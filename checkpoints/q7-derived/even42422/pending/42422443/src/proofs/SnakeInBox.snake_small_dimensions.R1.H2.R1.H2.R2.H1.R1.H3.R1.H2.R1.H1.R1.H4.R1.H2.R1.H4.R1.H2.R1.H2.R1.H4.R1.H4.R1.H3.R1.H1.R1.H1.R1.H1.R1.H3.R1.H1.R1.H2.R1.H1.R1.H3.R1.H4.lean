import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s39391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 7674638252865355120666) (lf 57349)) (node (lf 8560118009301034107016) (lf 117658213859356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1035937878814244998) (lf 1135009369001164858) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150634525732254580904) (lf 1062970466325332060) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 147336437276676) (lf 3162443) (lf 9445732855025110859812) (lf 147336437276676)) (node (lf 11215908654132681343016) (lf 14228717652) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14765695186) (lf 1144037459111051360) (lf 14765695186) (lf 14765695186)) (node (lf 62129856946225) (lf 6493992579054663139336) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51129237069837) (lf 3391869) (lf 9445732879214366670928) (lf 51129237069837)) (node (lf 8120639513) (lf 900818891990007836) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218701) (lf 999876091076919308) (lf 139103322218701) (lf 139103322218701)) (node (lf 974935) (lf 8559982881516640485388) (lf 974935) (lf 974935))) (node (node (lf 99517413499043) (lf 107214061568046) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971869) (lf 9150593959243499175976) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778806309) (lf 936847139790258212) (lf 6778806309) (lf 6778806309)) (node (lf 70927023726655) (lf 96768029491236) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1597603) (lf 3326245) (lf 8560226083593100328986) (lf 1597603)) (node (lf 4094009357) (lf 13423149096) (lf 4094009357) (lf 4094009357)) (node (lf 1679555) (lf 1116998268758130752) (lf 1679555) (lf 1679555)) (node (lf 1941613) (lf 1071984262045827123) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3277145) (lf 8191345257408394657840) (lf 1204243)) (node (lf 483379) (lf 125358687682646) (lf 483379) (lf 483379)) (node (lf 8120885333) (lf 135804450734131) (lf 8120885333) (lf 8120885333)) (node (lf 70926083956785) (lf 7305757404690416893960) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1288081174635470870) (lf 13087752250) (lf 9445804943405474496604) (lf 1288081174635470870)) (node (lf 94905178124558541550665754) (lf 1135017067730141212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105784551419033653416149022) (lf 11811577904) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056315) (lf 8191147079233580695564) (lf 2056315) (lf 2056315))) (node (node (lf 8412526037914533249156) (lf 1026927930309902400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575611) (lf 837764096207568940) (lf 12953575611) (lf 12953575611)) (node (lf 1062977070778040484) (lf 990888681219186736) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 2105473) (lf 129754184122416) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 9445795899922336022554) (lf 4764803079)) (node (lf 103915728511117) (lf 11543642156) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 123158725001312) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590573) (lf 6936606350433440595976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 3424615) (lf 8560289152679581302844) (lf 10671546503)) (node (lf 1098979476296319140) (lf 139654889193596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 1112479277041090568) (lf 6241869851) (lf 6241869851)) (node (lf 2023603) (lf 9445669789237164769288) (lf 2023603) (lf 2023603))) (node (node (lf 15100797085) (lf 1035935126880305176) (lf 15100797085) (lf 15100797085)) (node (lf 33539064438813) (lf 6862963506918730334248) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 16577790056) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 9445624755439914237964) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 26940786663433) (lf 117660831318102) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806492703664705601592) (lf 9298167914032467279916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266394310) (lf 990900781685899334) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 70926889394241) (lf 130855172161606) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188972293469052934) (lf 3408193) (lf 8781541981979301953572) (lf 1188972293469052934)) (node (lf 131403519221927) (lf 13423296570) (lf 131403519221927) (lf 131403519221927)) (node (lf 15034097864) (lf 9150548947436481200212) (lf 15034097864) (lf 15034097864)) (node (lf 110621361578709332567834702) (lf 122054918258696) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10404369013426501156891) (lf 3457393) (lf 8707863110767084290118) (lf 10404369013426501156891)) (node (lf 1564823) (lf 8264898035527627112476) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 16577036300) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852564565) (lf 90169349013516) (lf 7852564565) (lf 7852564565))) (node (node (lf 319523) (lf 878296496611885096) (lf 319523) (lf 319523)) (node (lf 106115557187765) (lf 954873083440300072) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821471) (lf 1112510064575086618) (lf 17248821471) (lf 17248821471)) (node (lf 141304224719069) (lf 8707908114877520871436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 128104447402121) (lf 138551552344176) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728707) (lf 1026930678283665460) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 1044949474772582480) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 1157564759124410560) (lf 140752387571806) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 286727) (lf 3293453) (lf 8781442897289941483546) (lf 286727)) (node (lf 1342130966160048162) (lf 10469900316) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 128106595147913) (lf 1008916280579457088) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1153042459476590643) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 3293515) (lf 9445795905419894161444) (lf 95118293049477)) (node (lf 97318524526761) (lf 15436677222) (lf 97318524526761) (lf 97318524526761)) (node (lf 16376365269) (lf 9150621013826612281444) (lf 16376365269) (lf 16376365269)) (node (lf 70926084202577) (lf 8117306057544056471560) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10537361549) (lf 3359103) (lf 8781713142954398154832) (lf 10537361549)) (node (lf 16711622837) (lf 7822257242551085383708) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 1062947927746248716) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023639) (lf 6936714439023520940044) (lf 2023639) (lf 2023639))) (node (node (lf 95119098552453) (lf 954870335466537012) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808194401697948) (lf 9298185926231953539112) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852630117) (lf 1044925280483172388) (lf 7852630117) (lf 7852630117)) (node (lf 141304358985967) (lf 120957285662756) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3457321) (lf 8191345245313766752282) (lf 2483101701)) (node (lf 26941055082509) (lf 126455112319016) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925315) (lf 9372062987713613070400) (lf 1925315) (lf 1925315)) (node (lf 68727060930661) (lf 1153049059969204328) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161240211) (lf 3277149) (lf 8560289146082511536176) (lf 14161240211)) (node (lf 1532083) (lf 15033303136) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 140749501890679) (lf 8120885273) (lf 8120885273)) (node (lf 958515) (lf 7674737322161552801800) (lf 958515) (lf 958515))) (node (node (lf 1302679) (lf 14362894422) (lf 9445795937305731367006) (lf 1302679)) (node (lf 1126004373065261234) (lf 9150611967044938924060) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862871) (lf 16577429564) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833435) (lf 7305757406889440149516) (lf 8523833435) (lf 8523833435))) (node (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 12819325103) (lf 9298023798844391161900) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 1112511165563125808) (lf 1892455) (lf 1892455)) (node (lf 70927023841345) (lf 114361826410556) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 7674638258362913259556) (lf 10134560903)) (node (lf 130304812884133) (lf 13423198254) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1035953272043389028) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 8190984947447971807240) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1253401) (lf 3244397) (lf 8117504250012521594950) (lf 1253401)) (node (lf 417831) (lf 963880281621315608) (lf 417831) (lf 417831)) (node (lf 14967087323) (lf 891811141637423112) (lf 14967087323) (lf 14967087323)) (node (lf 1859795) (lf 8781641045777941495816) (lf 1859795) (lf 1859795))) (node (node (lf 12953297049) (lf 878300893853155356) (lf 12953297049) (lf 12953297049)) (node (lf 35738221977629) (lf 774711502401011752) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338129) (lf 15973376110) (lf 6510338129) (lf 6510338129)) (node (lf 70926889492541) (lf 8707800028486463782924) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 57728186064937) (lf 1135030264486920288) (lf 57728186064937) (lf 57728186064937)) (node (lf 17248559295) (lf 864786793483468846) (lf 17248559295) (lf 17248559295)) (node (lf 9076870067985174806694) (lf 1044943977214443590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 70926084087873) (lf 127557308317776) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 110512261111943) (lf 3178821) (lf 8560226089090658467876) (lf 110512261111943)) (node (lf 16040452263) (lf 126456320278586) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 110621361574202983892762670) (lf 140746616209416) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 102815008792731) (lf 3473779) (lf 9445777909713082318918) (lf 102815008792731)) (node (lf 2023575) (lf 9150341751067296202780) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 806241099718197260) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114405) (lf 114358605185036) (lf 16712114405) (lf 16712114405))) (node (node (lf 1017911383462019235) (lf 107213658914856) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021045) (lf 1035937876733116456) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821457) (lf 1112516661644951578) (lf 17248821457) (lf 17248821457)) (node (lf 141304224522429) (lf 9445804899425009385484) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 101716168319113) (lf 85772107743256) (lf 101716168319113) (lf 101716168319113)) (node (lf 21744091140) (lf 9298023806540972556346) (lf 21744091140) (lf 21744091140)) (node (lf 128108608659657) (lf 1062963869255565392) (lf 128108608659657) (lf 128108608659657)) (node (lf 1157563659344150720) (lf 130857722298476) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 7674737332057157451802) (lf 1204357)) (node (lf 1417261) (lf 117658348077086) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 1144024269400817728) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 909419) (lf 1044957171353976926) (lf 909419) (lf 909419))) (node (node (lf 112161730035853) (lf 3244369) (lf 8117459201921619902512) (lf 112161730035853)) (node (lf 864788446912544936) (lf 17047289982) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 118211661586583) (lf 1144050653250650224) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129722695761) (lf 8781388844198808289288) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506572230797) (lf 3539327) (lf 8707863122861712195676) (lf 121506572230797)) (node (lf 12416524441) (lf 9297996768450533867548) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976408625308) (lf 1153019920293822476) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956283625) (lf 8191093036038052151308) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125905424130181) (lf 1135014320561684532) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592315) (lf 1144006672785473576) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132963) (lf 1071946878650048548) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358756543) (lf 130852890460196) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 303109) (lf 3244331) (lf 9445723842328297963546) (lf 303109)) (node (lf 59926672416781) (lf 98967589650476) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906513101) (lf 1035944475950366804) (lf 15906513101) (lf 15906513101)) (node (lf 13429734148749317144620) (lf 1153051258992459884) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838659603) (lf 3277151) (lf 8117459208518689669180) (lf 5838659603)) (node (lf 93091568025198314593337380) (lf 15301738596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967193) (lf 1112466082901360648) (lf 8120967193) (lf 8120967193)) (node (lf 2023669) (lf 8707754990291166740488) (lf 2023669) (lf 2023669))) (node (node (lf 14966841503) (lf 1597552) (lf 9445804950002544263272) (lf 14966841503)) (node (lf 1548349) (lf 1144000075715706908) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 13959618640) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599019) (lf 8781496932788888633356) (lf 16980599019) (lf 16980599019))) (node (node (lf 15503532199) (lf 13423370352) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 1035937877001551916) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 990895284127760444) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70927023743073) (lf 129754989428796) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1368199) (lf 3522871) (lf 8781442902787499622436) (lf 1368199)) (node (lf 1062952877965025444) (lf 123157382692916) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1513271053890756686) (lf 1144039663100477540) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135037413527748780) (lf 9445363544462503018504) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12416393353) (lf 3162479) (lf 8781587036667273412678) (lf 12416393353)) (node (lf 1564857) (lf 8265096191712208519192) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 990890333439754248) (lf 14967070931) (lf 14967070931)) (node (lf 2007157) (lf 9445732839631948070920) (lf 2007157) (lf 2007157))) (node (node (lf 105563720745112) (lf 107212853608476) (lf 105563720745112) (lf 105563720745112)) (node (lf 68723839311901) (lf 810740299420041256) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838173) (lf 17181892736) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658419772) (lf 8560280119092047478796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 89464347826474012186542088) (lf 1117018065000661092) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197728433) (lf 900822192135553076) (lf 141300197728433) (lf 141300197728433)) (node (lf 57731273498665) (lf 1071965574978715718) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358969569) (lf 122060555403356) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 110512261243017) (lf 3293509) (lf 8191345250811324891172) (lf 110512261243017)) (node (lf 35737416622125) (lf 139650460008506) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 1144030862041284692) (lf 14430134419) (lf 14430134419)) (node (lf 139654017663206) (lf 7305604282303086018568) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 120407194820755) (lf 3408249) (lf 8191345275000580702288) (lf 120407194820755)) (node (lf 3825639465) (lf 900814493943431196) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 1112497969007476748) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549845) (lf 129751768203276) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528894308389) (lf 878300894926897196) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138605) (lf 7896161319033439420456) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181492323) (lf 1153019921233346586) (lf 7181492323) (lf 7181492323)) (node (lf 9445872513900345131228) (lf 108861986488346) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 128105521225897) (lf 136349643374616) (lf 128105521225897) (lf 128105521225897)) (node (lf 1468220762757849094) (lf 1026930678686318650) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 128108608430249) (lf 1153035862406725683) (lf 128108608430249) (lf 128108608430249)) (node (lf 3318163) (lf 7674584209669826576410) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 8707755000186771390490) (lf 1335431)) (node (lf 7315267629) (lf 139648580960286) (lf 7315267629) (lf 7315267629)) (node (lf 745551) (lf 1008911877164236864) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 1071978769118249054) (lf 16846266603) (lf 16846266603))) (node (node (lf 1294470) (lf 3162451) (lf 8117504237917893689392) (lf 1294470)) (node (lf 105564995961000) (lf 14227996756) (lf 105564995961000) (lf 105564995961000)) (node (lf 1108003719927611542) (lf 135800692301860) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129722499121) (lf 8117360100739585015816) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14832607389) (lf 13087604776) (lf 8781695135152958406748) (lf 14832607389)) (node (lf 1531963) (lf 954873082634993692) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 10335739930) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445854497302812360888) (lf 6936768482219049484300) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125906229436549) (lf 107214866874426) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228341791) (lf 810742498443296812) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 1153057305299779620) (lf 130307766132901) (lf 130307766132901)) (node (lf 9445881521099734106302) (lf 114361021104176) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 90169349832837) (lf 3178801) (lf 9445732849527552720922) (lf 90169349832837)) (node (lf 59927477723149) (lf 116559775957036) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480269) (lf 1144030867007455316) (lf 15906480269) (lf 15906480269)) (node (lf 139104127639781) (lf 76974940848136) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893319) (lf 3391845) (lf 8781541995173441486908) (lf 10268893319)) (node (lf 134702591025317) (lf 16912449648) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 806229004821676040) (lf 1794139) (lf 1794139)) (node (lf 2007219) (lf 8191291192222633558024) (lf 2007219) (lf 2007219))) (node (node (lf 14966579351) (lf 878287699444989976) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311931) (lf 109961766895646) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008928926708973726) (lf 16577691740) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17114816731) (lf 8191246158425383026700) (lf 17114816731) (lf 17114816731))) (node (node (lf 15503581351) (lf 1008922877850550356) (lf 15503581351) (lf 15503581351)) (node (lf 35738222010417) (lf 8265096202707324796972) (lf 35738222010417) (lf 35738222010417)) (node (lf 131407277777063) (lf 1071960072789655603) (lf 131407277777063) (lf 131407277777063)) (node (lf 70926889590881) (lf 120959567364166) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122313) (lf 3277117) (lf 7674737337554715590692) (lf 1122313)) (node (lf 8707709976289488437388) (lf 136351522422836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329734856) (lf 138551887888496) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826572574823) (lf 103363220307976) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 50031738724379) (lf 3285391) (lf 8707854103567829532742) (lf 50031738724379)) (node (lf 1564851) (lf 9150593950447406153752) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 1071955126732570632) (lf 16846119067) (lf 16846119067)) (node (lf 8121131061) (lf 8781713103371979554824) (lf 8121131061) (lf 8121131061))) (node (node (lf 123158188507288) (lf 878300893987373086) (lf 123158188507288) (lf 123158188507288)) (node (lf 68723570745373) (lf 837761897184313384) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345490653) (lf 936847139119169562) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224768189) (lf 8560289126291302236172) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 92919941079177) (lf 1117019164512288870) (lf 92919941079177) (lf 92919941079177)) (node (lf 17248559289) (lf 9297996781644673400884) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642341) (lf 990906279244038224) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304224751809) (lf 140752253354076) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7379454317793297612932) (lf 3227975) (lf 9445723847825856102436) (lf 7379454317793297612932)) (node (lf 35737416605737) (lf 12885819456) (lf 35737416605737) (lf 35737416605737)) (node (lf 696403) (lf 9150621006130030886998) (lf 696403) (lf 696403)) (node (lf 1144045712696983726) (lf 8559982879317617229832) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981886983818403986) (lf 3539321) (lf 9445723872015111913552) (lf 981886983818403986)) (node (lf 4362543129) (lf 9150359765465805717532) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766813) (lf 1112503466565697548) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443416757) (lf 7305604284502109274124) (lf 16443416757) (lf 16443416757))) (node (node (lf 88255274414891845003001860) (lf 107213927350316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139101174472877) (lf 8265105207707556298792) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772442787) (lf 846775147242684452) (lf 15772442787) (lf 15772442787)) (node (lf 9335178535360133824700) (lf 127553684439066) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8560118009301034123428) (lf 102265050841116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127007083520135) (lf 1008908578629353530) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835670185) (lf 999920075568562268) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178761) (lf 8707601877799440515098) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 8117360110635189665818) (lf 155653)) (node (lf 7181131821) (lf 123155772080156) (lf 7181131821) (lf 7181131821)) (node (lf 1035945575395639430) (lf 1144016568390123578) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129196200) (lf 1112518865097424988) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 147337511018500) (lf 3195211) (lf 8707908128071660404772) (lf 147337511018500)) (node (lf 11216124826914795126824) (lf 14362935382) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134155184283858) (lf 9298276029010826690656) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084202601) (lf 6936714436824497684488) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 51131384569883) (lf 3416479) (lf 8707908152260916215888) (lf 51131384569883)) (node (lf 12953526453) (lf 9297969746852769595420) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 1112511163147206668) (lf 139103053717661) (lf 139103053717661)) (node (lf 2040055) (lf 8781343810401557757964) (lf 2040055) (lf 2040055))) (node (node (lf 125905692565667) (lf 878304193998700596) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905906333) (lf 8486529186987256873000) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315726437) (lf 1112503468176310308) (lf 7315726437) (lf 7315726437)) (node (lf 115457138711704186634747966) (lf 103365099356196) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 873787397950718084) (lf 3375401) (lf 8707800036183045177370) (lf 873787397950718084)) (node (lf 7315365933) (lf 116559507521576) (lf 7315365933) (lf 7315365933)) (node (lf 1794253) (lf 1135012667536048192) (lf 1794253) (lf 1794253)) (node (lf 62129722712165) (lf 1071984266676387944) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10109185075051814371347) (lf 3178845) (lf 8560280138883256778800) (lf 10109185075051814371347)) (node (lf 417827) (lf 14362214486) (lf 417827) (lf 417827)) (node (lf 5839167513) (lf 135805256138803) (lf 5839167513) (lf 5839167513)) (node (lf 111225898279995991730552880) (lf 8117414143935113560072) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10671579287) (lf 13087801408) (lf 8707908159957497610334) (lf 10671579287)) (node (lf 105016045559963) (lf 8265096193911231774748) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664121374) (lf 12013928496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849851) (lf 8560081960708442816524) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412526040113556504708) (lf 1035935129564659776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 9297996777246626889772) (lf 12953575599) (lf 12953575599)) (node (lf 1099005867797004452) (lf 990890336124108848) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70927023841401) (lf 130853695766576) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 9445804907121590779930) (lf 4764917767)) (node (lf 130304812916909) (lf 136350985551916) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 1117015866312949856) (lf 6375989319) (lf 6375989319)) (node (lf 130307497500845) (lf 7305541231908302716936) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14429708439) (lf 3309929) (lf 8781650081564498575420) (lf 14429708439)) (node (lf 1098981675319574692) (lf 900818891721572376) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376087635) (lf 806241099449761800) (lf 6376087635) (lf 6376087635)) (node (lf 2056419) (lf 8191345235418162102280) (lf 2056419) (lf 2056419))) (node (node (lf 12953313433) (lf 107212585173016) (lf 12953313433) (lf 12953313433)) (node (lf 68723570860077) (lf 7084324435803647606824) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338141) (lf 15839158380) (lf 6510338141) (lf 6510338141)) (node (lf 2072701) (lf 8117504218126684389388) (lf 2072701) (lf 2072701))) (node (node (lf 26940786647049) (lf 1144031966183538774) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806492703664705568816) (lf 1116987273641852972) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9076870068535266394278) (lf 1112510067527876678) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 70926621089889) (lf 140750776959046) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1188972293469052932) (lf 3440961) (lf 9445624768634053771300) (lf 1188972293469052932)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 8412724220483030745172) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 127552476479496) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10404369013426366930962) (lf 3482023) (lf 8781650087062056714310) (lf 10404369013426366930962)) (node (lf 2023615) (lf 8412471988117571960860) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 806229005090111500) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852564533) (lf 96766418878476) (lf 7852564533) (lf 7852564533))) (node (node (lf 811043) (lf 878300894658461736) (lf 811043) (lf 811043)) (node (lf 106115557187757) (lf 963880282695057448) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474257) (lf 999897533902471194) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719037) (lf 8781695091172493295628) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101716705222821) (lf 139651063988336) (lf 101716705222821) (lf 101716705222821)) (node (lf 1859779) (lf 1135017069340753972) (lf 1859779) (lf 1859779)) (node (lf 13282196222757368004648) (lf 1112516665268830288) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 9482770506747171569856) (lf 129757942218856) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 7305757414586021543962) (lf 286739)) (node (lf 1342130966965370924) (lf 136349911810076) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 128107132035209) (lf 1026930679088971840) (lf 128107132035209) (lf 128107132035209)) (node (lf 893035) (lf 1153042462899437660) (lf 893035) (lf 893035))) (node (node (lf 94568470126724) (lf 3342667) (lf 9445804912619148918820) (lf 94568470126724)) (node (lf 106114751783085) (lf 1638512) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 1117018059967430756) (lf 1761367) (lf 1761367)) (node (lf 70926084202545) (lf 8191093033839028895752) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12684861595) (lf 3383707) (lf 9445795929609149972560) (lf 12684861595)) (node (lf 12953526441) (lf 8264979100320919928860) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344028) (lf 1112518859728715788) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2039929) (lf 7305649320498383061004) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 1026927929504596020) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401632412) (lf 1035920280788975656) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693605) (lf 1044933530847346724) (lf 7315693605) (lf 7315693605)) (node (lf 141304358985951) (lf 122056797306916) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 73733) (lf 3522857) (lf 8560280126788628873242) (lf 73733)) (node (lf 59926672416805) (lf 11275206696) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925339) (lf 963886881912307796) (lf 1925339) (lf 1925339)) (node (lf 62129722662957) (lf 1153057309863182440) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 945853788618670227) (lf 3293533) (lf 8781650074967428808752) (lf 945853788618670227)) (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 630578718045208584) (lf 8120967253) (lf 8120967253)) (node (lf 1007715) (lf 8117459179931387346952) (lf 1007715) (lf 1007715))) (node (node (lf 14966579351) (lf 15033983072) (lf 9445804944504986124382) (lf 14966579351)) (node (lf 9224227824150620029082) (lf 1035913683719208988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 13289021510) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833403) (lf 8117414146134136815628) (lf 8523833403) (lf 8523833403))) (node (node (lf 6912548903) (lf 116561655914580) (lf 6912548903) (lf 6912548903)) (node (lf 12819325087) (lf 954873083708735532) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 1044933531652653104) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023808625) (lf 120958896275516) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 8117360116132747804708) (lf 11208302727)) (node (lf 130303739076749) (lf 102266661453876) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756686) (lf 125357748256868) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1067481769849749676) (lf 8559919828922833928200) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677910025) (lf 3260781) (lf 8191291226307494019142) (lf 1677910025)) (node (lf 516135) (lf 1008916277895102488) (lf 516135) (lf 516135)) (node (lf 14832853203) (lf 1112497968739041288) (lf 14832853203) (lf 14832853203)) (node (lf 1859763) (lf 9445723832432693313544) (lf 1859763) (lf 1859763))) (node (node (lf 15100780697) (lf 878304192388087836) (lf 15100780697) (lf 15100780697)) (node (lf 68723839311925) (lf 9297933724652820332584) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838175) (lf 16577839214) (lf 8657838175) (lf 8657838175)) (node (lf 70926889361469) (lf 8781587004781436207116) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 57727649128457) (lf 1144037463741677664) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557171377) (lf 1026930677881012270) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 1112516664597741638) (lf 1908841) (lf 1908841)) (node (lf 141304359002361) (lf 129756331606096) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 92919001325701) (lf 3195205) (lf 8707800041680603316260) (lf 92919001325701)) (node (lf 16040583343) (lf 12483166266) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 9371972926716181774420) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 6051225685288554807304) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407194837147) (lf 3539315) (lf 8781713137456840015942) (lf 120407194837147)) (node (lf 9076653869361316282518) (lf 6641602571436743295004) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 1112485874379390988) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114389) (lf 120955675049996) (lf 16712114389) (lf 16712114389))) (node (node (lf 1351717) (lf 1116999921246863400) (lf 1351717) (lf 1351717)) (node (lf 103916399599773) (lf 109962437984296) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564942032) (lf 1071955127940530202) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104664527069) (lf 90170288537626) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 128105521160357) (lf 13423018008) (lf 128105521160357) (lf 128105521160357)) (node (lf 178127595274244) (lf 9371810782835944980538) (lf 178127595274244) (lf 178127595274244)) (node (lf 128108608659625) (lf 1112518864292118608) (lf 128108608659625) (lf 128108608659625)) (node (lf 3162371) (lf 140753327095916) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 8117459189826991996954) (lf 1335429)) (node (lf 3288703013) (lf 123155906297886) (lf 3288703013) (lf 3288703013)) (node (lf 127556839325832) (lf 954868681635692608) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007723) (lf 1112516666208354398) (lf 1007723) (lf 1007723))) (node (node (lf 918828892453707908) (lf 3260753) (lf 8191246178216592326704) (lf 918828892453707908)) (node (lf 864788446912544936) (lf 117661971955796) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976533143) (lf 1144052852273938544) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129722695729) (lf 9445471630853560107016) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121508719730843) (lf 13087473688) (lf 8781650099156684619868) (lf 121508719730843)) (node (lf 16711622825) (lf 9371783744745506291740) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 1153057303689166860) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 8560027917512914272268) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99517413499013) (lf 1144021519816441908) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 6862999537914772619308) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425509) (lf 1071955128611618852) (lf 128108474425509) (lf 128108474425509)) (node (lf 140204578824415) (lf 140748495257636) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 8560289133987883630618) (lf 9463472261)) (node (lf 33538124849165) (lf 102266124582956) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432077) (lf 116561655234644) (lf 14027432077) (lf 14027432077)) (node (lf 13429788193594314407980) (lf 1153057310131617900) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5838725143) (lf 3318163) (lf 8191246184813662093372) (lf 5838725143)) (node (lf 11363716799950966136882) (lf 136354743648356) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956272724) (lf 9127223304) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056437) (lf 8781541966586139164680) (lf 2056437) (lf 2056437))) (node (node (lf 10671579287) (lf 16644595832) (lf 9445804952201567518828) (lf 10671579287)) (node (lf 35738222026805) (lf 7822176178857304195102) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612319) (lf 16577593424) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599003) (lf 9445579719443640451084) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745419427) (lf 138551888470140) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 109962706419756) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777123) (lf 1044938474622779443) (lf 131407277777123) (lf 131407277777123)) (node (lf 70927023743041) (lf 130854501072956) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1630343) (lf 3359035) (lf 7305757420083579682852) (lf 1630343)) (node (lf 1062946280693858444) (lf 125356405981236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513271053890756686) (lf 126457259884646) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1957999) (lf 84671522357256) (lf 1957999) (lf 1957999))) (node (node (lf 101165338640520) (lf 3211631) (lf 9445669823322025230406) (lf 101165338640520)) (node (lf 1515687) (lf 9150539907251877609496) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 1044933528968298504) (lf 16846151899) (lf 16846151899)) (node (lf 8389599349) (lf 8707908112678497615880) (lf 8389599349) (lf 8389599349))) (node (node (lf 123155906789528) (lf 1116999920441557020) (lf 123155906789528) (lf 123155906789528)) (node (lf 33538661785629) (lf 900822191330246696) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 738675004706947098) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672658288700) (lf 8707854071681992327180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 89464347826477860678582280) (lf 1135032463510175844) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17248559293) (lf 8412553066105004310580) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642343) (lf 1112519963132674118) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358969537) (lf 127558113624156) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 756688309476966532) (lf 3342661) (lf 8560280132286187012132) (lf 756688309476966532)) (node (lf 35737416622121) (lf 13423345728) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 9372081013107238862932) (lf 14698569875) (lf 14698569875)) (node (lf 131407344877742) (lf 7674539163777948139528) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 837756402579759250) (lf 3424633) (lf 8560280156475442823248) (lf 837756402579759250)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441811996) (lf 936825693676134412) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549813) (lf 130851279847436) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894341157) (lf 878304193461829676) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138589) (lf 8265096200508301541416) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 806241101328810020) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345131196) (lf 114359544709146) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 128104984289417) (lf 92369446043676) (lf 128104984289417) (lf 128104984289417)) (node (lf 1468229558850871302) (lf 109963645943866) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 136904835899593) (lf 1153035865829670992) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326211) (lf 8117306067439661121562) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 9445624763136495632410) (lf 1597575)) (node (lf 4094009381) (lf 94569274638376) (lf 4094009381) (lf 4094009381)) (node (lf 876623) (lf 9150593972437638709312) (lf 876623) (lf 876623)) (node (lf 16040943843) (lf 1153043562411065438) (lf 16040943843) (lf 16040943843))) (node (node (lf 1425542) (lf 3195219) (lf 8191291214212866113584) (lf 1425542)) (node (lf 105564995944616) (lf 136353669906516) (lf 105564995944616) (lf 105564995944616)) (node (lf 1108007568553853078) (lf 135802302988339) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084153425) (lf 8191147077034557440008) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 121508719730829) (lf 13087637548) (lf 9445777921807710224476) (lf 121508719730829)) (node (lf 4094124059) (lf 1026930676673052700) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701855) (lf 16577151002) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284664) (lf 7305703363693911605260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6641602578041397330052) (lf 1144021520219095098) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341883) (lf 9297969755648862617644) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 846773490995847216) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099733975230) (lf 120958090969136) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3211569) (lf 8707908122574102265882) (lf 1105927)) (node (lf 103915728511141) (lf 123156845821996) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472298815628) (lf 1008923977697722454) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 130307900350637) (lf 5682227753418909384712) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14429659287) (lf 3457381) (lf 8191345264005464424508) (lf 14429659287)) (node (lf 846777897163571364) (lf 17046683760) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376104027) (lf 738665109102297096) (lf 6376104027) (lf 6376104027)) (node (lf 2056439) (lf 8560226073697495678984) (lf 2056439) (lf 2056439))) (node (node (lf 14966841503) (lf 878307490654584856) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504365) (lf 9150539910550412492830) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465621479582) (lf 14899634270) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816699) (lf 8560181039900245147660) (lf 17114816699) (lf 17114816699))) (node (node (lf 15503515783) (lf 116561319690324) (lf 15503515783) (lf 15503515783)) (node (lf 70922862567473) (lf 8412670155297269645356) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608413863) (lf 1071960077420576828) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926889590849) (lf 122059079008326) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1188963496369373188) (lf 3309885) (lf 8117459195324550135844) (lf 1188963496369373188)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 123159329734856) (lf 139651399532656) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856897071) (lf 108860778528776) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 50031738740763) (lf 3309935) (lf 8781641079862801956934) (lf 50031738740763)) (node (lf 1466535) (lf 1116976278525575192) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 1153019920025387016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 9445795890026731372552) (lf 8389566565) (lf 8389566565))) (node (node (lf 123158188490904) (lf 954870333990141982) (lf 123158188490904) (lf 123158188490904)) (node (lf 95509714830349899919622172) (lf 900825489865179176) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321437) (lf 1112503467505221658) (lf 15101321437) (lf 15101321437)) (node (lf 139105067180253) (lf 8707863078881247084556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 128104447402149) (lf 1135033563021803622) (lf 128104447402149) (lf 128104447402149)) (node (lf 17248559281) (lf 9298023803242437673012) (lf 17248559281) (lf 17248559281)) (node (lf 62129454227497) (lf 1112510068198965328) (lf 62129454227497) (lf 62129454227497)) (node (lf 141304224555201) (lf 127558247841886) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 900812294652502150) (lf 3260743) (lf 8560289139485441769508) (lf 900812294652502150)) (node (lf 62125695672361) (lf 136352327729216) (lf 62125695672361) (lf 62125695672361)) (node (lf 761941) (lf 1117010363386036310) (lf 761941) (lf 761941)) (node (lf 62129856946281) (lf 8707556831907562078216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 981886983952621714) (lf 3187075) (lf 8560289163674697580624) (lf 981886983952621714)) (node (lf 8120705081) (lf 9297933718055750565916) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928845) (lf 990890333708189708) (lf 123709890928845) (lf 123709890928845)) (node (lf 991351) (lf 7674539165976971395084) (lf 991351) (lf 991351))) (node (node (lf 88255274414894044026257412) (lf 1116999921515298860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 8412679160297501147176) (lf 139101174472861) (lf 139101174472861)) (node (lf 8634112179769926238370) (lf 891811143516471332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872510601273245884) (lf 129752707727386) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8560081976655523119240) (lf 105563585773596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127008023044231) (lf 9298167921729048674362) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425608) (lf 1112511168515915868) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211529) (lf 8781388854094412939290) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 8191147086930162090010) (lf 286725)) (node (lf 7181033507) (lf 125354795368476) (lf 7181033507) (lf 7181033507)) (node (lf 128107132035271) (lf 9372080998813587701818) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020815994978472) (lf 1071977669606621276) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 147337511141389) (lf 3244363) (lf 8781695104366632828964) (lf 147337511141389)) (node (lf 11216124835161333678124) (lf 15034024032) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16376307922) (lf 9372063005305799114848) (lf 16376307922) (lf 16376307922)) (node (lf 62129856913489) (lf 7305649318299359805448) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 51131384569869) (lf 3441021) (lf 8781695128555888640080) (lf 51131384569869)) (node (lf 12416622761) (lf 7084387479601361141788) (lf 12416622761) (lf 12416622761)) (node (lf 139103053652125) (lf 1044933529236733964) (lf 139103053652125) (lf 139103053652125)) (node (lf 2089207) (lf 9445426597056309575692) (lf 2089207) (lf 2089207))) (node (node (lf 125906229436579) (lf 878307492533633076) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 1026913081534218280) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930430971941) (lf 990890335318802468) (lf 59930430971941) (lf 59930430971941)) (node (lf 115457138711704186634616894) (lf 108862657576996) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1089541) (lf 3408169) (lf 8781587012478017601562) (lf 1089541)) (node (lf 7315234829) (lf 117659019165736) (lf 7315234829) (lf 7315234829)) (node (lf 1925325) (lf 1144019866925006912) (lf 1925325) (lf 1925325)) (node (lf 68727060930667) (lf 1112519965414375528) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403111059) (lf 3195229) (lf 8707854091473201627184) (lf 10403111059)) (node (lf 417811) (lf 136353804124246) (lf 417811) (lf 417811)) (node (lf 8120967255) (lf 135805658841139) (lf 8120967255) (lf 8120967255)) (node (lf 111225898279994892218925104) (lf 8560136001704948105224) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1302683) (lf 1638595) (lf 8781695136252470034526) (lf 1302683)) (node (lf 138001528610971) (lf 1008892085954936860) (lf 138001528610971) (lf 138001528610971)) (node (lf 105785658228184424395685918) (lf 12616958003) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389615723) (lf 8707655913298387664908) (lf 8389615723) (lf 8389615723))) (node (node (lf 8412526040113757855876) (lf 107215269527616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575583) (lf 900825490133614636) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260004) (lf 1112510066051481648) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70927023841393) (lf 140749300564016) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4765048839) (lf 3473717) (lf 6936768495413189017636) (lf 4765048839)) (node (lf 130304007577741) (lf 138550008840236) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1135030264822464608) (lf 7449731143) (lf 7449731143)) (node (lf 139104127393965) (lf 7674476113383164837896) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642887) (lf 3178861) (lf 8781695117560772362300) (lf 14429642887)) (node (lf 466995) (lf 864774698855563288) (lf 466995) (lf 466995)) (node (lf 8255168603) (lf 1112485874110955528) (lf 8255168603) (lf 8255168603)) (node (lf 2056403) (lf 8560280116893024223240) (lf 2056403) (lf 2056403))) (node (node (lf 15100797081) (lf 878288799225069596) (lf 15100797081) (lf 15100797081)) (node (lf 68723570860061) (lf 900814494748737576) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 16577822828) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889607277) (lf 8191291194421656813580) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 57727649128485) (lf 1026943873429831776) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575613) (lf 1135001672419770412) (lf 12953575613) (lf 12953575613)) (node (lf 9076843046387410583718) (lf 999907980940656710) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 70926621089857) (lf 120960238452816) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 92919001325703) (lf 3522881) (lf 8117504231320823922724) (lf 92919001325703)) (node (lf 131404458762415) (lf 123157785346106) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 110621361578709332567638062) (lf 129751499767816) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10404369013426501148690) (lf 3359091) (lf 9445732873716808532038) (lf 10404369013426501148690)) (node (lf 1368215) (lf 8486258964412544385052) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 1112473779751305228) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852433461) (lf 103363488743436) (lf 7852433461) (lf 7852433461))) (node (node (lf 11208532131) (lf 1026927928699289640) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 1008916278968844328) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101305041) (lf 1112511164086730778) (lf 15101305041) (lf 15101305041)) (node (lf 141304224653533) (lf 9445777877827245113356) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 97318121808009) (lf 1135043458626453624) (lf 97318121808009) (lf 97318121808009)) (node (lf 21744091220) (lf 1144013269855240244) (lf 21744091220) (lf 21744091220)) (node (lf 13282196226605860044840) (lf 1062963868517138483) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 1157564759124213952) (lf 130857453863016) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1161947396767268868) (lf 3522835) (lf 8560136011600552755226) (lf 1161947396767268868)) (node (lf 1342130966965354530) (lf 138548935098396) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127557309112518) (lf 109964048597056) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449960547) (lf 1153057309057876060) (lf 7449960547) (lf 7449960547))) (node (node (lf 112160656171140) (lf 3178833) (lf 8707709976285125509168) (lf 112160656171140)) (node (lf 106114751783081) (lf 16644636792) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376054855) (lf 1117019159479058534) (lf 6376054855) (lf 6376054855)) (node (lf 62129856716849) (lf 8560027915313891016712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832345243) (lf 3441023) (lf 9445804936808404729936) (lf 14832345243)) (node (lf 12953526425) (lf 837755300114546716) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811278492) (lf 1071955127001006092) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034793) (lf 7674584201973245181964) (lf 8658034793) (lf 8658034793))) (node (node (lf 99517145063557) (lf 107214464221236) (lf 99517145063557) (lf 99517145063557)) (node (lf 9298010295745849426076) (lf 9150620980841263448104) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7852564517) (lf 1112516662316040228) (lf 7852564517) (lf 7852564517)) (node (lf 141304358887647) (lf 127554355527716) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 8707854079378573721626) (lf 2483134469)) (node (lf 33538393350157) (lf 136350717116456) (lf 33538393350157) (lf 33538393350157)) (node (lf 128657491853506) (lf 1008922878186094676) (lf 128657491853506) (lf 128657491853506)) (node (lf 68727060930605) (lf 1071986465699643500) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080579607) (lf 3342685) (lf 8707908134668730171440) (lf 2080579607)) (node (lf 1466515) (lf 138553498501216) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 806221308240166920) (lf 6510256153) (lf 6510256153)) (node (lf 811059) (lf 8191246156226359771144) (lf 811059) (lf 811059))) (node (node (lf 1564831) (lf 15302418532) (lf 8781713156148537688168) (lf 1564831)) (node (lf 1126003273486450842) (lf 9150620974244193681436) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862815) (lf 13959299123) (lf 140202833862815) (lf 140202833862815)) (node (lf 8255135803) (lf 8560136003903971360780) (lf 8255135803) (lf 8255135803))) (node (node (lf 6912598055) (lf 117661167542358) (lf 6912598055) (lf 6912598055)) (node (lf 17114325179) (lf 1008916279237279788) (lf 17114325179) (lf 17114325179)) (node (lf 61029808365639) (lf 1112516663121346608) (lf 61029808365639) (lf 61029808365639)) (node (lf 70927023808609) (lf 122058407919676) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 8191147092427720228900) (lf 13355786375)) (node (lf 130304812884109) (lf 105565196386356) (lf 130304812884109) (lf 130304812884109)) (node (lf 184724396580942) (lf 1117018065336205412) (lf 184724396580942) (lf 184724396580942)) (node (lf 1135037413930401964) (lf 8707493781512778776584) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3825410057) (lf 3309933) (lf 8560226107782356140102) (lf 3825410057)) (node (lf 93696104730989123072213014) (lf 1117002668952191000) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 936847137911209992) (lf 16846135515) (lf 16846135515)) (node (lf 1728691) (lf 8707863076682223829000) (lf 1728691) (lf 1728691))) (node (node (lf 15101075613) (lf 963877533110681628) (lf 15101075613) (lf 15101075613)) (node (lf 35738221912093) (lf 783718701655769128) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329681) (lf 17180917811) (lf 70925010329681) (lf 70925010329681)) (node (lf 68726792364093) (lf 9445669791436188024844) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 89464347826477860678582308) (lf 1035953271707844708) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12953559225) (lf 1144009971320356910) (lf 12953559225) (lf 12953559225)) (node (lf 62129454243941) (lf 1062958375723958342) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304359002337) (lf 130855843250256) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110511187370117) (lf 3227973) (lf 8781587017975575740452) (lf 110511187370117)) (node (lf 1071961176731410598) (lf 136351925076026) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 1117009263874408532) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 6493947543058389352456) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102814874558611) (lf 3252619) (lf 9445795924111591833670) (lf 102814874558611)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 846775145632071692) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114357) (lf 122055186694156) (lf 16712114357) (lf 16712114357))) (node (node (lf 29140078370853) (lf 1135014319756378152) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 1117002670025932840) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 1112519960179884058) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527037) (lf 96767358402586) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128104447385737) (lf 116558433779736) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 954873084648259642) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1071971072536854608) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227907) (lf 140753461313646) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3293467) (lf 8191246166121964421146) (lf 1597573)) (node (lf 4094042157) (lf 136350046027806) (lf 4094042157) (lf 4094042157)) (node (lf 1044949476249747592) (lf 9298113881832055013440) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 1062971569863491678) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745353863) (lf 3293521) (lf 8560181059691454447664) (lf 11745353863)) (node (lf 97318457409704) (lf 123159530176596) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108007568553951430) (lf 135798813253640) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084186193) (lf 7305703361494888349704) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12684861581) (lf 13087506460) (lf 9445732885811436437596) (lf 12684861581)) (node (lf 16711622809) (lf 864776897878818844) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 10335182874) (lf 53332690034775) (lf 53332690034775)) (node (lf 141303956185273) (lf 8707601870102859120652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 125906229502117) (lf 878307492936286266) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 1112519960850972708) (lf 130307497681061) (lf 130307497681061)) (node (lf 140203773386943) (lf 103365904662576) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11074084997) (lf 3309867) (lf 8707863086577828479002) (lf 11074084997)) (node (lf 59927477723173) (lf 105564659515436) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906611405) (lf 1117009269243183188) (lf 15906611405) (lf 15906611405)) (node (lf 13429788191944845590572) (lf 1153052358504087662) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893331) (lf 3514795) (lf 8560181066288524214332) (lf 10268893331)) (node (lf 11363716797751741530148) (lf 15435956326) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549291054145634328) (lf 12013600776) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2007267) (lf 9445624753240890982408) (lf 2007267) (lf 2007267))) (node (node (lf 12819095707) (lf 16913031292) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026797) (lf 8264898036627138740254) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 14764703795) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980598971) (lf 7674737324360576057356) (lf 16980598971) (lf 16980598971))) (node (node (lf 15503515811) (lf 139651400097918) (lf 15503515811) (lf 15503515811)) (node (lf 1581121) (lf 1117002670294368300) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 1044938479656304700) (lf 128108608643271) (lf 128108608643271)) (node (lf 70927023611969) (lf 140750105870396) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 8707709969688055742500) (lf 13355901063)) (node (lf 1062952877965025420) (lf 126455917625396) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184725470445649) (lf 1117019164847833190) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856929895) (lf 90169080578056) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269787) (lf 3244399) (lf 8191345269503022563398) (lf 1269787)) (node (lf 1515671) (lf 8265105198911463276568) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 1112516660436992008) (lf 14967070875) (lf 14967070875)) (node (lf 8121131109) (lf 8781695088973470040072) (lf 8121131109) (lf 8121131109))) (node (node (lf 1008911880251736216) (lf 1135014318951071772) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 68723570810925) (lf 7822257249148155150376) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838161) (lf 806234503587856410) (lf 8657838161) (lf 8657838161)) (node (lf 141304224768237) (lf 8781641047976964751372) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 89464347826477860678565896) (lf 1144039662764933220) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12953526449) (lf 837768494254080052) (lf 12953526449) (lf 12953526449)) (node (lf 62129454243881) (lf 1153030368271532102) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304358772929) (lf 129757136912476) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 900803497552822404) (lf 3162439) (lf 8707854084876131860516) (lf 900803497552822404)) (node (lf 62125695688745) (lf 116561118134336) (lf 62125695688745) (lf 62125695688745)) (node (lf 8043744303020015894674) (lf 1008923971792142422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139654017663150) (lf 8117261021547782684680) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 981871590655615122) (lf 3449251) (lf 8707854109065387671632) (lf 981871590655615122)) (node (lf 8120639541) (lf 8264916049926136627228) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 936847138179645452) (lf 139103322218715) (lf 139103322218715)) (node (lf 16443547861) (lf 140746884644876) (lf 16443547861) (lf 16443547861))) (node (node (lf 88253503491431971867082756) (lf 1008913530458210348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472885) (lf 8412670153098246389800) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772475619) (lf 1112485875990003748) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345000124) (lf 120956614574106) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128105521160329) (lf 94568469331996) (lf 128105521160329) (lf 128105521160329)) (node (lf 1468229559387742214) (lf 1135017069743407162) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136904835899561) (lf 1153035862407045200) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 8191093043734633545754) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 8117504225823265783834) (lf 1335443)) (node (lf 3020201997) (lf 102265856147496) (lf 3020201997) (lf 3020201997)) (node (lf 876635) (lf 9298167925027583557696) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 1153057309192093790) (lf 16846282987) (lf 16846282987))) (node (node (lf 1425566) (lf 3211609) (lf 8560226095687728234544) (lf 1425566)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 135802974158899) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084153393) (lf 8560081958509419560968) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 990895282651873420) (lf 13087653934) (lf 8781713149551467921500) (lf 990895282651873420)) (node (lf 4228341787) (lf 109961632677916) (lf 4228341787) (lf 4228341787)) (node (lf 69825364418591) (lf 12013830180) (lf 69825364418591) (lf 69825364418591)) (node (lf 1121531563521933496) (lf 7674638245168773726220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412526040113757855906) (lf 109964250579008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 7084387488397454164012) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079461) (lf 891811144321777712) (lf 134706081079461) (lf 134706081079461)) (node (lf 9445881518900173848766) (lf 122057602613296) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 8781695098869074690074) (lf 1543577607)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 117661166862422) (lf 5436465223) (lf 5436465223)) (node (lf 139104127639725) (lf 6051162634893771505672) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546515) (lf 3359079) (lf 8560280145480326545468) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 138555109113976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869907) (lf 806234502379896840) (lf 6241869907) (lf 6241869907)) (node (lf 2023651) (lf 8707800026287440527368) (lf 2023651) (lf 2023651))) (node (node (lf 10671595673) (lf 109964250251288) (lf 10671595673) (lf 10671595673)) (node (lf 33539064504349) (lf 8412724190796216795166) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144037465621446814) (lf 16577708126) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16846250171) (lf 8707754992490189996044) (lf 16846250171) (lf 16846250171))) (node (node (lf 8486285992611741450374) (lf 1135023667417153620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779568176) (lf 9298113870836938735660) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131407143526599) (lf 1112519962461585468) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926889525345) (lf 127556637229126) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1188972292462395396) (lf 3350935) (lf 8191246171619522560036) (lf 1188972292462395396)) (node (lf 7449485359) (lf 139650057355316) (lf 7449485359) (lf 7449485359)) (node (lf 14027423944) (lf 1144050658216755320) (lf 14027423944) (lf 14027423944)) (node (lf 69826572574767) (lf 114358336749576) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10404224882845128286226) (lf 3342703) (lf 9445723866517553774662) (lf 10404224882845128286226)) (node (lf 1466519) (lf 6346436651858344083484) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 1153057303420731400) (lf 1810525) (lf 1810525)) (node (lf 8389566549) (lf 9445804897225986129928) (lf 8389566549) (lf 8389566549))) (node (node (lf 1335331) (lf 107212987826206) (lf 1335331) (lf 1335331)) (node (lf 95509714816837451367415836) (lf 8412580081105698816040) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345490641) (lf 990890334647713818) (lf 141302345490641) (lf 141302345490641)) (node (lf 139105067180221) (lf 8781650055176219508748) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 97318121824393) (lf 1144040762276560998) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 954873084245606452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738601) (lf 999913478498795600) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956119745) (lf 129757271130206) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 900812294652502148) (lf 3293511) (lf 8707863092075386617892) (lf 900812294652502148)) (node (lf 62126769446957) (lf 138551351017536) (lf 62126769446957) (lf 62126769446957)) (node (lf 958549) (lf 1117015860944175200) (lf 958549) (lf 958549)) (node (lf 70926084202605) (lf 8781343808202534502408) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1286173) (lf 3219847) (lf 8707863116264642429008) (lf 1286173)) (node (lf 3825541145) (lf 6862999529118679597084) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218709) (lf 1112510063635562508) (lf 139103322218709) (lf 139103322218709)) (node (lf 1040503) (lf 8117261023746805940236) (lf 1040503) (lf 1040503))) (node (node (lf 95119098552483) (lf 1135014320024813612) (lf 95119098552483) (lf 95119098552483)) (node (lf 103915996946589) (lf 9150548923247225389096) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876069) (lf 1112497970618089508) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 130852219371546) (lf 2089087) (lf 2089087))) (node (node (lf 8560118005452542083208) (lf 13423050780) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575462789314) (lf 9371954898024021098554) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129425576) (lf 1044956071842349148) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227913) (lf 9445471640749164757018) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 8560081968405024210970) (lf 155655)) (node (lf 1342104577880981538) (lf 126454307012636) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 114912455614601) (lf 954873085050912832) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 1112519964609069148) (lf 1925227) (lf 1925227))) (node (node (lf 1206988891270258692) (lf 3260747) (lf 9445777891021384646692) (lf 1206988891270258692)) (node (lf 11216124835161333661736) (lf 15302459492) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134155184283858) (lf 1035953266137808996) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129856913457) (lf 7674584199774221926408) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1279072875734867994) (lf 3539325) (lf 9445777915210640457808) (lf 1279072875734867994)) (node (lf 12416622745) (lf 900822190524940316) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344076) (lf 1112516660705427468) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023655) (lf 6493992581253686394892) (lf 2023655) (lf 2023655))) (node (node (lf 99517413531813) (lf 109964250480692) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 9150611973642008690728) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7047258149) (lf 999897534573559844) (lf 7047258149) (lf 7047258149)) (node (lf 115457138711701987074490430) (lf 114360215797796) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 872488965) (lf 3424553) (lf 9445669799132769419290) (lf 872488965)) (node (lf 33538393350181) (lf 125355600674856) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794243) (lf 9298276011418640646208) (lf 1794243) (lf 1794243)) (node (lf 68726792478821) (lf 1153049056546455603) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161207443) (lf 3244381) (lf 8781641067768174051376) (lf 14161207443)) (node (lf 1482931) (lf 139652339056726) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 140754065293363) (lf 6510272537) (lf 6510272537)) (node (lf 1007733) (lf 8781496930589865377800) (lf 1007733) (lf 1007733))) (node (node (lf 14966579355) (lf 14228676692) (lf 8781713150650979549278) (lf 14966579355)) (node (lf 855787295844221082) (lf 1026906484464451612) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195679) (lf 12617932860) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615675) (lf 8781442889593360089100) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368103) (lf 1116999922857476160) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 864785693971841068) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611172) (lf 999897535378866224) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70927023841377) (lf 108864268189756) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1122439) (lf 3506485) (lf 7305703376888051138596) (lf 1122439)) (node (lf 103915460010125) (lf 139649520484396) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1144037464077221984) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413930598604) (lf 8117197971152999383048) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 8781713131959281877052) (lf 7895918115861830975622)) (node (lf 466983) (lf 954873082366558232) (lf 466983) (lf 466983)) (node (lf 6376087579) (lf 846775145363636232) (lf 6376087579) (lf 6376087579)) (node (lf 2056371) (lf 8707854069482969071624) (lf 2056371) (lf 2056371))) (node (node (lf 15101075615) (lf 878296495806578716) (lf 15101075615) (lf 15101075615)) (node (lf 35738221977645) (lf 8412490009113151242280) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329693) (lf 15972810803) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492573) (lf 8560226075896518934540) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 57727112224777) (lf 123158389456992) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575601) (lf 1144008871808729132) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266164902) (lf 1112511167039520838) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 70926620958785) (lf 122059750096976) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 8191291207615796346916) (lf 110511187370119)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (node (lf 12470404365078758055954) (lf 1026937270790029396) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 110621361578709332299202606) (lf 130851011411976) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 87421711769747) (lf 3391859) (lf 8781695123058330501190) (lf 87421711769747)) (node (lf 2023591) (lf 756690506821730332) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 806234502648332300) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980582645) (lf 108861046964236) (lf 16980582645) (lf 16980582645))) (node (node (lf 15235063971) (lf 1035935127954047016) (lf 15235063971) (lf 15235063971)) (node (lf 103916399665325) (lf 1026930677478359080) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248821469) (lf 1044933530176258074) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653501) (lf 8781713105571002810380) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 128104984289445) (lf 1144052856904466556) (lf 128104984289445) (lf 128104984289445)) (node (lf 21743960068) (lf 864793390553235514) (lf 21743960068) (lf 21743960068)) (node (lf 136904835916005) (lf 1062963873282097232) (lf 136904835916005) (lf 136904835916005)) (node (lf 1157564758855778496) (lf 140753058660456) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 8781496940485470027802) (lf 1106053)) (node (lf 1342130966965370914) (lf 13423067166) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 114362699792520) (lf 1117002671636545600) (lf 114362699792520) (lf 114362699792520)) (node (lf 8255299691) (lf 1044957166320730163) (lf 8255299691) (lf 8255299691))) (node (node (lf 112161729912964) (lf 3211601) (lf 7674737344151785357360) (lf 112161729912964)) (node (lf 106114751766697) (lf 16913072252) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 1135043453861691504) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084186217) (lf 8707601867903835865096) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 103914386186381) (lf 3473791) (lf 8560289170271767347292) (lf 103914386186381)) (node (lf 16711688377) (lf 9150422815860589019164) (lf 16711688377) (lf 16711688377)) (node (lf 9298154428528259072156) (lf 1112519959240359948) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 113643749955258445950943288) (lf 8117306059743079727116) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 125906229469349) (lf 1116999922052169780) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 1116985074618597416) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 107598678076773038304280612) (lf 1112518861339328548) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358887615) (lf 129753378816036) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 106501) (lf 3195179) (lf 8781641055673546145818) (lf 106501)) (node (lf 59927477755949) (lf 138549740404776) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832771277) (lf 1026937276695609428) (lf 14832771277) (lf 14832771277)) (node (lf 68726792429613) (lf 1112519965682810988) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080563219) (lf 3162463) (lf 8781695110963702595632) (lf 2080563219)) (node (lf 1482805) (lf 139653010145376) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 630578722608611336) (lf 8120868889) (lf 8120868889)) (node (lf 111830139851395718072385586) (lf 8560181037701221892104) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1826975) (lf 15436636262) (lf 9445795942803289505896) (lf 1826975)) (node (lf 1126004372998078618) (lf 1116978477548830748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 13960110160) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114833147) (lf 8707709956493916209164) (lf 17114833147) (lf 17114833147))) (node (node (lf 11745435815) (lf 123158725681248) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 1026930677746794540) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 1112519961656279088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70927023808577) (lf 127555966140476) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1237127) (lf 3424567) (lf 8707655926492527198244) (lf 1237127)) (node (lf 846773498580074636) (lf 13423247412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184725470322766) (lf 1135032463845720164) (lf 184725470322766) (lf 184725470322766)) (node (lf 9298226494919463764140) (lf 8781280757807751200776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893321) (lf 3342701) (lf 8707800060372300988486) (lf 10268893321)) (node (lf 1515699) (lf 7896161310237346398232) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 1112503466297262088) (lf 14832853147) (lf 14832853147)) (node (lf 9224480056518695862450) (lf 8781650052977196253192) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15101075609) (lf 1008913529384468508) (lf 15101075609) (lf 15101075609)) (node (lf 68723839311917) (lf 900818892795314216) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321745) (lf 17181335680) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672658419804) (lf 8191345237617185357836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 89464347790445215167578120) (lf 125357412712548) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12953559217) (lf 7084387492795500675124) (lf 12953559217) (lf 12953559217)) (node (lf 66527500755045) (lf 1112518863621029958) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304359002305) (lf 140751448047696) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110512261111941) (lf 3260741) (lf 9445669804630327558180) (lf 110512261111941)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1135023662652325972) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 6936669400828223897608) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008776339) (lf 3375481) (lf 9445804931310846591046) (lf 102815008776339)) (node (lf 4362543157) (lf 7084324429206577840156) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 891811141905858572) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549861) (lf 127552744914956) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528357437477) (lf 1144021519011135528) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021021) (lf 1135017068535447592) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181475939) (lf 1153006175592538138) (lf 7181475939) (lf 7181475939)) (node (lf 139104127525053) (lf 103364428267546) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101716705222793) (lf 117657945423896) (lf 101716705222793) (lf 101716705222793)) (node (lf 1468229559387799623) (lf 1008916280176803898) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 136904835915945) (lf 1112519963803762768) (lf 136904835915945) (lf 136904835915945)) (node (lf 3252619) (lf 6493992588950267789338) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3326235) (lf 8560181047596826542106) (lf 1204359)) (node (lf 3288702989) (lf 138549069316126) (lf 3288702989) (lf 3288702989)) (node (lf 127557309112456) (lf 9371900858127027437632) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906726115) (lf 1112518865231642718) (lf 15906726115) (lf 15906726115))) (node (node (lf 11678236806) (lf 3342673) (lf 9445624775231123537968) (lf 11678236806)) (node (lf 105564995961004) (lf 125358553464916) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951382) (lf 135800021213210) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926084186161) (lf 7674638242969750470664) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14832345229) (lf 13087522846) (lf 8707908158857985982556) (lf 14832345229)) (node (lf 9150449853405299277976) (lf 9298023790048298139676) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 12013748250) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284712) (lf 9445471633052583362572) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 125905692565637) (lf 109964250529850) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523358271) (lf 900818893063749676) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 1153019921904435236) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881521099734106334) (lf 108863462883376) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3326251) (lf 8781650062872800903194) (lf 11074117765)) (node (lf 59926403915789) (lf 13423181868) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 1135023667752697940) (lf 14832738445) (lf 14832738445)) (node (lf 13429788193594314358828) (lf 1153057310265835630) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671562903) (lf 3375461) (lf 8707755018878469062716) (lf 10671562903)) (node (lf 103916265447589) (lf 16643981424) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956272664) (lf 9127780360) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2007251) (lf 8117504215927661133832) (lf 2007251) (lf 2007251))) (node (node (lf 14966579355) (lf 17047249022) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026781) (lf 756691606333358110) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144037465621479638) (lf 14765416540) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114816747) (lf 8117459182130410602508) (lf 17114816747) (lf 17114816747))) (node (node (lf 11745419399) (lf 963886881576763476) (lf 11745419399) (lf 11745419399)) (node (lf 35738356260913) (lf 1144024268058640428) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407277777095) (lf 1112518862949941308) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926889590897) (lf 114362497499206) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 8781496945983028166692) (lf 13356032135)) (node (lf 1062952877763625100) (lf 12080513076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085556937) (lf 136352864600176) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574827) (lf 96766150443016) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 32437673631771) (lf 3260783) (lf 8560280150977884684358) (lf 32437673631771)) (node (lf 2023609) (lf 9150548914451132366872) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 1071931485487259656) (lf 14698569883) (lf 14698569883)) (node (lf 8121131093) (lf 9445777875628221857800) (lf 8121131093) (lf 8121131093))) (node (node (lf 123158188507292) (lf 878296495940796446) (lf 123158188507292) (lf 123158188507292)) (node (lf 68723570810909) (lf 8412553059507934543912) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212113) (lf 792718200235491354) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224768221) (lf 9445723834631716569100) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 97318121824421) (lf 126456924340326) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197695665) (lf 9150422829054728552500) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500754985) (lf 1153057307581481030) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224751841) (lf 130856648556636) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 900812293645844612) (lf 3211591) (lf 8781641061171104284708) (lf 900812293645844612)) (node (lf 62126769446959) (lf 123158187999296) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 139654017630382) (lf 8191047997842755108872) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 981886983952629915) (lf 3473785) (lf 8781641085360360095824) (lf 981886983952629915)) (node (lf 4362543145) (lf 774704905331245084) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 936825696293617676) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547829) (lf 6493947545257412608012) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274378863047984037892) (lf 1026927928967725100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557073053) (lf 9150539916047970631720) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007331) (lf 846766893926080548) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513899808129212) (lf 122056126218266) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6789194545579406164104) (lf 98966515908636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023060679) (lf 9150539925943575281722) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474212521) (lf 1153057308252569680) (lf 128108474212521) (lf 128108474212521)) (node (lf 3383707) (lf 8560027925209495666714) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 8191291202118238208026) (lf 1597587)) (node (lf 7315234853) (lf 105564391079976) (lf 7315234853) (lf 7315234853)) (node (lf 181426532859982) (lf 9371954901322555981888) (lf 181426532859982) (lf 181426532859982)) (node (lf 1126030764565946594) (lf 1112518865902731368) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 11678236806) (lf 3227993) (lf 8781587024572645507120) (lf 11678236806)) (node (lf 434227) (lf 123159664394326) (lf 434227) (lf 434227)) (node (lf 6510272597) (lf 135803645329459) (lf 6510272597) (lf 6510272597)) (node (lf 62129454063665) (lf 8781442887394336833544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302559) (lf 13087703092) (lf 9445795936206219739228) (lf 1302559)) (node (lf 8254873627) (lf 1117002669220626460) (lf 8254873627) (lf 8254873627)) (node (lf 105785658228184424664186958) (lf 16577232932) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315186360) (lf 8117360102938608271372) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8412490009117514285188) (lf 963877535526600768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 900822191598682156) (lf 8523341855) (lf 8523341855)) (node (lf 1099008067021611234) (lf 1112497971423395888) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9408965512754617893054) (lf 127555160834096) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3375413) (lf 8781713113267584204826) (lf 2617319431)) (node (lf 130304007577765) (lf 126455380754476) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 1117010368754810966) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590605) (lf 6493884492663606050824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642899) (lf 3408231) (lf 8781641074365243818044) (lf 14429642899)) (node (lf 1098981675520925874) (lf 139654620758136) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255152219) (lf 738665113665699848) (lf 8255152219) (lf 8255152219)) (node (lf 2023635) (lf 8781587002582412951560) (lf 2023635) (lf 2023635))) (node (node (lf 12953313437) (lf 954870333587488792) (lf 12953313437) (lf 12953313437)) (node (lf 68723570860085) (lf 6641602578033813061672) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144036915530088606) (lf 15570722920) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16846119099) (lf 8781541968785162420236) (lf 16846119099) (lf 16846119099))) (node (node (lf 1384489) (lf 1035945575126450262) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241712) (lf 1008900882047959084) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143297191) (lf 936857586157355078) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926889525313) (lf 129755660517446) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9740061028098481635332) (lf 3375425) (lf 8707755005684329529380) (lf 9740061028098481635332)) (node (lf 11879702695) (lf 105565599039546) (lf 11879702695) (lf 11879702695)) (node (lf 15034097868) (lf 8265105231896812109908) (lf 15034097868) (lf 15034097868)) (node (lf 69826438324327) (lf 120955406614536) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10404368998033204142098) (lf 3441009) (lf 8560289158177139441734) (lf 10404368998033204142098)) (node (lf 1564839) (lf 900812294920142876) (lf 1564839) (lf 1564839)) (node (lf 51133398294557) (lf 12013633548) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389566517) (lf 84671790792716) (lf 8389566517) (lf 8389566517))) (node (node (lf 303139) (lf 1144021518340046878) (lf 303139) (lf 303139)) (node (lf 95509714830349899516968988) (lf 864783494948585512) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321425) (lf 990876588403556378) (lf 15101321425) (lf 15101321425)) (node (lf 141304224719085) (lf 9445732841830971326476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 128104984289447) (lf 136352529055856) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630403) (lf 1008916279774150708) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1112511167710609488) (lf 66528037642281) (lf 66528037642281)) (node (lf 1157564759124410592) (lf 130856782774366) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1155085) (lf 3342663) (lf 8781650068370359042084) (lf 1155085)) (node (lf 62126769446953) (lf 139650862661696) (lf 62126769446953) (lf 62126769446953)) (node (lf 134155184283858) (lf 1135030259722092640) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129856946257) (lf 9445426594857286320136) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 33537051025421) (lf 3375485) (lf 8781650092559614853200) (lf 33537051025421)) (node (lf 8120639529) (lf 7084360458003596869660) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928797) (lf 999897532962947084) (lf 123709890928797) (lf 123709890928797)) (node (lf 974951) (lf 8191048000041778364428) (lf 974951) (lf 974951))) (node (node (lf 125905424130211) (lf 1144021519279570988) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100905971885) (lf 1008898683024703528) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315693667) (lf 936838887815667748) (lf 7315693667) (lf 7315693667)) (node (lf 70927023726687) (lf 140747824168986) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8560118009301034123400) (lf 116558702215196) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 963880284776317062) (lf 1116994970223247418) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 1112516666074136668) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3326217) (lf 7305703371390492999706) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p39391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4acc95a92a121c24a5c79c52b5a1da4a5c7a052b3a1d64a5c79f52b1a51e4abe0078098a55b232c8c684eea557106c12d92a98636082a953c4c90a754a9612d809ca54313243c692a0a5471324950c5590a754a7e10a8219216d4a763788772a537106c7df8633118e23f494cc88f25294a5e013927286bf0d7c157825503354a562aa8454a527011c04c52919016217444b8454a51b106c870928d21654a3e21b811701194a361178632a517009c041528983864a1e22a828724ae2252939c41b24e54a1638487050a7d4a0e21192818e121c1429b527f85b61b2c2e1527d8b6e19ca2f0c5e107d149ee0408801100623ec47e880f0ff6037c003805c903704640ad47138e261b3a409c02700b9048646c8812815f038407180af1036048293cc085100249de47d880f0636038293ac78d0a751d8e3ac87630d9d46860e291a0a45748ac1e05273a4ca020a938c23b052149be3a68239020a49b63199153010949ae1e483d905d549a62109267855a0aac0115265a2a618ca931c1c302e949860e58a20a4bf494404f525d81a201d292dc54f1e9d467e01381cb233d496618d8a32a4af22cc41e5255825e14e2929d25324aa15242a79114a4ab494c87c85432201494e2a585550aa243c2928c129025a0baa927c1ab2269493645988cca49702fc24b51e18e0a0eb48f0479b8e0a1e6a924c31303fd491e1538307057d0c9e1548326a48b23ec3fc52438ab61432445c88b083d4906226923f87ce48f6435888ea47700bc91cc083089a48de405885d112d0c9e1d58326a46b0e9c1ee471b8e061c6a5c0c703170148ce041880500ba47f647687fc8e3f1c0c38f4909a3fa2422918c8fd118d45c63819170a3c7478c159522f862a45c2190c2a101ae0c82916c2a1064148ae42f890b92162422914c70306261c62913c873244b11ec1f3486b91fa21aa911d1b107d1488637591c2a43f4554400521d805e48540404b818bf22e0290dc0c3243311a424c5217810648561f39213901621744395211915e23ec446486590ca219c483484391ea210a429c90b10a5483e0d885c4a41b1644367520ba3de0aca8eec70306264772904c7030bea1c62903c6a10d2e1a2c88452058e064772901c6c50ee9213e1d8867290370b34427881a909304147d747f58fea2122159c29f05654806382872f0f2d47fe153837506061bcc15f51fd921623ba414c8e3105147ee154873b065d47e627280d71ee947de43188f391ea23ca8fac6ef0ee90b0e15382c2a3e720a447188f6a3e30a9c18182bea3df210447851ed9ede04047d551eb8de61dd28f4c7f510c9479e38186e923ca0b4c38c48e58e061bb418487188fef1fdc47286aea3cb15cc2e251e390c221064818840a3c31cec3cd484b8fee212c16651df90c6209e47a8826917b242c45e51dd8dce1c62470c8e311c1476e36382eaa3b31bdc16043bd90be0ef28a4c2a92291475e15487050e761b3a15ec2a705790b0615382c0a3ab087410f8f24a2931cec8a451d3a09e089478351d182de07328e7c8bd1216208a8e6c72f0f31472e18891c6a39302d406951c78176034a8e2c1650379470e23484848ef7133c07a42bb854e0aea3bbc77b0d661dda8e0c2a90e6a0cb28dfc7030dd22b4a8dec2a9064d2dce3818b728b4f1c1c0da85770b8516862d086b50b4d457e20f808722be22028ddcc21191e1ea464851b98faa0e9c3cd51b7862207fa461c03722a1178643885e10fe31fc446151b5849610e401b808ea36746448ca91b1919221b6476886ca35f0c2c0ff91ad85be0f728d5c30f0e3d227643588fd1139213e47a884e88030f7c20051a98e062e06189871e95af2b5c170879c89130c2c18881588903120435b848896fb1acc362847e95b308f40474ad78e0a125c3628796840306c42e341fb83f60b4c1004ad386261c72568cad115a62b5c24f8ad896f30c5438f4b73862a1c7256acad516fa2e0424f8b7695ab2b545bc84a116e52b5625284ab16e12b465678ad509422b42567c4a509562b3a8d3c1b90ae6170a8d2c6e90e2d468e06185350766125c362879aa34300b4114919f81060a0c40188fd1075467604c809b00ee01d406183af0622452a8cdc6932321466647d882ca32f200443483e708ee021c07e850ea32b160c01583e8a327020c3f7c8050fde21b41f451918b0618c28c7c807231b2364454518b8b160fa28c4c58b00620fa28c3c7f11069461630a842ca30722cc438518180620fa40bd917f90e2207e459881ea2fb1344367517b8c2a192a417c8fd105d45e626a842ca29f00b48a78082a2ef00c40e19175808201728b9c61104ba08228b8c6e70e3545be01881c50b0e05da8b6c31303ed45ae48188e690eb23ec43a51698d0218c28b3c60b0c614596166883f1216212a8b1c1e500ed4586416915f91f620028aec1ed00ed456e218845ca2b316ac5d8514d87661cbc8a65157819e0baa8aac8fb101d454e46688b310114546219808ea29f05dc402881d91da20728a6c7050a5a1f343cd514b8e0e06c41755149875a0cba8a3c3ad0e760caa8a2c17f0322008a8a1c7050cde32360dc85c8971b450c64685db1719450e2e685d1171d45062e68c56a27f06c42e1513d8b9a15b42c7513b8176125a89cc1f103be0baa63cc6ff0e0231e289bc2ef06660efa89ac56d0b5d05f60be81890045) (ReplayFast.packedGroup 6 0x216c87c4859850e026400780172592027413587fd087a085402780510776216424c485b8132013c2b092ba90b346f412d841b10b2216c31944998132013c6f5910b0ac21e34981853d09a2126242dc3bb076a231446388fb11fa20b441d828303964aa46ac8d5b204e408417585610f1a1c543f34859867229aa41ec8f5118120d604c800f002e4b2404e825b2562106c88490f7204a08bc1dcc74d25b50a1e3fe8443087a0a1c08f812f024a407c10a8f4501fe106493c42878ffa4c54221843d25260a1c40783b91cb9203e77481051f890ee67e38fcb25423f3c10a8749252e3ba21afc15702a60c341ee4287a5261ff421e9315042a110c20d82871c8a3ae475e835f24de3ada1afd29308364a84760874924d90a1e1dc87fd087a08542218ddf050e43c47a290fd0e9a4a5a143c7fd0772377c21e9315042a09bc4078de71bd643d47a48085101222cc41e885b050a0a1c12d81bf0386027c835800f00320144027835f0e96442c9359332901f1ff41dc8ddf087a4c5410a826f0836216421e8215083610643a4874d1e8643e404293031012200426a88b311f6407498f8835101e4c926efc43d262a08542218de51e8a37746ef90fd252e02143a18749101244044598567107a0a14143825b0396027c87d8051009e49ac3f2878f25f9379621e9315042a09bc9508de51e92009c0428809101622cc42e883d10e60a14143825b037e070c04f906b001e00641f4857d25f1379621e821504de106c6f28859a52e18cc46388cb11fa236441d8859050a0a1c12d81bf0386027c94d8f0c9bcb010421e821504de1d247a68027010a202440188b311fa20f43fd919300ba0a148bb857d037e096c83792fb013d0ee694987fd087a4c5410a841b1bea0ee47228eb724de3af21dcc7fd262a10f410a92931bea110c20d931b0ffa4c5421e8215252637d41db83b907760ed4221841926664cdc6f28de91e92442c0139303010a13544008803204623ec47e831b101e1fec05781c122e94cde3fe843d252e3d342b0878d2606134c99ac7e50ef21b9c3f35333887a1d0c999874d2662442a999c43d21f24cc62b0878d0fc937d61dd8443087a37d475c92a11d8137d6221843d1f8e01041db83b90776110c21e84190ab61324950910b1e9a37d46f89297004e02143a1833910162004401885d11f623f4439880f0ff60f9c02e84770382142c057810d204d4cbe23486cea65b1c5417552ada55a18ca995c1cb22e94ca621e8fa891cf239c357532786364c5e20c9316a64b038c005820ca647106c12d8285107620bc10553218636409a98fc31b20394c7600c819ea63743c47a2926f21f94c6612d811f01394c5e1ad80e122aa215a98ac445087a3f32989c443087a3f1a988c02f0b06464a987c3e709c62aa23fec7fd1f4d4c1e46388fd111d4a4623b850ea51b00bc94880829b9b0b8406947fda51a37349838fbe80c723b43fe806180c6000403052cd88f648726e6cdcd251a4b347df85630e923f0a911d1910b06488a966d2cd1b99486e384921aa61b1c240618498a30723ec43448cda322160c466918307c94c262ab92cca5ff06bc13652bd85520ca26e6cfb7251a110421f92bd26124bfc3a1812f013a0264028804f261e1d346e78dcd21d64c34876530f825e37046e190db21ba4c36935826b0ac21e343f1815926170c541755309a1aa1d3487053078e9a3ee2967c437022e4b3c94752438992490a982c047006601da90cc70924314c0e0979274a5ff1d243a590d8a57b4a3497f92bd1f6d4c06954831b1066048407052ff9f6e110497f87491f7d4bfe0978fc125423f0a97ed26b05d61c543f452fb801e006497cc255033d4bde21f90e0a5eb4bcc868844721954bce220843f21c54bc623d92ef8aa213aa22dc42f0aca116a976c43325d7157c22f52758ac249d2974c7950a754b9e8de8ba0a5cb1e3433a52e38fca14ec3f387330dce1de2970c73506514b7e1f186cea5bb00cc04652c982124b2404652dba5524acc3195245a48a20b2969c31b25520d6c41688fb10ad4b062a384eea553106c95452b3a3322312946cfa725824a3413792d325654b2621180f4a5674a3496092c908364acc960928d25924b6c08f812525ba10cc46388fd10764b7c21987a107760a1412d809b001e4a3c0468777027e29f296fd2d91f854b7620d8419219e404493bd2770c654b6e94692c12592106c958809d04b63edc21992b30832231c46588fd11b220ec45482850776117c2a0856909de437296cc56908bd4b069608fa6a5af10bc2b2845ea5834b0496ac26f04aa2902969c0fd1f6e4b46219808d259f024401b8250a59b10bc22f52cb88660264007808ca53f46f494f52c98422089c117905f1186433a963c55d08bd4b16023809aa587236442c52c1845e08b479e52bf90ba202a946d28d087e04bc7dd52bd887e3eea41cc82d11f620e293bd2771189229647e88a4a56718cc7df529f863629aa94dc00f00320d7a946cfa708824a7c94d843f25264a347568eb319963ad42b0878d0a7614f42688099009e1262946d29f087e106c95992bd21c24a3494b88c5118e3ce447d88fd105a20ec04e825b050a082c19b831b202a042450452b3888210fc94f929b25661ddc55c52bd8882158404c804f1f824aee3c6853b257314f495bc4d1256b1c2424c52b3a562)) (q (ReplayFast.packedGroup 6 0x22be48189009143240c45c489f91b222823f6c8ed0fd9226e476889e90f323b443c488591f622123f9c8fb0fe51fae47d87ea913323ec468488991f622ba357c8eb0d5d221e47486ae88cf226c23348859132119a20fc887083d220e442841e9103220c20f480d9112107a3f9c881083d028e40680a2801b1fcc00647ed8fda00323f5c7eb001948be381922ea41f1c1c907524b88e2492a8e6c705239948261899208a3cf179c8f351e58e0e47928dcc7052371468e38291a296f31c0c5bc51a58e0646928d5c70323552b4e3818ad2a34f1c1c8d342018e0e0802201c3df08050ff61ef83fc8f2f1c143cb432f85520cba196c2a906591e7e382879e8f331c143cc447587c211d238ec7030e391c6638187188e2f1c0c38b479d8e0a1e72055c2ad01550afe15382be8b8b1c1c2e24c8d8e0e32322e4c7070b91170638385c0a27f1c1c89f45c38e0e170a2e3c7070b8d0ffe1ef83fe8af70f8c2bd4169855605a289dc709227512563848494893b1c2424e44978e12125a24dc709093549fe360927ea37f17d48df4c798df631e296dc4770a11235e332852311ae22c646c88b0a5ab21ac3fd47fd899a1ff2969c70d156d4b46246841f07e2220c47e8876812f04943bd8157002e02941e383d5012e236e12f82ea916722cc46d52cf8efe199292ac4c90ab6495295dc2670ce54ab61ea8048a54700bc11b858b232549ee064811f02a50126024927aa5370f1c1328298a52f16a42ff527b80960baa93cc6090cc9473e8e781cca4ef0fa48d88630a2d710dc08b92dca217128c02d484d805e213285bc02710991ffe42e87fe909b0204405c80b10ba225c227407d83e601ee03d800f00f9158e217856308bd0ca60208812850f0ca41438fa8859b0b34357916b10990a1e143843d0d3242da6f4c419260106960f582ea833b0694009819c91eb0144134809a90b71bbc3bc485988d6136a41ac13305d51ff626586ce877300bc8c9432986524c4c194828707723eda24cd2f50886111487f43b9887a10fc34c90e086530a1c09783290ffa10f4222885907721ddc24c809d04d6085404c800f002e09bc5228255259246f453793210d2e23d21dcc287025e0ca43fe843d013a111442c826b042a026400d826f09924b3c2ad853b04aa0d7c336842d0a0a291414383290ffa10f413792cf04aa156c10a910b1bd228ea194c12f0132013c028809d050e20d41dc885b0ac20a1c19484451bda44246f7926b0d264414971856124d605643c8878b05d64bf424483150ef21ad43778c8d0bf90ee62b0812f0132013c028803b2526132495092b1254614e494283290f22122c2228ebf1bda44247a5802705d649ac1178693010612240ac910510160c5497e885d0e860ee241ac287087a20d4194526f83ea0baa936c015085920568c3881490a30b344338850902323f440852078c0a180c2b985c88773106c467887f0771442e14387fd087a1a5c7e743b98c6a15f41dc85fca19f1c443f450c7881e17fa6f4c7bd22152166903910c8ffb1ff486786a121d91ff634b869921a50ca619490cf088243aa194c6810d324342143c3290ffa431c42c80fd1bd20a1a894c4d5026e44a242cc3290ffa110c42c8faca44f072c03050c788863eb2811c7fb100723f44014859850e4bb442c4f33831607ea6fac3e10859216619482870ffa09bc42c855f025e4a4c6fa90230eee09548638f2b1e5e3ccc10c87471789431e10b8a409beb11148638f31217e3a9c1188085252e202c42e88731be9451e013932a9beb00bc9874de58552451a454c8a911b221ba194c2870ffa1114221826f1bca03f46f492271fbe4b4419481251bea3d6c07f90349beb04946fa809b008e3bb411780ff1cee40e43a492969beb08bc092825b1bea03fc7bb4df588363d7c77f874925b50ca607e809d013209ac00b835f0aca37d407980f505521364194522781fa09bc96892d9084610bc6fa8125225303d4878c017013137d66fa8f4f02063bfa6fac0ff020a40a26f4c55f025e4a4c0a9815708be0c342af8423238e14e26f2c2870ffa110c13790f125ae37948888de908664b446fa92d9021244a481a83bb0e96489c04e811f264d489e12d92d29bd3110c8888f5b045a00bc043880b10ba489a6f2c44325ae09bc6f4843325a2042496c8de51181445639c879a9bcb08bc2a081411bbe027488a902904b637928c1c74d0c6543f6013927aa1e30a1c2af88c121e120b68c1882ca1f30ec413650f184de095410a8a40a0474c0c21192c69e9315f40d04df58422089c461907c9bd700141f34de9845e4b526f3c78f04d619d26f2c3bb0e924b4a6efc41b08321d3495648cd94fe29dc3d68a7a86570aa419548c788362332460c43308bd216698482878ffa0a1c9944835825e216a1dcc5a907e90a1e3fe8443087a09bc1438835077204bc092901f259e040c8784835850e1ff4221843d04de106c20c83b9023e04bc09290fd203e4b3c10a90f10e9a49da1dcc2870ffa1114221843d08364ac49498099013a005c007825b259220d410a83b90932216475e92db1ce50ee620d90fd21e20ee480f48598ffa10f41438445106a21644634499918243d43a58498918f1ff421e8215050e026400780172592027412d92b108360a1441d88fd118e377c46086329bbf085499188f58636408a460c7490e9a) (q (ReplayFast.packedGroup 6 0x524638185fca7bb1944325873127b9523e0f3948d847e0a6a9cbc21d02be4e5aa45c7ed100952260978098a90f0f6ca42c12f02ad520e3b285670a1a10ac32354818d92187aa3fc08328fb200ca3e888f089951f60208801100a21d48fe805b094e0fc2a3dc3db0535233e3f9888c9043087c348860b0b0a18c40bb8821119d51e6446844aa8ef1ffc44b545fa8be0fcaa38c21d1f0523ae21e947111d551be0e3821d229d51b63b2850682ef057c0bb53e1887a009ca3693e128dd51d643c8890a8e7185413388f52792192aa37c0410ff621dca37547180820204400880510ea47f4a37c3f30baa0ca28a9c63122a6020aa36c02728d723a4a34d2370105519e2608880a8cb04bc89b5463825e14eaa30d13704ce49441ea81e30521517e2e89174a8bb1564286517fa2fe0fa2a2dc5830d2649daa2cc02b2449515e30a8674a8831bdca20545587d2514e4388873103e1ffc0bb800900b9514634991b2a89f1d0c327432b8e6a0caaa24c22b289151362468520a8931824a24942281bf182c4458817106e037aa25d17f02ed466e10c919aa79f11149e754398ffe017209cc1390131037ea1c80dea893493440654478062162c1f554458c161fcaa21c879110551060ca82bca87f1e34338543d8c160864104543b8c160822476c04d080223b41ff543980160822a1bc43702220232a1ac2f50df550ce172826ca827504c3bd54319112228aa17c50d0a121bc439886ce801b003443983e8a85b1cec1d68798a85722bc3a85429848a023aa08c13709aa026404e842d002e098ca0880faa84f127c1f85425836a15dc0b454238b1645a2a10c0c3093545a63049168913b0f9c44e84b4a4df0784937519b8c16466aa0fc4470fe5236e04c88db013550763f78086a83709a413582eaa5c7011c9715419827204ec17548db875e236a8b1c035008e458aa0bc4712569505612d809aa82704d421680f928231cf495e540f830a008aa06c6110411502e027805105d54bce22292f2906b04d441a51cf8356473c473540980320682a03c3df2309501602b82eaa8072d142ef8bb4a8030eac95e51798c2a45e29ffc1c722e94ff63f78080a7f7151c27553f98b6e17fa9fbc439049600dc04953f58872091404853f38452020a9e2c6ed27894d8601a9360a7e31bb415f53e7891a4f9a9f7c12f25254fb647a93eba4a24a4a9f4c5670a194f9e22285ab07dd4f96017822927c7161c8c953e19006020a9efc61927bb185c36753db886a192a9ecc19b033e167415f48a790f2229a9ebc48d07e14f5610b861125164afc44553d3a57e085c94553d18ffa1b3c30c842ca77b18542cc93bca79f184444053cd8afa0fa29e5c5c30d92125a9e4d1e50ce54f1e0df805ca4fb185493e53c586121c6a9e1c1fb14414f0600e819ea74b4e9419453bf86120afa9dec593275d408e945902310254eee092809ea773135c36753b7a26e099c47a812d025249449dad13907aa0a629d9c56d035616bc37093b1917e22842c753af886a191c6fac76b0eb61ff46fa86cea75b0ea442e53aba74a451a9d4c615047e192a9d3c22922ee4e96811928aa62b047c98a53a3891a2a0a9d0c66311a62354417887922e600241f9539f8ebe1b3a9cec43527371d943235399805a057c043916122e5467611f919ca72f1fac9cac801010d0fd625183f4a72719cc2d483f2a7231fa43f3938f8e5e1e7a9c6c3ad0e761e7a906c59724194e2e2b985c2a713163c45d8886a70f45841045385a4a2026404e804f04c60baa9c1c099009e0baa9c0c1cb00ba4b541f3537f8df2491a94dc4c101c5467601a81e5052a4a6c14d8261233a455e0689156a6fb124c063534f89764d3a9bdd2bf01014de61f883e726ef21d443453758b0e0fa29b9c5990c954dc640291fd22e94dbe9238072a6db14849b5c8b110f54da643a87f8a6cf00ac9b2c86d24494d8e01b823d01154d860f68072a66f11b40555275a4ea1e3499b535fa30e082229bc78d0a6d4d7605e80c100454d6e23b83e6a6b31acc242850ea6af1d1c34b8636a6ab057c10453538d9216929a8c5b707f94d3e2a184eca69b0134011534b8e8e1a5c31953498c1622029a3d2d507d14d1601d9314a687162c93b534189764cfe99d8208a67b0124039533b906e222a99cc1e705354cde2158670a6671e7c3f0459382ce164a995c8b9117d4ca636292b4a64f11ec1f5532383e60a6298fc65b07e54c6e25d888aa62b096c04f5313805e4892987c4c101c14c061ed8298a5f7135493a52f9a3d21aba97ac4c10fe54bce2d583f2a5c700d40f28072a5c3009c04052ad84ce026a927c02f07cd46769568072a28308c494545938b2616cc2bd513784ce027289ac053013d42de39d83ad25792b5e108829a959f16dc200490383ba07bc175490180a6026247ec009041123ee24583f091db011c8ce48eb887a42da474c43d089d239e37f924e91c7084c8ea48d98e0a2b5a468c4b1159d1c3e37f91348b631bfc2d845af8dfe16ba37dc6fb0e1d1e1637e87848f0f1bf43c347838dfa1e0a45ac5cf22810ac614f82b0856b0a7c15a4867872244da42ec2a925c1126624c843d25e5028e43380a290ab219c42a482b90ce20aa006c85d001920de42e883690432174410481790ba205a233c8fd08cd220647e8880903322d440c48bb91c622ea45cc90311cd) (ReplayFast.packedGroup 6 0x104246936d07e14c668aa919901c24c6410355b380560f9aad8c555089955fe02083f2a64f55fc7e692d7264d56be0e1805cab5b08c404152db81fa4b6aad5c8032b53085c0415273846249ca9bdc3e7115213aa993d37b264e3f042218fdf2afe4bac7e6559f81320564027805124d54dee9938fc12afe3f342198ef3005e10c47f4842308863f7c7eb8d491a9611ec1f38873257e04bc04c800f0032013c028809d0abe14e429d92b507621b141758799091249ac0ac8157060e03f40438211046e066c7c853279fae55fc7e68d4926f6101c4768025006600d47798f912b3e56a42188fe9046e162c043880510da4c9aad4d57f08ba3f32ad3c4692b4b030c24b55a18d6a121a9bdd37b1fbe56847eb55a38b321922ad0ce6700a655fc7e6841b2b460094ad28fe9086211ecad083e71de621c44378037230e46347c8809b269e096c07e809104224d52ad2d5a3004a014cabf8fcd08f656841f38ef310e221bc2198037230e46347c8809b269e096c07e80910422057ca1d55a3aafe3f3423d95a100560f9c779886f2a32463407e934eab4311ec01383e710de46349a7959f82023df4acec12512014dee7eb959d2afe3f342af959e915b13bc9bd88acab3f11ec7f4959f2afe23047e6559f9de60894632559daafe3f34acdc43125d556660548474ab2f0404966559583860182ac9d5851f81564612d820eab1f1d9c324558d8796562e0f1829aa8db13242ac946cab1324042958a84ab0f1a7c8cf557f887a3f04224843f2afe56160978900ab0704dc48055818882399aabfcfc708823f7aabec43325b9501602a9404aaf71dfc3304b9d86362e72229c55508a555e63868c34aaef1a84946557587be10b2ab9c05307fd55c605d92b4aadf282c4ff84a1140150260079408aadb1104ab5c68d089d500607c940101e955a600e81a0a7d71ae435893ea80c7018c40255678466021aab2c437022e0242ab1c52d07661e72ab0c49711a1557e52b8a79066629aaaaec34d06a60d045e74aed95da31dc575833315dd31de5768337067a2e525b4cc7716da174c5b4555b847e531aaacc43f2aaf1524226554b8b6e014caa4c49708052bb65768b9306922e7278cc2a9054e552a789cf192a923c4a78ccf25044a088c78c4f259e5e3c92a95d52b1e35433e3b090ceaaab2e8caaa822104363c52aaac223174755545d48b9b06662e8aaaad555173a0cfc5ca555586720d2c5c9534780564d1caa840b9817202d40115553a47a1132aa8c02b00b5553e0178082aa9b04643b4850aaa9704641e98769071155261188f2eaa8f048444955458b060fa2aa1d18b2427484c04355418b221ff29fec02f27f954fe05f8022aa7b068435a82beaa7716f420155338072008a846c6f90581411611c823720893cbe797908d0466413a797c22d04524152789d5331e5e30fe1138f14959b02f40114acb9e26162c7b04ac9959230fc56584a5159930fe25484a718852b2661d8ac9096230fa5fac357067a2fd2a9cc5492a6f10fc2295535a47a113aa99c231045608bc78455318856108c32354358db250d23fac7f5120d4e0647988de9657175c595521790a623fa63bc5df0baa3152632c02f242d31862158c5f8e0e1c143384ad180564e02468cad111a2317c25384a318c9317e63084ad18ed234625788d10952317aa97c5e923c954b6a96952f1896177462b552f8bb6177c626552d96d62db42ec8b66aa57123479055298d3e23a2a93c60908821fca312c6250fe5549608f848b0a49548e4678450aa4308c43408632aa3f11ec275551d897610fc4404511900a200c436888f07ce113423b85410a17142c2118510aa370ebc136551988660232a8bc54f08995456219845caa27030405b807489e746342795411826e504400d8098aa2300cca14550f8efe148aa86c11b04820242a85c88910d149969328086aa130f3c14b5507821a1deaa82c4d5024e14e2278c74d09e1540e45484f0aa030c6c4458837041553fe23d94fd87ce22a427654fb824a0262a7cc125252548de91b8450a9ef182c10654f580820fc2920c54f08f64902a79c10129e300bc04048879052221aa14c439285153be0d585d103a153b63ce879705a21946359871a8c9319242128650a9d706e42e151b98e5e14a48dc54e989aa03daa73c02324ce06cc17551dfa3be0f0aa72c7310e6610b21cec39d0f05538e00780190345538613594df825a0272a6ec25d0415536e204804d159d536621b81170a11535e3f387e50dce2b4a8a9c02d0b0a454aa6ac0530135534e3918782a9a31ea41cb83c0a99f1ac435f8484a99b0e0492354cba9962db45b485cf16cd532ea6585dd0bae3122a65cc550ba23132a64c41b1122113aa63c6150c995316397879aa58312ec96051cf900a200c436918b239e0fa2a61c4c9085953062208685089d52fe02094bda5e61a14a5dd47511d152e611e8092a96f0ecc3cf54b58aa61a2422554b38a12144425c874329631fcc462863295b300dc56c54af82c206b410451cf80821fec43b805b00ba0fcc17e91cea95b185432354ab90522112a54c1cd294f20942c754a5825e056204bc10d012d528e2648538a94310ac32548a1a27a20964508824a93f1bec8fb83bea93b156429b547f804e51faa4dc11727e9526626780f8a92f040426084eca92b107ca49d18d09d5)))) (q (q (ReplayFast.packedGroup 6 0x527e13f949e902b085440a557b8f76596a9b6c44326d95576223957a98ef557463b5483886a520a475c02711d5454e11b9152a96b1104a5a5399842e4e6203cc23f00f1498e0149262a3df0bd48f756e788664b62aedc4c12bb5586e2b0961aacbf1edcb2f55c38432570a822c23120895b960189374a6fb00a49ba405580aa4df29b9c23f26e5028e15280a2ad5710e4b55470f8b9a1c3ab2bc2f52cad575601a95d4ac9b0e5cb26563f873658faaa6c5672a99543621b950cadc710cc04852fb824e4bea473c5d111cd584e21b9612ac670dccb19565586ea5952846c3072119533637994ccadc302ec90c45938c36164a925c709249548263749208a52300bc418918710da20241f594f101fa4a42b6fc2a105465b76308820ca91700bc15282a30fd6522c43480fd25220faa560cabf14fe1eec56056dbada2113ab16c4352c595b661e7829aadaf0afc0ce56cf8c225b3ab6ac4cf2ae95b4e041916104195b4691e83e8abbf202430895dead9310148ad4079886a07cc01a8599033a4ea40cf816502ce19243b296c9003201e2b64c4090b924f142fe4079ad9201e2b67c2a10546088410656cd8816456ab65c4cf021a1432b64d22f0c095ace3b796b2ad8f00bcab695abab56223ab62d18729ed5b0e1f4923d29815b064628634ad7f12ec29056bd90ee4bcab5dc21d267d543e2a3950ea9e71e6c33a529b90d24c4a90fc10129e6487c15282a12535522e15282a3005e522ca78484f909e19c2adec6912b795ae610e8d9082f70a8c14f802d02f54b6e92792db29e1498e151829f24c55ade0209550ad6b10f4abf54238456508ab59c4cf0226143ab58c4410d0a59049ba56af86ca0dbc0a856ad824e135408580f4ad57093404756a98c2a19cab53c5ab0cc55a96949951b25895a8e18a871a8bc316ac2f056a1849e45eab4fc5ab15695a7633f969baa4e51e2b4cc81d10615a5e88583f0ad2b10c422f534f88f64d3ab49c4f508595a4689c829aad1f4d9c402568d887e1514226568b88ee3192b44d3c50c0951be0af858728dd5a1e1189310a5bf0f8496f541380220054a09568580564902a27c4ef0c0e513ab41c24b0c9d5a0620c844cacff110433f844ea8ff10f4a3f567d8976110c3f9452d8ce619dc1d9861d0a5a1e6ab3dc04127ad512ea2583e8a87350e4439567988d21252b3bc14500e959d625d941eace71a444745671808e4ab29b8d37101050db61b693ac89f713ec24051efacae47bca1a53d788864f5ab37c59f086a121ab36c79d23c20e9c1c5466d8cda10b2b2cc7232cb253428e8c5db23a11d4e3938752acd71b6c39386290ea11c3e0d6865b0e1d59a61a7862f0ea1599e36a85dd2ccb0bfc37d56639eda040477156618f8a3e92a4fc2f70bbe1b643e2949eacbf1b4c2ef86faacbb1b7c159565b85f61b4c19c8727078259664328750acaf1b6415856558606594e37982bca2e31f641879170aca31b9c38b564f87621e72b26c7a90e461e12b25c3a9065d59261d48674ac8f040406f564592161e0ab21d19922aa082c103841d0016038ab20d23d08a158fe3958784ac7b0c1437b818f058158ee2be93fc959f101456756378dda58dab1cc69f089d477e17b91df039958de184871ca5870c2437682bc86bb021c1ae92c3100d58d612d8298ac671be48f856318d86167ab17c90b104558b63b7864cac570894043562982be4602b13c86d110558961ef83e12ae1588e4958022ac431f2c8b85235861e1f4c91a561f8d1a1152964c12521e24b22a89c0772a2649bab0ec6eb16e5586e3c881310a752056260831b2bb62054a6e561997022de4039544d89765132b0bc0332bad585614182f70509584e08d8092ac23057c8b953f3805a4fcab07c0831006223cab6432381e60274191826cac1b014c0114093806e024ab05c037048e023ab04c4c10636576c00593188127091c049435b87760d6aa6ec61129b951de0209476ac0f014c48083ff023e122c2905477a8ee23a2b02c12f2561580e18382ba90770a0c41d9257105e2254104841b089d148e02988950a4622cc20e8660ac03013403b55ff8c224bd2afec429004557ee13394d4abf31bb492348fb91f614faafbc00f011557d647a9460a63b003c98e53ff80524ffaaf9c7b50cc957c6222957e91bb20dc46e55ef880e013420055ed8ae61702af5c70d1519017e9b4805ea8ef51dc02e55e9889e51dc40955e791d251dc19455e5801e4542af1c03322a145d6020917526d24bcaaf0c04703de077492f435b8e960d6a40dc3cf1035577e8c3820cabbb0454120808aabb70c6c08180e28247029409180f4abb30c1415d55d7822a022aaeac1d902ca066aae9c1e5053555ee308957aaba316742ca86ce91af026404d811f04b6235a291c895111a22cc44485230a3e047c245809f0806096c2d48666ab9f050448055378a8a54daa50c423294157363a6860924c9572e150839910a1572618380d28f0f0e7c3c355c780a616f4200545f8056223c446889110d621d48fe945f07d1571634f8454ab87182ca2855c18c12183c9c455bf8c2a10d4a619115085956f6a9a9544ab77166421c824b22f556e630582230636107c4068121230e038c00594f6a31700c48c58871230e49342c5815f043e182c8c094f70c6a0abc18c8743071956de21c824d012156d62198ad8a6db) (q (ReplayFast.packedGroup 6 0x10f46a6c04128bd351e30a92e49a6b08847524d25887e348626387f299af12ec308941e994f01049794ca583c601e2651c4c10976407a650d68109dd327615682a901f11fae2209326854b11ec632400d805e0a8c152800d0422020c40087eb007620248c382a1282a081a64cc10d024a2f4e878877a972707a4039400d801a4b5c5c98bd2992f10c4325435d89b24ee2006c35d0afa00340178d21192b1fbc5ebc02f2b512f561f3923d08a92f4e69a921f1a292e4e0068d21024a0a9415082a3005e085cad488091002461c3f59345040d29c621f924094d3085c9464a67884610ac3274a5d911e54da1aec00d0c921d0c52e8a671a6a348469282a1053e00bc116810506b9299e00682a1054600bc21a864b0c0e5b4c10b82211b35297669686490ece52840068a69243e29746b78a671aad29763b3829f0216049407b8d211a9a0da43508a5c94d319243b3876f1b423824533c6a1042e0a8414f8b9906d22e8252ec2171731296637982be912f20dc44b4a53a46e0202481c417080120ae0418441101505ee097809c82eb0054010819a80f30adc0ce400d853a327c0068079052a0a5c18582a5053a0a8c017809d01360e94060803b00a20bac3f6817b120501e6006829d193e05d412d825f04c6294c8d3807905360f5452c882b0e0a03ba52ac6f7057920ae1508a71105501e603c8175053a327c12d8a53234e098c12f800d14a9296652c92bc94ab0a8414f882b14ce063c5258a5714aa4af432c873b14b9299e150829f03fa05e418292bd1495294e131825f001a0a7464f817500f200bc3248a5305360f5407786bd14cd294e324829d193e097c131885d14d2078c0df829d14ce294c35e925094d30a8414f81fd060a0c4c5ea8b9317ae2f4c11085d91b65296635d80ee8d5b0e1c164c10b065d05e635986c30b4503be9289382801b5424164857d053a327c0ba807905420a8c017825b04be098c8d386ad0862003404a93fd07d203f4438918702f203bc64e46adadb201e40ba829d193e0b242be825f234e05e4131802f037e078c529826304be025464b4179805e0f3c0bc829a85930a7464f817500f200bc324966d0eba1d9c64c81bf052e097c13187990592078c52980950d521ab4218915b0c96185c89f8c9a8d5b00bc3564a53853a240464a80988d5b06fc14e80950d5204a4928914b0d59240e14e8ca524a10b268ee82a1053e0b240fe83050622292c52b8a5314b22974b5785d9025e240a533c2a104be098c2e1885d14d628cc5338a690b9a08846d94c9f84ce185495d92ad0cea0a5414b809d01820ecc185914a992b013c64a82ea801b0a94151809900760032077c2a1053e063c146891f14960e3c8a2875d01de0cba64ed66d0c9a181c1074179853e06fc0fe8179060a0c4c6c48a5714aa174c52c4c97853e063c0f1891f192e02f48a24c9b8806104a64acc95194632948ba8c9c99330a8414f9658992f0a749c586a905d6100c64a8ca3194a327ca5f8c9c8d5b100c65046a98e12030c17542c999ae3884a378d90858b1c1ca48417b90625b3c64d417582ea172c13782c505921aa435682a10c4205ec0ba829d1afe0a94151802f1aee088404188010fd600ec04d802f0442020c404918705420a8c12d820682f705ac2cc81e70c920a54131885d14d628cc50e8a67294e47420bacdb9053a35fc0ba811f192e10d43b7962d0c9210ac2be817b25ae351a0bad5091b720a746bf82a105460a7c017825b04c60f3c14d81bf194e329464c8611041e0874b4c8174994f0f3c14d9139009e0262650cc95193e329464e8ca1194d325e64b950899431a24a3b4c97853a098c1e78129024a0a6c89c8c97243e32826dcc599291e079c3248375033935fe133861518be4ab433a8295013a03041d991389aef0a84151802f1b7235dc308821d2da5354e2db92ba82f70a94150802f01fa044c04088091002207c8aa80dd02f6354a6a3d291005e1434287854108ee0fac439886d257e224404196b91a8e1104226417b843a05ea6a3cd7f043a5b7a566c5872d8505e6151829f02f1291e21a876f0232490a0bcd17f02f1240e707877f1c4d158e22392ce8aaf011c481806f15990f2e1e5829a80f3522c6a384350542011cb38807901364a4c2b196cd22b6117c12d825f04c6101c2ab95631056171c52396ed10ba29c65358a710cb229a2b76c64d0c9218648d292bd14da29ac2e98a68948f36cc7138e0f04421dfc5234df18efe2aea03ccd47291601e4b38804705420a7c04c809b075e096c41596ed0eca473442e8a71149629ac4728a6d2de21eac6f856f18d0a1a2471356ed886a0a84151864d0c92181c215857d2522083a415c2a1054600bc6dc8221010645841034079886a016413782c505920a8414f85cb00f207ccb7682950536186413192bd143a292c53581d3258659544158a6d14de23e4b2f5591805e5b44474548b9a8e1dbc21a864d0c9210ac2be9291291600ec3b784350c9a181c15082a32b22026ab77c10525995bb632682a1053e07cc9b982950536098cb2a885d1495351e6a38d34add715ac0ab56e987d24d9691e968c9a8f011c15082a3005e026c6a3825b0c22083c9b28830acdb0a8414f829b2cb30d941ba8a4a9a8f59c46a3544b8062512aae6c7a92cb108e611c95cca72f00b49cb5669a40259b2b2dc6db2cd1) (ReplayFast.packedGroup 6 0x5e3c92597b10c165ce2bbac6992f16113a680cef12e4600ac34c844f111e21ac1f4857f2b661b8444a88b324ae20bc918888d2f165f0cbe097751a0204bc2ad84c9226a14ec12d877d24f23bcabbacf391e7e04bc2ad84c90c125dd404f57c380a63b9abe0d7231de21a64227978b0056223c43583e90afa532402c97bb2f7f3bb402c978f2d721a64097855b09925c742478493226a4a8429d82690f2619bc20084172f7e094c78b82190aaa2efabdfc59319be1c4e17581a50e255ef617581a50b261c4e38985fcaf77103c79c812f0ab64a847a0855518815ee626393489a03340497c8f5cae475c8c71c577388f6153ca9c888f2ee65472bdbc30f0bf95ed69a4888eaf671f3c8e657b1824a541a92fd1c524bd5ebe4489538ae473bc434c93ef008e5ebc04d825b2e4621b444895392e163c42bd7d29327de5d647788699028a3bb42a48aa8af5b0f7ca6a8901025a4944a7381b92496100abacc047172600d4bac807307be5ae448081d92e0a49425c9c03501a22e4abd5c3a307b95ea66818cff24a15e9e9f78eecaf4b0e8c13657a387d25e868d88634af3f21d4b3d579d8bd2100abcdd4591f895e6630484450fe55e5e30484451101514e01591890b1608ac0e19452aedb495cbb65795874e1e72aabc86d1122555abc9c25b2e555826081960889e713cc43757918e7a0cb2bc7c3ff080616dc20b578d8b7e100a9d9c041087a00ac447888d1122355c435887523fa56cc1f4957f276601725eac47b0a9e2f52bc5c88f10d656cc44891fd111a21d421e978aa5f30864b6f92f8af1753d425196b6af13223c4359458af0f00acbc2c43d24815e0e25785e4af03516482d577faef6417abbec60b043218cabbdc43d008255fc02e81c127615dd6bba853aa8bb1324a2e577990e2461c9aa57778c1218cabbac77d04b61992bb9c41d10d62294bb8c3e50c4e13aabb7c7930e815db612e821505095dae1f78045276153462e893b18ada4ec42d754c98d32532297cc60904320974a6e87f30c660a14b0a86650e4e0ce423292f929a15da63bc87e0aecf41b4b8cd18900625c62b8bd71710e15d960af9756aec7466c7e45719ae3221c28cdc693233537ae99f88691bd55d861be81a0aa4f1304a93569b8a9e1304b4d575f8c125d3aa19c2e128655d76438924d0c6d5d6e305964d24ee2314002919928795d6603a936108195d5e2c5944aaeab1b242cf575388f63e6aba8c58b2e495d3e018858b045649daba6c2a705560682ba5c43d087e424aba4c699087a10fc96290df04b6466aba3c68d1fd15d167c78fd52e8700c492057418c22198ab9fc2a705561ae4365859f03415cf6474923da47a5b92b9dc1e903b20baab9cceed1a423b7ab9bc00927ad5cd605b82eaae673494446573190ea4bcab97d1892e5b21c48c3972b8c16087c9aa519b8b06182c10c919b000a49dab94c89511665c22b93d23d231153268c480310b1608ac43694c924ed5c963049276ae474624770572189824ace08195b8a25b1a3434f912ca337466c959943cae131844b84571f803a066aaa3d54701c55c7609d971b84d644d2b8cc58b2e2f08ac926860b2e2e5932878c13721e203eab26c21922cd58be34086091166495c926821904ba45a431986650cc60a0c14296152c9a58bca775717a30e207c0bb827526a95c5612d94d4a9630974332477b8c121a04a5840a5816e02943bd570b8456182cb855713aa4e22320d2c1db03495c3e05280faae175c3cb8557119a4222328e2c5b92389508e12e821928455c3e9599354ae1b091c03c40f7899e03daa11cd912566508ab85c58b045618c2a8dc9012a365352b84c25d0cc55b5621b96d49aa718546a957079f1a3e147c593e71f215c16023803524cd5c0e023805308255c06131809d074a0a5aa07c199281d4f0600893c0adff0a9c15581a2adfb00ec9e3931cadf7323420285c2adef00bc08096f7231f463c0434139809e04e2b7cc21d1b015bde260810109dd5bd63828709025e14fab79c2211d4d5bc61ef841112495bb61e7838eada7108c215864ca70b4e1417296cf80a2236ab61c053120204a446d56b98e0e1c24b57c053080559b609280f6a01f403c07f8105205d403e8078101217d474611f859903ce0b140ce82a723a15966234847eabbf03fc729445388821a2422955378c2220bc44080d92db94d6609284cf021a1dec07b8017015251a495e885d26b1529e90a8086a92300bc07f831b2bbe021aa45c21d0442415aa34c263025a027aa0fc55700f5503626084bb1ced4f46220843f22254ee6a6a826304be56140298557081210041ff807b0e0e44ec3669156a7071a14344911a9d67110421e8eb2a68b15142a98ed0a64f15142a98e1ca5cb0f3c1ed8fb4a59f08746c951d1a3a24a4612f826301de487e1ea81f10535474604d809d052a013c0969138a2ff11ec69b513f887a10fc7564c9f84ce05eca7086150cea327c14b86c707b61e6a752c2431c4f1dbc3244e21805e383ea34844e9c13161c6dcc15f289536ce38384028aaf535413189012ce2011c0f981ef0aae01bc20083ff24fe030c8a5455783de07cca6a826304be24041ef9671008e499c47686a908061c1c2d385569b43103403b4d9b848658b26c8c15f2819362621a93d09aff10d4323842b0a0d35de2208685089535be22294f49aaf))) (q (ReplayFast.packedGroup 6 0x3f7421f802b0136096c9208fdd087e2084ba28fdd087e559412895572b6611dcaa68f8f1fd6057c0e186a11075357e6af843f005649049478fd49cef11049204d5fa51e3f547ee802b00b256142079685087a153c5ea8a850d42158487648cf80561a6421f844f111e21ac1f4857f2b661b8444688951166495c964928f119e20bc9188e770c1234846af92f89cef5ee48174e19823e240270bc2512ac9371e00794fa91f75cbc82648ed8c1649da467d7892d1920861089565042641d206fc3c101be233c410958111da3a7c33f88fb001e00dca448e812e163a6a47dc67f25924a3c736969b1d3123b606f88cf10421a64476800f006e5224baf9539111e21ac8c48e5491db233c34c80df10424b2494788fb11da5dcc73b48eda59256040979585291205ec01d805111d9371695a853e91db096c13683b11c2e12e4260961b1cfa39c473f88ed08a523ee94792c9119e1a6406f88211d9239d430488fb1b8e3b0a47dd28f119e1a6406f88212b0204bcac29489027205ec755803b00a209b416883b1074623b4225854101a60562476c88f111a4d2443a84b911f520869f7803322d64b2441088ed1b46401485588c78a9e549c33f88c691db42849e89003214e1524263969c904300cc96488211b89231e220947890434fbc34c977308f6153c10c8821088212644638e1911da4492410d77327de20842608f769b8b00cc964916b1b8a4fbc9e886991c2354e444797b91ee937168b593ef1fa1233e06f8e651f4200cc964916b119d36a62a7847b006248fc22548cfa7de233c6d48545087e3714ba3844a91db10244764dc5911a335c7f44da9a06a449c26084410d1a153c6d2c6112a45233e888911d205a4f4434684c701cb1844467953881bf037c7d080e51b4a003c01b809b1d02369e12d972e9b4b0394964928f1cda3a64260854f08f636940298e95087a208630593490fe6525444788691042112a6d2c47b0a9e522474d843f2ee6182c3f9949510d2208631483e481cb538447a8033008e4a4c09480e522d620846d1c4bb087e4d24b9148219b4a368c8ab8d8f2f8e01ca072d3ef008e36a46d391571b1e5d6403990a9209a06fc41040df81ca1a6406f8dc5001e00dca4480990136049412d8e112f7d5c2eb9395389c231a64305970b1cd6371eb9995389b8b037c6e280531c22371ab88d5391ff351d49eb4dc7a592371c34c8ff9281a5ce27fcc17b04b61a6430582191c2e12e426093031cfe153c9a593070895385e10c860b0d324d243f9933f111e2314434800508965f0cbbe4e118d32106c21e974f2f89371e9478e5e9b8b4a3c96486991b8a5dcc73a95390c165cca6e2d4891cc1037e34c88f529c2011c019916b252653e409480df087e5dcc6e28e111b1e371c6ae4e11887e35846e3d5390c165c426e2c0df22d64b1412d94f92f7a131c21f86990a923fe206fd29302524b1412d804700664fbc47a94e101be10f470894db1b8e37146c74e118d32106cba7803327de011cba48e112d725eb45c9919b20f5037ea7088f5008e4fbc019916b258a096c94981291c2e047ca7c86992f6a5dd46c792691ac6086496e84c101fa037abbad7751ac95ed6a7088f5008e4fbc019916b258a096c94981291c2e53e434c97bb2eeb1304b9cc54f1ff35ed42254e179bf637e4bba8d8fa2ae49bc03940e59cca23d4a708047006645ac962929329f2096c08f81291a865f2470b843f09760394350869f1fc62b14bac807324de317c6c7860704265ce2562d157028a050c38187050fce38ca072d7c91c2e151421f844b111a2224b5f848d01ca536c7df40e59c2e10fcbe485450896223c435888d11125afc246848b112a1fc440888a50976011c9f788f529c23efc1ef96b92f5a100ca9d9157172616a40b48073004606fc18580a101ca00c491240e5a1063fe42f280e508f612a418e84eb2af62b1270bc04727de23d4a708e1722ae0bacbac807320fa06fc0fa8db922455f2602388f529c2380c8ab82eb2eb201cc83a81bf03ea36e488b57c7837e36946d190a32e7620848254e779cee110476757c5850e3a14aebc2472bad5d7e745975f1d9d39de34c8ecf1cee3b0c304825d0982549c10c933f10d222343bd800508965f0e27183e6af831c24382853caf7f5c2c74557bda33640aabddd19b206538468cd8e10904300c44105775a336443abadc25d0c225ce60af933eae47223cb464db98b0e084c6dc45bb880224042dd812d025249bc8ab807aac4f220446943c187823b8a954c12f254149e630584c71a03589c8c443c1ae4600ac778869907822f5477543c19a02110477997231a02110421e843f1de21a6493c805309ba532420d80592f1e5ce4438886d249a495c8c3889108aa4a542a0977524965ec477f809b04b60864bad977d2c2a082c14292a90b120e443a9886507815dd6029978f2d7204bcb8e84c9091e124c89a92a10a76096c134866f1e2e34443c9840104325d6c20b857d2f795ce6b918d01087e110421e8ef10d32532493c805300560fa42be97bea4f30164bdd8f3e9a033404b91802b24823baa680cef12e463404b9c977500a61a64227888f10d600ac4469231105e225492b88b32b660fa4370857f0136096c77992790dfa4be2bbacee72e465dd477857398d32113cb9c978b2f855ce62898699089e223402c97751dce) (q (ReplayFast.packedGroup 6 0x5c7489a978f24ea09a47ec85b724ea5f046a7859a98c30a1c88e90dd0f1a0f4c3f24ac5a7de536c7dd4a69842e29a43508ac5005e020c6328801100a11f423d887523fa21b41f48c6126563f72630c65302d6172c0978c6120e65dec84180532e3a44d4bc782691c61420e86c92a921d941ce76392a91db52b16bac929329c223d46a18ac49bd30c6cb214a69805e37a45348217005e383c21f8fdc94d300bc5ea812f253244d402996b92e3a09a4bc78e310aaa29a2718c5b724ea38c42cd911e9bd34fbca6d82171c1e51ac97b47878f0e037c0178de90d3208c49888e0f08823f9281dc417151537a606f8787042e44b46e7c02f16731fac707478781be00bc3c38b390d3208c498894c917aa383c9469073087e155483d92a9210d2ce63c380df16721a7c6f490830452319423d911725524cac8914b398f0e037c59c85a1005e01fc10b82531c1e28f421f91230b0e41f259cc78701be01fc9f78417042e094c5d9478781be00bc6e7869904624c44707843f1fb6037c6e78231262200bc34c8bd51c1e51ac6328477251a155481d8053087e194c9f7812f082e44d4200825b0cde2ce43c38c5aa0770a1c86b954d21d1373e06f903b1b9e1a7c8919453887e1524915c2172475373e6e78053239e105c20085a9042e00bc0418e0f18ca4a34404843f09561fc48918ecd039617928e7d6b92177014c1ef8b932e0a4fb26e7c653005e10346e790bb239e56a48708803111e54e26e7c047172600d449294e111ea499c077821728d6373a81dc0df27de105c915869f1bd24aa497d91172b2e40ea915c12f27de144c329929900a644d4200825b0cde2ce462d82170f0f0e7c017807f01064a345d988090aaa095492b8787066258549158284a53300bc5ea86532176473c86c95a92542200c94c90eca767011c5c993eca65710fc2a4923aa323182433d9190a62f2c9c43452c9805e5512942cfc7253e3dca07bc10d01ed45a61d0836510b9221e92691690d0222cc92b825d2e1258bc141961529de130c4435279825e419c09284431a423fc28bac10d099e59b2834c60f07712c9e2218d209213072c8ba48b9a0da4ba47f8460f8b16160c83444c58c1e13143f9472d8bba2c9a311c1b90b8d16c64848782878311041e045158c2245ccb8494dd295e1fcc0b185b10e5a4caa1f8c6910cfe00bc1dc808318ca48ec2c4857f0c4620043f9887508ca131428a88b907e20fbc45f80450b5d488e2208e20a39f10f4ac888e92bce38840b793b2a2bb10f48e7512f850e416c88ec1190a15183630695c0a1773ac4ad588e8a12f0c0c1754eb9844a020a74fc43f224d37ae34892229bd31a8434f912e9b8f00d48ae4c6198c24a126afc0372bad208602984010ef753540dc951a845f4a7c43440df845e037c93c8f7309e3371c964422faa4e49e411780370066037c6af422fa4f2037c94795270ef6240411784f12176130488e97670c121a0423d974f20b21114bcc821904ba37aa278d28f2526027412d909709e24124b968de889e31304949847b1bd221c4434886f249a461c8c688211f52040c2784821813a096c48081150116023410884230c165cac3f9934b20b2110c837930320cd08be06f92792bae3ea43bd89012a4e4a3c949809d04b608bc84c8e970206088ca4a422f9f520a1c11797211041377e23d8eb890433adc305831b041620c4436979a8ef7549c93c928f01be04bc3bd8ddf104242ec2608e9e9bbf037c7cc80df2a4e1dec6ef8d5e9bd34624a2c8e869bbf037c93c95270ef604b447a8129008e4b1412d8de904a2377c0474de9a58a096c02388f5022a02346efd2691a66363cbb1477b825e549c93c928f01be575c7d4877b2aae377c84c909b28a63a5a3bdc0df24f2575c7d4812f2a4e4a3c7e284c10e9a1dea6efd5d71f5204bc08f928f2aae377c6f4847b0982040c3a68eb9aa0651626f4d28f1f89377e1178eb91d6e131c081874d0a860c6cadc93171bbe09dc6f4555791ea04b40239759172604f404692691a6603baa93c0df1f95525618d964328f321a4a2c545382065126a2c92f991524d3a974c609253f111c6905111a8b2130488847138ab61324974459b8b6e164c2ad84c90926123c29d87930d9e166c389527981be3ba288ed049213e423c8c49111af3221a285dd06521ee508c84c50979d6e4194a2990989abf357c72e4821a136412484f844710413a7e7e38f871f9a111ca24477b9f323f1c7e6822f088e1dea708c31b29b9357e7cc8d01a8a63e1a47dc12f013d189633785fc8783182433140df8782189406f48cf8cfe5d42410c4c70c123402312c821119e189400780371b8e522404d825b11f610fc7b692791f0118967088f9d087e15246af84bb2ee6516423d886910de463431284ea9c234a3c02c9585081e357ca2c847b0a9e21bc436918d1122120461685611c22112c34a8fa49c23106421e84eb0e8e425a6afd28f1f35233e41088cf001e00dc6e3948929921a647c5843f089e223cbdc8f6a919f208434c802b17aa384441088cf251e208434c80591abe3f42708c8210d3200ac5ea928f2592208434c8e9f087e384274fce9f11ea538494792c929921a6401590711bf637e481480ef05aa182c10c95c324ee443c2be81a52e1a4a7c85d4e9f8d3201646afd5851077103c54548219f42357c00780372912) (ReplayFast.packedGroup 6 0x5a6e9db86c70f35540ea818d831b024eda41dc22510764fbc9dc84992ece3e442c5918910e221b492688912d365dec34a8fccaef7462443688912e8e3f32b4dd0ff0d2a1554b4d5767a7de126401795350cfa162c7c597672e8e3e1abb3c77f0cfa182444a88b30cca5d3e12d92c490770894ba7883b2ece5d76017958529aa5254145860b2eba1a54bbad55720d920ee33e883b2ee700bca9a858b0cfa18243d0958512025354ba48125025a096c14584470efe1e742b18c2511a622cc9189349112a551426387c108963fc2ba7c2252e9e5d7cbb3c5150b164624438886910da49348c3887511225d8ca4a90d10d2a1534b4d50d19d7e59ec8685763af2605eabafd5852d72182ca4a975d0d2a487c6f696c2aebb00bc93b858b20da5d4621f8e20a92b525487f574f844a5d2c2078a36ae9700bca9a858b0cfa1e84ac28901025a1e74ba4877f178d5d269119066ae8f15342254515a0da3a44830978b0a295d16263969698d7162c2c1908698d331ac3d58c68ae73162c2c190849adb35ac6b682ea8b7317fc30282c50b721c6c35c82eaae6704641c4572da49a457ab93c67b0cfa441a300c5a50c015c96362877099ab06fc6e74cd399aa334c175571da80a124c201535b8aca10bc9ad57138aca10bc28646379f523f3c34787490c6d21264248fd2ae1b162c2c18f8cae171c1433b569d823e0372b4dc6310836112ab4bd7132cfd0da61b480f8ac870a9c1548384ac6b04147ec562f854a41e2b0ac41d09d5579e211845cabaf11ec74455c19caa51647c455ada546422aa59d1891f0d4fe620293f8a6b700bc33e86090c66499446480fd10da4d6ca59559788f63ee2acac887204d56062af8460a5e3162c8c497a310de10748c692f0aaaf162c8c48871103e461c3c3d72b0f0e05daaa8c58b2eba462291fc695247d551633e9776aa6b19f4b925527852a54861e78256aa071a5454554ef8cfa3f32a6ec15b22e2142aa57c74901fe4992a4ac6950aaa4a326e7c3cf1b9d4c462be9192a5ef1c0c38287e6a5b7499c8ab52ab8b0623b2954c225251502de0ad80b702ad4a6630492958cf646ca93ac34b146149ce95f954ea4bf182c6f5523f887a18d62a7964126251386438886910e649343f992bf0c6a1384043515f8c1219fc319515d86ba03ea897c56908c144b691f844ea247217485b87e4a2170404260915ea1070a9475b4e31805e38c2839c60b2f4538c623d8105294d373e11d829a8473041411c4dc7837e05da698c47b21ed34b6017915c9a0318943f34a69af3e21a2443c31b01fe590c9ca482b900621ac96d4787837e58d2389c42108bd166e01785070a1a11dc07e94a6850f0104b4b40dfad72370a057c0af1f42037c1128287015e037c0178c6501064cac18e847b10063e747d18f9b111e4aa47d285158d2a4a5223ec67f2e490ede33f84412a690c7eba5923a863b19fc4154287815e3e62066c0870afa1fba057c7871f96221c3c380af1a023972057c787110e02bc06f8231005e0a1c1db80532f1e492c72e928b18ca0ee4404880508fa11ec23c857f230e47f46968d311f8a5ec47b9809b04b6182ca1d820b0012058418f831d00b61abc06680cb10a10ede72e928b10023edc43a967b1f8d0a1e0978787110e02bc06f8231005e56b4988880510da3974bcd8fc91a5e34cc954855b0e2649547e7848b0d2e0a1c89a82690b350a1e01795ad100a21b4bcd880110ea08c463284771f6e53d414392730e864472057c0df14d2037c44387870b0616247e682310d0202bc72e928b18ca371c404880108f20fb445991871f8e34b469884470a2902be3408609046200bc289812f1b8e44d412d95ad18ca2024400847708f639749269257116645546968d311f8a54841419615050a156c2648743038214ec285911d0efa03f40868fa90cca3dcc19c83b7083202ba6e3c231005e56b46328801100a39747db887523fa2ce247ed29f1001221e44388fc9adf011c5c9803527de0f7cb5c97052f59221e06f878704620ee42c5802f2b5a200440482311f0e162c2bf858927de011c02c803517265d640678fc71a5a34bc6988d332f5a4ecc7db84991f9a5e64262888680c7070c03193f2967335bc020910a94d308c41dc48fd9f961e1e06f802f0f0e23f434c8231167123f63c397470f0e037c10b8dce8f0f037c3c38a69005e23f434c82312b5a53245ea8c652656383ca35928d101211dc93985410aaa461c3a1912f00a6536c2db978f1f263184838924b22453186097927491fb037c3c38a69005e23f435095a91002201443a91fd10da0fa4927847708f631841148f2f20ea55348444c6188f61b849958fdd0b9604bc63085b724ea3faa630d3ef20e6194c017977f274e420a47ec0df0f0e29a410b802f17aa020c632932b1c1e51ac9468809100a106c2aa84ad230e47f447e907d21c2536caca8ecc91fb4fbc0979073210644d4aa8825b11f92b160238dc694d3037c10b80df0f0e29a401780831006223cab68dcf0d323fa2534c02f14d21a6411895ad0772383c632946b10122014401857d087e49cc23b918723fa223c3a184550a82138c2aa84ad158a318471880532d7216dcbc7924b224637e49298ec32aa2018400481bf0bfa1c54a1d825b24bd448e88e97b101363ddc9558fac9c630a1c88e90d498c304bc63080530b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3e4168d9089bf360433f975084730f6c14b40c1805e08e4b3892c50182089426f8898818308e4962825b29f259c49f780c1005e089447e973907d221c48c3868f11935cac8424239919203043d0823904ce23d4a7094d502f623b421286730cea1714361879a91db104c22e4239805e089411c88999132160c347c68f11d922660608fe4847308947fb88c9018200bc304867d2a6a160c26f94d5013a049444c823b176e1d2411c94af202e40ac222935a976f00bca9a85831f5d22663d08ff7044a137c0bd809d025a1e7404d8051001e535401795350b0615f4060931d2dfe078c0778e130efe104c5db44df805e54d42c1857d0cfa232406087a10c42098c83490730f3a226411d92d709be1ddc3a4823919261dfc887489984b619f45e18099194a1d2444c4bc38f424c74a71828d11ca2e9c5e387af1785329612d8125025202546b48ca51f5d35a633e86091b96384c6b48563098e5e5c4694ca5994a0f3c46d8899054e0aa43a18386a0e7098c12f9489025e157c00797c129de078c14496ff01dd41a612d802f2a6a160c2be867d0c122324060958512020494834823b25ae137c11c94af2055137e01795350b06430485e844709bd41a6ac288990e8641a43a48faea0d35ae41e78ca52d860a9c1548386913319f43049545118a22642b18fda9fef2324060802f044a3fdc33e868f25ae5ce488c874720e53fde11280c1005e44fc017970d2a6923f601786092a6a162c2c1907b1fee23f40414ac9808e51a4b3896b929aa507c200825f24fe455a464c225119203045649671216600bc30783e92a6a21c4882924d0d1e459a564c22511920304564826711ea538483491b30d1e378c6f080ef07aa48fe0f18298a36703044648225159241a401792ab226e049447a8de31bc24084a30860b04765a22564c2251192030456491051d7e1a3c30591b2959303044648225005e54d42c18fc891931a540608621159208944649671247e10348b185a12e72312a91fd6710d2a03040178901025235bc89fd73911d92326060822511922b2434a802f247e099ca6a817b227e383a932c4c701fe56e291fc4170f423b542c1870d1896469462b48c98d2a23226abcd5711d142ce8b19759081a033c6b74dc78e925512564c02f044a0c72464c059207518ce263933e8a2b08ec65240c181821d1c26e87a10c421454bb1863303ce373c3bb822511922b2441d8dc70a8e12ec23d90b2a187228c96050b3805e4dea6e3ce3121852b26202890108c20494ae7900f164123260f38dcf044a137431087a10eee1d1c01795350cfa08e426f857d18b2111422382c529de101485946338f421454bb1807d018201fc2dc82250c661d1c3d0883b1192151c25d8ac9231221bc8c6951e95933a448308a6994d25162464c747005e4bc483f483b825e157c0bd813908be098c211853b0a724ca43cc46338e8e137401795352a8a137c2c588c9088a21b4bc08e848b7310143194515818214549f796712772126411284df1f9a48fc7e044df8e8e00bc304867d2a8a499446288c90fe621b426f83e68a2b03043a387a1005e14540f3822510762b242078dc704ce44dca70969b053204a430383d52f4615f42dc4dc78182089441d8ac9081e14543a384dd0f4218846e3856b292a151c6228bad04761dda6e3c0c1044a14543a387a1005e54842be907295931d1cac2890129aa049413394950a8e5bdc81286952ea120ee06082250a2a1d1c3d0802f0c1254d433e95450afa488c46295212cea3f1a28ac0c10e8e1e84017883b081e089456485152d36540c3038d318b165e8a28ac74709ba00bc28a858b23125544bd1886f0d2a10748c68d3125dd2b263a3802f0c1254d433e95450b164994462924d01fa0404b3a88952e9252d48948ff090775354133822510765d74baf483baee65d2a319c4610abe1174210807d29aa014cab9840104be492c2da81692a6503063d0883b03ce030413391372ce25384b4d94d502f60a640948143084a18741ea814709361e6c22f8677081e16e42f38ac8818318cc96b80c10cfa3f5a060c63325ae03047eb48d590ea436cb3d9112818320ec0f386331b9e4b5c03e82250f4200bca9a857d058a53bcbbd877f1b8e235404d8299013a003c02880c1078e0f54ba682ea91ab1dfc30486210f421ddc12d82630ac61e7446a8c9310f21d24751967b21615dee41d81e7005e0894a9a857d058a53bc96b8fd0a9df5224097855f02f604e4007801900a24c74131974d03420bac145830702b118ce319869529dd18ce112802f11da20ec0f3857d0c665d6401a974d2ecf011ca3482c522ae097c330d3230286027a319c57d107608943d095210c665254ba88fcc8c6720ec0f38dcf0f4215f4a9082250c12488c7d487490c663f1c46284470efe22642b1866104b616a4a6a90c6a4e30f3c9385689a95e3ea2a90c1e7291256140078019081e5a240d0483b8f4220eca90976384ce44dcb4d842508ba117c0a3852d0be20a62b4dc26702f6538462f969b0ce9548641d807d25ae089401795210b164624a9a887110d23b248c388752ec6444cb3d90db2f265352a90d521107501f6205929300fa05142305521a5ae3e226e3c4052ae6236462d483b844a1884017807f1076099cb3894d5081e540c2c5918910e2207c8c38dc72a421e1a6e3cdc70529) (q (ReplayFast.packedGroup 6 0x304310802f00fe077c1ed856908be108c11c8257224623f483d423982c200bc0608225019a077c2b483db25ae098c12f95571b2641cc3ac41df84c6097c71a8e37211603bc1ea955682c303340b081df29aa05ec11c91051d7e43fc8ca886910ea434211cc225019a05840ef94d5047206fc017860b1bd63b549b890e68473077c0b080cd044a0304017860b260208e20efc1df055e08ec1128161082e28da157c02f0182089406681610c1608e412d826f055e44146f68def1f52160c44397a3204a1d3470990f6855f182c0178deb1daa43144438083207a34b4092890121cd08e68988deb2219077e12d8161019a0894060802f2e7256b41f483db0c1621c440f918711921e1c6f5906c82c3033411280c104de172c0b081df03ce4c0418e41df82c2535406682250182188401795ad055e0f6c14c81bf03be07c40c0809f0076555c9198e908303103c6c341618b96033411280c104de097c11c816b03ce0c746e78181178600bc11280cd04b6097c131819304de030418e83db081e020c5078a73144220241ca91df230e0584a1d43f187e25d420c9c125025235b44438dbd1b7649420c0c23903ce09bc0608225019a172c18e8dcf07b64ce4131825f04b61884017807f2b0a5ae44808053024a04a40c080ef1ada221c6dd418187be1c549c88567028a10ec18b81810326065401185fd015616d436284730c3e10b218ec02f1dba443430580831a5a20048779585120244ac0928d25208508e613185cb019a0894060826f005e56b41ed82af2aae41b46ca8e91047244e409480831a5a24048304239844a033406095ad055e098c12f823917863774077423980fe18841ed829b04ae098c12f96b904725b0a157d2a31b2508e64809585059e1c543ac8145062e0abc7c8858b2c51033611280c10c4200bc97880cd02f6137c18e809b013a0144096889909c22b4c0f1883b047215a411d92f725ae03bc36394b726692b4e060809d0136014444c829889c30304017822525e2137c066831d013a026c0288899025a05eca6a92d7053207f418984e10ad24e42270c02f25e2182463590e922360fa422284e091330f6c1ea883b9c5238ac928431d89be03340bd94d5044a030441d849907b60c7444c823b052d22660bd8899024a027244cc02f25e2226487d8fa924ca408218ec411005e4bc430486210b420c745e583e908fa49dc4348ebb219a196c43a95f089bf03340bd8225018200bc26f809d25ae04940968ec10f3a2b4c0f39271053246f47da813f1ab6221c07f831b161a19745894ec187b644bc2b482990bf24e42569c0cd09be4b5ca6a822501822b4c14c81bf2eca41a2569c0c1005e4b94b1a95432c5d137e066822509be079c980908289bf0334a6a817b044a2b4c1ed829903be07c420784df01391b0694f888c89bf06fc3108d870d824944bb284de9b0f04b4094925122961ac435e87030b4a17ea26fc4df1b0d2ede08280ff20392b4e060802f176e162c8c4847d10d23b04880979f21a50336017822525e2030412d8263019a44fc4168fe7225e104c2b483db25ae00bcac28901023e04945698dcf2182221c815915f2065430686090bd201a111c25d964695a74e44a6b8ad30d661e7a416c02f25e220b47c65087905a421a89fc0cd04b600bc11292f10182188403f85b91076484c208929511323ea46f08de322ce44fc70992aaa5e318242c1867b24ed4aae87d915f21e54a5612f8263047656345d9867f0cf6488e6f18de101dd484e0608225019a20ec2dc825b0c4201fc1ef95852d722404092916704765634b6186cd0d8e1b2c78c861f087646ce26d842ca2cf182401788991f52221c81092951ce520ee304802f107649dc2c18899220d20ee33f97268b730ee418ec02f063a183a066c26304be188403f85b903ce033496b8dcf107635a61ed856908be4bdc891842311fa4e4438a80ef0d8e1e7c99a48fd825e43c408e8156907716e40f380cd1b9e4b5c12d8225018200bc7da88fd1076221c6ad81250132005c6b45085a57a03ca6b4c609005e58d404388091002461c1058fc306325e6425c80fa9ab740e48af903091fb4b5c20284612b9e58d44fe40cd8b72079c12f822511fa420c6e780cd11323ea45e18d5b1ad237763838703081e180a6b4cfa904c6097c0178c9901de37648af8ddc9ab7096c0178d69110e356a6b4c02f04b64214131825f01dd2f0e16b8d68819b0f6c0f3802f291204bc2b0800f25ee055c5e180fd019a5d328afccd7020a4e5289fd411193210ea841c0c111323f3a47ec5b903ce098c12d8225018200bcac296b9120204946e788fd07b6420cb6188991f5242164438d58a107182438a83c12722159c842979b210542169428868878300bc33f844108fa15f42fe85a90782234c4599231112a457c22587430a821fa247ecfb5005e2264aca45b984b6182411280c10c4223f4416807f0b724b5c131825f20d20f6c2b4907320f6095c3ac8d87197a3614b3a94788eb34bdc07782d50e2a4bf43f387590f3d41ee1ed856925ee44bc131825f0536487c2fc80ef0fce1b1c3cf5073805e04bc0ab80fd24265702834d2d71d2620ec83c90811fef335ca3c4e138ace025a6b4c715194b103c9034bc384c6097c2b094a501de103c18a9206976f226483748fd84b608944168f87113319fc911482da312) (ReplayFast.packedGroup 6 0x3ec07a810b2579478e0238d3f1a82236a8efc07b2207011c04f8143053130c688191570d721b2c5b98c30a3b735048ab51c59c1234726c6c21d1b1944263428a8aa2071ac435e8703186141ae34796e49863168ca654661a21241ac347906b2dca440a300d163018200bc023967103e601ec03b801127de51a49dc80d1019e1264330825f22ce1e7c3008dc7257a180c90391570d9a1ae436584850e3632341ed85ff053615f432083e90fca21b42a08567028a052c4488d2f22fe03cc58c844b187230c432c900e8c0318046a191568cc307cc03d80470cc1463e2958496814b044c05246018e061c1c35886bd0c0123f611288fca2cf1aec8ed513f8d6a187a5b5c34b15f52c4e1128b1296d32da462b8c530bae2daa070d5df1cb1037606e80e100161074106512381823f2a589c2211625440623d8fd4a1a30304860c21d1f1d0da60ce93c106d1425e0f181d705d5421e3599630a1074be4989507b98ca41ce23d8fd2a0db21e44185069a18a1a247da505f87d215f4324505582e228c2821c43d089906dea7381b705d540f611094709d8311ec7e24e8d8eca159c6bf48c98442232271bc4350c925b4c5e1850c9c6b08847d44e299f6204147ea4e2384423ec270dd5750825384e324864b22f60a6c14a861722e232342fe4defa45e45c40ad4deda68a3b0c2a68eca9bbb5a2c2874dd58832106c9924dc783e636f612196d89b2b057ca484d87805e04148c78d6c9b03154c3a58ca09adb1d2c9604d698eca159c3f24d5b887a51f2696ca8d095e27aa654c25b110d31ae121958e97e310ac2874be18afa4a5a5e5c3a105312f0e07e963a9627087482a4ad3a5aa516247ec21d20bd232610e8e8291731dbc21a864e91331afc23f483b9b8e4c1c229482da78a1c6c37481a08b730e9c33a426184c216e240fcf730c663f1a301c7070e06180a3c3c3d105351d6619783868c6f0a9c155819a8c1f101cb0045b984ca0baa270c0f901521b3a26fd139052911f62ba842c8877101422e43f1854e425a157c051238908e68aa969d013d064ebc588e883030f4414b41618efa23343d787b5155503362c5972b2d3205da060c0cd258a0584066804728d259c49f780c1005e096c12f818103ca4b8c5c9929327d6050c0a2871d044a373c9c8819325e23f9a0c0c25f04b60584066804728d259c4060818107b60894157823907e10abe41682ae87e308940b080cd2ce200bc2dc977484730894066967102c2096c01784490b725ce41f48871230e497c4644181805e31ac1f48871230e08e411292f1210d0586066804702c2027c0c0936102864c8a18ec3db2645060606681f302c2188403f95272645058606681f3008e51a4b3893ef04be0584562936103020f6c18e9391028a4a4a1e0c6b10d761c14bb4431d806a1c0c2f9974d22ad060606681f302c2373c02393610182097c112825b00fa51a40178fb5110e0c748ab81811bed0c7615682a92e0a35c4213829d824a03ea0c0c1f3008e51a4b3891572ece38dc2be847c82c30304066825f044a096c0f9807d2772011ca34967127de1884017807f02c20f6c14d82570c16555c0c094b320b2419c6c08d8310d2455c93c88b903bf042c0a8418181820334b38807d03e6096c12f822502c2011ca3483db005e555c0c087150e063474077418187823e420b0c1610c160604bbc91888303422c33f906e82c300bc30592770b163e4a066c0cd04ce23d4a7094d502f605840c088ed084a19cc33a85c50d86137c3cd418182c20334956803b226e04a4092826702f65354a7088f5005e10440c083db26020a5c11281bf03be078c11d818b237a182c14e8fa92446160c60597a306722fc214ec02f246637ac66941df837e00bc305955703be183c7f8905920ce4c5c1f441df805e48cc6f58e8c83030584066826729aa104489b812529c223d4060802f044a060430581df05320a5c0f1823b031620ec7da91bd0b0637ac9908bf083bf0f5444c8deb1be637dc077418181820334112816104ce535420888f5226e09bc310802f0b4231ac1f48bcb10e221cc92692bf010e312c0c08299181607f4182831307260bb45f08c4d07861b641a491e283030f3c44c86910c6d0586066826702c25d8c89792d9260217c421292ba82c3033411292ad0076099ca6a88f5226e1884017816107b64c040df81e703e20604919955719790586066822504ce05eca6a94e101825a6c30e879b0cee1c1c9db829d1baa37cc70d8ca9087a0fc2066c0c1005e03340b081df29aa05ec04d809d00a204b418e843b07d2160cb9c8e231c4a226491f80ee887721a443a843b09bf104c897443b9dba43bcb3d912a863b0274096809b009e01440bd8ec11c6a38dc9da80ee83bf0584066822504b6097c13181df055e0c741ed856925ee10ec0f18d4901dd10ee89783db04c6097c12d8dcf08264b5c2b4802f00fe56144809391024a064c18a811d02b50c7611280cd02c2096c12f826303be0abc060802f1c6a38dc8988edd01de160c8ca860b03c621c443997a3230e4afc10580871b9e0d147da42af818200bcb9c83e910e221cc8c392bf010e03f411c83db0ad24bdc0ab815b025e4e4418a8b730d7203ba11cd72b2115077e131825f02c2033411280c10c4201fc96b81df03ce373c6b492d7224238c47da41df82c24b5c13180cd044a))) (q (ReplayFast.packedGroup 6 0x6f4a88807d21663b82347cdb7037b544403e96711de638b49499695028e04a4962825f04b653e4b66804728d24fbca88807d037a21a4347829b03de5ea481e8ce48d1f08443474e2daa2201f4b388ef31c5e4a4c09293ef2a2201f4716503d8c224a7a717d51100fa59c4779967127de4ee424c9293024a4b1412f825b008e51a4a88807d19c238bc90f82110c22057c99f8eed098e3b7a717ccdf01dd33966728ce305d538b60de8ee910d2184476f8d251dd938a67ac870d1ebd36f601a86369b6f544403e91d11dc1363e10d8f28976b086c67645e18b0e17821f5c86d07d51a3e34781bc8cc30f9c300c47b1dd5112e0af861126810a4603e8ee0837b5b9477740d9888210fc7ae40a58d363da203ec07d042206f4962825f018202940f280d8814b01f40de90d080fb06f4052807d258a096c060967108963fa41488f8f03ca2ed46e78e2888974b5c05240d99a8a03620dec0a5252604a403e94f9258a098c12f84312d2a4b5c2b48145028e050497181bd04220a6c0f7916727d60cbc11c877505820e1218ec4bb08f60404a7e42398c9a192430b85a2837b02949499695028a4b8c96b915b080e01f4a7c93ef258a096c0179671063a08e446881bc863b02949499695028a4b8c0a08147258a097c12196d92c860c740f791e2863b0294949807d04865b640df81ef1c12477a148d06b1fc508e601791db1f6506f604388091002461c43a8d912e0d02960de86010182029411c840d120204a46b790c0847302941088239079e07cc14d40d9808e51a497180350c6e455a052c0a5037a1804060802f2ce244041f38871230e3fa406c840d12025354094825b1ade36447c740d9818206f411c83cf01b23e3c11d933881b300bc06080a5037a44041f388692ce24fbc3008409093218443f984b910e2461c5da80fd02be5b7418c80d92cda3dea052c239079e18040528211052210342ab829a852308e41e780a5042207cc148825f0232590c0de804728d2030486092e31a8a455a052c23902320f3c0de804728d24fbc30080c12ce2029420696b91202535464c812904b6097c6b78dc70cc2455c7f48441089502960de80c12ce20c740528fe8863b06f489140a584720f3c0f98119037a011ca3480c1014a0c74971803524e208ec067825f2c86363a052c239079e06f402394690c02030409281df2f62029404f806d055a097c6c7cd451b1d0c76b3893ef0c02102424c823902320f3c0de80c1005e112c067831d1ef636dc44784531fd50c760239469063a553478c87690ace097ca6792fc88970304017815b186215047bd8db7111e112c3448fea9b6f200c0438f8f02be54da6c6c1291add08e606081bd047238a47118bb5805e021c8809214847306f402394690c0203046c692e3006a07940678d6f081a08e41088637176a097c6c782211b6d08e664c81bd018259c47f480c1037a00bc0238f7b1f6203fc18d9491110e021c005825b047220026c6c1bd0c020304b388dbd081a53545898c9904b63fa46c68fb09b7b59c40f981bd008e51a4060807f207a01cc06880cf04ae2ed412f9167257a45d47168b131b7938b67168e2f05d540f60de8b1300225ec4b3881bd01823fa46dec0c11ef63ec46ca8f8e95af1a6cba341df824a077a319c6b7240506f630081bd081a5ae4b38804727de24040948dc72d860f542ab8ad70c65207e66b888c8c6718040de840d120204a46b794d504b604949f796710c663e1c7e68fc702be1844223881e8c6718040de840d0aae36f43194dc78d9a49fcaa44633920204a46b794d504b604949f7802f2ce21fac31991db1b1b00bc4438f6b20d63de268bc06d25b506f68e88dc7207a371c8e881f3008e51a4b3881bd1f52345c00882ad00e60344067910304be34cc1754d179f0e3f340af8e3129223f14bd88f72837b371c0f9804728d206f4068910304b6097c94981251a2d06f6b3893ef0c02102424c8dc723a206f4a7c825f04b607cc023946927de00bcb38863322c60f6c6c68d16a2c7476c8b180871012200c8c3888f2389476e4438f7ca38b114c6c88f92a2c703fc7b58f7f1efa364482fc89708a5363638a831705861acc37993328c673e0c7b78fad1f66057c30886329a2f00bc6c688871a2e346c0774d8d9a4e34a40774c3187b6159c0ad48d1a3da03fc0828f74837b07cc0238073002659c49f786010812371ca34809f063a0a64094812507aa051c24d8c311b1a0bac0de85ed005e234423b83e710e621b495f8891010e417c2298fb301fe3df282fd2e501fe3dfa6c6c6cd0d72121438d88d098631c0ca6788d0975f00bc435905e94ab2954b29864888fb100c1ef847d0b851e1e12187868303090c0c04601808e59c48b1860115922ebc61881ef03ba08046c691c523b6478c04c52238ece04728f1cd1f24a1476e10e8baea38b4b3cb7c8685043a314c2d58d7a9b1b18045d78c3103ba07bc023946922c636348e280ee98630844564804728d2458cb38807b176a097c2e38c311b1a455c8e2c21d1b152ed6023809f02860a425d7c601159259c48ed8201238a0a245d98bb123c6174c2e68bb5237e2eba8f1c1ef008e02648efc12923c547160df916323be488c8e295e0a447382468f51df9a7e3504af051db8c022b24023946922c659c403d91df04be171c618804728d2097c69f91daa427) (q (ReplayFast.packedGroup 6 0x286c82a8a3c8bdf17bc566843922f63522566c5ef193e34322f7c6050bde2d3c6568ce703e600c45668d04969f544465a45ef8ca606fc30286c70d720b6c16c82cf00b207f43248b4f27ea526c08a94290eea003c1ed8099291205043cf93910bf217bc9918a8a969f00ac3028ce7169e1a2468883db18d62ed45ad883110da56cc23b8e8d28b233ea5adc61126aa096c14b4b4fa8ee33bc0298ce3148118168da8cde8bff08fc0f3859903390aae6a19295198617fc69186a10d1a1a7c3028b4f0556166401591b51a1a344430a939d19f6490421e931719dd0aae16d82cf03fe0aac6824b4f85b60b6416782dd24f2334cadd8cac8c0b330c69186a11a86181410b8c6508ee45fc7468d4e8c0b00bc2be8c948bff348c65a8b63059e0b6c0fb84490d1a17fc20b8d490d8e0b6430a85b70ce2467cac2879a8bff1a7c34686a10d9a0b7466485ff1b2e364c30a93510b6e50fc24b45ff8d1a00ac0e185ff0afa0fa443987ff00ba0024109944a8bff0aa45a982a7169e1ae416786cd0c0a17fc38d85b716b636ec78c847f1c0a11ec5b04b5b86660cfc5ad87d916dd33266c581c314412d8e16782db03ee112436586b90d9a0b7420792b51992168c38e952d1b56362c6e481c3087a5e2c5b18b6d094a1132664cd23059e0b6c0fb8cc9277245dc68e53b980561fec3fc886b10ea0fa45f096b499930b3c16d81f7199228829dac3ef0b5231828cfc615262d36e638d85fc9ae707146dc4cc3a52a350c36586b905b60b3c9dc85cb03fe467c15585a3276a35cc6618587286f071c51342ab85560a9c01b824b03354ed616d82cf0b9607fc65a81cb1455467e66f8d23233e4ed489a8217025e5d4469d53b5842e4ed28cfc25b1a4632d410b919ea827092499a53b9a7724a54a098cb5032634aaa0fc1152b6d504e16d951aa7734ee4ac28d3f0d9a504616e954aa7bb00ac65a53b99a564a540c98cb4a76b00bca358d2aa72b0aac156932787be583294ad295006a4c9a9c9c10d24fd4dde30a843529854c9e9bb8cdf27de4c9c9958d3aa52b1ae4366804724ce4a542428926a52b011c9339293252a1b3416e93ef093a24a4213926908ee4e4c09e81450a1245fa9c9c4a312254dde35c86cd22d6121c019916b008e499c8bf8926a6e301f4057534185520a9c1209340a6db042496e52ab85520a9c12192aaa6b72984527833314e54d3621e9392999333246ce5345805a020c40088751012461c03e843d07e651ac2d492971ab60c6466c5341879e0e1299ac2a9054e1dbc08c838ca6671d9c1274ce9a2e6097441cc8390505338e15482a704222ed41098ce9255a0f3c6869489070a0e1c3088cff01fa046408587430ece33ec6718d11258234944515327842e08746b9532395121964548531f84920e1a035c79f0fbd019603580650045144601793fd010603f428853178d9a0b7498b51a18d3e468298bc5b7287e552a676c217042a33b2983c41929f94be6a13844ca5e700cc04752e38386084c50d52db84de35ee22480ae94bf1a7c0e59476949b293452f833f14f9332666481c31af54aa636586b905560a9c11e80372552167c0d152a9847a00dc95452b385b60b6416782dd1c5d4aae3b383869b7b08fc6de52a983ce18da253c4a7089936f60f28dbca54710d4a03529784ce5aa294ac2ab055a0f7c9a65285898e4db2878c4d521e12c5e58b833f160949fe2678c9ca4f3330c3468cd8a4cb4554aed515f8442457a92fc43527ba1dac32445978b2e362292cc803255148fe24b86c5290148ce2ba85c2a3231bdc36740b18fe64a6a051c0b101452316978919100025cc446252158b2e5502901c2012bda169c0cf51eda63e36428f1c21b26a9384e0f385991c25477eb96887094bb547452e51db80fa39528e2c21b24b10a4e8ff829287d70fac40251638afa35fa1e0c3c12cf5448e6ad8082a2071d9432443198cb636420eec1dd063203ea868c8b32ab94306222848d2cf61dfc43d88b10a3d42ce10d906b8636077281ec4bb1c5b510cb3d4e1fa32a4ddc6534111886e50dc26781112825017e02081c700be4bca701c2ff0399369e0078da70135345e00093d68bcb1fc42f24ac9805a559a347c61102be5aea32ac3ef0caa54e22abc68507970f049f342918c222024400918710ea0a4410443c190f25eba148c00925e507be4b8817112ed02ee05d849a83bb057cb6e41bd84860f2a03ec04700fa06f49b192e3027a02620dec07d03de13c401995dd22d64fbc0ee81bd2ce23e3c7c387eb1f163dac7c48f83098e4aca03ec29125c6011ca34807d0782338466f915687830794971825f22050a4614881dd837a59c434781ef03ba38b20f7c033008e578cabe92c525260a2409e807283bb1a3c27893ef03ba18248c48869043e233c94241dd837a3f2c81e804728d21a3c01981dd04be07bc1ef96b90aae2b2468b807283df097c01995dd22d6011ca3493ef006206f46d081ef051a0a24047926901de1c0c70f8e0307824c9cb5841dd8d1e011ca348033037a535404f8da1025207bc0ee8e2ea07b1a3c019804728d206f40f9807301a2033c962825f1c5f35146a182ea9c5b4b1412d972f1fd136de0188acc819b00c410f80cc876f0edc8c448cf8062233a347c1bd00fa4b1412d972f1de106f634781bd2a2201f49499695028a4b8c770468f8d1e) (ReplayFast.packedGroup 6 0x1132615c24b0c95305e3438ce8982b19c4427911495a72b4c8bb462782a6189c0ab4af98e8e1d347da400980fa10bc240800908ae157c2b48af908624a4c0238cad02520514a10807b035e305460b8fc32b2e55e46198c2b212a36746cf926e98571a5c7df4c1786264fac38d4c15950211ec8808fd91fa23e6c246869718792b1e61a8ac7095230aa609cc13182a305c3df8c72982b1e943d98c14982731bc60987a918e1318e2408601150130a694980472ced1a4e5208a450c5228f2290c10515910c761168e3080d311ec10b8c6480130024034802f15f210c421793ef29f21484870901921b2150c18e4521a7de00bc7ea931310d221bc444918d0a423f72004c06908c2102c57c842f01824fbca7c86931852002412d910f23364282004c0c11852318c434887510e2461c9eb80091a0e400c3058b269a0f096ca1e4c63a5923f4a614c02f262621a443788731112463495f85212c564fbc0808f768d270304017869308f6493c43992bf2c5630460808f708d27096c86b919b212114869a780fd08f6150c25d8443091a227493d852080d310bc219843100d23d4c230840b1ea2096c03e919b1e3d19ee3be851e80d311842058431085e10cc03e80690b422b2c240847b18ce318c2a193ef1e423d6c3498f5880d301a40238b9280d310c4230840b00d21094219842f15f201f46e4847b0846096c6088067185221c44598cad1b76317c6838d0b0cf6343a6ddc433086211842058421084610bc57c8069182201c403380cf006a455ca73816529f2506c05586b70d92167c0cf82111b7530a61f28ef10b063bba608cc29182101a601a926900d25cfa608cc11006a4cf40d780ee9b93096c79d8f3d23363c6a33dc67b0b561824222866298530ba435f870318524a04ab04dbb9de63b9c77788c51de136d6bb0819e990b0bc46424db18022005c03b4daba08a3cba009c019002601da6b7c229046241d2673ccad04d9317636692b498230e8c1d78158981f304462e8c570f66303a608cc110f5e1f1462d4c1198221eac6064ac19582336667391bb19c63362673c7ab0f661e946134ce38f8a1ebc3dd8c9299870b74366849695f357bc0dc8707080e01341ff8431085e10cc9f794f9252601f46568129092e35bc35b86c50d9a0bac8ab807b24de0c2c1898305225e11843b895cf04a60cbcaaa83891f6a3c4c57c8ce71edd2be66718cc315f1339e67389f487d700bc1f54acb9b562b2a1f5c3eb010d36ae2c185871e29365e21c936c9b2719ac0dc92329b1712342a193132a165afa6c2cff9089935c63b293e89ad7099c9804d67908e1e626aec02f09821fcc4008ca09aab2d3c4454d4f824e541a09bc1370a751c963b394c68c4f0c34069456f8ade189c39293889a9304049704d43821e024a423c43528d915de0da85770b892066109975a820f0acc0838819108d34362ef94349a0b0c3c37487dd0e35321615894ab03a131de17982b498531ac444c4b058d9a1ae423f4aed95da31dc5828afd066a2bfa582c34706762c1260fcc1f1852306c3d98c8498531ec43e48c28983f1f143e187ab183d33be67d854319fd339e0808c771f55338e63b8ee499b31e8c53e4cd382c22aba2bdc6170af5039e05e80e7266d3326020843d28be58e2661c70d1e5932f67da869b20d114de264853724364a82656c09b075e0262654c4350eca531a650c1010101325623880bf01552ed601b94b896c71bac38d4b5b8826579a5a7c817106e4c92566d4bb2d6908de348802d046e454c20d8e0e8bdf014c2004005800a45ca155cd43055617bc5668b4f054a08846934b4f9a860aac5a78acd0bde00bc15482a7055a2d6c2ff8b631942200443a8bb51b0a088464a8e05088218446ca87f31aba12e414e4c958c2a354c95682671b8200ec9a64bb5805e3284402886d07ce11dc9c98bb51d1a325465692cf195235aa656d4d5176a4e4c0178ca1013600ec64a92cf1b264d146e84ca18442020a64ac8091006461c44784531b2e35c410e906a976b1b1c16c861504ce51949ce94f296c700bc36382d91b6235e410e808318ca200c23b888f1d1a3ed42298dbb0c2a099ca3294f296b7350c1558acd1a4e2d6c6a182ab169e17bc11085ef159a2d8c01780831006223c5da8dfd28de53046c28e05178708fc64f4bb58bde00bc22482a927262ed46b3831b110e298412d94d508212ed601780831006223ca60880510da5b949c98435100245544049187176a35546c9831b01fe18546ea939d1c421a6c6cb4bb5a75235225b1c02f05b60b6416782dd198e334c6688221086a020c402880310da223cb7294c1197a4ea466c4b5b80fa0aaa566c5ef005e181407e80811006223c12182a9054e0f3c1c38743159a4aac5ad8e0b08a6327c7024b5b805e0204401888f100e463465085531a9d2d3e6a182ab169e2f0c2f74b4f8afa350c1558605169e08fc5ad4b4f9a860aac302857d169e16645adcd43055617bc01783e910e64afc041821d044235e25a7c57d0bde00bc1f4887310da4afc4488083044236d4a608c9f1b75181615482a7169d17be30285ee969f0f3c1218384959b090c99a46058afa337ca88949b27ba50a400783e910da2244a448d372d1a34ea2f7c5ef048a337a2f7c6050bde2d3c67382a7159a0a6c1e78bb4969f4fd408a8d1d054e2b3410d8d26959b)))) (q (q (ReplayFast.packedGroup 6 0x28e450b8d6f16a92ef61e982be96ab3d4c1158f0e967b13945de4a399476290c2558a38967708a49954a03829e280a59ac21719c5280eae482bf06e60dd4285908d06e200d45018a1183b23132501c2bf06e60dd41b082a71912050c1e2915707a603dc28cd7c10e061c2428c8d651c3a280c5084b3385ce5b3a596c3cf057d299671f8f23038e3c1a50bd345269928567bf870d1ef1284e7ec81011de9280e5098a1501ae280c3dc8a0c942b29bc3dc8a649427284c3dc8a169423282c53680d71429241678f82131e1d23fe15f837506e2192215fc30718aa0afcb0181d901a50afe8ff82be90ab24c448e827512311d4e2558932857f0c1c9f88855057e4d44536814f26a212ac53242bf90aa0c1c5968c5505be053c9f483dd0f42050c50884e90dba0d143938753120a23fc4798853057e1bdc1908b3309562cd4b338b3c9667050c50a432187320c82508c14f155a284442ad37f153a053c9bf8a9527d20c1c5968c5505be0f743d0814326a24dfc2738b3316762fdc1cc80d7068a1c9c9168855120e0afc368875296674fa42738307165a315416f83dd0f42050c9a8937f0da62ccc5aa85dd0bbe0afc37b8c6696ab1e8427386d32cca23c44578a630ea70d143a94b3396662d541cc80d7068a1c9c90b8752a7d357e40a4814f26fe4fa4501465d808e027a1cec65d07394fa69f489fea8573e5410c8fb0a7d312ac5054b8b8b961714a6548b5916a2e2a9c7c4390c8d315662a83a527d202729a2c0fd271e4d12a0bcfa902063dca77bce751c8e03fc7514a199f2a04140818ef6942312ac55e451d884614ea28cc51d0a32286428b8a10a7d73ed47d6854d1f51146628c851b154d31561838c54a7d30c1c1d18c5598aa0fc2443c221110d312603e8412961f0c1c6244b0b80ae5e32584cb09161e12ac58553b9886e2b62923cf011e5a040c7a84c4d82ca067a468c8d1189a3b92645c0ff020a40aa5f7c31b17dd2fc62128bf0965b491c3588143078e4db41f8451d955e2a7c28e8a1296571c0c38287de95cb2cb45958ae50ba62b9a595c5df16552cb65748b2f0baa2cb2644c705074e0fc262ac6b1057d22d645a8c550bb2314a626c8d11dbe040c7754c49857e1adc0554b8dac6a3bd25c5cc4d1892174c6254b8397062e346458b8b191126e627484e713714e3e27484e715294e2e33f9118a703014404c536d80a2097c04f5351860e0e8415f86b325794d369a28a0309c627fa9a2ca0d153a1394556534187ee4ad257dc4a1156d2bce57a8afb09c62bca453d34f114e4f5a99bd4eb08054cd601b95188c3b187421653258eca3ed2991c77f1f6949be08b9482a393213ca6247ef80561fbc945514d8c2a23d413392972a5e027433a914d0c8d343638b91a50dce191a500c18724dd0fe650583f9140a4c5c50449e98dea168a2b9c5730b450fe65058a0907f227cc82a8d0d0bbe28344fb86fb0de61b5c4ff89e9211a4c8a4f4ca01060e27a42588a0309fa1202500c9f3141206544fa827b23fe0a6c7d286f3057e1da424043f994162454b1e89f7286a172c2e989fd140e06c48f2857307ee0fe4500956f09521bd44f485a3062201c48e49144a64727a425884a91406280427e9658a62f1b542ec86fa8e6f1cdc3cb530788f64c1c920527b886a13243b288470a1a11dc93d47918f220ebc29d449b9202126c04c46d98db250d4a1588f09ae34c048258d711d114c0698090a303863b12980c1c5038e3a62836d06d2cf54b3e01894fea5930f7c20951b38bb64aa2295c6c90d86136a23ed4d504be5c0c48082670a56149c23e4d31806234c281ec443207915e601081690d921b0c2bc91b2990f1b24ad04b5d8baa17345ae4b8b8baa2e1a5c1cb83190e2e142e78b8a990f17742eb8c86a4f349e437d4b838bbe174c2ec8b82921f196448752ab8ca6323224dc0c50935243e3c186a311c2243a5e5d1bd07522f2a954c1711f194a8616f82d103ed4a560e38e08a4f703f490e4ba98cea19c40dc85c49737200cb91426b84d6027a5cacb9b172a0d641a98bda972b2e6c5d4835717292e6e1a6835106922e6a41ec83d11bd49e69c086a290cb1efc19c83bf10ca59aa90bd217245949be1829652a4d30a9c18282eaa4170ec49c751d58bd24e2a5e7c35506862f3a8e9c6d9241650d28ddc3bf23ee50d2784c7af0f662e3a671d1d523a52f6619a834f068e2f6260fcc1f19b246ec6718c2496273ec4589821f1e1117962f2887ca4bb070c6b8c1cb1f1933663be8cd8855f10d46b841db83b60aba91ec23b2b19486e0dc96faa33f5ae4b615173872255ea705c55b1c15454e109961082cf16540b350d1822a4d02835d1b5255131de3728c76958b102c5625069847e568a82ac2ff2cbd411605f941691af111c46b4523888e148a801c42b285d3fe63089443194d3cbe65385ab21a221f2484c02b12113c6639b842c9e27558cb27809c9b17110c6c5405f8052017a718d0b70a79382e26494d89c0b14647d64dfd888601046c2c5491b0937462a584c72181372647a94e101dd36ee023925d27d93676017946a9a1746d49b84d07a47a58e2674c25b04220a0a2cbc0292b5d16462c885968af70fa445484ee82cf059c2de857a98e71d94b698d7089bf4ab402782672e02137a638d2ad00a651ca61ed1770ff61fe48fe886b10ea22441f394f5093e) (q (ReplayFast.packedGroup 6 0x542e185828f07b947de2ec817323dd20f62ef816d23dd1c3e17d83c323ee4c5a351c65b0e1e20f4351480b90160212a83d4050805502ea05809eaa070bccb2e54f389d23dd2a77c0ad2b955366181837107b9041e36f8357020d535e38381b905d552ee33881b90ce952e66068c5906722fcaa59c5770b8a0f8c01154af8c2a19c278ac0310c16087c6f54a3dae1a28f259ad2c5035e5a920bbc03102ed238e3f984c120090fc61f88b3511c63c52a4ac615086a317c96f87fd2309524e9ee9184a907151ca40c47b26f551f611482a4a8e706bc68e4c7f84921922261c4c30fed31f663e8c7f0f763062a38c5670fd1516ea2d82aea46f48dc9f9546d8f3e1f8aa30c6990462383aa2fc3d32661516e90a9482a8ab1a247d254438106200c4479558a87b234c2b145e1838a17821fec7090e0e0ff2a17c0c11f614fee1148e0ea7e308445d753e98c7218fc21648ff8ede23fa9eec4cb0b214efe2a78d76a6ff057c13f944a8c63182c10f8630a6af00acb6d53518eaa1d7c96f534d89761d1c9fd53458056515294ed4e525394d0616f82d103fd15ee326864b0e8615f42bd5311805e1dbcb16864704224c420bbc58702ed4ace305821928b514c629895a49c0706a413a8e0298132eb45ef8347181149eebd88125002e027a916c6150862343290bc86f10da4634448968109d50176015804100ba1754b5a4dc1887637028e9c69f0d223e54a888fb08a5f11bc29784daa3071f4c3cc5181861606bc0fb514d891e100a89dc4d10859434623795d0a183282413e89faa14b156493d456f8db615ba200c43122f5015e02b85bf0801120eab693b12d6911ae2358482a11b15f49ce48399072454a465c4bb26ae1d1c2a39493119540f6305822323053fe630a8d9a9e5f10c4b4a845d04ce53548a64e1d9166158a002c217000a56a2709c02f02021304a7e4df9882e55ca6e3c75d0d9d370611f8e129b631a44b2091949af3026c02782952e02425a6b7c9f3141209fc4fd4d63806e023269fc29f072a459466845018a025a4a693c7cb2989348e18787189a3b0ebcb9a4cd18dbe0d2c1584bf786e2580a5dcc6ed277d2b1e074832685831bb418482c0818b0314a9f4a6f91762112195c36f0655224e39b92010c99197e08d95b68caf10742a1951e8c0b123420e841b0a921814458851f0cae197ca9c8655a8ea0fba302c48d083621ec449865488fb152c86042398c1240f20fec1fd05b60b6416782dd1c5e347423e88c11a463474a4d917f27ea09149768cc30d721b342428433059e0b745fb80d321a256d43638569029a1c6c3ba829b158e08e42fb864888fb337c14ecd2317723474acd8431005e2fdcb4a845d25ae150423e917f0876493c434887514de0a74a7e80fd020a18146934bb983fa4aca537ca6f19a111f65fb8d23082611f45dc4d3189fa11fa68ec1fd0a153226308844511152dee3418f2e95ab176454641fd97ee32d45fb82db1912348c56a95b5059e34c40fe970d0d961ae431085a50d9a121469f86b9059e1c7468e82dd0d9a54b45c19341038e2e1c5ba84a116f534c65fb8cb51912348c56a843308762fdc9ee845f0a824bb486892d72dce45fc1f3886910de21d48c68a6f053a2be42754c89991234ba671c22319c5322656a8d2320d63474691906b21a232243058bf727ba162c0af8d3124ee5cbcbab869504b606fc97282989a63348c83590d11912338e0af858b0c164624698918110e20cfcb624c89843e088c6bc4c55846a233a56acad51a452fde03e8d22978308747044bbd824a44da14ec4b9098212ec6b182a9055a0a725dcc2dd00a64ab46e34b558ba624c25a3c587168d240e0298902967b156c09792a6965b11147fc4ad58182337a537cdf92cf6370251cc4332c150bd617a91d28a331884285c2ab1a5d0afe66184028117131ca91406d94b60ccc5374067ab92053c03682bf06e60d841ba830702860f141e991d92c7a0664045850b00ce1462285c50b0dee12141f0846d281d022e24082bf06e6053c1e78375011628e450b8f9a81170a9c18382bf06c20dcc0a183c500da47640c281990116053c596963d15a92cb638496250092008c92594e9192928e615f8371029e022c51c82bf00da022c0a783d3060e47640c281992c7a0f140a1837306c20dd45968519854e01dc6d8804b009203cc6448518965b019c54c8aa9093e12ac4998aa50046325423894e9227528e613d8a3895e709ec8514a1187c21084286848694071d0496f4905884219342d248ff97e258b244cc905042e087482546f9874e1e6a349c73922f901b6ae482bf06e201b484686f914060a9c34983c51132455a349c0351421139e10c8f5287e30864671406d829e022c15f837114720afc1b98375142e022c03682bf06ea2a1454783f10c5e2cf455943f1940623fc7ea408b8dda0afc183808a80db0afc183806d0dda022e1e9871a80db01b415f837106e60dd4045814f09cd022e03683f1140623fc15f837106ea2cb434990a480db57241f8814f15e6280c47f82bf06e20dcc036808b165a42941128f1e967b12ac54b4af3857e0dcc1ba8a1687e30c1c1f880d289cf2bcc2738b3d1781139e27484e717710fc615f83c50286053c5de837106e60d841ba807100da2d549e08c4d01e6322428c83f096ab0afc1b89617029e280c47f837306ea) (ReplayFast.packedGroup 6 0x26c12f83e307be4ab42e48021002a079c16281a10bfa0c2446d4987964e01c40fe8fa5171e10841f18b6b0b4a2b640f38dcf1f6a261c68980c11c65261e00d8099024a079c6e78327025201f41ef88db07aa487c0ca840f133a265c199898696d7006c04d825f255a0264094807d195a0f7c35886e922723292593cb8f00e23e9400d92ad07be522404c81250852108400a942926e63e4c0188b6b0afa30e41f48f051e823d7c7b488690c222c9a61cc031043a464a5b5c01b0136097c1f183df255a172403e84290842192c14490c680e30054038928f16d501c677a8071171e033e1ef840f124901c65c78fcf07be3f0c61a8925085210840108015087a30e406880711232033c49993c50be648bc416891f125a24c432381710d324222067c925186a10f461c807112320f841ef95711252033c2e58cb5193608b413c91ef1246019c48f4cb58452326e2508c64987324942e58015003601cc48985f70bf217c4498892d126624bc34c856d0daa0c0437d88f71176163c11484b1247530d64928b8f07be1032604c69f0d1a44c2603c1152a312e7601783e710e64afc11080869723005400d9618971f4b5c5b5c481124e11ec7ec4b1788f6384a3a9c7532c451876269861c96232c5c199834b16212bae5758b6b15dd2dfe26792a296db21b4448904296c31e243a04b5f84e250025acc43125b10ace01596e884e30ab405495d084d716641358035082e09c431f92d8853b16647774271806e16641388eef053a09c401a85991cc50a76138857d27fa0a740c880250b3215f442483e91b9e21cc9e98f9e84e318fc138845f056512ae25d84aa96a312eca414b4d8976151c9bd4b49887e5d1a56bc43f15ad2cde10b8f988d271a6c7d242718dde190431f8639053a15040c88015085a539425c87752db20a7401a80250e8652047ec8f9b04e2397a159c26b006a166420b426b832209ac15986930fae0d92572c4bb26f51a4e31c859904d6064431f8a8b1442177c6868a8c88b352ec8f2867084d70acc2a0829d004a16642be845904d61a4c88783e9087e554a135c62108b20aac14e8037004a00442cc857d04d51166159859908b2157c7e4445985660a740c88037004a166432087431fa63bbc2a08fdb097622b442496d900d23e7a159c5990c7e0acc57284591f912b96159829d006e009400885990afa18841558ae504d709ac7e98b371cee3d8a59bcfd327fa040442496ad1ef12b967e9869387d24d947ed426b84d618e434986708957151c45643218fb2348a159c29d0332166431c863f0c8212041908d0d22e21d9c15984591f523b045d58bdd068e301a159c6390b3218fc1908d0d0ece09ac8b8829d0902066401a8037004a19042be83e910e621b495f889105663eac72f8eeb1812152497094c11fa2234497d8fd6856711ec5d58bdd186630b461c8c070d3e15141cb834705650e162a78c2c86430a7424081910c7e2da42d4870708b212ac19083848d271c1c00a86390c7e10b4a7284d12ba10c8601a862105560a74012863f0afa0fa4434886d10ea224423d8e5f29825ad4aac8fd71f723f4419094070cdb134cae844ab890212aa1c2c38516c112ae2558ec1070b30cc2ef8c3486cb28843368a8a853b06441b2838515ca2da438385950dde15f401b80350c7e1a4c22c829d0ffa18e49364ae5870a1a4c1b2876504d616647f38a8515221eb45464853951228842ea8a8a8d27005431c85008cdb177c54645c39a5a2a0214ec62105390d962be86ef0c8218fc31c8599006e00d41b2800f0b2a386c5b687fd0e0e326a1c2c7650b3218e431f8d0c86cb1d943b782a9059e0b641b281fd04de337c67683dd198e336c65c83bb17390d962678e1a84d715f4135803503fa337c65a426b8e5e1c140cc8191006e005400785950b3218e431f86410dde15f4ae8866d06ca10b426b8385222a0ecc13542718d3a09c21c2c7670eca1f3c08e8de515da23449fe8ee486f735bc7ca43658e5e1c1401b801106ca4804a5b879f271a1d9c3b287cf22ba170c08e88d115da2b9479687650ece1cbc3828037002252dc9c6915d11a24ff214ec2ab19ea3334868829c86cb1f2c90282d123990c8600783ff08de501a138c75d0c7219040c881cb169206642ca859902d618fc377857d19be0c841bd8b5f04e23c245a683b10d250c861988b51002a2b9c1c28b5f06ca348c5ac8b8f2cae20fc429832117220e9c349c69329890c8639587ad06422dfc0a38b368d270054336c7050d2610b21c2cb49076a09c41c28b4d07523c243cc866d298a13448eb4f0997221c5c7844cdfa36a337c868c2170fdd2db6384873321a112ae5b68b6109562d92159c7b305de0efc431885f1086242c15986a70f0955162e285c70aea1e5433a45c385be1e3c2e1534bac2a4d2aaa1ce3d01823a3aa39c31128e51dce39786e70f961dcaaa0c16f0c5e1b6c2ee966711ee23c445d88af0b1e1aacb2d553f84fe073416583c2aa6f1cd43bc5535842e3e6aa99c2251f95004e0f4803500f6004c183819a826f135409b5527874a0e8c04e5523815a0e5442554ab85fa0744a558c76aa430dcc8f85181851a4602a8fc4ad18c929be1588a6f2279463e3df827f077d216e061918e8173190442d4065862202e403280d2865703a41d5832a94030dfc5004ac786d62b1aa8ec1872bb1))) (q (ReplayFast.packedGroup 6 0xb862ac8536853f08846ca428f888e1312139c2212921069e37a966e82e736f48ce4097a726025a0b6c0ad126903e6254894281af05b44b2896302e62582065c9e312de27744ea89930c520bc4059c17114dd02b605983bd084e108418780f904e60534287829f018e0a3c05640c7819624da056c3c50662053400f8273029e109c0a380f5061e1c0c00d89d9018e0bac0d391fb12424f1400f842701ea02b44ac89491312035ca7940ad8542007c21380f505c20bcc274893f12b602b44db42f39eea035c48b42e18542251449c894d015b0e6417980ad2a061c048b2429f829a007c00a8421011a109c0a380f50a8223441c940f9877a032c21383e107be03e417082d9074e0e941d0829f078a272c4cd895f0a761bb424e899313860cfc70240f9877a0c3c07c828f8d721c6a07cc28f077a03e44ce807106ee10a4210864d0dba0fc21bbc9750f7a25e207cc28f077a0c3c1ee8071084e10841b183770a1a28443a2852d0f0203e422f865081f3007c21380f9138e266437289508f031c0c00a801b0286544c2fc80728e8b0c3c0388d23198e1ba43a287bd12a2273c4dc8fd30b063f523a2c9c7129e27144dc86291fa914b6210845f0a591b964dd91f912b919463de894f13723f143508f9a8a5b01c41ef8650851f01c400a801b07be14b44ce920f051e052438980730ca3103c65a452d80e2032c3a283c7077a0c3c2968651230514b61de842908420f7c296828b0ce6479c32383bd0a5a0a3c1e7882d04ad14b6372852c8e8b278c3de89ca8dcb0ef436ed3c519b514b621484210c9a0f3c1de830f0196109c00f92c30dba42dc296813f01f62d8c21384210dc914b61e780cb0852108432683bd25861b7485b84270a1a14b2372c50702391b764bf899306aa2c4a296c427003e03e42968b1311a2251a296c52d128e0d144b9452d86b20d0c4a540b38166248a1dec93300e21edc49841ad835a24721c9cc39029a2452065c0cb126a3434038429f8852109c17183a1140507363d587a513c9032e0388021002a07341c98273053e4f141de89910dca46ac68285cb019626ca1dec071072609cc14f86dd0f4a07340108015235634142e589b101972e042f681a101950a7e4de87a51375032e03880cb13a627844c8896d13b60bc40b8865911ce22fc42082b481971df421486710dfa1e94391898d139e25a44eb829f05e205c42b681ab019658944e084630fee20fc45b82b10e92163a065c98d05e20a7c37e894318ee52ac7c8883f0f02032c425439387261e943d389c6872727843d889c8839b02cc03889a90f4a2692059c07101661df44f340b3876a01c44d380b3039a26cc2f989aa839b02cc03889d313c209cc4de86e1136626ac5c085cb0bda25b49e289db05ee09fc0d589910ada05c40e694a927a6208a139c3e125f502ce0389553016624f44d68273072601c43df83e307be279c4dd89cf13b2450c36e89b11382275c5c0870108c6386c2b68969278a263414f817119a220fc42287f711761d142c7439380e21efc37496a313ce26ec4a189d925bd02ce4d6807101660e4c4f380710f7e558c4d889ab0bda14b21c9d55300e102ce03880b32aa509ce1f086eb135e254c23f40b3935a01c43df83e307c2279c4c0895d13b20e4c4e08701016626d44e792090dd225a4b5191d705ee06a4139894313320a8419c9523077926d603887bf13622e044b493c505ee06a44c681711a7d26be1f084ff26e526b67c98070927b01c41da89a701fa01c43df8021002a555424093c5127a26b42f985f9139e06844dd898d12d205c42748f88935b46b4038493d81fa5554240893d13572e44964493d80e21f044d789ab136a2de44ec893d094626b2aabc0c11fa95556213842107c24bec2875553aaa627843e489c8aaa71efc3e089c681270b040498bb8aaa31bc4a41c3e108fd336e010801519b6068a4ecc3e107be2762a00c6f70b494f4e45e867d11cd4dce375847ea6cb0f8c37485a492ab0f8c2cf85a50bea05d24a9c071084e10841f089550a1e1eec4a992fb8dd6121296fc4a31381284621386eb142120b60108015061e20b2936c4290b730e8c2dc522f8c5225da907c421002a0232317c9cf0c5e2782163c01500360f7c0f7cda12de10756bb68894839f075416381ce82db07bc0b6816f131546b63df89b0a32726ec698c6f11a61431e21484210bea191a7c9c7bb12653c2616991ac93b314a424a496b93b217644e645d792d6175c4ef4e1b8b9a17444b44d2d8e0a1cbc96f4cd185de3342686c7a31265337e37485a299b748240cd45d78bae25a2663c4290842481438c86e90c8d32e616786b90e31269e4d389e113be1eec4d24cb5935e26cc3de89b093cf32d43d987bf13cd32d64f187a913c132963d98936934f32944d487b7134d32963e287bf13c9326e18d80dc8963483c49744a587c20f7c49984b1094a244cab889289873008400a801b003e588a61ad20d0c8d2e3e3468e0e96d7006c04d496b8ba617544b54b27836217224cfc92f0cb224da4cec421002a023a4cac985067e26524cbc3331f6925c619a833312e124ee4d3893b0952267a4c3c91f0666248246dc68d1b3901c661a8b270036026c12d80711f4a026409481fd171e261c46d89971c665cbc6cc49978036026c12f83e307be4ab42e4807d195a44e486348db8036) (q (ReplayFast.packedGroup 6 0x17cc5b940c7884202cc063845d0be64b22063d6f10be62492059c0b301f2008400a81a10852108432381cf018e05d482740c781f205c2059c0f9004200540d084290842191c0598331039e07e491a80c70fba032c12a808d027e05b40b8c919123e05c4496416d88521084323816d02eb239c49a416d884e14ec00d8021002a007c83e89372c46035e28d8916819703e40108015034210a42108647039e023c2ae8864816703e40e784290842032c32681750fee02cc2ae871301ae413c0fc87dd02d9032e49a84290842062c059845d05e2191c38985410e0603e40e783e307c20f7c05687d10fba07e40fe8f95058e0bd436786d10e224b2402c836b0b82032c0e9896512ce386c31490ac83a70df44d1898516ba074a1bec723015a1e8417b8397231e217c430890b115e534c3a886590c5227321b5c429002a006c00f83df297652cc33842f5839e10a42138421002a0dac3a042f18be6208a163c0ad0f4225a44c689e3134a0bc436f8723072e0efc4318861108622bc158875102e218849b289ce83f32464498827f124502ce07c801500360f7c067805900ee10342e585f3126a17b40fc8919123e24b4473892f05e21b7c05941f992d2273c4c689d702e21b6c0d58c8483a707e436f82f1015a27344e281ab0fa21f740e980cb1342209c1cb8863231d07e60b88629209d062e07c8021002a068437484210036062c163845d25922dcc039418b81f2008400a81a10842006c2f9807708ba033a07cc93501f207e40c580f906fa24d20c5c18b11cd07e60fc80f90c4224d40e782f504b20df217ac1f901f218840e78421002a094404741f981f2188449a83e303f21ae42d288e683f30bd45b59181035e073c18581f90746005400d89390bee243c03a42f581f224d417a85f511cd0bd62e68935015a1fa417a801b0712050404c45cd926a03e431081cf128a0df6498862d12350bd607c82f52a3a0df43108187039e108400a894289630f8ca0042f588520f8c2ae818f0dee241207cc429084220fc323864d05ea03e4182944081f31084214883f126a02b441686470bea1f8417a90b7109a23e417a8fa9039e3e5449a8429084220fc32385f5105a17345b580ad0fc20ec432682110afa24f425883e10036093c04c92ff121e1a8c3c4920d1e6603e449d91d326fe3e322e6c2a705520aac4268fa885eb2dac49a80ad105a10a4210883f0c8e17d43f083b107be0f8c8a187e9127a1e840e7801b0662026497f86a30f1205044a083890552243c07c8933123e173417a494187c60f841539190907f12c40e78421002a20fc0e784b11282108400a8253022a02324a2c421002a0dae1b58943811a094a4a0c4b1039e09444a0484d909a26524a0c421002a023c432c93f123520b65b581af039e12c418581f90b96460449a80ad0f4210a42108015003620b4323864d218e17dc499807517ee247c432833106c61b64393892090cb005400d807510ca093a416c1af061607e48c08421002a006c416808d10ca03f403a83930bf21292416c253105924fe7d88dab187e3c92258c935015a1e841f183df02d624e42fa818b031e24c4499891b123e0d548f785cb0ba612c249ec7030e0a1f8249cc4290842191c47c81cf015d243e214801b01324bfc62f947291f324d40f980ac8b9b174c4df84a9128103e64ef80f913810e6e1cd85cd13bd239e4968629126117361cd89d70b9e273a1cdc96b0b9a174c4e841cd839a0e6c317c72b0b6316c4a1a45f58bea18ba470c3e307be2c9a46fc2d505ca07fa24ec3e107be030c24e48bf80b2104a450c6df0da6263a432c421002a0524046484b8042005400d801f0d4920fe047882d87e2246a352c4a52c451a8e1f083df261918be214842107c6208c374818b0c9a167a2aec55d12fa48bc4bc455d8c5e18b431589d283e715a438941cf839e24d42ae81f3019e172c05689310f4209bc210844908ba17dc2fc85f1125a24cc49786290d461a9448e88df051a23cc49182fb262d157621083df00fa23b4b7841cf84de246449a81cf059724cc498842107be41542ef88ef12160b2c4258059019e11742ae8412859702b43d083e307be0b2c0d481ab117e24744978937191a194ca69455da0aa23e48f488f711c2177c36982ff015a1e8421084490e26117493c86a50aba194c314892d0bd2267c3ea938d124620fc49041cf815a1e84137842111ce172c498816f019e1124389845d0fba1f442f68923126e20b4497416f8b96246400a801b00b201dc2f985ed125a24bc36d8629039e05bc0b8891b123e21940b592c290cb0dc41b3892312420bdc1c88864839f22840e748e7802a006c1ef81ef2c6e247c48c84210042005400d83df12621174209807316e61ba449681a1236522fe1f183df035206ac48e9143125d212e17f884a909b0d2c19c89829097074c8f99054907f0bdc1c88339231d20b63918397121d208e1f18cde898b0b7426247f78dd225523d3c07d16691e0610a8e108e8b093471346ed87c244ea372c5df1c051b7621c96828ca301f472c4603985211822acc34f179d14de01783e88a630c548e340b5816a2c3a0edc26903b50c8637383208a5b11bc298450f874e5eca056c743015914368aa960889d300bc8cb44c585aa5c721ded5892ae50e9621290028733180c9034377887a2132179c43518e5) (ReplayFast.packedGroup 6 0x1b3c48e86ef02e21b9205cc02101721c1c12a8015015a1f343d0842907c60f8447085eb0cea07f43b180cf123e24b448d834723ed033e12a80ad06da0a244c38f948173095400a80ad0f9a1e8406b81f904fa238413b8937123e194c1c8862e816707e4500827c8043005405687cd04aa1c1c37983e307c20a9c367873505e21c843d083df004223bc4858937073a1e0c955891c804302b438386f307c60f8415386cf0eae095417d87a10df61b5c5be89268037005405687cd0035007e00a80ad0f9a172c00dc175125d005606b8923016602b401080150036007cb1181d300e21d9405980ad0346140c49383e307c201c43b087570172247c067833312420aa436787090e0607bc49440cf815a02cc3ab87610ed2033a0d1c0b3015a109c21089150a121bc417180710ed21d5c3b280b9123e0d24067c1cd1f6207f438989310d323ea205cc0ad01661d5c3b0876907c60f8415386cf05ae2962059c0b30172008400f80150036588c06b89230842023c04680ad0e2624c43e4807125ee068c48f94cd140201cc06741a381ae248c49887c900e202b400a8421011e02341c18259094a1b9c0d14259815a0054210808f011a0e0c13b833304b23ea20d1c0d7124602b41f183e103fa3e5436783330e6a248205cc0d7124602b400a84210166023c046838304de2b64a14884b25861ddc3b986e7123e1e8449b95370ef21c4c498839712421c840d140b381ae02b41f183e1017209bc491884b0e061b9c17180710f961c4c498893703fa0e5c36793510ec61c8439a89210346247c18482bd058e02ca063c0c712590b1e0f381e52de102ce1f080ad10961b9c17180710e060f8c13781fd0f9624dc06b89230d9e1c841cb8021003e005400d962301661e1448891e912320bdc1e141a38666219c7d48fb110be19fcb22418b824e234205cc0d71246035c171807125ee1c4c0c580ad03460e0c05c8f951f5224c412cc6991f620aac9a840b9815a062c0d180d705c601c497b8259058e4d4413b80ad070624844988735065654dc05c89170dce24b41ca870f126509de056892112620db413b891c858f0aa4490425981ae0b8c03892f7015a0ccc163825926a20a9c48f4259815a062c0d183830ef21cbc49882e3015a062c0d1838304b205ac1998021002a006c00f9623126e02cc48f963f299a2804063890d1222244c48c892d104e47a417c85db2a7d068e06b82e300e24bdc05683e307c209f40fe876326a2068c37995370595068e13e83e101ae0b8c03892f7015a0f8c0fe87631f2a4d440c58021002a25c417a86e70fee54dc0d1837d12e50bd613e83e101ae01c497b80ad07c607f43b18f9512e24d4401080150fce34b437781a305ea0df44bc897706d60e54387437d868e24fc4c6862b13150dae4b9832b12ad0bd64c7834712f50bc61cb839113350b8e0e9892a84fb246c13e893085973e5448d833512410b1e05686f3123d062e06b818b02b5095606b892283e71b542e786fa83a7035c49187c912610736010801f002a006cb1180ad084e0f8c1f08d2d0d9e24dc94080b31f59062e0568021002a006c00f96232c4a5544494849f124d035e05691ff03e602b406b89270de2074c48a818b08420054046842907c6008400d801f123e520c27e9623039a0b1c17182d9074237d44908255067a50ac48d42c783e602b406b89270de2062c03883dd059e0c3c69689330f5a24da0f9c0ad01ae249c378818b084200540e9808d0042006c00f837507a60de448d82c72c46520c3b783f119b612920e6c0ad002a008400d801f0399062e1ed826f015a07f40f986f11a5a062a163c3e11a610ac61f0919283e7035c49341d3815a035c1f089270de2140c24341cf861a34720bac3e307be0dac2e040d782ea02b41f18021002a0f8400d801f01ae01c40e787050e5e0e9c0f996231262074c3e186cf0dce24ca0f9c931015a073c8dc8929074e035c397870502ea0f8c1f081d30d9e1b9c0f7c4a11265074e05682cf03fa09bc13d83dd06f2246a0e7c0d7031701c4056893712621eac8b8893281af02b401080150036007c3ed87d90ea502ce05980d682eb02b401080150036007c48c81750a1e24dc498818b039b1f6c3ec86a4831702b403887ab126647742fc892482eb2464214818b06d605d4338418ba4da02b400d87cf291253120bac5f1124905be1108f9481f3161c2c590ac8167144c28b849d125102b60ba80b32c6e23e405680f9126a24c40b780ce82eb02b40c540c7832a12c2056c0f9123224d405687a1016603e40fc8303039e10a42138421002a006c498885504f60e8c48d83712882191c473892d018e3ec436d8921068a1c9c48a83932c6604fc0a4814d124e245c03989130a0e138c17e8ec70e9e38040e094ef120d031e2108015237a0954084808c8167074c49a80ad01f207e41e980f9123202cc49982ff03a624d4450891f02ea172c05687a12cca23c442080c7056205ac498827b123607e40e781ef12421c9c36c86810d3207347d489370faa1c4a0f7c0ad0f4242dc49b82510e46188436c40c783a603e448c893104f6246c48f89350036031c19f8921158e02620e9c0b3031703e448c82cb126905d649a80ad01f2005400d83df03e607ba0b6c211019700bca0e40c7926a247c1ab8914816703e405980c70dd2005400d807700e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1c6d08019263a066c37b952105350f1e260843d0fda079434a95d328f6487c1e381491aa24cf234cd7211cb102ce25e84c10ee610f434c8d5f016656e47ca4699898210f434c87ed91d2223c452886b0fda519a3b9c43d2d0a1dca40fc43d26911dce21e857f0ee65d0c7b54773898210f43b98e5500665c84aee8f828ee710f48c4944510d112f640f87730979207e25e843d2d0a46d42248d0b1cc912f64168f75105a3f5425e882d2852003ca0f82451f123eaca3491bd238912f641684bd008210f47c4881f1f3520b6bc384bc90531044510482788f62a0236ccfd52a22397a25ec6d9097a4fbc7ba87631eed12f69f784bd1faa3f4421c941f0a92131c41192dd1f56410c00380fd0636551a25ec4bd0ec63e2a36cc6d91cbd208e21e8d84903f45dc3fd87f923fa21ac43a889125f256ca40ac7651656516a3fbc6a11db91b6621e86d889fb160c27e4763ad1a223443a843d0ec516ce00a86d70eea16cca1f47f588461e54098853e8fdb153c23d97708fbb134c21647d99d22338c75347d599c63a223e8d07719c642fa1f1c10307c50dae0158acd28ee070c1b547858d121a347d2478384f65d4a3bcc4491a151dce8da8fd48ec7345c92047618492563a1b5c02b087a51dc0d5836a8d4b10d430a83bf0bfe317c35247578bea3932352c395242a1a923a9c61527351d4618d8a608e9f185462f8426885310f42144735886e16c2390c7a915751c4e7d2868d1fd91c3e22493708e035c342d08411150d1bee30f842c8dcb1bfc38083ee8db70a8410646d9ae8639521f9c89123fa010401593c7111e2234435887507d22f841f946d78b9a1b521e1c439048a0f0c63846d598be45f421646ab9e3e3c3c8bb8e468d4f1a7c71046a58ede191a351d5f305091966417972a8c5f152491c461d8d2a154c5294015802a1872316c01527d1019600a80648c57005494e4501802a1402314c01526b906de00a81b6818b005406245ff802a46122fcc01522f117d600a93768b2300542c845eb802a503a2f3c0152e09178600a8d888baf0054adf45d3802a499a2e6c01529c916c600a94c28b5f0054a734589802a4512216c015085905f600a817c80470054011457f8c4235ea2aec4cb099a5744533451b8ede144621e851b0422319491d851108ee15048b1451b975e223c82185411c6d145e12495a28a1f029cae84005900620bc002450984b6221a271c02f087a51ac27192388a07085412e8611274113f623d83e489c71a242a082b11f490e5600a8435230a4f741ca44df8b0e12fe11980ca897b10f4ba144b1911e48c481e44a788f644b2005c8150982002c99f44a58e7e0cb224ec621015d121e01885e0890711ec2a794fc8853454c0cfc8972ad5028e015860b00821d3411197a30afa16242bf931d033e026c0ae825b28764cfc41884bf097a130443c87ed0d5e028ca7a4427802a185421c918526ee0cac9ee85b3271e4e748e494ae8843040c286886911460fa4277857d0e864e3a1f1c61109820c6c1f0cb4f19110f7e383970a87874ab400784df011e109462f43bf8c2a4a5c62f85b306550e8e3c68458873b5064a054293847e17fc83481e704ce0a4a1cdc43d2db644b44748d57159a51dc2b686e1112206ac8fe94a905fa5ada1cbc4c929390df6108837c872b093ca504393894e53d21becca91f490daeb6d912d0dc24ec21abc027042e448a1a4c1c109050cd6b7292d527fd0cae00a8615086a524c9d742fb8a9e11ec90b945885ef1adc26d42f5842e2e3a178c25d0386084c41c42e38c220974165d6270ac50b1e1bf9652857b06c42f591e485631d9421a8e370422166c28882898856423213ec6f5265d09de18d8ff484b30d5c1a98a4484ab29ac504833d14ad06d600a81b50376008a0fcc015076206da0f9c5e723c907be00a91151e321e6a0e9cab10bba2ada0e6d52d23ca2da20d6c4bb25a1068e92e90a902eb072c0e3904c82e30d2c03840d787a61fa2067c0311dc1031e40f968c817306bc33940b39eda3e540818f9a815b3dec7d881031fa901c636f8cd10fea1d42010cef104323b8a00dc2d3060a0e6200ac01500e2035c05689231262006c3e289330dce34b416796208037005403880d7124632944984015802a035c056842907c60f843d087d70f9a095400d85a90ce2008417d80b9054e1bcc0598171126224dc4cf8397019e0efc198817526a21b3c39087350f062484486833511e6246c0f980c682eb0b5c6d78e252ca6079c99c81950bf905c62d483e30b96175c1cd818f0b45033e42f890b10c623cc12a839700420bec00d80ad002a1e8437d86a70dae1e0c32c82b0816702e412a80ad01ae02ca05cc015015a1f3449b8021003616a412a8015015a1f343d08397017209f413b872b1262247c4cf85d30b6102e6010801b0f4202e448f80cf121a23cc5aa9434819f09541cb802105f6006c2d48015015a1f343d08931133e24842e98783286a46ec35588ef068e22f448d85af06da06b205cc255072e008400d85a9002a02b43eb87a1123e0bec1f1833310ce46ec43185cb0736210c37785a302d6595a010c015015a1f5c499401b802a02b43eb801b1265007e37986ce803724c400f801b125e1c1c01080b904aa005405687cd0f420f8c1f08937123e24641cb9435293e23dc1a389871052246c154873506da) (ReplayFast.packedGroup 6 0xfcc097817b270204e482182630a825f04077913907aa0e6418a94a491c3156c3b283db108e1fa491092548cb3238432c88e1014610f4473978b11df56c442148e78ab609bc0fe83db25ee4edc77948e181460edc7784659814610f4a32817b115e3d9c12d95170cb2223a46cc40f0cfe2a2a45ec35305e6028c6fe8eec915f09bc0fe8cfd276e3d52450c56b1551210e13781fd1ed2344c9db475185e61c4a1a9c0a306a60bcc770435385e60dac1a980a300fa392a1a9c2f306d61d4405183ed087a00c41a98cb104de07f422493b7025e05ec9c08139081e098c077913924820e641ea83151c8e156ca5243538146210c72680a31c9232c413781fd276e393c1a98897905a391a1a9c0a304de07f465893b7086a0d4a421c0a3196209bc0fe83b7276e393a3a8c07d06d50d4e0518e4f07da39242468549107e39443bf868910850bf63a882f386d609bc0608897114206acaa7821129e203f40178f8d00fa10f422483ed243e4904bc58dfd081e410cad8854105fa0bcc110907125ca5212179c21101fa146c1798a551f6a0d4c52742fda0fa521c84441ab887a2004402887523fa21b4abf83292d6e493c29b81ab05fa15b437094a89143225c7c6836b00fa03047478cc1005e09bc0fe843d08920fb49db8e912482103c7448a8b0a221a243b28e92912f0dac03e844907da103c44b821d2a9d225e21e83ed10022014401887510da223c9279043093e12b4a138a8313d600eca4480ba90cb3f8c28d8fae90ab090ca84484d994239ea40fc68922491de62aa8edc8c5f0d2c527442984ce0f7c9db436b86d6207c1b58f8106d635ec317802f087a10a442a802f087a4904a3f8e988c5f35ec1b5802f014610a49f786ab2142226431746ab805e5e12214c43d0a221dbc3b28f951f4a08cc1cac55524750dae1b5871306d6028c21e8031072a10a461e8e4a88530dac21483951af62134018843d0d561fec8fe886b11220f9c82192410146391c24f87788d5700c4051843d0d552136051884c872b10a4a64836b01461c3c1ca8eee90c749047a74395a9920aac01880a3087a21341ca8863111e21ac33048638c2a028c22490430a824fbc92988f529c2317ca7c929322ae03bc09483d925fa488c0ad484d8fda3bca387c0a31de11aae92086aa872b49047aa436b887a00bc920870f06d60e544268c652bae0d26aa78803111e20148fe880110ea31941dc86e1087a00bca30834906510e5621e802f0e1e0dac17a9241087a00bc9f982291c1e1a84632923b100221d49d38ec91d964cac24f93b51d850dae4318f8d0e1e0bd42248395045a0dac35080af0a221dbc992436b845a084421e802f28c256441b5857d1d06389c7474395887a00bca3082ab014648ec70785410d4235ec28882b10ede422c6cc839490c71c3c17a843d005e518415580a3274e08a491d8e0f0a821a846bd851105621dbc76e8ed719ba0e52387c8630e1e10f4017885490c70bd438788651f1a10f401794610556112470783b90d424dc42be8c65087a00bc4308863248241e2432c22910ca319421e923b08920fb402393ef01325084206849f1505219e88c93ef0a8a4492432c02f087a51841148d7b07720aac2be8c65087a48ec224886110c64fbc92948638c2a10f491d8541008e379c47a809b18be03bc0fa871507b23402430d3ef08f64cac889470f85ea028c4308f8d0e1e10d4288876f0eca218c35087ed2115218e6ce9591042208b42be917b20ad218617a843d005e08a470783b90d4235ec051857d086a10f491d8541056214443b796a110bf4cac9f7912a90ab4904426c0a311310bd621e802f05e9212e2468549107e3d943bf88439546236455d483f8ace1d9454f9679092a132c283483981463bca416c605087a153c2269675111918be21e862e903f028c77147ed8c420aac3524779887a45dc9b494f48cf7122c33d4773820218723a8c0a31ddd1c4e0518ee08d33028c71c44bd9a9e156c09394e9208a38c20f2c43925e502ce0849362814713c40f280a3277202ca0f2c0b3014654340f284bd1ed6338c7b740b3897a02cc7b644bd8146045c0f28621086e1124057950d251e2ed40079605255a1a64263916b2a1a10dc08b8bb5097a207c3fd888f2d6e23a4b3f80c90d2a30c47f646999f5a338c7c544bd9cb2109e6718e5483cb02cc05181e52c0a109a0f2c0a3016637f40f244279f3a526c7ee41e5a2d6395c0cfd49b1cc902ce059862125b502ce0cf8f7b03ca028c08b93f7033e0aac8b58d1b1ed63de421380b2833f067c051916b097a332473244bd833e079613780a322d6172c08b93f703f611241f68411087a49846838e54833f028c0cf8037251d067e1378449015e028c155811722d610f422483ed283e07940598f831f22067c3c040b3855609bc05991770ff620bc8a98fe51a960daca2d86a10e250796a0f916b0e9e4ac47d78411064e1d42059c4291ccd028e25e80a30166079434c967f00fa5e2c72f4699a0d608f469c95f51fad07962bf84bc8167028c25e81e501650f1e18d8a6283cb09bc0fe843d1f1234e401883b72b7a3f5c9db8fd281673e24a648f9a814712f43b98037087a02cc68a8d190afe08f4aee8f6f03ca394c01595bd1ef2079c05141e58ef21dca059d787097a1dcc01b843d016608f483595dd26c61a640f2844907da)) (q (ReplayFast.packedGroup 6 0xd2402e8449093a01d417a82f3087a0ddc74c8ea3045a553c6328d9d24760ee4400887507290dde08284e5042e3e521a4c57f00ea53c4401888f2086200443a837727fa487417a82f302d616b41a483958dc205ac21e8e990d1a1a7ca13849f2ed50d2647584e30b9d064e0db940a80bb19541798449072a02bc12486990326017432487670dae172c7cd807505e605ac10b83488daf1b5c7d2869b21451b5e66486ab8d42446a02ec04100ea0bcc2be85990a6e21a44398875257e1ffc02e928b15e6204a34cc2f304920bd403a8e57042e36741dc85c10afa563a1cac07505ea10f427297870729139663284e52475195603a94f1100a47f4400887505ea4874017843d050e4b3472f45cf869206aa2e0ce990d423b2a271c07529e220148fe837705e605ac02088eb102609ec0d54395842e395a17ac07505ea03041ca41b5836a17221cac57f05eb01f4271839505ea3e82271c07d0b820e5403a851b05ea05bc27142f585ea01d22e0c07d072a01d42d68f9b2a6a236a2d6c6ab00e90e5603e83948b2735149d944b799ce026a1e5d3b30d764ecc2ff93ef0d7e53e426d4395889202bc25b83cb055601d428887650a360bcc21e85931f2a3e941ca8221247615349f790aa872b166421a917b04220e522c9c0750a221d942c982171b3a1a8442f459380ea14443b5875b05e6164ca4a44b7889202bc25b8fa300ea085c4308c64896f0bcc1e581ed0b320b1415593b2879712dc22480af05560bcc1e585ad1b5a4ecc85745ad80ea14443b2851b05560bcc2d685c10d42085c6ce45c19c564eca2d6c07522624314350822d1b390f2e03a85110eca146c1e58f951f4a1a6c1108d9c896f12dc03a843d0b5a42bc433922a8b5b0f2c7d144b78556112425b80ae897b223c4018bd6896f185417983f398be4eca1e5d529111e200c5eb807485471dbc63f41d1886a5aca05dc2491171028e15186da80eb028c05d807503a2519477641d1817601d4411803b255901d62bf81d10176028c21e8449015e01d402083f3079617d4411978b2c723d621f9c449014602bc21a82ab05e605ac67585ff277a00ac26684cb1e460e6cae8869b06563e921e5c4350c2a0aac17985930b32191c3ad876b29290cae21a875280eb028c15580bb05e61a6403a93ef079501d6179869901760aac0e88449015e01d42c9859903da0b14195407585e60fb405d8549091a1a6401a84490ca605ac21e840d2086208c447888d112200ec000804510d621d444d83e907ce0fbc37093b10b9e12dc06480748797340c9d941d18afe028c05d82f3087a112415580af0c2a07442c985990796010441197871e9e5e2cad88f572606108ca98875f0dad0f2e05d82f30b321a640f682c52765074622482ab07da10340e880a30795074605180bb05e610f40e892410ec600941f993ef1c710fce7248d031b75074667e8cfb03a10f2e7778cc91dc507469d98e468177028c77980bb03a201f422483ed11b21c3a0e8cd7b0177028c77982f303a2474405d80a32f1623a43468ee286d70044ab442ff8c321f7214ec8772afd074605d80a31dde52fc41c40bb8c420aac1f682f301460dac14e83cb07e64fbc03e8047097a07b49b080c90176161477680a31de61e14a9c82f302d610f4446889110ea226c24697110a9212d425b8a2515420fbc02286e105fe16b42c7882503a1169e30894b08b0b159c40a813d252512f61f9807d27de0f2c21a80a307da3d8c7918f590d1a212a1f9c3cb086a0bcc051843d07da392c72791d11c7e1a3412e83f31c92291c2648b3d1c8210b425e877d0c0e38ec33288dd0f010fce05182f31c96474471f825d0d1a0fb414e8513091a1524302845507e6225470e8e5087e7159c746967918e90f2e05183cb2f4e1a621e5c0a30eae028c775436b87da0bcc05184490b960dac1e583f327de16147ae85ab081a2a221f9c0a3087a393c72485ab24aa5304245865487970dac2e583ed05e6028c1e5807d008e16143a88b93156a16ac1f98f690e3e4b4a1f9c513086a0fb41f943cb8146155c727436b814610f41b583cb27de01f47ae87511e4216acb9494c08797028c21e8e4f1c9216ac34294c1297a225401d88b311f6096cba0436b81460dac03e87510ec60f2c7aa4585808e2e4c01a95ed240617042d38201049254f21b5c0a3112e393a19ac69107810bce179836b0e250bce179833505e616142a788e08eaf20b47794585915e0bcc1b580a30b0a391c31088bd0eae39242a488e196da5b9245ec8af05e60dac0518db71c9d22be2c2807d06d60bcc2e580a3087a0fb445786850d3e1a6c78f8f271f4a10d430a87530bfe16c422c84b91e4254ac3be85490a3e484482148afae7a0bca41fc21305051d46342869f1e4d18c603e8e4e8b0b1614051836b1de1161617986912ce6161444792310c610dae179875127c208440138a5f297e0dac7c8883f1bfa22bca328f80915f327c826483f86d61d440138d5b1d723e3a3a8c36b23b61d4225eca47021a12f23a8c75106d63e023a8c2f3087a085c35346599d224fbc83f43f38a92123441f43998afa14da1b5c2f306a7087401693e285fb1a7c9fd42f385fa1d441a982f306d600a445e86590732028c21e83f3248222ba1f9c059014610f422483ed081e23841f988ee8733194c02c826f03fa10f422483ed081e) (q (ReplayFast.packedGroup 6 0xcac87448bd8b0e453a457c0811f2d226e10e82131e35225e44b9047042a414a44bc21b04263e52433c8671e1608848294867843a363a432cfa52132361c84d4861a1e6441c6c390fa90bf10d498848578b0e5b4456b484b9f0208b47c14839adca3b82416c69f17a920ae44c86a6904b2c2c17544bf81fe12fa411c10514a5206e995910e8d271a7c349481387d215f4b504811849e19223fcc21d05491fde081849e81c7038c4474785805a0874a2147619bd24072276c1c70f090d6e18d835a8593063c12486150ec21d9c22c838f070e1e24164416d8afa05b224fc4c108f6153c241849f09d90d6e10a810306b637a442b47dd9e3a41245e0909c8ef303fc3bc46ad8d5a5bb2314c6150ce6515c2bb878f0c52452a3c2c21b1c111df602480a700451de62c380ca8ec71d9ca2f4079849201e21c9c6450b9a47aa0e0c7af166102060e0808104de07f41e14081838218541c98d9b010209bc0fe83ec87270e4c04081c104de07f430a83ec87270e4c2e7c4cf0c2a10d4216439380ba0e4c7b943ed98be4eda1c9c39311a204740e0826728ae379402e8fa9063627e21c9c1c107da0e4c1dfc267252e23d4a70945723ca0cac2eb4393838209bc0fe83be83830e4c8da81c0893f228c0019264893b040c77d41c18382127a1c9c39300ba3e641f6805d0b9e070424e849e8ea710445a9449d893a34bc3a745cf838245ac02e8f0d19ea1a942e74751849a58b2387c0ff1ee507060e08393086a011ca7085ff25264fbc04d84cd02521c3c2f38b930ea6535c3cd94ae8e1f0e4c387805d042e1d4403f8d2f0d491d4602e954f100a21b43a88fc88eaf4ef43524753886a17fc266832b0b2a1674a4a43f5a2f64c4412741c180ba3e6402e8e5d274e017472e839300ba07047e4805d228e4eac3fd8211045a2ebc3b78fa88383010421a805d0c2a188432985cb26223ea4116954f274a1fbc6328801100a0704370887523fa4ec41fa96b6872701747e2839300ba2cdc15246d5802a1b521cac5471e990e4e02e8fc50ea61d5c3b1849f0c2a01747cc8e5d1ee601747c381c3008210e48bb83950ff215f43258393049a14347d447638ea601743b140eb887203ac2ff47638c2a3ba421c80eb08591d5e02e84f11dd11d4e040805d2b763ba2040c05d01023f12389c11527e91b6e08f83cb888612342a196be810301747e48621079601743898fa9020a1b6c0178081100a21b43a8d6e51f0d1b6e36d8bc30e1d1c4e36d870f0486327a387c05d1f311b6e02e8fc50c4201a41e546d782f21b5a025c2e505a6012c05585ae8daf14ac26d86b70b451a66295842c8bb31f34a62459385ea445217bc5cd05ee1dd21e5c3cb0b26099c2ec809b013a003c7788637886654640a0845e8b270f2c2ec8ef10b2618da32ac1c7209d18de1f6843311d9164e01980470ba6578c603859304a1176602e8fca8b9f35cc7a344e5834215dc5c143cb8796139421c824518e11396797849e87970fb41e584390bfe13948da80eb0826456a2bfcae715c61764574451b9456289c2ec8a2c89cb10e42ff805d07da46d4075849d88224f0c134c49d1d76139474b40eb808e4b14949803325ba09a407593ef025215e4011851188e602aa272cd731d0d0f2e24f83cb1dde3b8c6b98ee0879710c42ff83ed16b610c42f383ca89c7120430089fe893f0174774449da4ba42740e39048887b4974532439b859e0b6c0ff8636872b00aca1c83e88727084c7c342f585be479442742f38d224e2a11dc26724f5080e10b8e0e82ab15ac0aa41e79cb2041472f40e39022200c08084c128ce328404282030006038a0d5ce5302023bda0c0c1011ca501d621a8615195230542ff405d80ba060421e81e724b201d202ec181087a079c03a81ab1006553c711818100ea21ac29b857d1006553c108805d086a528441585412f16410a0f3c7fb10ee223c1c996b6835701d40c082f305ea06ac43987ff19aa0ca20d5c18104de06ac07e807505e608ec02e851b055614dc2be851503ce410c2a083cf1b9e206c0ab829703ae351468e41e780ea0604179805d066210f46a6886503ce373a1bbc1bf24e10d2662f8d7885eb01d402e851b1af506060c08d7b00ea030417a8e648303017417a807505e610f428d85110eca06041a48377072a367491d87790d12474476b4395a3a234d21bbc34900ea14443b282f506ee3674342869b1db90dde1a480750a360bd4b7994bd0b5600ec342807505ea146c1a496f30a221d944748895116608847da94892aba3eb21a4c0750a221dac3ad8621055610d417993a90b2a52520c0c05d05ea060472b80750a221d9401782f5087a0d246ce8b8f0fed0d2610b80748303017403a85110eca188415584350a360bd4179844907da06046628f951f4a17fc9de85f5099e13d42088e9b1cda47042a68bee830301d428887650c420aac17a82f3087a085c6ce86a70d423b5c66e93bc80bb01742d6818106910d5e10895f48693555c03a418180ba0d242d682f3047e09bc03a80c1035603f4017816b073611240fe82f507da474464f8411146e0d5c821854106ee37fc88c8221270642f41ed947b0302055ca39815a86ef530434d91211c0e0f6ca3d815702b651cc14b4357887a35347e941ab80ea0bcc0b594f111d606aa1a4c5ad05ea397a02ec05d2f0e3e6c1ab807480bb) (ReplayFast.packedGroup 6 0x17fc2fc84b921223ffc081848285ef07ec75781c514390b3604082f90c420aac01e83c3112e10e42ff84b901d6185417d82cd1d563ab47508e710a8a00c421042cd8c2a020401e82f9087217fc31082ab0786225c17d80eb1f2e070c7d38c5f094a372417b82cd271d0bde17b875f07b20b0c207935a86a742dcb2492bc85f30bec01e8439280e014c17c80eb082e55cc296890085f713c401e413182621e5429e42f98b6e52bc20187390a5d0b362be9344857f1a4c35590a2850349747cf40758c420aac1e1406384ce14cc89a94570766531201ec03d00c63e1a030d6ef1f5100fe950950a807b018c0408fb700ea018c17d8cf319ee03ac72285b724fa096c0298d53057e100c78e8f430916070ca2c847b02be084c438886910e6512c92b91870ffe16342c09355040e107430981c30b2e0a040308007007a00fc17c8391110a0b3217dc61506a6217c031821d05f50ee6a2c909886a701d430a85b7109e52bc1a98d53049e32a42eb42bf8b6e014c35285f5057d0df61ae940686a7018c7d4823305f70a947e24137882e288203ac06301d601d409b8e451e8e0bec78e8213252a391217dcff909da3ea209bc0eb026e018c03a82fb1d2e08a4134882b1d750bee75d858716fe39cc7fc84bf1f5104dea3780631f9101d60318ee900ea03ac03183531d7501d607595fb00c609a403a937d10e64afc9f987dc80eb43cc84e82292d1e4a2a031c081026e3e1409b8ee100c657ec31082ab0bea5ae421a861526220ef42be853710e64afcaa782110c9a01d42de8df4826f018c31082ab0d4a03ac040813705f6390c0318eaf06fa3a549f9869f1006223c2fa95391d590df6075813701020bec72180631ff2219c7fc8ea11d5e173c3bc8e7085fb0eec2a6928685f704dc40d80630c420aac30a82fb0b6e52bc427841a85f7018c07595fb026e2dfc2fa84351cc210fc17d861505fa3a742c393fd01fe4c447ca42fd886a185411483b90afa0fd217dc02d1cda0bf473c413785f6020409b8ee685f7018c31082ab0d4a0bec21f813700c603acafd843d1dde4df4436889115ae161c683837d26890bee09b80630bea3bb209bc0630fda0fb4031808105f610fc0148137077e425411487ef1c1e15f435088d885f70bec03143ed80c657ec1f6441b8c2a317c21a842d0bae485419543ed805210d430a9311043a4a2c402886d10250ef621a96a085f717d4a378fda82eb1b3c2478083882e0ffa031c0eb00c639540318f8900c63b8403180811f0a018cafd802714e203ac0418f8d02ea105c2a783bc82eb41340ba82fb04b6085cac342fb80a644d49dd811f11363fd2041d6b900a6188415585b7295e100c0418793091e483415282110c921d0c17d408380d24132031c0eb07da19ec041806306a6106c7618ec51aa62cec74c441b9d8a16dca57878d1d9615546a98e990b8208a494640638cf61e14031413791b64df2031c8e101d60fb433d80830a6a106c47385410cf6020c1f680eb29aa096c44c928b18ca202492b81370aaa3e942568062826f00b43c694af026e16dc81593012146221c14090bd076a1d9c3f248e7a14208a4a8f80628a6b51bc29a453384ce17fc89a853328ad14d61338d53226a515c29a910e91c351bc33d48bd95521edc555441b907e5352041c67b07da153ca6a825b043a00b40418809230e4d5420d92389137040426090fc907f096c016883e90c70404802483f82be087494592391136202233dceeb10c612ec2a2843f107e0fb4029968d111a222477785b70cf652ba431c54f07da20fc40d80eb005222f402988630386299479085b718c251645ea847b08063e9443792170916227c3db84b290c70fb441f881b01d600a445e88e124fa096cac280291e42084c431945908365de2470cf231eb207ec20b8bd516ca1a842b08f64917b18541338d530cea44d47ac85358a6a37e233dc67b080522be245851e907f153c1f6881b038e57eca6a825b1dc61a7cae2889524ae20fa44dc41b26bd20b63508bd4903703ac71c43ed87da02047dc43ed81d623841f6947d115d0fb631082ab01021854416881b07da519486f481ba8de206a416c02d087e151491c8211193d206e0408e5a8bc34d9c41840eb81d620b444d881b0bc23e1ca6d93e51f91226e2f0807d1f3120b62f08ee89057057c45e481b81023edc2f0c0eb0c420aac47385e11036239c040889b1dc2536c7c6807d27de20b441546a7887e1a9a416c02f105920ae838843f105517862e796b9008e01f42f048e78102206c7c2489b8c420aac03e90471e0e53e444d807d1aea011c2f0d4e1252617849f6489b80fa00bc7f788eb2095206e40d80eba2d603aa40dd3ef11ce00b444d94f911d24fcc114880510da4dd4a6d88ef2d721884155804700fa538494993ed0bc223ac40d48efa65640ca474c8e7113653e4b5c86210556011c03e94e125264fb42f088e911de23ca2f0d2a3099a14b419785e091e701f47cd48ef805a23ae2608101090523a603e8f6c91cf226ca6d88e71ae63bba473c07d1dc5178695184cb086a1854a9d85e11bea191ca6386f7049e0f34b99489b8c420aac023807d01024fbc04d889b04b6238447391a127e6200c44788e911d61a947dc48eba656437a474d3ef2d1a3eea473c07d1f2d23860408ee68f0f1e1c8df87e091b721b4448955891b3)))) (q (q (ReplayFast.packedGroup 6 0x7e01f83bd003e04743af861518be00540b3851906ba55d43228481082e2a045458a210f0628da00fc03f0eaa185462f801502ce0d4c00f82ad91a2068a01fc61518be005485d80150c921854a988c5f077a0e4c01f81870312237c9a0833d023a0ab416d8420855b4924156433d8c2a18840ad850b067900fe20b803f023a0e4c00a95310c2a317c02b82ad177250241fb813f01310fde1c9811d079304940ac42ad8fd21f7c09f90b701f65c3c156926a807f0e4c30a8c5f0c42056c0a983c907b2142c20b8057007d0e4e30a841700ae54c4ae78c5f0346234464e812324d604940a8434b8fca1fa43c7930a810b005428c861518be059c04286f307264f048ae4085802a146430a8c5f0e860ef40b3819d06d60844322915d01f617e437384b9182a020c1fb952d24a6021427642bf90923bba0aac3bd268221748d7966d024a13540aa408586963bbc04288071006463444784ef057e11522e0c41716022c745788b1b23ee2c7a2c6c6450b1a05f2270c345024a0ab407943458c2a317c3af875506ba0d4c270401f824a59b407984d70e660ab400f836a867f0cfc5fa8bd1068a2f8a2dfc7c30f92309a2d9c3af2e35165e39381708b1b14442ff458198fa160464187c5183916063df87bd0f6e306a256cbdf17ba12b4561433f96422c1c19f8b008aff2c4457e8b0306722bfa2acca1d22e6287a29eca6d157a0ce453d43b3876607ba29acfa5042a3ed2299c02f294d134e269976e80ab01542b5452f951e2a343d18a908a371c246d944ed9f523e547da95771e5912fe9ca93b2893b2a2c3d98a90887b29e453d87ab14fd10861698165017206820e9c51b03a6177c2ed8ab2883723d4077434b90c23d1a036ca4d00da0ce41a58a4a87f31fa43c4939e87eb491c645900d020242f21dfc3bf1f510fb6175841700ad02e646f80b903fd0f0e1e497ab074e515a038c9f713f228344fd8b110e4e01c21d7c3b3075e19d2177c2ef1f690cf662f950b07b249ac05cd14b01710bbe177833d1ead0bbe08280ff20610ad650489f7140a27ec37182ef056a211442088bb11e244f450385bf2492282c3e283f8877f2edc24e8f42877b2f0c00a43959e860e547a243a186ba03d21c8c6cf0922020a19ec1031e090cee2bf833b0bbe1cb219dcb2f0bb62ca217dc47b1f5503ae00a823f01d509a61348ba30ab22f6c19d8be885f34ff47af8f5705663942140c1e3280a162213bc28104ee4ff47a742818a9a15149fe8f5684ef154c7f04269876a2f645d141a3882e27f2075c26528ae0e9c14b403f8d5200f6a0283fe802b00540408fb7007a10e430a940705f217d4265803f0b6e52bc4279411083500fe01e82f90872501c26686152daa00fc126811b0ede22e4075832f01d60b441d08137a3b20e3a075c38d07160c0c8ec403f802a3e1c01e8439280e185417c96d5094a00547d480eb007e09a40fd813704362d040d18337067a0d145a18b3f2caa2d2a0d1c11715b904de01e8439280e185417c96d5094a00547d480eb007e09a40fd81370d721b2c6f08d590b46161c18d8b56826f00f421c94070c2a0be4b6a84a5002a3ea4075803f04d207ec09b803d05f21854b6a801501d600fc13481fb082e014c02b95c72ae62b7c0b48c950112008a09bc4172d7210e430a95c716a637d41a28b6e807f09bc0fe82fa802b00f431082ab002a1d3c01f4075899e10b201fc081007e3e1401e80150c2a1d4401f80eb0102396c01e8075034610fc13b81c71a0e00f421c85ff002a173c25280eb03f600fc0408f95026e3ffa13bc03d087217fc00a85cf094a03ac040803f00ea07ec85a9017212a0c6c0e18752834700f421c85ff002a173c25280eb03f600fc2fa80811f5a40540d1813786361d4a01fc03d002a17d431082ab08721854a0384cb026e00fc62f8591065504de01e941f026e03ac72a81371f1a00f421c94070c2a0054b6a84a501d6188415582fb03f617d47c0925d04ee10fc31082ab05f63e0434f80532c72225492b809b19d2559213bcfad04ee287209bc0eb007a005409b862105560bec72b8d731cc504de01e80150cbe00f400a80eb0c420aac17d81fb0502071c09b4281850200f430a80152daa03ac31082ab05f607ec2fa83bd25c63e5410d8390877b0a0401e8615002a5b54075862105560bec0fd85f504220e440e1813687233e547d29007215210fc2a6815f06361134447882f2e2a081a140c03d002a0cac654857d04220a040e39344850332a4108832b0afa188415582fb05024d1217dc439280e17d430a8245298e317c6548df50b7a305217bc76d0c9d005600a808105f23e12166c73f2579005601e941f002900fe30a85b71829005601e84390bfe0b342fc84a509a2005404082f90c420aac1e180eb0c2a00fc7558e9519963a84738831b02060bdc906938f0b661d7c75a855307761a845fc8be7029a2c3217bc2f71d2900fe01e84390bfe0b342fc84a501020be431082ab0786225c07586151f4e0bec0e1839120264d146b9831b0afa435c8bd938f0b661d7c86e83bb0d4228ac01f8be687230bec0e18081007a0be431082ab07860b347d384390bfe134400a80eb0c2a0e4462f920d271e16cc3af9489001e00ec04680fd0b2e1fec8fe88a5112236047e1439183f620a217dc081007a0be431082ab07860b347d380290872) (q (ReplayFast.packedGroup 6 0x108c00a801d0492059c30a8c5f0c92167402a82a7056e063c0c2819901d60d841b985b9280a008c08380bf014e1be469186c5034e15ac50b8fd901d2048c0e48fc9072a085c05b41c98d4215346f68a2b0396443a091d0a10a9a426205fcc5f0b7250141e886f90d8a020c05f8496820f185462f94bb0e82143c17540eb802a0074124864900aa06640c282b7054e15f430a8c5f0872108c0758107014f1e243c795d1280a008c05384711049041e30a801d002a092421184390c9215f402a82b701d64784472838b01fa15ac2be819724a61602075cc5f297619d407596370fc103ae15388e5158203ac07e8a1307163f3c1d482eb02463dd473f82b3207103b60cb80bd94263dfa02ac615017a146402a934101720c4c18884170902170a075c7e101d9015600a801d0492004421c85190c9216742be8615066203ac1e283cd07a61c6402a91e1071a03f40a6819701d209dc9fe839480ab317ca5d82eb020e051c0a78054820f105c08341a3956e2aec3d18ab8820f50141ff848124a6471c2568b65188e2eb46218c41188a1e9441e40eb882e007400a8249071e042c1c386490b3a0cc431080eb22921f8438e82ed151e2a445398a4f0dbe5732075c01d002a10e407540ed9582065a075c249071e573c124838f01fa19242be80ec817b005400e82490c92185462f826f03fa041c0f180eb0502425ca0280bd0131060e1e78387075a1cec0c140c584ca0984a0280c507fd066e3e187b1157d060e1e786ac820f00746e7801481db494c8d28581032d03a645e8aac816f290c50d85df1481007600a91b50039007e5d28b9706662e7a00ec0b7003a007c09f8900803f060c00e861518be005400f859d077a059c3108519023a0d74316810701d22ee40c7819b01da09c426987410f1214f40e981a30a6a07243db87c514f9072653c8a6b06722ae20d1c1a30559066e00f80e9002a014c2f5419785f23f3a074c107003e00540b3861518be14642ce801d023a0d74316818304d203a44804107802a059c00f859d0c2a317c1de8519003a04741ae862d0306062c9988fad2b9e3ea420b85491509035618980b8810b29e43908ab8803b185462f8015003e16741de81830a3200748f882b5010a18fc135862d0b9a066cae8801908de020a042c0150306007c2ce801d23e218541de8519056a004462f8167010a035412c8a5b06b228c206ac9f713ea0d545064085a3e23ea47ca808511a20afc06a83a10d3e049c0a38a57157228ac7d68aa903921514083401180225c7a042c9f5141209ec4f9401d802a146430a8c5f003e007431f862d0b9a5744038c46f1bf1007600f8071002a063c5dc83bd0a32060c30a8c5f010a0cf400e88d0810b5b4c00a818b010a1f843c48b5e80e30ef400a85190306185462f801f0b3a059c03881970c7e18b41be84a4832f065c7d48f95064a0afc34f903a80e300541de85190306185462f801f0b3a059c5768f9500e218fc1be88d1064b43044fa407195da00540b586150c425b4c0c587a100e22d845af40859f523e546b783f50d3e021215ad341061602e20cbcb95069627ec1a389f683173ea47ca8fb5064a1a84904808594f2290413c8a2a80e32bb4038401d8c2a317c2ce816706ba0494b36862d024603d485b818b002200740cb8bb9031e47c456087e11f4a021429a8add15ee09fc577419783360c4c1858ac10fc2021429a8aeb1f69060e30a8c5f002a007c2ce857d02ce18841088183032e190c0aa837d280e4c9c30a8c5f08e602ac16a8dc880e301c47d48f9507ea1a7c53c8a6b14ae165c55c4155855633d43f78ccc803f007c05bc04d0a3642ec00a401f816e007a01fc43d02aa1f143d98abe803f00fc1de9341056a217400f434f901e3ea20aacab70f5e2aea00fc03f0c2a0ef428c934101720c1400f91a9235e05544688a0913f6282c4fb89f90f8a265a0aac03f0c2a0ef428c934101720c4415a801f02a90d2e51a927514890cf64fd8a0d069e27d215ac0150c2a00fc1de8519268202e41828313003e46bc0b58621064a01b485b8ac1171a014c04c832701d20ad2192cfa91f2a3ed43508ab9156e1eec53c42ad81fa3f9c7e785dd05f1074e2ac8a2e834728d43dd8a44810b2e347da403f803e0ef401f80850292050c0a7830d07860d7a042c03f010a04f4480418b86a61cec19294bb22cd021601f83bd003e2de40e982bf1ade27ec5049661141500fe1de801f002a00fc0c580fd023a04fc0d191ff281245a404241a38c92068ca6c83030785068ea048098831700fc00f91ab03a60afc0d1403f807e02deace811c807f007c0a8815b0ad6062c0d1401f802a007c30a803518be12fa00fc01f077a185401f91b706224d0416d80b8807f007c01f8143120100fe00a801f0c2a317c0b3803f023a052c09e8519016e1d7ca66835d033a1914aba40b7aa621fa43f28bb90f1e1e241b59212807f00fc30a8755002a0d4c0b384e1055900fe310801f0c2a317ca9893310a1602dc01f8417002e492c1ff40b78fd202dc1a58531161500fe0a280f50559007e30a8c5f002a42ec01f8615077a007c1c9833d023a573c1e443938f9e0f64a5d81fe867b007c01f861502b61f343eb94bb06790d165458ad5150d0cf61de81ff059e4d0430a8c5f11be49a43aa87a1002a059c1a9834511a2014c2c68aed0b81) (ReplayFast.packedGroup 6 0x2040c191e102ea0844124923511ea4924a04809b04b601b40b34183802a015400e806102d618843298183061e348c36886b501da09248d78f092f5617145438829149206a4a688a8883070054472817182d618845478a4f152229cc39187a902e105d647280eb033a1acc9a0879a82e7041421f880a82cf42d47d48f291f2a561c7504131989e302c09887a918a105568f081548263434c86e8eb505664392095d0cd1d5e435c15990de80ab007404080610822015405d40c5870e09a402640bb951e2a3454587b721a643a434f8fa480ab005430a80550872092c3264055802a167469188e5003a10442be808100aa0924041ca8f14e618bc0264055802a167469188e5003a15f4040861508b2478402a4061802a185462f81730105015602a80608107005411f801d0c2a192422c82f50f361b14aad8435082215ac8d28b7d24a612546168c43094230ea030c387009901564728d2304d101367d48f2921623eb401796e8803b0054310801d009a142c2db94af0e5e18544278c5f0b32059c02a84c50f1a06942fe93c50dce50248a686ce80ab18542db884f295e317c2cc927d02ce53142ec8d270f9e18941fc81eb034a1244a83404d803a185400a85992b76188428b8647086a01341558cf500c23762026c01d0c2a00542cc8647086a108c2db94af0a2e42dc834884f18be56ec02684c50f1a06942fe93c5246a0daca048403234603ec03688d1023a0dea026c01d0c2a00542cc95a30b6e52bc4278c5f02ce01343c485b700a6076c201924b02fa17f438a871105d61244367404d8b6e213c3cd86c50d6616dc02984032a96492c16a817d1b71007600a80550bce005402a804d0a36007421a861502ce37d4aba84cd099657443234055803a17d400e8435002a185402a80bb06564ea404180c5059e0b641ee40c5802a007430a80c5086a059c6fa80550c2a007421a864681070074062812b05b204c43b58082826304ac168801d00aa0cac38f801505b2185405d8b7f0c4204c4359832d082e0552098c0c5010504ae00a80550256092c00e843527520cac30a80bb16fe188409882cf05b60aac67a8cb903fe191c7d48de10e1e4a8c27c833a8263005402a801d086a4ea409888df2546132c24b8df88263005402a801d16fe185405d91bd018a0cac31080830ed6105c098871f02ab29845398a8f22e62a32098c6b705aa0ae424b940907fd020e00a801d02ce020a095c01d020f18549ed40838ffa4a8a02ac055002a16742be801d02ce1884062810701061ff2083d2a30039031630a8c5e810746d40fe8ced02a9015600a859d003a10d40b386152826105c1fe87fd2ae900f653b8aab0f8a2aa200ec015239e005400e82490c2a00f4325812b002a059c00e8249007a031428c80550106041c30a8c5f0c921db46e341078492123c58581ff020d04ae01e8015003a092415b94e305ae146402a81670c921db43ae8174807b015401e8519002a105c1fe8161280d00f604180550c2a18fc28c8c5f026216e40c1812b0079060e1e6801c8263185462f85190c7e108c0418055026204ac01e83af0f2a14fa095c61518be0054294848f025619d4ae883a909a504c600e863f002a092415b838f070e108c2ce808300aa059c30a87630216052c0a091a5082e0c5c24081310a7e0ffc8eb801708e904c62948c950ce20fec2c44083802a007412486150106192c04180550a3200540b3813082c3134433641318b3a185436a412b89260fb2076c8e523520672041c015003a03b428c80552506108c12481670c921db43ae86cf091e2c2c29c813102560bac15b94e3010503b600a801d0a320154941842301da1e543c995d1091e2c2c29c812b05d60f3400e801500aa1464076879525061e4cae8848f1616108c29c812b05d60adca82863f04921d62091c7bd0b7d03b62119462818b015400a81670c2a09bc0fe80ed002a015413781fd0c2a317c00e824902ce031432485150eda1d74367848f0fea00f620b803c818b007431f826f03fa00541248417018a515c14a818f030503161e7861518be092414d923d032205fc06240eda752167436a4063805600bc71c4055803a146402a96b9079a372202ac015003a092402a87250ad6018a074d1dd007d018e02a8015003a092430a864b003a005403180372d55018e00a801d0492015407480630e4a15f407640e9802a007412481670c2a501cb5c84d709b214641ae95d105ed018e00a801d0492015430a80630c9501c6466816119a61f1c55f406380c6005400e824900aa1854074875d04d60e6c62f95d100e2501a074c417151e2a143e08a7280c7005402a801d04921c94031955a80ab005400e82490c2a01543ae863f0ece03a41ba86f9033a52ec33a830b051a07fa074c01d00aa1d9c30a80e90b665312074c055003a1d9c2b580e8820f108c9e084fb08e903ae4729229033903a600e80550c2a005421c80e90a321d9c31f8423049203ac90280b7033a0e041b4925319a63e9405e8ae1164a09ec57a40eb803a015430a8015087203a4a5d87670c7e09241988079056e47748db815b01fa494c6698197155228ec55591f714a103a630a80550cea52ec62f801d0c7e1d743b6801502ce09bc28a826503fa50141c882ea817f049407a40b7a682237c0ff914b035e19e2053c1230a8e154c84d40558872))) (q (ReplayFast.packedGroup 6 0x2ec320815505be47940c28bb3168a17545d841558c822ee442e801e8257055400a823f0c42020400e8013002200f43af876702561f3c1eb817128ae0a34b6b4171807a04ac3108081003a004c00880618f9e0182095c015047e1884040801d0026004401e87550ece1d9430a835318be379c1339297053606c40f1940b0c5220d40c6811d15da3e9a05dd0cd21be3cec86b80b7897600bc2a28105115900f600a91b5003a18840408013002202dc2fa80bb002a00f40b881910ede06141908615034a10440c390cd212a1a840b94083839a0b4c04140b783164fbc00a8621010200740098011031604ac05b418b802a1884040801d0026069400e86210102004c00880bb002a02de01e81710642185420880b7030f0ad4a9641718c2a08fc0a8c267069104ae30a85950b3a18fc36a408382ca4f6201ec03d27de020a083cf971dce0664acb8c648107041c0958621010200740098083002102de8668eaf21d2425479d80b70d42115401395aa8107104453980d523ba2a3454583450105041e01e861518be005411f8621010200740098267252e0a6c0d8954503c60e7201ec015236a04ac00a818b086a4ea43108081003a004c008876f02a2041c1088171030600f42a08194807b08440b8818723ba00f403881a923c2069caaf41078256041c0c54195833a069c1dd8a7883170544040801d0c42004c008856b23ba3f0c929803c82a304ac00a861502c205420c4c3b10139058621c8c2a82a3054409586210102007400980150c2a058462f93b3082254b486690df21d2425479d86a1087e085c71041618c42020400e80132ca200420a8d48d002904ae3108081003a004c00880150c2a16542ce863f0daa04aa00fc185003e060a024c0492ba104ae00e86210102004c00880bb8c7e18542ff859308b1020e3e290e880270aac6df4011803a185400980110f1a1164a98930280ab3ca480581012161004600893ef0025004630a80110c8e0054008955b0175004600a812b02a210d400e8415002246ac04080832a5a1924124805482a308fc324412b8256005400e80610e0a00440418435082a46ac0408dc905a60f340e680548257190c64f40bb802a007400880810b3a104469180ba8107185415a823f051a075c9e486488023004c998801327de007420a80150c2a004436e80130bea007404086470c92108c108823f0492015404181bf2682237c0c380b90312108418988b50b8a1b2436192bd018a19bc47d803b00da3a848118f28818b04bc6e240838102007400a85f50c9208fc12480552a5a2394a04948880ab43a485a909521ae069c3a58c58802300542ce85950026007430a8c5f0daa116417a81610c861e4c02a812f0022063ca44801724260cbc98f82690315004630a80150b2a004c2ce86d50872190c02a8c5f003a11643c9816105ea17d4040812f002202646e48017060e0adc909811d02a100460089213065e4c7c134818502ce3e545d982751689015600e9297057a0a6a009c01d081a0054009861518be00d46dd4013802a004c124823f0496084402a801d010218540419341030e0ad405c8183062603143f0408380aa020c30a85b918be0f6420d40838026020c095417f9e760a9486b412b8102007400a823f01ab10445438a7314422a2c2ed827f2129031685b806c8107004c32185ff002a015449e801d0c2a11643c495d10822004c0ca857d0492092c04084cb0105004e00a80550c92185462f801d05ea01843c495d1018a004c024c03503d205fc3be973a802700742068015018a185462f8649003a0bd401a807700260122062c3bd003a015432494c700c210e42be861519520204208812b01aa03143e982b5030a500c5d940c581aa020400e80550c9215f4654801502561044a638061087203140c783650c9215f45dc80c5803a020485b80c481ab020400e83bd00aa19242be8ca90c2a04ac208806101aa1f4c15a836481ab007402a86490c2a005417a82c900aa0354040801d0c9215f4654812b082201840e68b69037619bc04d40d5877a192400e861505ea035402a8081003a19242be8ca90256104403086490c2a00740e4867303e606ec04d41c98cde214a0d4d08f0a9a424a0d3c69d0d42433202ac055002a069630a83f2833b423c18f8f1a8333085c7734197805e294a0c2c175030906467a08fa5042e05c20c2cf95042e3ca2033c03505ca0b4c0ec95d500ce4cf20bac21504423c6a030c61508b1015630a8055086a0554030864682e7433479d975121bd05c68698f4121d243943538fa482ab46d400a4061802a007402a8061010216742ca857d086a17fc3fe8cf1199643446cf4055803a105402a41319e72153479a40b7a19a154c86b405582ea005430a80550dba018400e8081026202dc1d386f90d86192410882492a163c245c5819121d102de0988175002a185402a86dd003a018404081710c2a02dc1858303033902dea9380b708361c1ca658dca826305d43108155002a05d430a80550dba00740308081026205c610882490a5e05ca098c081003a018402a813102ea18540c28171002906160c28a8f151a14bc5398a372a8220a20c8cf3b21ae437c6c390b4830b0c1405b4183a16a3ea47948fad0d4e3e520b9d0d321ba3d0487490e51f6a1a4c0b94175803a105447280150c2a015436e801d00c2) (q (ReplayFast.packedGroup 6 0x3ea421a84470c220884aa788010fe6348425c9001085a45d430c92bd075253520e9c02f088e467cace94d504b6075c8e8921f044200bc21a88871fe2074c6c884b9233210b431e84e883af221c810401d886a1e84008941f031e1dbc08c8f1d003a145c0eb904883d711f4b3d84b910ea13a20ebc21d088e074c25c8ddc83a708743089273111501260c1801303a601240eb8f990d063f2403e91d11f8a3ea422384bb03d613c4a0b8d6d19ae228a0f5cf351c8a3c340af821b03d5075e0c180491f52074c00987a103ae088443241d79f5200bc0eb807f088e01f48e88e351b0e432475b90650082203c04388091002461c43a91ec83d7184499f93cf0cb60a72024c0130d0607f40c1941f009233e478e8f4704864a4442a404983fa060c009804903b6426466b929a83b7090c42a921f04be098c0ed8ddb01dd076e42a826304be096c121921f23a212ec223868f1b0603ba024c6831bc601220e9c1d300261a0c0fe818303b63f247cc8447233e4744a6a921f04b608441228f4308963c320edc183005e01fc7d4959d1c6a53541df80871b0e096c3b0880083af1a0c8af90f283a7004c34181fd0306507c0e98f1d039a3d1a0e9c18300265ae40fe8011009207340e98e97081220820e9d09919ae21a41dc41cda33e090c90f40498d06111c3d08011003a43cc42a80490976096c3478f8c8307004c3d080110d12060c3ce97952402593c074812d226a53b42078c5718b21eec60641c980a61a242a684470efe22544468523116622242d485630806107445741c1911a2d220ddc61104ba0014a1e41b1ab9e53544808b31028e30941a68351066e2f1c649836d180506ae3d089011042546c0a3840905a61c7c56041838306004a0d4c40f18b5069e3d08011079e215402491d12c9e1c0cb5c841102e503ae4498bc681d31e74b27812d0cb902de55d97952c9e0a5a009c195002600442a680e901d602dc0d3956522d60844733816b0d4209bc3d081c325122a2c51583b517024a843ce803e834f10fc350854d246e3bca075c6a1087e15340758f910d4210fc2a691b51e620eec8da8f31089a017444a8f3f24ae014c10a9415050903ae25e845081d3507c00986a1087e153400880e91de61dbc228888f10064fc4aa740e9802602de2a686a10f422282009c01100263f32024c85504c6097c91e80ee8027004402480b71f460044a4d8ef300fa10fc2a680111cce00bc21a87a1089a48ec44788910422522c43591fd175e224c8e885370ed615f407596fd002600fa05bc011016e3e8c07480310a9a06a421c84f127ea091407e8fd7006210fc25d857b1f663df4303831b04363552074c07d087e15340748ec9020a3a9a05bc011034e429c7ca9051016e46d479340b78e9602da0d3c1a7036206ac31841b188722b647c841ab805606a67aa8f310e962d420d3c07d087e15340748ec91d4e5bcc6c340e980ba113491d888f10064b84807959d044242e2024c0110092063c0088fa28093153400880e90092507c793843f043a48ea024c7a10022090c1e788552c9e0a6c3d0803f17020122074c1fd002203a4a0f8f27005e29c485340e9a83e1e840088243079e215414d964f034e172c56b888f10d603a431894591ea903a63d085370afa03a432441a78486069c83b8f8d0b5a487c8cf9060834f48f48e8919f223216b487341a5979a5e545e4418d8c2206348a9419da7e620248c3915283373204bca8c188333217c23b8bf0832b00447e641918d36207a0c7c7a10ede366c08c8243079e5bb439b93c51581063646e86648317154c41141838d1237c2082c2331b0d020601581050e9612aa00ec01d0102060c84e41878c2e17220c1c68b220905fe995912a82e7303462b87af18b505c61108f5c82ab3f5c0808f7c820f2cbc0e08b1481031a0c34e909e803b1a843498689215d0056166842c802702640a381708023007431080810026004400a82930c2a317c0aa95bb020d00f601e8fb882e305c40cd8ab70f5a2aea0b8caaf15561eac5544167843a212a0b0c07f035505563a78756825701f4b52401b8612006a076d1a501d90356384827c8177011c9b040b9a45a004202ac2db00a9020e59592fc80c30f6ca38405585ca2cca026c54f260d012624e8a72807b3044773401f80aa041402640118102007401e8621002600443b2801f06421f6c2068049068a2a14866854f21ad0126040801d007a1884009801100c2007e00a86210102007400981a50092185409593410c42020400e8013007a02e418280110ece005400f8161030a1d541a984110106351c12d935b02cd020e00e80490c2a04ac3108081002600f40088767002a007c0b0818501061d943a18183017610441a24083a682237c3e583132492452c0d786768093007c0418049002a00f430a86210102007400980110ece058409581850ebe1d940bf8047006a4dbc2724083803e1884040801d0026004401e8767002a18543e58049006a19c42bb8bb9034101360818ef88093020400e801f0256035200fc015236a185400e803d0746188404080130022190400a812b0eaa1d9c026818f1bce317c42e80490822007a026c01d081a020400e8621002600443a1803d0eca005430a83a30afa1d9c02680bb04d619040418081003a188400980110e8600f43b28615074604ac2be8767009a) (ReplayFast.packedGroup 6 0x69e6f98df721a6004488691070d0e121c8378035008e2e4c6d081d924a202620ccc765086a166c14480ca80d7066403541838002229a06bc1190ace1da41e980d70fca0b040c141a38b165c5ca23419b888638b20ccc7e9074e1f7a0cbcd8d1201064602e8fbe831f0174773418da842126a0c5c5491881056e2b3811907a6035caa6961d02b5060e9c6838881af159c3b480d682e30f4c0ef415580ba3ce411b905c81d7094c52040e9828e00fa054c05501dd02860aa8ef28093088464d401d80a61dfc21f854d111a0724291888904b616a489a95250805004e0098fc7002601242788eed003a012400887a122ea50b4bd880a901d602140098fad1f3a08b47ef802f2c1d021621a9358809300740098011009202140508fad0d420eec7ef8fad03aa55b2050c0131f3a0044009801d0092028434480851f5a1884155807d29363bfc18d80e902e24744788905f216505c679c8fad1dfe0c6c7ac84110b56314c5f98201179503a63d0919f29aa24041ea964f064e300c5f38bf30f6a1ea43d78bf918022ffc5c085010c7a0a6a050d0ab29363d72042d41f031e1dbc06c8f5d1e421a240508e490f4203a47ae868900ba068c0428f39079a2084204871e814300ac17896db1e2215f41514049802600440248fad005e0644050412ba00a037607f82210636221c043825b1012200432e918722aa047c06e40a1a06e221c12d805d29aa438a024c01d0026004408c80a10d420124017805d0d4204643b7818f0f42438cad4880510da05c476780e902564a4c0d1808503560b4c0a18b6329b905c63b781992b65028600e8011031e004c85581190d120126220802f0ede0664896401d80263f1c0508013003a13c4776401d8022004c050801d1f5a01249e891130d12063205bc419115901262a9802f00921a24220818a809313c4008959d02e2126491d401d8022004c0508183003a02dc850401d805e20b400e8441009218d20c1c10b024a1e841e796ea8143004c7e38013002202840c18fd11fbe3eb412e835b1eed060e00880130142060c7d68fdf0d12065c8508f4f205246d4122942920e2003c18d821b28d24b9a0cbc011002602847d681831fbe1a242a9874b00223eb47ef84410c22065c8da8f8b0436066c80281030982069618d8d54833746d49fa8245177e2f140a691c1174e0a6c5d095d906662e620cbc4411dfe13046d241839f5a060c0c8c689088206361108e20830701fc88990370aa61d2c0b896f68143004c008941f01423d3c77f80d91eba154c26086891b4902860098011014202de01786a1042e56a4404880324ae22cc44780b70882184412e86a32c3d02de152911281430074220804900261e840088611014200bc0c88243079e060c05b8611088206320c8d0a1209a401410e910a831b1e843da8197031a06442b58bbe8307060c0c68ba70323090c43190a0831b08747fa8d5d20e1060e0178f8b043a2e9c04382431002238c85040a1803a110402486210556004c05090a11aba4012050c07d034d007602486210556004c00890ab222601f442a81a70039012600980110d120644855911323a201f442a801d8aa641fc41f8ece802702840248013003a1a2c0c1877f0f420044bd89175015250b40c680eb821a49fc3b781d1299e121437a86eb24be0d8c56040a18026007434581830efe1e8400880eb031a507c77d84c7014103ae009801d0d16060c3bf87a1002203ac0c6cfa9077609bc12e81a52c9e06a2075c1830092004c00e84350d16111c3bf87a10022097410b80a1031a03ac26382491fe1029e12e818c809300740c181bb1f520eec02480130d161dfc3d08011014e13c41ca856b033506ee024801d0306004ca0f8f43036312ec05041a9984a3c24137825d2f4a2f32053c1f301431a2c22382e28093004c00e868b0375007600e81831f3100760508435003a07f40c180130efe00440c79359009208cc0c180110142063c7d487a100261dfc00e807d03fa10d49ac804903a6474411081d7053e39cc80881a9240207aa024c7a100a6467ca6a946907aa593c02440a183063e64053801d0306004c3bf87a1002201f405081b11f52074c8e88fa90c22076c2788f351e8659f43a5880f2185076e7d481db03ba07ce65184c7203907763088447101a107c8c3918d1ada4074859906483b703f49fa83be83a7104462d938d2f2a4804a5c41b1888e507c42a8f4304b6184425d82ca8143004c0c180a7005e06c47d4807f00fa111c8af82211d6e43240208b7b21e64744832829f203a04940e984b9101e021c9cb88090142461c0ee41d3824a4a9434741b18026060c0fe80a700fa00743bf87a1002221540ed964f0822316a053c01d0306004c3bf80530362029c84c84bb0c22235a0d8c0530efe1e8400894690f3a2aea024cc251f5246f40d88c0300e20ccc1848be4803b060c0098049003a074c0f98f99046710d403e949b26b2391479a8dd11df507ce00981830092074c00e8f99086a4d6403e818300261a0c7e491d11f52088401781d7053e39cc80881f30e1e021a0f9c8091002461c43a83192be1075e110861120b23fc4263831b01fe0f820e9c01d0d0607f43bf81d31f32014c7d487a10022467cace949b28d20f5477d8f470f3a46f418d921f17d61efc3e48c0517fa18f428041d3803a3ea434181fd03a6))))) (q (q (q (ReplayFast.packedGroup 6 0x59fc00e95cf206208dc81542a7898e5a5cadc90be854740a486a8fad06362404111832714650a763e883b70c1259fc7f986c120e1036e27884492b0a05ec0979489081e098c507800f2bba46f453080db0902209a06dc05d21b6404c06d96968513105c119c481185d013607e804c81c7113444788a50982513ca3340b783fa038c11980b701821124008805d2bf64362119c0e328ca08ccafd805d0892004479c843f09765a3444793491e7908ce02e95fb1e6d07ce3428a5c82ab12ec59640e3851207f40f9823301c60a3402e802b0892564c0aa8499248109ee224825e82ab09ec146805d23a205543fc906082ab4744ac2959d039a24040aa900f023e20244008803230e4554447968d1f5a012481b40e381c608ca13dc44904f5038e146805d21d65614ace822d224e40fc071968c846708cc7ea42959f120a4e10e815f270e553a119cfd700ba1124149823321ae104488442938892561412f919f2b3a5614220844923a2073490f8013042248ecaa78541101208dc8c39079206242cc9f541f383e60a34779428599ae3d620f9cf550882017479b95850c220a1444681f308990a36220968485130a24060802b00ba3cdc73b8f3e8513030477980c100561104304967f111a4904142d5852b3a3d3c94f8efc8503017479f83b71e1509f621b85b10c36045c705855b24860e94315848f072d09eeac2825e84ef017475841d99d460a7c73a812503ce0762138c2c30dee17f2135d0b3098e4cea014c0291f1d097e20b825e84cb014c2c8848f04c35e74ab9425fa33e17bcab982d505a64f2a09bc3cf04860464752876f243e04da12cc119079e156ca42424b8ace08de1ed80532b0a467ca3487152721080e10192851e01066e263819a8467184402e91d120b608740af928b1012461c104825b10aa42c48599013024a068a116c4411d3d080e2a48f5881ef049c07b40a584061a1405242038892004c7b24201a71a59a43b3838a83e7152492d40c5ad5a03120f5c77b080507767208e3b2e4239320d5c1ab1db1076e08084c1034907661108ac922c2068a0ebc05d1cb507562608e52837739ec26081ba834f38ec0d38e4083a71104a0681bb89ba39347d88e7b02c206963088221034906aeb908e7c835311240088e66834f065471e41718e7a05c200ad2bd0e7a0052062c12f0132005c09c84d521e2484c85b86c50189068e30892a526a9066621f85452d7d05566a4928b043a3fea05bc429226e0494956804f00765194a7095fb04ce06640aa80b71ad60f7c84b40b780ba009c0d18691034e439405b9014834f0174013807f09ba10fcaf483770355068e02e90df202e43a421f877282ab017403f8449002223f49458803111e0554aac90de82ab5a340aa419980ba44dc09294652bf6112400890e120322e6c6a441978892004c7da40b78202154c3a380b70c3906562608611267642ca0c7c3d52b15062e65394751aed05c639f842c80970b9c025416fa88a059e400962a825700d4b9d807281bb0b0c96182bb06061acca3640b5816a0daa067c47b0709029e3bf80a680174dc400593ef0025002e9f7800a816300c40d1400b815e004405884391b2e46d496e803322d604540478211019e002c9e880dd1f35002e07e800b02cd03760958fd6801703f43f580dd0d1a05bc0058da91f0505be6d48f6a8017184412e800a81bb03747d941679f2a127c7b6412b9fa23e247ba84c71031037624f8f7c819f02bc058843925ba03f48b591b51b2e3f146518fc70a864b3c7c340bb80ba3cfa058c0b11dc6033c05880af002202ec06e8eed0c420aac779868d2a72338477a888d28b6159c086818b1dbe102469286051dcd037605880af0176033c00884810c023bcc3468c330812063a067c0b11dc602ec05880af0022033c77680dd18123da47b295390aae223c7a0886b032e5b9478b40dd8ace3bcc346953903163bbc447840d10d6065c41c40cf81b218042408ef30d1a30cc775840d094e065c06740bb9dd202c605780110c4202ec15580dd02ce12640958fa50c420aac0588567102a03f408c816f033102c67ce86210556059c7cb8fa30c0a3e6c25d80b0825702ec05780110c420aac06e8167093204ac06b805d1f8504ae01786210556059c00894530255059e02384092d7216ea095c05d0932490486a40dd817602bc0b881951f4a056c7ca8567086a1d94b658011005e0374095802f1f2a15247cf86851aee062c447840d1eda200c0cb80ff02ce021a06ec02f01b9065605d80af002201640ca8499088210fc0cb912527ca19620cac0af002205c401780bb01ae30241014171817602bc00881712ea600bc1f3886d1122065485590a1277e42a20cac02f2ea60f9c43688912a723e8c3428f9e82e300440178171032a106422093d1090653e40504195a4823f420b8c43f005e0174995924104523ee40cb8f8881af159c15840bb9f3206540b880af1f9e035c2f385850175035e2b384350eca5b2c595801101ae20447d4857d045a1c3c1f584770376141a0b8cfc71f9e074c09289011f6e3f14246802f08f6150c18e889d1f5203240b841959f8e07540578195088e32640eb81a7204e065c26381a883af159c0ad8fa90e1e08b40cc41d5a9f2074e7e28f7308f6150c70941bb9a5e485206ecf9501ba40220d5c545003e294a0d4c81920dd) (q (ReplayFast.packedGroup 6 0x7471c80bb2b3a0074060827682a350bc72040dd803a02ec06c813701ba0544724843f03b9054600e80bb01b204dc06e80c102a23b64afd81d682a3007405d80c103a504de72380c11d8d0376a3295851d6607740d580c10375036606c80bb0c42007436c9429004a4fd408480fd01b9037e22080df296a2234aff8e5281bf39fc0ca8e9281bb075424140d98176007406c8e39024a4db4ace8449002203747518ec91d5607641108e8923a208fc76284110b8e456206ec1e71cb211ec5ce40d98892004406e80df1c8e392406c84490022393c0d391d10c2207cc72540df81ba1124008816101be3a8c7648ec31cea4f44098c4c70349037e06e8161005e503424140dd81ba391c72087f71c7503760178161259a3a8c73a80db8a1205ea06ad489167a05ec02890f8818f2cf406392548177007472b40a580221d942b380dd055d007600e8449015e007422480d501b602ec3b280a5003a112400880d503fa045c94784f1283e46d42b382af001e3e5406ec09b195a129413680dd05ce0cfca2d8416814b007406a80bb0892029406dc0131f4902962248011014a035c77140d5817658142248011003a3e8c220801d0176291c7ca84c900ba11240fe9255167a5bd40638f1b02ea4294a2a8e20818f132421a842d0c2e0bfc00894d5091e0ec49ef879925fe09b442381b90dd603542fe89028177007422480af003a3e6c00e802b0892004473b8fa2814b110421f90aa810b1fac920401d803a0214a4d81fd003a021406d9605014a543421b8ad9251e13c4ab2800f04224ab4063844909323f747f494151f621844071901901761a241e040c7aa1a13c4947800f28d246f4b0292ad0f3a55941088117014a10dc56c809b05161124207813101be031c34a81730b96160c8d28c4a826319fc4678c0d17e62c7419b8f8281b707f400e80852c0a4a3c08b8567001e30c4956946907b64bdc9c8831527090296a4d95fb014a5814224825f0b96535412d950d022257ec21b8ad92aca084406d80df1fd2031e0a8869510da22445a480c681bf44cc8458ce31f69036e06d80bb03923fd41db8fdc81b7036c0e48fad10763f7206dcfb51fd6110462a860901c6420205dd0411f6a31547fe40a5abf61124b02824b04bd021600e81fd01be064422480110056070424c80a500ba035c0428411017643bc87390e30a9a215c91d90610422036a05dc4490022126406b805d086a02ec2278e21111e08444018baf29e21dbc3ad920126b20cb45488a6106824c8c7d640bb8d0a1a248744085889200448e8801320c643bc0af8137010a065c139901a814b112400881c1017611240088191038212641358411040602940c5408b88923d040988ef90c22022a0c5cef51dda153413d818b1dcd09ee1e08f3a8407112400887650ace0f6c0ad87e90fca4e345dc820284d700448e8801304763d7c7b48f170c2204dc0428fb504d63c1211dc7650ace01845958715270908b613194de840701749ad8f28838306442248011038209ec22480110026080c11b802b233e487c0f8821118ca553c91d8477100a150443693cd045908de220843f225508b6b5c84351afe18f49d7842d0b6a13e46f785fc84071124008824a838306440e084490022097a0e0c19108920044009824b0892004406c8f5f1ed256748cf81cd0c225354782921f032e096c10880e28323132421a84490022561492a8b3d0ab605ec09c92190a0e098c42391cc81bf00740fe81c101be064406f822d0502030413e823b226e047c14e82030d2208da14ec43f1e7615246d84281818200ac7ac8f391a06387c7ae860b1e2a37ac1ab8f10845b0a0421480c1193208b2140c0c11dd909f613e8f63066a3cfa13ec67f046f10fc2a483c11b623cea116c22d1e7e182c0cd8f02845b19fcba283c11df1037e06f822d2bf6092ca6a825b1fba3fac7f481c98392114a06fc0df045b1124afd825e81bf0304ace805301be19fc329824b29aa096c11640dfa55a182c7818f5d0496349406f8842845b3bd477681c9169107e618d82231ba9070600e81fd03821324097855b2dea05eca44813926da098c00780190076425c17583d5294a03241838f49268d070602e94652b0a3efc0609585050105468c48f9081db10dc08b92431c16156c26492810c5609f417040e3898e540206fc6950381036e07695ea818f3eb4671907f08523e3205bc70503f102a618d8bec803b00ac224805d003a02a400895fb21b2519453890e0815311240fe80b7003a037c05484f101b6126407180c7236a0542071c05d0892126487590e3087209149fa80fd01c5054602e80c7087209149fa871301fa038c80a8fad032a4172071c05d00561514b74857d01c63dc2063c05d018e438206dc44903fa467c1ea82d500a651a4b5c80b7003a037c05480db005608b492040df80ba3ee48cf83d505aa014ca3480a900ba037c2248fd501b70914b48825e81531124ac29489081e12040078a812852440200ec0b703fa007422495fb085202a456c823d084a0542054c6210e01007605b81fd09e2036c00e82371abe02a211bc1fd016e036c00e8da31f5a3f7c33f84b12cfd02a66d18fdf118e0edc7fa401d80ba00ac06f93d12b7a007412095dd1abe003ca3480a9243e0bccb869356803b4f44278805d053a4d8c11e80fd05460a9c81790130cfe) (ReplayFast.packedGroup 6 0x2ba00ec01d00ba396c2248011003a399c01b804d0cbe00dc02680b30d1a1104310928f2aca0094108844f01ae5b6a026c01d1cbe110405d826f0d1a5614029801d089200443bd89010806047c245844f111a22240cc8e60806f00dc00e81a8806f00dc00e8e38806f5b1c05d401d806e0074063804d00ba11240088089010a022ca0f90b881171124008811727ee017404290610386374c31082ab044e4d142c390e728b643bc35082fd2c0a438a042c11727ee0174137802b0c421104346956d26ae44b444788950afa495c45987450109022602e802b0892004479f84410d1a44b423b808903a25534523808b1e710226224801100ba3cfcab688951166495c220868d26ae223c015912d04de18840c280d4809b013401b801d00ba1124008941f236a3f0402e826f00561884220868d2ada4d5c896888f112a495c4598085912e0352026c05d006e031c79b844900220a3479f4037806e1884155804d010a584c08d824d0ede1d4432488ff0c2e1bd406d85a2809b02148da8089010a013401b801d089200447d9826f0892004427881172562546c19382d305760952044c085236a007401b804d010a1a8422480110112415c7da81c304264d142be926e8113007402686a1089200447f6801d04de00dc04280530c420aac22480110112029206dc0532d7216442348260814b13c408b80a481131d94b5c84350e6a517442386170112192413289e88113014cb5c808929aa2404a8d8cad0272039c16985ae810b1124008804d018e3bca026c01d0d1a11049ab857d006e013431080850422389a026c01d009a46d4070821504263e0a042c68d08824d5cab688951166495c447802b01aa44b2026c01d018e039410a8ee4806f11240088085009a014c00e802b0c421124220868d2ada4d5c896888f112a1b8441788b3051a03b421c80f702d600dc6a1825d0c225c2444085a9097211942f78403085a3254afe815d041e0a8406d80de81ef0bc47c440ed803a1a34220802b225a031c30040e384de2262026c0e3003a112400880ed009a085485f404d81da038c00e80f7024e00ac02693f6824f112400882150426415a07bc0c7003a112400882151e6103b6071801d051a08547d54085810a3f5a071c0e301cb0074070c02b0c421104346956d26ae035e896888f112a495c45980d5905e454c370861101aa119444040d5905e0974b6f97090506174406f40c7803a085c015801d2c1e0384063805d0892004406a84991c42035c35090ee81ab0074224801101c209bc06a40e1803a085c00e80c72d8e01742248011054a436a063c01d042e00749458803111e319423b87ef0afa0384b5c80e504de188415584490022031c0768e2108aa1554746823681db112400886a11d1a05fa072c0e101c7021422480111fad0216015844900220212070c449003a535412d802b08821a34ab6960f26ae44b44478895112208a445987f123fa03842e581cb244e240c2d4978281c31b84006862108f2037e06e860d1102199433187290ada4e2206ec6fd0dfe199a06dc5cb082d036689c947a8177007405d81d6819f090c10087670f0e31aa065c039004502ee05980bb003a032c12081151abe1c4c732918b1ca9032eace81fd003a02ec05980cb08925614afd825f039a092cac280cf29aa096cafd80d9018238ecba28e4e81b33b640e48eda819702ecafd80b3017600740fe80cb026e56148cf80cf01b2550c28a857d00c65ba206cd585019e04dc018968d2dd2223c2c58803109a3932065c0b3017607f42249585039a097a059c0b31932032a067ce4901823b32065c01d1cb202ec05980cb022e4d8ca4d801d084e007473240cb819e02cc05d801d01960544720844900223a9c7d68e6f0c224a7c4468869100200bc29b857d01b2038404340d98892004410888c9220647447da8cbd1691032e06780b3017600740fe80cb1c763924263843f0636036472682230c164d24071888b10ee096c41b94d529ee5cdc72140d99c92131c21f8449002209ac7278e4b0d0a0392065d5df018200bc22480d901b6032c73d8ecd087e131c443831b04423554043820526322002065d5df23a2032c06e8e52819708fc2248011005e3b3cb798ed5010e032c401857d111e440c56b8edc81bb577c22081311cc1036eaef84491d1e3a2c7358011087e131c0d28e9081b3577c06084df01b239ec769829f08523b6206cc01101b23b5414f8e7881b3004411d80131dba0a7c73f40cf816613242ad80d9019e049c07b90b70a75036605d801d0ca1033e05980bb003a07f4067862101b2559421b928f022e382c0768ad90422490c01284770e861f648ef83e681b302ec067801d018238e2067c0b3017600740cf80b3003a033c73d8e4d005e036a067c449002210d4ac29255167a05ec09c83b105fe48646b340b3803a396406e80d90176007406780df016605cc0598e651cc210fc25d8e55046a162c3a6860b288a5b0206fc0df1d8639d4763843f098e0c6c111860b2b72222c07e883726c608340af8e8881bf037c7299721087e3982067c0bb01ba036400e80cf016605820b9c7d51d8d05862138e64819f007406c80bb01ba033c72f40df8fee39ea067c44928ca56140bd8eb3081e098c24081ab019e46f423d856117da1ddc06f8c37047a0d0c5d540dd81b202ec00e815101ba))) (q (ReplayFast.packedGroup 6 0x2ad45158ab102ba17447a882931f1902d696281b305b60b9c0238cad08624a4c01a812b0046290412480f1085a18eca7c80b481e303c42884167824e397cb66840b158a180c83a8033033a3d4a0aec43925ba050494940e39faa1a1c07181278ca6002a071d6cd1fa5019e2028820804b019c01280e304263a22071c1310422230c0934025804a09e4108865303ca085c0eb92c52d9a3d4407180350c06101c79b86230b561e9c51440e38422079407140679cbe019c012c21704220094af184e680cf085c32987a7008e08440f281d7195a33f4962929319f609bc0ae8a1f113200d403381cf00e5057632995e32d9a4b147a881c51e1e00d43078f370c465a7a093c2171c8d042ebbb91b107cd02a614185cd227d0076304801c810b12eca87401d8cfa158a005c0e100160214054801c81b307241f18160803b01f4240801d081e2a02054c90100a632b4b5c80a900fa13c4a448129090200740ee810b01b20392085c07d09e2077413781fd233e08dc1448241243d0366125826f03fa042c11182890482045406c92530ad62c8a085c74d1bbd02a603e8481003a02a42078245175650a400791b509e2507ca348223237a2fb410d831b032d02a600e84812b3a50a40078cad12025ae421c8245012209bc0fe807d283e04fc0948223237a5a440cf841701510216005807d010a049c0ae959d021644a40b380e482bb01f40ae958501b6039401381990392067c11d81610982021c95f8c8882bb036c03e815d01c9059e0e481dd039a08e40b0415d804e07340cc81c903ba067c304844702cd049e0bf959d030a036c03e80e504aa088c0138221010e200443a82fd0399021609383cf02ba04940858185010905760938243079e09bc0fe807d032a05ecac294890272098c01d81a3035208a40c5815d0c225a44260844511025af40ba41a382f6098c09c95850392090c1e7826f03fa06ec0cf81612d2213045968202832b01f40ca41998202067a0cac0e5039a07243088447056d049e111825502fe061409380da830b05eca448263002e0312093c07d04420394ace8027010e2024400918710ea0bf40d5959d02d604940d18127194e47440b9417f8446036c03e817f02f6096c0728027110e067a0bfc17f093207240ed819e82ff01f4ac294d504b603940138185004e05fc0cf844703b50616443819882ff221c0ca4085810a055a005c0e1015e05fc005941f01b5002e06f800b01ca009cb4795a882ff02bc0bf91b501b60384b77822282ff07240ec80ed01c20c9400580e50446036c2788237064e0614569817e864f086c308831b09822d3c4399458864b03b4070800b01ca088c10d861129aa096c2f093548643014cac294d5120214ac296933683b3088c00580ed06420c940ec8131026e070c8a9924506510c962908809230e454c06f432180fe088c19081d904aa4e62190c053044218442908809053e461c8a9935502fe096c9dd431f888e12ec9ea41f983f25c8216fc2df04c90c7608b933480af15f402b970c823315943b782492826046488e9713299e157218cca191e3d0c46378846a861f004421886150bda17cca57884f1a4e191a185d2d71fa90c1623d8a9c86075e44252842c85ff13040818dde85fb59ec0b042f988f62b92144cd5f0b420074b86828885ef1adcb9242f5823e01220b3d2f502cd0bce637965118d90bb635b935280af101402b85b727f245b42fd42e38e8e4bba170c7470aa24d2a16fc6ef0ae50b2e12296e2859311ec05842c5ad0e41ea161c22303ba338c07642c19e724d347a042bf82be03b207bc03701ed08d623d8234857b10c46e042bb9fee3d6a15cc11504825b8a11ac58b288e08d4bd042b7a8b221a43f984c1033d0316ac180c4856b110ca26404981fe0122159c5671029022e21a808a8563144c00942ad8856305202ac2d300a9099613294c68557135cacc42a79e5e0042151c40100210a8613285fe853b5a54008428da2b600420d6c44303590a2e2228502803f137400f42838b9a1dc2140c5ab0bc909f609e8b2284f708ac46542778fce482c3f44273a8b20a14434426b8aca5a52132c43100210446a86811084c31014a8a425f880a116a00ec01d1d81095600e834e84970074651423b803a54ca11bc01d282d08ce00e9320845300746674223803a3ea2107c01d1e95083600e8d2e840b00747a64203803a3f22100c01d1bed07ce00e8ebc83bb00747e541d9803a42620ebc01d1e85075600e90f483a7007487941d1803a3d120e6c01d1f8d072600e8fcc838300747e741bb803a34ca0d5c01d21fd06a600e8ebe834f007487b41a5803a44320cfc01d1ee5066600e9024832f00747f84195803a407a0c8c01d204d062e00e8e72830b0074808417f803a40020bac01d1d7505ce00e90fa82d700748654161803a3eda0aec01d1d51054600e8f34826f00748644131803a3ada093c01d20cd046e00e906e81ef007483240ed803a3e1a073c01d1e8d039600e8e5c81c300747e240df803a3e6206dc01d1dd102ceb5c8cf0803b007405940d782d2008a06ac8a909f9033e23d84b4818f180411940bb8d621af42d282c4803b01f400e40b38892002c00e40a58fb60a6a045c7650ace141a044c03720b50216067856a80bb0c6c5a7404d9b2610b201bc1c502be084c60b401d8176007496d402584de) (q (ReplayFast.packedGroup 6 0x96c8c3915505ea027201bc03700b6018c72b405b80b603640f9406380c6025e098969480c7399402dc0371cae00dc07295b500b6018c1209151001e026c12d972f1ca9016e04780e52b6a016c0678e6723b618243a68234811f4b5c072405b81ca00dc72b803700b6018cada8ce323b5018e3288f9480b710cc01b960b00b63a0495682412bc9016e6d38433006e023c1208e56806f00dc02d91b51ca900de0728e6508664b64031831d1ac6582c08483030eee025c73a8ecb006e3a8c18d874907762fec0a68be8812f018c18e843325b2582c3bb8af909020c12031ce5500b7016cb8c8e6480b7009421c833100b613c418184811cbe394c23d83c680b74b5c06c401980c604e42af95850032016c09792eb0846147404b8538816f00ac9bc4063ab0a016c005806324aa006402d8139012f4ca407b406380b62cf40054019803207f413782d902a5006600c806300b6002c264961b02a5018e2b0812f00b6006400592a70f164ac42648063016e5f04ac283db04b2025ca4281392b3e4ad4b7082231bca580c36488470c3e095c216850504d1018e02d8019025e1584a51800a803304bc2b09585027205ec00c879107624ae200cc561025e04e4be0959f02f652240078017036e0c5400c806280cb497432a4019a912006400b800f00ca04e4ac280b700b64fbc95a86c9036a2d64897841305da17f205bc12f0ac25f0403180c52b0a4c24a449381027205ec00b800f18ba49ac0ab92b728c6586c05b815309125b9c6e781850239054e0bd812f2702016c13640c582a603148e1806282a7031403195852dc204bc2b097c10d72567a062c063025e1584be0805b2912005c007805300a2013c00592b50992211c35b86c50d921b34b0d926b032602bc84b9485294a187c18385b128121414041859e80c7158409785390846528c02d845f0015016e0bf805b08464baa02dc1892912013c029803b002e51949f7812f05424c0cb7a818b0abe56040bd94e10a72518c3c9866f118203141978c5d1b9212240a98315019205b420980630c0217f41f3857d10e221cc92687ff1dc6016c7268e510d2e59320b6c5312ae2472c8e38627023a104c17b830d060e03f41c3816d0bf9054e0a98159079a04720c5c2a128ca02ba0c4d4650bea4c2405741838dce1dc20bfd465002202ba0bcc54329fd05d621594fb024a005c04e80fb0752484a075c0eb26660a8a0b3cb7d10b104863bf812082bb014c567413b85ca013c25b4131a7ea50a40a092ae8257152c46b41279c6e0844aa7859b100a10ac43683990c8d0486223848d0b564f9c43e887b116622c428f8525083a047c9528668822f001c98940f78f3204ec0c440ebaa620a82070c31d1c2d03668da84f1002200940e482bf033e03b4859821b106220cc40e812101b2037c8b7820301d6058407b83e301c103de012821b00220724278819f216620cc09080d901be083408b96050566073405381c081d7009410d8011039213c40cf90b31066048406c80df2b0a03ac48081cd0a5a029c00581c1022e0aba06cc4f1033e009418d801127ea526c07e80e101b23864987409f80260702022c3b103dd009621c80250c3217349c78025008a088c8da817922b617cc4608619087210b439c85cd16b23ed4560814d028e4b2a022c4390eba1864126864c804b0094022865f04450236b25832f0756027a022d2d7004b01149768045004a507c30a808d01e352dc0c4879e811b1204460808d028205345ac80991f6a003c8a8863d01e1023624088c108720234048800f0c7a02645ac81471f6a03c617d8c12814b3f6c0e38f8a808b009430a800a804b012c8da80450d6e1b24a0f8025014a168c9c796e70c65029647a843908ba10b437696c92dce18cc156952f0c8d009621c842d008a1bb4a0f80a508ba2304237802501d6104c078800f2a325b9c3198fb50f2e053432385f3158103c635b8cad013212dc3cf82d316b2051c3198fb50e362b02075c05303d5029621c842d00fa0b2cb4a80a52b9e2d6a052c8c122b610e41228c970c9a17dc05291f4819f00247644045887210b427892ed09b5010e35b9754800f1234221847b0a8612ec434886f10ea222444f918d27ae0fbc15a851f0966033c2758007008601141cf87230da60c04b3e888510a215c435740e38976060ca7e4049910e4c5402440a7888e1a2c05340b581122a4c55284af13dd02260448a9b095227b2044c4a3094227c2025c011001500260048f9b00fa397a01bcecb0262152c9758ec2804b4a4c023957d006604f43d380728013194c72f80370d0200940058047011200d4310826f0ca64b14656943304da011c65692c505ce0b4c2d794f90012012c36286c908e61bea044c0e3016a03dc07180b5008e09bc32992c5195a09b40dc95ef118a0222071c6810c4209bc329812708161e9c98280ea816b508c7c640379cbe038c0128167016a445c078803720e903c605a81d5258a096c88b80e30ca600d4301840721b2188c2d58a3f0b560a2c1488fb12a9e091c7a940b58ca6002c02380e304de194c96287a7195a50cc13680b5148209bc32984312526038c078842d0256117c29394f90dad04ae329826f01e24b140238cad04da06e416987a708622ad4515864715620b1c2e892a914ad03c69628047195a09b40dc825b0f4e10c4303863b08be) (ReplayFast.packedGroup 6 0x5b6414c811104b6025418a84810c02043c089862727220e0c0868108822710cc96b80190ad2052c78984571632303c05e4111802a10cc96b8299012a056422b8c62818f188400a92d7247a10cc0f885a11596031c0a940f58f3a01c4079c0f31ec9031e2198457018d02ee956826f03fa538421495fb003201540978425257603d42e286c301761e6a087d72f1e1d0426008807d000e3c147a091111ed103ee13781fd00aa004403e800705d6339467e80b32222343a07ac2670ce9033690d85750d31005613781fd01b600540dd8055047a5c0407782d507aa03d200ac01501b60b0c1e78241052e0a6c0ee81bf04b6033407640e78022067a040c60900a61dfc33e812a802b036406d401181ce2ef4008801509e2326412a807d0222567400c822301f6070411080070102009c043880110ea043c3a58108821f074c65381368213201c8c6880110ea126400392c102d605cc2d5957e8103069c04081aa8023042400892ad021e0904afb40118022005406d40e7822203ec00a807d000e006427881252b3a074410280e702a244dc5bd820e80230044084c1250212044c5e9411184de00540fe84291932002a086c581024604343e087b9184104360918c230f8e323a084c0150015004600a8011021103ee00a812507b644dc005810d0ace055a07ac23d2e0200fa079cf411c3e3da205dc56902a5013e8808c64802b2ef400a8019009e04d402a826f03fa53ec092856907b602740a9807584ee4bdc9964015977a005200bc053247e100a00ac01901f604d43ce801500ea044400b81171fc1005e027807d0176108ca7d8125002e03d4069814902960c5403840bb8032013c00a813508ba117c0a78c9929f604940a58017013a03d407982cd017644e45c086b10506018a05dc0550536373c1b680bb15820c540774111993204cc0888019026a1e740b6801507aa077c24087772202304a0b6c01909e204cc0888015026a1e741ea81df09021ddc60980c10c0104ce00c80fb1fc2005408bc07d000e3264099816d080a13c408b807d000e03045348f5682db01f4003801501f600647f081332a2a0494ace849b2746045a099d11f226612eca2c854314d2111c43490ed11121014b03411781823d02088c015003204d403a804f00aa01f400382eb2d72045c7f08e331bae03045348d130222383208bc04f00aa005400c81350f3a01d417587030d7e1ac48b392d729f604943b8847f002e2b04ab083cf029a4212027c04f0266026207dc16d024a026402a89010b8e04d400c879d025e02640a9809d002e04d4211845701f603d49098117029a1acc38b88b515823f9a0b6c1250132005c00a813502da108c843921282db0494480807d11d9054eb818460802b049409a8015013210c4097413584c604d404e4015802a53ea03ac26f03f90056137801503fa01d200ac6bb002e456c0929213002a090cb6c85f72941005635d812525ae2d6438186b1002e0064b4a8431002a1dd4079814d00c6354203ac04f002e5a54218805505d644e40de8075002a2d6409283d501f603cc21584d709b2052c906864723d61dd43738316817f3d3c79b8f0f1e563d54308906d23c501d621881bd002a005c00c96c9031a5a5402a8075099e526405f80fb09fe025415582990b225eda09ccafb1531024e04983890b9a060a098d6b72b2d045e1b793ac821303040ee405b8442016a07bc5010c8d03962038006811f5164003406383de2b02016ccad0b5e026a003c02d1cca018c01780f71cae001c9598e62800f039400c8e61011e397c25d8063005e001c733844702dd03960728cb30032398465b808f1cbe018c08b815d1cb5035606a934e819f12ec0bc4007819e060407e80f703ce53ec092801700a20c8a000c00700024892083c6b3227d03de01680f71cc9000600081ac81ef030403140c582e20cba01fd097053500b6072803f02622d64016801909ba018c0f390831f5a3b443a5847b0aa213cc98940378aa2384a016c0191cc2039413580e516b200b40628e931d12151c25d8cbf197600dc71e811701ee567474240c581ca00fc0728b5902721db400c920102a605b40018109019e10c4097845f29f6026438b8141028e041c0c080c482db10c472b81fd079e48f4a47845d233e104a0a9c0e516b239a209cc24902721922062c037018904e62cc824901ca10c43268619025e117c0ba8099011a05040a3838a805b00b40724131a5ae033a016c00300c6006407284312d2a15040988e5f005a04bca7d8181281a53fa098c26b01c900fe153803e825f5c0c22e4085888e0212084c1091dae1a1c76e41098d161a7476a403f8032185400184311cae00dc01f8e4b085a11745ac845f25ae5384b8180b91ca2391c0f780990d3a1c3423d8c91028e31b41888cd881ef00bc0c094fe807f10c45ac80b908ba117c96b94e108265c0c2a081ef120253ec0a3803f1d962c5c73f4003ad92000a062c1b11c9d02fe30a818680c700dc71c40038032172c01b92d700c6390c6578cab1c8e3924246800708f612ec91283e50002000c01893d7035a21dc45284670ade195a031c0191cc24b5c72f802f0862117c2a0847b09764dec92794fd0e8621a407e818110ea0494a7d8017007602fc07993d70856136426b82a9199630d200ac015026a0ea404e405b805e021c44388091002)))) (q (q (ReplayFast.packedGroup 6 0x3e6005831880af002c02b40f78016598a07ac00b01f10086005802081e7002c97f40ed80160fc2075c00b1ae1039e0058fa481bf002cba940d780162082057c00b015d032e005951a8193002c80240c7801642b2060c00b215102fe00590ae8177002c80340ad801633aa054c00b1f3502760058f9c812f002c06f4095801609b2047c00b1fdd023600590a28117002c12740878016094203ec00b1f2d01e600581fe80eb002c0fb4071801607ea036c00b209d0196005904a80c3002c7c0405f8016414202ec00b1e41016e0058f2280ab002c7d040519ed224247a0403f801600fa026c281194d0126005925d00ca42b2022c00b034250240b284b6807f313498e84b68073002c09d402780a206bc04d40238766011404e401f801603aa00bc61b0d310056151861506f2191a008c25300170064011826f03fa002c02a80170862456c008807d000e08b496b8039003e00fc12196d9243e17dc077864b0c92181c3a180151b8635840cd8dfa802b005c00596950a8201f40038015004e004423d94811c2612ec6b2403f8016007c96b807d000e0054013807f002200fc90f821111a20124043880510da01f404740498022005403f88d11f56016c7ba403f8016005c21892d9045a4b5c011826f03fa015400a80ef1a7a34e46a88d1f020a34a200fc0230072002c00f80168073002c02a80170862004496b857922b65a54153801500fe01f4029843b29aa00e4201924b0195008e13781fd002e08fc011818f233d008e00b800b057a007e624915a8017006400b82a700160054008801f00461dbc3b28223002606440d2829f0235008e011803f002e007c0e682a7001610d400a8011002606440d2811b043a184494f84e8804700fc00b8023054e002c03e83db0ace022c0308d69219e1c5424286c5296e1e7c6e68158807f005c01182a7001610d413781fd0856132c01f8647002616443818061040100fe00b82a7001610ac6cd82230022133419681cd002a1d9427a84f709f237bc1588191046603fc5844023802e0a9c0058023086a01f420b80288047007c0768203002e0a9c0e481cd01ce131c00b82a70016005403e800702c259ec02f847d10fe03240e08c3102b603f410e861100ba088a00fc1cd0022007c011819e805355cc2f794d5120214b40264023898e01f420b8017054e09bc0fe8007002a009c0e48203088e1844596888b02c2205c41b8053233e17bca6a804903c6469c03c8222803f474400b401b8032073200bc01501820774185801700223dea00bc015020200647ee807d000e005401380ce802b005405d8015003e008c01f82d50036025c2198055002209841908017085a48cc2f7401b802a007c4608015003e54542a080110036025c01182b9015a00fc1ea82d508660064b7387771f6208b4062807d000e56d4014801703e20a6406680750afe050404c803b00da3f5426094fe80db406481a88a7205900fe00a822d04de07f400f80970036015471782e901dd008e96b8014803f006c7788019002a5a542b2807d000e005401f806d04de07f415e843108760154008822d01de0f5490f81f10422090c14c802304b602fc0388f39003e5122038c01100fa001c5348eff07c63d72036c0b31a0629a467e403f807e01b4779403f802a456cb4a8055002209bc02996b912025354656803903fa100c061924b0d520f54038823f007d01c600a801100aa10c403e8579019501b677380150862004403e800700da3d3c77e84c708fa4b647ab406d802201f4003806d1dfe0554780406d898201043088b2d035a3d6201cc43123aa48cc07b80cc803708b400a92d70c4202ec13781fd0032004400d845d00e20b5416b83d5002e44e401c82992b6a0ae4066806d00eb0c24138406d802a4b5c00d845f0ad2188422e807105aa005c01c82b900ea3ed4008877707aa031403640758c42005400d845f0ad24b5c22e807105aa005c01c82b90eee1204008801901760f540628f131826018c9e2806d05f5005e05d8019002201f4b81841301360c840668017085900e600a801b25ae01c41ea845f0ad2188405d80191e26004421d8039012a023435b86c905ee187c216846b00e9025696b8b7d0b9a01d2046c45f0ad24b5c00c84db085a041c054847f00eb18046094071802a188405d826f03fa006402a801101de1aec35e86bf09b61bea00dc01525ae02ec13781fd00aa10cc00d80ef05d203ea01cc015017604247ab40239f5a3cac5348f288037006c00a8433002a4b5c00888d1023a138a00dc3d505aa005421992d70176006402a801100fa001c91e8039012a026403a80f1011a031c011942502d21b2435a8c8700365524038401b88664b5c31085690282115c42d86010ee2006a063c095002a004402a82d5247a188496b807d086600e403a808d01760064078809907aa001c64a80ab08da031c2b4814108ae180417b801baae60e24609801b01e5031e16a8015002202ac3648c95012a026c05d846100e2486c20140758d8a1b0c05580d680e30f5400a84330176006403e800700e20a6c90f8313272203d2038c01508664b5c04a809b04b648f4087801508c2015496b826f03fa0f5416a80bb003201f42408601082601d4b2780c700e2304c1c18dee818f005405d8108812b005496b923d07aa0b5421980bb0032004403e8053018e) (q (ReplayFast.packedGroup 6 0xb400785d329f6026465680fb01e60b9c0b28049036e050c09e814501561adc36280430e3a03c4022837f0116024c3f180bd1add01ae00882c50c1601ac7a882731ec5019e02b80af00320154005808f00e64a2c402886d012e516486d91130886019a04bd28b100a21b4a2c928b100a47f440088750056319459c8fb880e702bc047800b003e015c00c807700e63d3c79b84470082123430080b680e7007c057808f00560154008801900ae002c03b868108f601cc085856907a61d0c3f280f116fa2a6203bcf551eba29a479f40738056516423d886f021646343a382c114d23f82038d0db091a444a007c035001d015e96b80ae803f0004057400f817e01ca000c00f0c1610cc02a8001001601e4035801f1f1a358cae788c08003003c96b800100323f4403884c10866006423d801f00ae21bc8c682e325b23f82038c4f100323dda02bd45909fa3e2c0478fda8003003c30592d700aa01c4221805709764c6c441883710f2028c372800080af007c30584f11eea3e240cd805680e34b5cacb800f25ae015403b8070812303cc09e804880ef28e42198d630c161204278801925b2008c3bb8091011e00ac46083e7029a21c44348c13230e455486e901b00ee3ed2048c05700d63ef202bc4331ac6011c02b809880e3003c00f8f84801f003c0708fd5001e13c40388fb100aa3dec286947880e702ec0244071808e0264019863680af0504460400f801e00cc603400f861628e4008843300aa137400c80730902301c08a92cb001e04b404d8f8f04b6070c02b800b031a024401380f300e2117496c83130be2008c63c86710c0e4d54418881d24c63f740008fbe81232dc47ee848d1f7d015e02b8a2280ab084401f80550866454404880330022086410a81151f61015604b821903b900fe010822500a900b602380c1011e00d407d8cad0072025401f82e7005a010ca7d80aa80ab008410b8054818b09fc53a40c381ca55ca04ac2d305a20252047c035011e023400340c1808e026a01fc0f3007d022e6da837f06e20d9c045407981ca00a202cc05901a501d602c807880e3016403a405780b201c2003c057000d0126024800680f701ec00340bf81a2001a05dc1e9000d02960fa8006813b0784003408f83da001a037c06f000d02362058006806700cc0034035806a001a023c047000d022e3d080fe80c71e84031405180a20042043c435024d01f62a58120809b00540264077820607e2039c4dd220101b6568801080d75144008400b82ba002a032c4f706210186484801080bf570c0084057808e01da024c04700e5000eb66800280635ae46be401fae5e087c2c5815f289600c4305934304ea0044ba78006802b072c008c011022601f40298097195a5354480802b00b20064a7d92d7002a10c4b648b5908ba117c06680710642032c2a080872aea1d0c31c8b8301820be4046401580fa014ca7d80190022044c00a8049017e041c06380c1003e02ea024c00b012d005608985cb0092045c00a40498b96025c96b807d00a653ec00c80110226016402481c7014a03ac27e805f011e007e9748868802b044c2e585a100b201c404b92d700fa2404094805329f6006400894d500562d9c1f488710fe2005400f870b0bc616a420184970d6e1b1438b871d296e15a41ec87e4803f2e245c285cb012e2e0c5c380cd29d61edc22b86c300d6039a00ac09725ae172c0088059022601c42d0807d00a653ec190801929aa0054aba8433013900562e584251b261cc422f8b830fae060a008c07d29aa096c0898053012e2b3c0088901080614b415080151f1a5cbc0634015812e01f402980110806016456780191202030c24b81130a5a0a8400a82ed00e250dc030401580fa014c04b8acf00b2015a008c059022601f40298097159e01c448096b903fa01b40328011011610c414e80c5295a007c00a837f017237240a28316818b01b4089807d00ca004414e809700a616f45678019195a24042d186410dd2021a049c7e11582039a043c09708622d640a3811080c3044c030406580fa53543358097086655d40898053159e0064032810d29f61b5a032c06500fa014c04b8433010e53543359575022616f402c8acf00e25ae40fe94ad275e1d0c188809301d6037c5ba409380fa53543358097086655d425c88c10a8200aca404065810e01f4a6a866b012e10ccaba84b9118215042de8053159e044cb5c802b03fa15f4a5693af0e8601942c3948101190196a408064810f01f40298097159e044c02c808700af015c07a40878226025c03e806d010e014c56785a129aa19ac21995750cde00646568901012e2304219805329f615942b495cf028e03140b380df01ce024c6348c6680db01f4a6a866b012e014c5678113120203b403684331182050404840ed812e10c416f864a80db01f40898053012e2b3c2d080ed147a168402c8071018e01b40248b46822f5c3407ac0f500d9032e38f80b905a6032a089c113012e10bc219807d0032014ca7d809c8227025c03e801900a6117ca7d85652b9e4cd404e411180c6039a04ec0a901ee00ac067809c821f006404e407d80fa006404e810d14d202a2086d2d7012d04263bf88d6820f3e348c480c6820b0a8407d40ff87124f1460f406780564a2c6328801100a21d48fe82868017002c03340fb801612da070c00b01c1) (ReplayFast.packedGroup 6 0x2d6400c84f1004a001c00782ff02061d2c0678fe0801f11ec0158f7f1eee1d2c5a6400789e23dd400091b5004a0044218801916b2008c7e88f891fb2070c113815f014e0c6c7eb945704b6081c418881d10f205dcb3d8fd32d923ee2000c001000e3bc402a8007009d00360238099195a030401980912a31002e2188615002e2ea2003c00b0c4211ec0038011008e53ec006810f003a511c437918d269e000407b400d8c42000401f800d000e00443108001008e53ec005847b01ee14ca006c0070022023c00786210002011ca7d800b00320114056805d00b6372406a802d01f1001e003800b08f618840068001003e030412d808f23363bba003c00b08f618840068001003e011c04c811f29f6023c01a800f003200bc1188481004e001c07283e70a6621a4080803d11120f2c7bb4027813204a4a7d8cad0c42011401380ef0d621af435f859f015605f45dd85831a810036005847b001a00a4021801d003f0084118801e803b002c021847b008e0264a7d811f006200747c684fd10d221bc444918d07964d34020401d808e026408f80c104b653ec25d808d225e02f417188ab114622cc444801d079602840ae803c8063011c04c800b0a8611ec02280d501c63e34018808d0902012403d814504f90126052809d24a1010e310800080531884000800b001a11eca23886f231a4d3c4348889045600a42c5827b003e011c04c86db008300f405e80e5225d0036164800c805313c4a7d8047003f3194010400d80323e2a005c621003e002c00080208017007c008823118ca00a48a0880510da46544008875003200340054029803e00441188c6522822014436919520e5007e00f8047013204a4060804500123f5c69c80a92836003c0588f88803f011c04c81290182096c0048621008a3f5c69c941b003e003c300860b052900368398fd1080a59ecacb400b80fe172c00292d70022553c40291fd054a319400c912f1516002c0c68a8309465adc86c869721b9001601080110032001400696c925ae00a410b954f054a2354400402980220064010843116b2008c002800d2d92456c0c692d7005200ac18794af0bd20a8c108954f18ca20148fe80490082010c55287ab095e5adc86e4043894604c2020caa709422afa014caa300520a8418794af0bd252b40328138805301a4038400d800a10c45ac8023001a22fc480806925ae446488d829d017203a2006c45b051a035c88c912514d2439a002c00d16b21a2c96b8fe1000a0c7c43b911b2cf65b2486e400d88622d64011800d0c4200ac01496c9031a2aec55186fd042e56a4308825d05e231943f788090dc2118c8c3820b04121cac0b193888053184400686210056085cad4825d05e231943f7880910021b848c3820902c6163c45b8fdb000a234c12e8447051e4f5406e84c280430064008804100b200847ac861104ba00a45ac8f650d1606c405385631ea23e344698c99023220bc78087811e5900a6308802b00aa3d84340804324ed00860108059005600a402a92f100c23cf2014c0590d0e194c0108b5900a200a4386804c80533ce4223877f0362029c2d38f3700d63c2c4698119105e1e0479440218052016496b802105763d4a010d2d70052014ca7d80590082017c010929880bf18247a88f591e0208bca2c402984d610c4020802916b2014ca7d8cad29aa240402c8653019a0c84b57842d2b4e025407986070e3e017ca2c847b10d20a1400a8b772cea38a202fcf4f1ea23bf47ab8687098e152c084405980820164031806712024b5c7a8805f1ea610c45ac82a1053a02e47ab80230a5a05140a3869d0e1a2b0463d8adb0e86019425182f280cf018c02c804100ce01bc45f828c80df3d4402f8f5280cf010445f845a80c7016496b8f5480b3010402c8ef300a653ec656890109ba00ac033843116b21854150829d017212e42a08147290253fc3a1864704ca018c36b824905dd019e777805f1de1016626e804100ce29a4a2c847b00ee22fc438886f051a49348c68059225e3f82033cf3f28b211ec45f886f051a463479e912f058101060158045008202cc033806f0976150ca2c847b290221bc3a1918d00e601d479f94e111ea372402482d51e7a0b042b4808280eb5b240ae84051ece44bc3a38f6880e701040338ff700df01bc263807300ea3b9c12f8405010244bc7ab407580ea097c0ae8f5480e701cc03ad2d71e6d01ce12f96c91ea501be035805304be53ec77e406b9e6e326477c40678082002c79c404180823bb202ccf5b00420b82024c43116b20a848ad829d09720ab42a094810bd21d0ca564041808200ac9eb887710d64b5c3304045a5ae011458286b9059e0124218845f003215a40a58cc30e3602d2024c00100b245fc02280fd160a019c54a8457009248746844067a43a0064677404983fa2c148bf8a990d2e012402280fd0056487467d8d11019e4b1c67f4059960a45fc5404049808e02642e9917f008a2c140a0813f08c201bc0fe8a99018a288a022c01919862c1435c82cf05ba45fc54989ff008a016469b8d3b011229a4540871d080a34aa022c6cb008e174c01a86b905b6006436386cd29f6136c08285a50066330c0618b05007a45fc5498a9715021234046970d1c29010e2c18621003e3bba01cc02700e900b60578039003e015c00c805500ce01ac02380c1006a))) (q (ReplayFast.packedGroup 3 0x260049118800f00040028019008e53ec001843116b2008c03c800b000e00247eb40078002001400c804729f6000c2188b59004601e4005800d0132047c060825b000e15440078011014200f403e8eec802311ec77680e31dcd003e2a8847b005e493c70988711166003c06794ff0192405481b8419083a1a74b53400f814200f403e8f76800f3f840038f691e820f2c9b593e6800f150c23d8d8b1c26406a002c011000210c400c8b590046001c00285cb001e3f447ec870d0d3a2aec3bf8fd701722ada007c0070042000400280150b9612045ac847b259a01b45118101007600e418994fb142a2a6a003c02b0002) (q (ReplayFast.packedGroup 2 0xe02b80050006006a002d2d7000a144c2b3809e800b4b5c06c80db010e1d9400292d70381001696b80190025000e96b8001803200042188b59004600140238003013253ec03c811f001600340038009001e3bbc23d80111fc200dc819401188f6150c6c5901721d2525ca188084801f44948738d8b1ec5) (ReplayFast.packedGroup 0 0x60004001804b015d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39391 : (runProg 6 (evenMask 217) (s39391,get4 s39391 0) p39391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h71 h72 h74 h80 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s39391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z7335,(R u1 Z3 1)⟩,⟨Z1041,(R (R Z4760 u8 8) u72 72),Z1041,Z1041⟩,⟨(R Z1814 u103 103),(R Z5703 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2697,Z6663,Z2697,Z2697⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3661,Z7560,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1222 u8 8),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5849 u120 120),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2863,Z6794,Z2863,Z2863⟩⟩,⟨⟨Z680,Z3874,Z7811,Z680⟩,⟨(R u27 Z1404 27),(R Z5117 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2369,Z6083,Z2369,Z2369⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6928,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z914,(R Z4408 u120 120),Z914,Z914⟩,⟨Z1545,Z5400,Z1545,Z1545⟩,⟨(R u34 Z2551 34),Z6370,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3220,(R (R Z7203 u10 10) u74 74),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3496,Z7373,(R u65 Z33 65)⟩,⟨(R u21 Z1103 21),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1890 101),(R Z5747 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2753,Z6693,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3729,Z7673,Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4877 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2226 44),Z5930,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2879,Z6830,Z2879,Z2879⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R (R Z4004 u8 8) u72 72),Z7842,(R (R Z749 u7 7) u16 16)⟩,⟨Z1470,(R Z5155 u36 36),Z1470,Z1470⟩,⟨Z2404,(R (R Z6185 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3105,Z6977,Z3105,Z3105⟩⟩,⟨⟨Z933,Z4532,Z933,Z933⟩,⟨(R u91 Z1580 91),(R Z5450 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2590 u98 98),Z6469,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3264,(R (R Z7235 u10 10) u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,Z7396,(R u1 Z92 1)⟩,⟨Z1135,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1135,Z1135⟩,⟨(R u37 Z1961 37),(R (R Z5770 u36 36) u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2797,Z6720,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z555 91),Z3787,Z7723,(R u91 Z555 91)⟩,⟨(R Z1357 u74 74),(R (R Z4903 u8 8) u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2285 37),Z5976,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2938 121),Z6862,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4104,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1508,Z5315,Z1508,Z1508⟩,⟨Z2435,(R (R Z6220 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3155,Z7008,Z3155,Z3155⟩⟩,⟨⟨Z995,(R Z4636 u120 120),Z995,Z995⟩,⟨(R Z1629 u16 16),Z5492,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2641,Z6578,Z2641,Z2641⟩,⟨Z3280,(R (R Z7263 u10 10) u74 74),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3615,Z7537,(R (R Z166 u8 8) u36 36)⟩,⟨Z1181,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1181,Z1181⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z5793,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z2827,(R (R Z6759 u10 10) u74 74),Z2827,Z2827⟩⟩,⟨⟨(R Z642 u5 5),Z3829,Z7788,(R Z642 u5 5)⟩,⟨(R u91 Z1388 91),Z5081,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R (R Z6036 u10 10) u74 74),Z2339,Z2339⟩,⟨(R u57 Z2954 57),(R (R Z6903 u10 10) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4256,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1527,(R Z5373 u36 36),Z1527,Z1527⟩,⟨(R u80 Z2471 80),Z6272,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3196,Z7031,Z3196,Z3196⟩⟩,⟨⟨Z1025,(R Z4716 u120 120),Z1025,Z1025⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5611 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2670 u36 36),Z6614,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R Z3312 u120 120),(R (R Z7286 u10 10) u74 74),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3378,Z7341,(R u1 Z10 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1854,(R Z5710 u36 36),Z1854,Z1854⟩,⟨(R u37 Z2703 37),Z6669,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z290,Z3668,Z7565,Z290⟩,⟨Z1228,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1228,Z1228⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5854,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2867,Z6800,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z699 80),Z3880,Z7815,(R u80 Z699 80)⟩,⟨(R u91 Z1424 91),Z5129,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2377,Z6090,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6948,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z921,Z4436,Z921,Z921⟩,⟨Z1549,Z5406,Z1549,Z1549⟩,⟨(R u34 Z2558 34),Z6385,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3239,(R (R Z7209 u10 10) u74 74),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,Z7383,(R u1 Z38 1)⟩,⟨Z1107,(R (R Z4794 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1899 101),Z5751,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2764,Z6698,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z450 65),Z3746,Z7678,(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),Z5951,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2918 57),Z6848,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u80 (R u71 Z755 71) 80),(R (R Z4020 u8 8) u72 72),Z7847,(R u80 (R u71 Z755 71) 80)⟩,⟨(R Z1495 u85 85),Z5180,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2414,(R (R Z6192 u10 10) u74 74),Z2414,Z2414⟩,⟨(R u57 Z3117 57),Z6983,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1590 91),Z5462,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z6476,Z2594,Z2594⟩,⟨Z3268,(R (R Z7240 u10 10) u74 74),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,Z7504,(R u65 Z116 65)⟩,⟨Z1139,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1139,Z1139⟩,⟨Z2011,(R Z5774 u36 36),Z2011,Z2011⟩,⟨(R Z2801 u120 120),Z6726,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z565,Z3813,Z7770,Z565⟩,⟨(R u27 Z1368 27),(R Z5013 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2304 101),Z5994,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2942 121),Z6872,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4140,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1512,(R Z5323 u120 120),Z1512,Z1512⟩,⟨(R u44 Z2440 44),(R (R Z6226 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3173,Z7013,Z3173,Z3173⟩⟩,⟨⟨Z1007,Z4668,Z1007,Z1007⟩,⟨(R u80 Z1642 80),(R Z5538 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2646,Z6586,Z2646,Z2646⟩,⟨Z3284,(R (R Z7268 u10 10) u74 74),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z177,Z3632,Z7542,Z177⟩,⟨(R u71 Z1193 71),(R (R Z4844 u8 8) u72 72),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u121 Z2093 121),Z5804,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2832,(R (R Z6763 u10 10) u74 74),Z2832,Z2832⟩⟩,⟨⟨Z647,Z3839,Z7793,Z647⟩,⟨(R u91 Z1392 91),Z5085,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z6054,Z2348,Z2348⟩,⟨(R u121 Z2974 121),(R (R Z6909 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4300 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1533,(R Z5377 u36 36),Z1533,Z1533⟩,⟨(R u80 Z2481 80),Z6280,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3200,Z7036,Z3200,Z3200⟩⟩,⟨⟨Z1029,(R (R Z4733 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5661,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2676,Z6619,Z2676,Z2676⟩,⟨(R Z3316 u120 120),(R (R Z7290 u10 10) u74 74),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,Z7362,(R u65 Z21 65)⟩,⟨Z1095,(R (R Z4776 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1867 u98 98),(R Z5716 u36 36),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6674,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3691,Z7654,(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1248 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2211,(R Z5870 u120 120),Z2211,Z2211⟩,⟨Z2871,Z6804,Z2871,Z2871⟩⟩,⟨⟨Z706,Z3886,Z7834,Z706⟩,⟨(R u91 Z1428 91),Z5136,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2381,Z6098,Z2381,Z2381⟩,⟨Z3089,Z6954,Z3089,Z3089⟩⟩,⟨⟨Z925,Z4464,Z925,Z925⟩,⟨(R u27 Z1554 27),(R Z5414 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2568,Z6393,Z2568,Z2568⟩,⟨Z3247,(R (R Z7213 u10 10) u74 74),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3521,Z7387,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1111,(R (R Z4800 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1934 101),(R Z5756 u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2776 u38 38),Z6706,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u27 Z528 27),Z3754,Z7699,(R u27 Z528 27)⟩,⟨Z1329,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1329,Z1329⟩,⟨(R u44 Z2242 44),Z5956,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2930 121),Z6853,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z760 80),(R (R (R Z4036 u8 8) u72 72) u120 120),Z7851,(R u80 Z760 80)⟩,⟨Z1500,(R Z5189 u120 120),Z1500,Z1500⟩,⟨Z2421,(R (R Z6203 u10 10) u74 74),Z2421,Z2421⟩,⟨(R u121 Z3136 121),Z6990,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4576 u36 36) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),(R Z5468 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2618,Z6510,Z2618,Z2618⟩,⟨Z3272,(R (R Z7245 u10 10) u74 74),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3579,Z7510,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1143 u85 85),(R (R Z4831 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5778 u36 36),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2805 u120 120),Z6730,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u80 Z608 80),Z3818,Z7774,(R u80 Z608 80)⟩,⟨(R u91 Z1379 91),Z5022,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),Z6006,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2946,Z6877,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z4176 u120 120),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1516,(R Z5348 u120 120),Z1516,Z1516⟩,⟨(R u44 Z2447 44),(R (R Z6232 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3180,Z7023,Z3180,Z3180⟩⟩,⟨⟨Z1013,Z4684,Z1013,Z1013⟩,⟨Z1647,(R Z5588 u36 36),Z1647,Z1647⟩,⟨Z2651,Z6594,Z2651,Z2651⟩,⟨Z3296,(R (R Z7278 u10 10) u74 74),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z187,Z3639,Z7552,Z187⟩,⟨Z1203,(R (R Z4848 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u121 Z2106 121),(R Z5813 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6770,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z657,Z3859,Z7803,Z657⟩,⟨(R u27 Z1396 27),(R Z5092 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),Z6068,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z6914 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z898,Z4320,Z898,Z898⟩,⟨Z1537,Z5382,Z1537,Z1537⟩,⟨(R u57 Z2499 57),Z6290,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3205,(R (R Z7179 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨Z1033,(R (R Z4748 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z5666 u36 36),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2683,Z6625,Z2683,Z2683⟩,⟨Z3326,Z7312,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z7367,(R u65 Z26 65)⟩,⟨(R u21 Z1099 21),(R (R Z4783 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1879 37),(R Z5734 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),Z6682,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3697,Z7661,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z4872 u8 8) u72 72) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2220 u108 108),Z5898,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2875,Z6823,Z2875,Z2875⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z3988 u8 8) u72 72),Z7838,(R u80 Z713 80)⟩,⟨Z1447,(R Z5148 u36 36),Z1447,Z1447⟩,⟨Z2389,(R (R Z6171 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3100,Z6971,Z3100,Z3100⟩⟩,⟨⟨Z929,(R Z4500 u120 120),Z929,Z929⟩,⟨(R u27 Z1565 27),(R Z5439 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,Z6400,Z2580,Z2580⟩,⟨Z3259,(R (R Z7230 u10 10) u74 74),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3545,Z7391,(R (R Z87 u74 74) u98 98)⟩,⟨Z1115,(R (R Z4804 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1941 101),(R Z5760 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2784,(R (R Z6714 u10 10) u74 74),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z546 91),Z3776,Z7703,(R u91 Z546 91)⟩,⟨Z1348,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1348,Z1348⟩,⟨Z2276,Z5966,Z2276,Z2276⟩,⟨(R u121 Z2934 121),Z6858,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4052,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1504,(R (R Z5273 u36 36) u120 120),Z1504,Z1504⟩,⟨(R Z2430 u103 103),(R (R Z6212 u10 10) u74 74),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3143 121),Z7004,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4596,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1617,Z5474,Z1617,Z1617⟩,⟨Z2627,Z6525,Z2627,Z2627⟩,⟨Z3276,(R (R Z7259 u10 10) u74 74),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z141,Z3602,Z7531,Z141⟩,⟨Z1147,(R (R Z4835 u8 8) u72 72),Z1147,Z1147⟩,⟨(R (R Z2058 u103 103) u120 120),(R (R Z5784 u36 36) u120 120),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨Z2811,(R (R Z6753 u10 10) u74 74),Z2811,Z2811⟩⟩,⟨⟨Z628,Z3823,Z7784,Z628⟩,⟨(R u91 Z1383 91),Z5039,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z6022,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2950 57),Z6881,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4204,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1520,(R Z5359 u120 120),Z1520,Z1520⟩,⟨Z2464,Z6262,Z2464,Z2464⟩,⟨Z3188,Z7027,Z3188,Z3188⟩⟩,⟨⟨Z1018,Z4700,Z1018,Z1018⟩,⟨(R u80 Z1651 80),Z5596,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2658,Z6606,Z2658,Z2658⟩,⟨Z3303,(R (R Z7282 u10 10) u74 74),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z191,Z3645,Z7556,Z191⟩,⟨Z1212,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1212,Z1212⟩,⟨(R u44 (R u34 Z2119 34) 44),Z5829,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R Z2858 u103 103),Z6775,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z669 u69 69),Z3864,Z7807,(R Z669 u69 69)⟩,⟨(R u27 Z1400 27),Z5099,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2365,Z6072,Z2365,Z2365⟩,⟨(R u121 Z2982 121),Z6923,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z907,(R Z4356 u120 120),Z907,Z907⟩,⟨Z1541,Z5390,Z1541,Z1541⟩,⟨(R u121 Z2532 121),Z6358,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3209,(R (R Z7184 u10 10) u74 74),Z3209,Z3209⟩⟩,⟨⟨Z1037,(R (R Z4756 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1801,(R Z5689 u120 120),Z1801,Z1801⟩,⟨Z2693,Z6654,Z2693,Z2693⟩,⟨Z3351,Z7317,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z7337,(R u1 Z5 1)⟩,⟨(R u21 Z1051 21),(R (R Z4761 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1817 u103 103),(R Z5704 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2698 u120 120),Z6664,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3663,Z7561,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1224 u8 8),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5850,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2864,Z6795,Z2864,Z2864⟩⟩,⟨⟨Z681,Z3875,Z7812,Z681⟩,⟨(R u91 Z1421 91),Z5125,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z6084,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6930,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z916,Z4424,Z916,Z916⟩,⟨Z1546,Z5403,Z1546,Z1546⟩,⟨(R u34 Z2553 34),Z6372,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3233,(R (R Z7204 u10 10) u74 74),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3508,Z7374,(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1104 21),(R (R Z4790 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1891 101),(R Z5748 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2754,Z6694,Z2754,Z2754⟩⟩,⟨⟨(R Z429 u10 10),Z3742,Z7674,(R Z429 u10 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2227 44),Z5938,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2884,Z6833,Z2884,Z2884⟩⟩,⟨⟨(R u80 Z751 80),(R (R Z4008 u8 8) u72 72),Z7843,(R u80 Z751 80)⟩,⟨Z1476,Z5158,Z1476,Z1476⟩,⟨Z2406,(R (R Z6186 u10 10) u74 74),Z2406,Z2406⟩,⟨(R u57 Z3106 57),Z6978,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z934,Z4536,Z934,Z934⟩,⟨(R u91 Z1584 91),Z5452,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2591 u98 98),Z6470,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3265,(R (R Z7236 u10 10) u74 74),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7397,(R u1 Z103 1)⟩,⟨Z1136,(R (R Z4810 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1969 37),(R Z5771 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2798,Z6722,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z557 91),Z3799,Z7725,(R u91 Z557 91)⟩,⟨(R Z1358 u74 74),(R Z4981 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2287 37),Z5982,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2939 121),Z6869,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4108 u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1509,Z5316,Z1509,Z1509⟩,⟨(R u44 Z2436 44),(R (R Z6222 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3158,Z7010,Z3158,Z3158⟩⟩,⟨⟨Z1001,Z4648,Z1001,Z1001⟩,⟨(R Z1631 u16 16),(R Z5503 u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2642,Z6580,Z2642,Z2642⟩,⟨Z3281,(R (R Z7264 u10 10) u74 74),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3616,Z7538,(R (R Z167 u8 8) u36 36)⟩,⟨(R u71 Z1182 71),(R (R Z4840 u8 8) u72 72),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u57 Z2067 57),Z5796,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2829,(R (R Z6760 u10 10) u74 74),Z2829,Z2829⟩⟩,⟨⟨(R Z643 u5 5),Z3830,Z7789,(R Z643 u5 5)⟩,⟨(R u91 Z1389 91),Z5082,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,Z6038,Z2341,Z2341⟩,⟨(R u57 Z2955 57),(R (R Z6905 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4264,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1528,(R Z5374 u36 36),Z1528,Z1528⟩,⟨Z2475,Z6274,Z2475,Z2475⟩,⟨Z3197,Z7032,Z3197,Z3197⟩⟩,⟨⟨Z1026,(R Z4720 u120 120),Z1026,Z1026⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5615 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2671 u36 36),Z6616,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3313,(R (R Z7287 u10 10) u74 74),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7344,(R u1 Z15 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4765 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1863,(R Z5711 u36 36),Z1863,Z1863⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6670,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3670,Z7566,(R (R Z294 u69 69) u72 72)⟩,⟨Z1229,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z1229,Z1229⟩,⟨Z2170,(R Z5857 u120 120),Z2170,Z2170⟩,⟨Z2868,Z6801,Z2868,Z2868⟩⟩,⟨⟨(R u80 Z700 80),Z3881,Z7816,(R u80 Z700 80)⟩,⟨(R u91 Z1425 91),Z5131,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2378,Z6092,Z2378,Z2378⟩,⟨Z3052,Z6950,Z3052,Z3052⟩⟩,⟨⟨Z922,Z4448,Z922,Z922⟩,⟨Z1550,(R Z5408 u120 120),Z1550,Z1550⟩,⟨(R u34 Z2560 34),Z6386,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3240,(R (R Z7210 u10 10) u74 74),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3515,Z7384,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1108,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1108,Z1108⟩,⟨(R u101 Z1901 101),(R Z5753 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2766,Z6700,Z2766,Z2766⟩⟩,⟨⟨(R Z455 u74 74),Z3747,Z7680,(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4886 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),Z5953,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2923 57),Z6850,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4024 u8 8) u72 72),Z7848,(R u80 Z757 80)⟩,⟨Z1496,(R Z5183 u120 120),Z1496,Z1496⟩,⟨Z2415,(R (R Z6198 u10 10) u74 74),Z2415,Z2415⟩,⟨(R u57 Z3118 57),Z6986,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z945 27),(R Z4556 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1591 91),(R Z5464 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,Z6478,Z2600,Z2600⟩,⟨Z3269,(R (R Z7242 u10 10) u74 74),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,Z7506,(R u65 Z117 65)⟩,⟨Z1140,(R (R Z4826 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z5775 u36 36) u120 120),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2802 u120 120),Z6727,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u44 Z574 44),Z3814,Z7771,(R u44 Z574 44)⟩,⟨(R u27 Z1371 27),(R Z5014 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2307 101),Z5996,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2943 121),Z6873,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4144,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1513,Z5325,Z1513,Z1513⟩,⟨(R u44 Z2441 44),(R (R Z6228 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3174,Z7014,Z3174,Z3174⟩⟩,⟨⟨Z1008,Z4672,Z1008,Z1008⟩,⟨Z1643,(R Z5545 u36 36),Z1643,Z1643⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3291,(R (R Z7269 u10 10) u74 74),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z181,Z3633,Z7543,Z181⟩,⟨(R u71 Z1194 71),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u121 Z2096 121),Z5806,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2845,Z6765,Z2845,Z2845⟩⟩,⟨⟨Z648,Z3841,Z7794,Z648⟩,⟨(R u91 Z1393 91),Z5089,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z6056,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z6911 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z883,Z4304,Z883,Z883⟩,⟨Z1534,(R (R Z5378 u36 36) u120 120),Z1534,Z1534⟩,⟨(R Z2482 u108 108),Z6286,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3201,(R (R Z7174 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z1030,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1030,Z1030⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5662,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2677,Z6620,Z2677,Z2677⟩,⟨Z3317,(R (R Z7291 u10 10) u74 74),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,Z7364,(R u65 Z22 65)⟩,⟨(R u21 Z1096 21),(R (R Z4777 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5721 u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6676,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3692,Z7655,(R Z298 u69 69)⟩,⟨(R Z1249 u120 120),(R (R Z4868 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2214,(R Z5871 u120 120),Z2214,Z2214⟩,⟨Z2872,Z6805,Z2872,Z2872⟩⟩,⟨⟨Z707,(R (R Z3976 u8 8) u72 72),Z7835,Z707⟩,⟨(R u91 Z1429 91),Z5137,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z6100,Z2382,Z2382⟩,⟨Z3093,Z6955,Z3093,Z3093⟩⟩,⟨⟨Z926,Z4468,Z926,Z926⟩,⟨(R u27 Z1558 27),Z5431,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2571,Z6394,Z2571,Z2571⟩,⟨Z3251,(R (R Z7214 u10 10) u74 74),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,Z7388,(R u65 Z62 65)⟩,⟨Z1112,(R (R Z4801 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1935 101),(R (R Z5757 u36 36) u120 120),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z2777 u38 38),Z6708,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),Z3756,Z7700,(R u27 Z531 27)⟩,⟨(R Z1330 u10 10),(R (R Z4891 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5961 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2931 121),Z6854,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4040 u8 8) u72 72),Z7852,(R u71 Z761 71)⟩,⟨Z1501,Z5199,Z1501,Z1501⟩,⟨Z2424,(R (R Z6204 u10 10) u74 74),Z2424,Z2424⟩,⟨(R u121 Z3137 121),Z6991,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z973 91),(R Z4584 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2621,Z6517,Z2621,Z2621⟩,⟨Z3273,(R (R Z7246 u10 10) u74 74),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3589,Z7513,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1144 u85 85),(R (R Z4832 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z5779 u36 36) u120 120),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2806,(R (R Z6748 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3820,Z7775,(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1380 91),Z5026,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z6014,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4180,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1517,(R Z5353 u36 36),Z1517,Z1517⟩,⟨Z2449,Z6237,Z2449,Z2449⟩,⟨Z3181,Z7024,Z3181,Z3181⟩⟩,⟨⟨Z1014,Z4688,Z1014,Z1014⟩,⟨(R u80 Z1648 80),Z5592,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2652,Z6596,Z2652,Z2652⟩,⟨Z3297,(R (R Z7279 u10 10) u74 74),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3641,Z7553,(R Z188 u72 72)⟩,⟨Z1206,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1206,Z1206⟩,⟨(R u121 Z2109 121),Z5816,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6771,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3860,Z7804,(R Z665 u69 69)⟩,⟨(R u27 Z1397 27),Z5093,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2355 u38 38),Z6069,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z6915 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z901,Z4324,Z901,Z901⟩,⟨Z1538,Z5383,Z1538,Z1538⟩,⟨(R u121 Z2516 121),Z6354,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3206,(R (R Z7180 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨Z1034,(R (R Z4752 u8 8) u72 72),Z1034,Z1034⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5668 u36 36) u120 120),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2687,Z6626,Z2687,Z2687⟩,⟨Z3327,Z7314,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z7369,(R u65 Z27 65)⟩,⟨(R u21 Z1100 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1880 37),Z5735,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2738 101),Z6686,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3699,Z7662,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4873 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2221 u108 108),Z5910,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2876,Z6824,Z2876,Z2876⟩⟩,⟨⟨Z717,(R (R Z3992 u8 8) u72 72),Z7839,Z717⟩,⟨(R u21 Z1455 21),(R Z5151 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2392,(R (R Z6172 u10 10) u74 74),Z2392,Z2392⟩,⟨(R Z3101 u108 108),Z6973,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z930,Z4512,Z930,Z930⟩,⟨(R u27 Z1566 27),Z5441,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2582,Z6449,Z2582,Z2582⟩,⟨Z3260,(R (R Z7232 u10 10) u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z7392,Z88⟩,⟨Z1132,(R (R Z4806 u8 8) u72 72),Z1132,Z1132⟩,⟨(R Z1957 u98 98),(R Z5761 u36 36),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2786,Z6715,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z548 91),Z3780,Z7718,(R u91 Z548 91)⟩,⟨(R Z1354 u74 74),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2278 37),Z5973,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2935 121),Z6859,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4080,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1505,Z5282,Z1505,Z1505⟩,⟨(R Z2432 u103 103),(R (R Z6214 u10 10) u74 74),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3144 121),Z7005,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z982 91),(R Z4608 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1621,Z5475,Z1621,Z1621⟩,⟨Z2630,Z6526,Z2630,Z2630⟩,⟨Z3277,(R (R Z7260 u10 10) u74 74),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3603,Z7533,(R (R Z163 u8 8) u36 36)⟩,⟨Z1148,(R (R Z4836 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R Z5785 u36 36) u120 120),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z2813,(R (R Z6755 u10 10) u74 74),Z2813,Z2813⟩⟩,⟨⟨Z634,Z3824,Z7785,Z634⟩,⟨(R u91 Z1384 91),(R Z5051 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,Z6026,Z2325,Z2325⟩,⟨(R u57 Z2951 57),Z6882,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4220,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1524,(R Z5363 u36 36),Z1524,Z1524⟩,⟨(R u80 Z2465 80),Z6264,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3192,Z7028,Z3192,Z3192⟩⟩,⟨⟨Z1019,Z4704,Z1019,Z1019⟩,⟨(R u80 Z1652 80),Z5606,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2660,Z6608,Z2660,Z2660⟩,⟨Z3306,(R (R Z7283 u10 10) u74 74),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3647,Z7557,(R Z192 u72 72)⟩,⟨Z1214,(R (R Z4856 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z5832 u120 120),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2860,Z6776,Z2860,Z2860⟩⟩,⟨⟨(R Z670 u69 69),Z3866,Z7808,(R Z670 u69 69)⟩,⟨(R u27 Z1401 27),Z5100,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2366,Z6078,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6924,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z908,Z4360,Z908,Z908⟩,⟨Z1542,Z5391,Z1542,Z1542⟩,⟨Z2537,Z6366,Z2537,Z2537⟩,⟨Z3210,(R (R Z7185 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1038,(R (R Z4757 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1811,Z5691,Z1811,Z1811⟩,⟨(R Z2694 u120 120),Z6656,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3352,Z7318,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,Z7338,(R u1 Z6 1)⟩,⟨(R u21 Z1055 21),(R (R Z4762 u8 8) u72 72),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1850,Z5707,Z1850,Z1850⟩,⟨(R Z2699 u120 120),Z6666,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3665,Z7562,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1225 u8 8),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5851,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2865,Z6797,Z2865,Z2865⟩⟩,⟨⟨Z691,Z3876,Z7813,Z691⟩,⟨(R u91 Z1422 91),Z5127,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2375,Z6086,Z2375,Z2375⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6931,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z918,Z4428,Z918,Z918⟩,⟨Z1547,(R Z5404 u120 120),Z1547,Z1547⟩,⟨Z2554,Z6378,Z2554,Z2554⟩,⟨Z3234,(R (R Z7206 u10 10) u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z35,Z3509,Z7375,Z35⟩,⟨(R u21 Z1105 21),(R (R Z4791 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1892 101),(R Z5749 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2755,Z6696,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z443 65),Z3743,Z7675,(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4880 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2229 44),Z5946,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2885,Z6835,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u71 Z752 71) 80),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7844,(R u80 (R u71 Z752 71) 80)⟩,⟨Z1489,(R Z5174 u120 120),Z1489,Z1489⟩,⟨Z2407,(R (R Z6189 u10 10) u74 74),Z2407,Z2407⟩,⟨(R u57 Z3110 57),Z6979,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z935,(R Z4540 u120 120),Z935,Z935⟩,⟨(R u91 Z1585 91),(R Z5454 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2592 u98 98),Z6472,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3266,(R (R Z7237 u10 10) u74 74),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3568,Z7501,(R u1 Z104 1)⟩,⟨Z1137,(R (R Z4811 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1970 37),(R Z5772 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2799,Z6723,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z558 91),Z3810,Z7728,(R u91 Z558 91)⟩,⟨(R u27 Z1362 27),(R Z5008 u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2290 37),Z5984,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2940 121),Z6870,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4124,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1510,(R Z5317 u36 36),Z1510,Z1510⟩,⟨Z2437,(R (R Z6224 u10 10) u74 74),Z2437,Z2437⟩,⟨Z3160,Z7011,Z3160,Z3160⟩⟩,⟨⟨Z1002,Z4652,Z1002,Z1002⟩,⟨(R u80 Z1635 80),(R Z5504 u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2644,Z6582,Z2644,Z2644⟩,⟨Z3282,(R (R Z7266 u10 10) u74 74),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z175,Z3619,Z7540,Z175⟩,⟨Z1183,(R (R Z4842 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u57 Z2070 57),Z5799,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2830,(R (R Z6761 u10 10) u74 74),Z2830,Z2830⟩⟩,⟨⟨(R Z644 u5 5),Z3833,Z7790,(R Z644 u5 5)⟩,⟨(R u91 Z1390 91),Z5083,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨(R u57 Z2956 57),(R (R Z6906 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4292,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1530,(R Z5375 u36 36),Z1530,Z1530⟩,⟨(R u80 Z2476 80),Z6276,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3198,Z7033,Z3198,Z3198⟩⟩,⟨⟨Z1027,Z4724,Z1027,Z1027⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z5649 u120 120),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2672 u36 36),Z6617,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R Z3314 u120 120),(R (R Z7288 u10 10) u74 74),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3410,Z7349,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4766 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5713 u36 36) u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u37 Z2712 37),Z6672,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3689,Z7640,(R (R Z295 u69 69) u72 72)⟩,⟨Z1232,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1232,Z1232⟩,⟨(R u44 Z2175 44),(R Z5863 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2869,Z6802,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z701 80),Z3883,Z7817,(R u80 Z701 80)⟩,⟨(R u91 Z1426 91),(R Z5134 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2379,Z6094,Z2379,Z2379⟩,⟨(R u44 Z3069 44),Z6951,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z923,(R Z4456 u120 120),Z923,Z923⟩,⟨Z1551,Z5409,Z1551,Z1551⟩,⟨(R u34 Z2561 34),Z6388,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3245,(R (R Z7211 u10 10) u74 74),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7385,(R u1 Z41 1)⟩,⟨Z1109,(R (R Z4796 u8 8) u72 72),Z1109,Z1109⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z5754 u36 36),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2768,Z6702,Z2768,Z2768⟩⟩,⟨⟨(R u27 Z518 27),Z3749,Z7682,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4887 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),Z5954,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2927 57),Z6851,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u80 (R u71 Z758 71) 80),(R (R Z4028 u8 8) u72 72),Z7849,(R u80 (R u71 Z758 71) 80)⟩,⟨(R Z1498 u85 85),Z5184,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2418,(R (R Z6201 u10 10) u74 74),Z2418,Z2418⟩,⟨(R u57 Z3124 57),Z6988,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u27 Z954 27),(R Z4560 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1592 91),(R Z5466 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2606,Z6480,Z2606,Z2606⟩,⟨Z3270,(R (R Z7243 u10 10) u74 74),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,Z7507,(R u65 Z118 65)⟩,⟨Z1141,(R (R Z4827 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5776 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2803 u120 120),Z6728,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u44 Z585 44),Z3816,Z7772,(R u44 Z585 44)⟩,⟨(R u27 Z1377 27),(R Z5018 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z5998,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2944 121),Z6875,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4160,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1514,(R Z5336 u120 120),Z1514,Z1514⟩,⟨Z2443,(R (R Z6229 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3178,Z7015,Z3178,Z3178⟩⟩,⟨⟨Z1011,Z4676,Z1011,Z1011⟩,⟨(R u80 Z1644 80),(R Z5583 u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2648,Z6590,Z2648,Z2648⟩,⟨Z3293,(R (R Z7270 u10 10) u74 74),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z182,Z3635,Z7544,Z182⟩,⟨(R Z1196 u85 85),(R (R Z4846 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2100 121),(R Z5811 u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2847,Z6767,Z2847,Z2847⟩⟩,⟨⟨Z650,Z3854,Z7795,Z650⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R Z2351 u38 38),Z6058,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2976 121),(R (R Z6912 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z894,Z4308,Z894,Z894⟩,⟨Z1535,(R Z5379 u36 36),Z1535,Z1535⟩,⟨(R u57 Z2490 57),Z6288,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3202,(R (R Z7176 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨Z1031,(R (R Z4742 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1765,(R Z5663 u36 36),Z1765,Z1765⟩,⟨Z2681,Z6622,Z2681,Z2681⟩,⟨Z3321,(R (R Z7292 u10 10) u74 74),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3447,Z7365,(R u65 Z23 65)⟩,⟨(R u21 Z1097 21),(R (R Z4781 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1869 u108 108),Z5723,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2729 101),Z6678,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u71 Z343 71),Z3694,Z7656,(R u71 Z343 71)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4869 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2217 u108 108),Z5874,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2873,Z6820,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z3980 u8 8) u72 72),Z7836,(R u80 Z711 80)⟩,⟨(R u91 Z1430 91),(R Z5144 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2383,(R (R Z6169 u10 10) u74 74),Z2383,Z2383⟩,⟨Z3096,Z6956,Z3096,Z3096⟩⟩,⟨⟨Z927,Z4472,Z927,Z927⟩,⟨(R u27 Z1559 27),Z5432,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,Z6396,Z2574,Z2574⟩,⟨Z3257,(R (R Z7227 u10 10) u74 74),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,Z7389,(R u65 Z64 65)⟩,⟨Z1113,(R (R Z4802 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1939 101),(R Z5758 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2778 u38 38),Z6710,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3763,Z7701,(R u91 Z541 91)⟩,⟨(R Z1331 u10 10),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z5962 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2932 121),Z6855,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4044 u8 8) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1502,Z5201,Z1502,Z1502⟩,⟨Z2427,(R (R Z6209 u10 10) u74 74),Z2427,Z2427⟩,⟨(R u121 Z3138 121),Z7001,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z977 91),(R Z4588 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1606,(R Z5470 u36 36),Z1606,Z1606⟩,⟨Z2623,Z6518,Z2623,Z2623⟩,⟨Z3274,(R (R Z7247 u10 10) u74 74),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,Z7519,(R u65 Z129 65)⟩,⟨(R Z1145 u85 85),(R (R Z4833 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5780 u36 36),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2807,(R (R Z6750 u10 10) u74 74),Z2807,Z2807⟩⟩,⟨⟨Z618,Z3821,Z7782,Z618⟩,⟨(R u91 Z1381 91),Z5029,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),Z6016,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2948 57),Z6879,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z826 80),Z4184,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1518,Z5354,Z1518,Z1518⟩,⟨(R u44 Z2452 44),Z6238,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3186,Z7025,Z3186,Z3186⟩⟩,⟨⟨Z1015,Z4692,Z1015,Z1015⟩,⟨(R u80 Z1649 80),(R Z5594 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2654,Z6598,Z2654,Z2654⟩,⟨Z3300,(R (R Z7280 u10 10) u74 74),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3642,Z7554,(R Z189 u72 72)⟩,⟨Z1208,(R (R Z4850 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2112,(R Z5819 u120 120),Z2112,Z2112⟩,⟨(R (R Z2856 u103 103) u120 120),Z6773,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z666 u69 69),Z3861,Z7805,(R Z666 u69 69)⟩,⟨(R u27 Z1398 27),Z5095,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,Z6070,Z2358,Z2358⟩,⟨(R u121 Z2980 121),(R (R Z6916 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z904,Z4344,Z904,Z904⟩,⟨Z1539,Z5384,Z1539,Z1539⟩,⟨(R u121 Z2525 121),Z6356,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3207,(R (R Z7182 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z1035,(R (R Z4753 u8 8) u72 72),Z1035,Z1035⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5670 u36 36),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2688,Z6627,Z2688,Z2688⟩,⟨Z3339,Z7315,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,Z7371,(R u65 Z31 65)⟩,⟨(R u21 Z1101 21),(R (R Z4787 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1885 37),Z5736,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),Z6688,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3726,Z7663,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1254,(R (R Z4874 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2222,Z5918,Z2222,Z2222⟩,⟨Z2877,Z6825,Z2877,Z2877⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z3996 u8 8) u72 72),Z7840,(R Z722 u74 74)⟩,⟨(R u21 Z1461 21),(R (R Z5153 u36 36) u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2401,(R (R Z6178 u10 10) u74 74),Z2401,Z2401⟩,⟨(R Z3102 u108 108),Z6974,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z931,(R Z4516 u36 36),Z931,Z931⟩,⟨(R u27 Z1571 27),Z5443,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2585,Z6458,Z2585,Z2585⟩,⟨Z3262,(R (R Z7233 u10 10) u74 74),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,Z7393,(R u1 Z90 1)⟩,⟨Z1133,(R (R Z4807 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1959 37),(R (R Z5764 u36 36) u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2788,Z6717,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z550 91),Z3784,Z7719,(R u91 Z550 91)⟩,⟨Z1355,(R (R Z4901 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u37 Z2281 37),Z5974,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2936 121),Z6860,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4084 u36 36),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1506,Z5292,Z1506,Z1506⟩,⟨(R Z2433 u103 103),(R (R Z6216 u10 10) u74 74),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3149 121),Z7006,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z985,Z4616,Z985,Z985⟩,⟨(R Z1627 u16 16),Z5479,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2632,Z6528,Z2632,Z2632⟩,⟨Z3278,(R (R Z7261 u10 10) u74 74),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3613,Z7534,(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1152 21),(R (R Z4837 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R Z5787 u36 36),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨Z2815,(R (R Z6756 u10 10) u74 74),Z2815,Z2815⟩⟩,⟨⟨(R Z639 u5 5),Z3825,Z7786,(R Z639 u5 5)⟩,⟨(R u91 Z1385 91),Z5073,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,Z6028,Z2329,Z2329⟩,⟨(R u57 Z2952 57),Z6883,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z830,(R Z4240 u120 120),Z830,Z830⟩,⟨Z1525,Z5367,Z1525,Z1525⟩,⟨Z2469,Z6270,Z2469,Z2469⟩,⟨Z3193,Z7029,Z3193,Z3193⟩⟩,⟨⟨Z1021,Z4708,Z1021,Z1021⟩,⟨Z1654,(R Z5608 u36 36),Z1654,Z1654⟩,⟨Z2662,Z6610,Z2662,Z2662⟩,⟨Z3309,(R (R Z7284 u10 10) u74 74),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3649,Z7558,(R Z193 u72 72)⟩,⟨Z1216,(R (R Z4857 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z5847 u120 120),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨Z2861,Z6777,Z2861,Z2861⟩⟩,⟨⟨Z671,Z3868,Z7809,Z671⟩,⟨(R u27 Z1402 27),Z5115,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2367,Z6080,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6926,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z910,Z4364,Z910,Z910⟩,⟨Z1543,Z5394,Z1543,Z1543⟩,⟨Z2541,Z6368,Z2541,Z2541⟩,⟨Z3211,(R (R Z7186 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1039,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1039,Z1039⟩,⟨(R Z1812 u103 103),Z5692,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2695 u120 120),Z6658,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3353,Z7319,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,Z7339,(R u1 Z9 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4763 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1851,(R Z5708 u36 36),Z1851,Z1851⟩,⟨Z2700,Z6668,Z2700,Z2700⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3666,Z7563,(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1227 u8 8),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5853 u120 120),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2866,Z6798,Z2866,Z2866⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z3879,Z7814,(R (R Z694 u10 10) u16 16)⟩,⟨(R u91 Z1423 91),(R Z5128 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2376,Z6088,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6947,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z920,(R Z4432 u36 36),Z920,Z920⟩,⟨Z1548,Z5405,Z1548,Z1548⟩,⟨(R u34 Z2557 34),Z6382,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3236,(R (R Z7207 u10 10) u74 74),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,Z7376,(R u1 Z36 1)⟩,⟨Z1106,(R (R Z4793 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1898 101),Z5750,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2758,Z6697,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z447 65),Z3745,Z7676,(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4882 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),Z5950,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2915 57),Z6837,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u80 Z754 80),(R (R Z4016 u8 8) u72 72),Z7846,(R u80 Z754 80)⟩,⟨(R Z1494 u85 85),(R Z5179 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2412,(R (R Z6190 u10 10) u74 74),Z2412,Z2412⟩,⟨(R u57 Z3112 57),Z6980,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z936,Z4544,Z936,Z936⟩,⟨(R u91 Z1586 91),(R Z5460 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2593 u98 98),Z6474,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3267,(R (R Z7239 u10 10) u74 74),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3569,Z7503,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1138,(R (R Z4812 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1972 37),(R Z5773 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2800 u120 120),Z6725,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z560,Z3811,Z7730,Z560⟩,⟨(R u27 Z1364 27),(R Z5012 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2291 37),Z5986,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2941 121),Z6871,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4132,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1511,Z5321,Z1511,Z1511⟩,⟨Z2438,(R (R Z6225 u10 10) u74 74),Z2438,Z2438⟩,⟨Z3172,Z7012,Z3172,Z3172⟩⟩,⟨⟨Z1005,(R Z4660 u120 120),Z1005,Z1005⟩,⟨(R u80 Z1640 80),(R Z5505 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2645,Z6584,Z2645,Z2645⟩,⟨Z3283,(R (R Z7267 u10 10) u74 74),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z176,Z3620,Z7541,Z176⟩,⟨(R u71 Z1184 71),(R (R Z4843 u8 8) u72 72),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2086 u33 33),(R Z5803 u120 120),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2831,(R (R Z6762 u10 10) u74 74),Z2831,Z2831⟩⟩,⟨⟨Z645,Z3835,Z7792,Z645⟩,⟨(R u91 Z1391 91),(R Z5084 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,Z6046,Z2345,Z2345⟩,⟨(R u121 Z2973 121),(R (R Z6908 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4296,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1531,(R Z5376 u36 36),Z1531,Z1531⟩,⟨(R u80 Z2477 80),Z6278,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3199,Z7034,Z3199,Z3199⟩⟩,⟨⟨Z1028,Z4732,Z1028,Z1028⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z5659 u120 120),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2675,Z6618,Z2675,Z2675⟩,⟨(R Z3315 u120 120),(R (R Z7289 u10 10) u74 74),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,Z7351,(R u65 Z19 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5714 u36 36),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u37 Z2714 37),Z6673,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3690,Z7652,(R (R Z296 u69 69) u72 72)⟩,⟨Z1238,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1238,Z1238⟩,⟨Z2207,(R Z5869 u120 120),Z2207,Z2207⟩,⟨Z2870,Z6803,Z2870,Z2870⟩⟩,⟨⟨Z705,Z3884,Z7833,Z705⟩,⟨(R u91 Z1427 91),Z5135,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2380,Z6096,Z2380,Z2380⟩,⟨Z3074,Z6953,Z3074,Z3074⟩⟩,⟨⟨Z924,Z4460,Z924,Z924⟩,⟨Z1552,(R Z5412 u120 120),Z1552,Z1552⟩,⟨Z2563,Z6392,Z2563,Z2563⟩,⟨Z3246,(R (R Z7212 u10 10) u74 74),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3519,Z7386,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1110,(R (R Z4797 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1933 101),(R Z5755 u36 36),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2771,Z6704,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z524 27),Z3750,Z7683,(R u27 Z524 27)⟩,⟨Z1307,(R (R Z4888 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u44 Z2239 44),Z5955,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2929 57),Z6852,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 (R u71 Z759 71) 80),(R (R Z4032 u8 8) u72 72),Z7850,(R u80 (R u71 Z759 71) 80)⟩,⟨(R Z1499 u85 85),(R Z5187 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2420,(R (R Z6202 u10 10) u74 74),Z2420,Z2420⟩,⟨(R u121 Z3132 121),Z6989,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z967 91),(R Z4564 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1596 91),(R Z5467 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2616,Z6488,Z2616,Z2616⟩,⟨Z3271,(R (R Z7244 u10 10) u74 74),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3575,Z7509,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1142 u85 85),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5777 u36 36),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2804,Z6729,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z596 80),Z3817,Z7773,(R u80 Z596 80)⟩,⟨(R u91 Z1378 91),Z5021,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),Z6000,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2945 121),Z6876,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4164,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1515,(R Z5342 u36 36),Z1515,Z1515⟩,⟨(R u44 Z2446 44),(R (R Z6230 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3179,Z7022,Z3179,Z3179⟩⟩,⟨⟨Z1012,(R Z4680 u120 120),Z1012,Z1012⟩,⟨(R u80 Z1646 80),Z5587,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2649,Z6592,Z2649,Z2649⟩,⟨Z3294,(R (R Z7271 u10 10) u74 74),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z183,Z3637,Z7545,Z183⟩,⟨Z1201,(R (R Z4847 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u121 Z2102 121),(R Z5812 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2850,Z6768,Z2850,Z2850⟩⟩,⟨⟨Z656,Z3858,Z7796,Z656⟩,⟨(R u27 Z1395 27),Z5091,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),Z6066,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z6913 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z896,Z4312,Z896,Z896⟩,⟨Z1536,(R Z5380 u36 36),Z1536,Z1536⟩,⟨(R u57 Z2493 57),Z6289,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3204,(R (R Z7177 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨Z1032,(R (R Z4743 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5665 u36 36),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2682,Z6624,Z2682,Z2682⟩,⟨Z3322,Z7308,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3449,Z7366,(R u65 Z25 65)⟩,⟨(R u21 Z1098 21),(R (R Z4782 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5724,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2732 101),Z6680,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3696,Z7659,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4870 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2219 u108 108),Z5890,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2874,Z6821,Z2874,Z2874⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z3984 u8 8) u72 72),Z7837,(R u80 Z712 80)⟩,⟨Z1446,Z5146,Z1446,Z1446⟩,⟨Z2388,(R (R Z6170 u10 10) u74 74),Z2388,Z2388⟩,⟨(R Z3099 u108 108),Z6958,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z928,(R Z4476 u36 36),Z928,Z928⟩,⟨(R u27 Z1560 27),(R Z5433 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,Z6398,Z2578,Z2578⟩,⟨Z3258,(R (R Z7229 u10 10) u74 74),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,Z7390,(R u65 Z67 65)⟩,⟨Z1114,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1940 101),(R Z5759 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2779 u38 38),Z6712,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3775,Z7702,(R u91 Z544 91)⟩,⟨Z1344,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1344,Z1344⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z5963 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2933 121),Z6857,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4048 u8 8) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1503,(R Z5204 u120 120),Z1503,Z1503⟩,⟨(R Z2429 u103 103),(R (R Z6210 u10 10) u74 74),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3142 121),Z7003,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4592,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1608,(R Z5472 u36 36),Z1608,Z1608⟩,⟨Z2626,Z6524,Z2626,Z2626⟩,⟨Z3275,(R (R Z7257 u10 10) u74 74),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,Z7520,(R u65 Z130 65)⟩,⟨(R Z1146 u85 85),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2048,(R (R Z5783 u36 36) u120 120),Z2048,Z2048⟩,⟨Z2808,(R (R Z6752 u10 10) u74 74),Z2808,Z2808⟩⟩,⟨⟨Z621,Z3822,Z7783,Z621⟩,⟨(R u91 Z1382 91),Z5033,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z6021,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2949 57),Z6880,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4196,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1519,Z5357,Z1519,Z1519⟩,⟨Z2463,Z6245,Z2463,Z2463⟩,⟨Z3187,Z7026,Z3187,Z3187⟩⟩,⟨⟨Z1016,(R Z4696 u120 120),Z1016,Z1016⟩,⟨Z1650,Z5595,Z1650,Z1650⟩,⟨Z2656,Z6600,Z2656,Z2656⟩,⟨Z3302,(R (R Z7281 u10 10) u74 74),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3644,Z7555,(R Z190 u72 72)⟩,⟨Z1210,(R (R Z4852 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2117,Z5820,Z2117,Z2117⟩,⟨(R (R Z2857 u103 103) u120 120),Z6774,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3862,Z7806,(R Z668 u69 69)⟩,⟨(R u27 Z1399 27),(R Z5098 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,Z6071,Z2361,Z2361⟩,⟨(R u121 Z2981 121),Z6920,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z906,Z4348,Z906,Z906⟩,⟨Z1540,Z5387,Z1540,Z1540⟩,⟨(R u121 Z2529 121),Z6357,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3208,(R (R Z7183 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨Z1036,(R (R Z4755 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1799,Z5677,Z1799,Z1799⟩,⟨Z2689,Z6628,Z2689,Z2689⟩,⟨Z3341,Z7316,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,Z7372,(R u65 Z32 65)⟩,⟨(R u21 Z1102 21),(R (R Z4788 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5737,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R Z2748 u85 85),Z6692,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3727,Z7665,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4876 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2224 44),Z5922,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2878,Z6827,Z2878,Z2878⟩⟩,⟨⟨Z724,(R (R Z4000 u8 8) u72 72),Z7841,Z724⟩,⟨(R u21 Z1467 21),(R Z5154 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2403,(R (R Z6180 u10 10) u74 74),Z2403,Z2403⟩,⟨(R Z3103 u108 108),Z6976,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z932,Z4524,Z932,Z932⟩,⟨(R u27 Z1572 27),(R Z5444 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2588 u98 98),Z6460,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3263,(R (R Z7234 u10 10) u74 74),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,Z7395,(R u1 Z91 1)⟩,⟨Z1134,(R (R Z4808 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1960 37),(R Z5765 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2796,Z6719,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z554 91),Z3786,Z7721,(R u91 Z554 91)⟩,⟨(R Z1356 u74 74),(R (R Z4902 u8 8) u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2284 37),Z5975,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2937 121),Z6861,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4088,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1507,Z5314,Z1507,Z1507⟩,⟨(R Z2434 u103 103),(R (R Z6218 u10 10) u74 74),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3150 121),Z7007,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z989,Z4632,Z989,Z989⟩,⟨Z1628,(R Z5490 u120 120),Z1628,Z1628⟩,⟨Z2639,Z6570,Z2639,Z2639⟩,⟨Z3279,(R (R Z7262 u10 10) u74 74),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3614,Z7536,(R Z165 u36 36)⟩,⟨(R u71 Z1180 71),(R (R Z4838 u8 8) u72 72),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z5789,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨Z2817,(R (R Z6758 u10 10) u74 74),Z2817,Z2817⟩⟩,⟨⟨(R Z640 u5 5),Z3828,Z7787,(R Z640 u5 5)⟩,⟨(R u91 Z1387 91),(R Z5078 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2336,(R (R Z6034 u10 10) u74 74),Z2336,Z2336⟩,⟨(R u57 Z2953 57),(R (R Z6901 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4252,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1526,(R Z5369 u120 120),Z1526,Z1526⟩,⟨(R u80 Z2470 80),Z6271,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3195,Z7030,Z3195,Z3195⟩⟩,⟨⟨Z1022,(R Z4712 u120 120),Z1022,Z1022⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5610 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2665,Z6612,Z2665,Z2665⟩,⟨(R Z3311 u120 120),(R (R Z7285 u10 10) u74 74),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z247,Z3651,Z7559,Z247⟩,⟨Z1219,(R (R Z4858 u8 8) u72 72),Z1219,Z1219⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5848 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2862,Z6778,Z2862,Z2862⟩⟩,⟨⟨Z679,Z3873,Z7810,Z679⟩,⟨(R u27 Z1403 27),Z5116,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2368,Z6082,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6927,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z913,Z4368,Z913,Z913⟩,⟨Z1544,(R Z5399 u120 120),Z1544,Z1544⟩,⟨(R u34 Z2547 34),Z6369,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3219,(R (R Z7187 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z1040,(R (R Z4759 u8 8) u72 72),Z1040,Z1040⟩,⟨(R Z1813 u103 103),(R Z5702 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2696 u120 120),Z6660,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3359,Z7334,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39391 ok39391)
