import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35437 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375401) (lf 155655) (lf 155655)) (node (lf 3825541129) (lf 94568604368926) (lf 3825541129) (lf 3825541129)) (node (lf 5637709890) (lf 131956429127776) (lf 5637709890) (lf 5637709890)) (node (lf 16711999657) (lf 882793492458504206) (lf 16711999657) (lf 16711999657))) (node (node (lf 11812348040) (lf 107215269789760) (lf 11812348040) (lf 11812348040)) (node (lf 106114751733905) (lf 139654084034686) (lf 106114751733905) (lf 106114751733905)) (node (lf 6443114574) (lf 1144052859924365436) (lf 6443114574) (lf 6443114574)) (node (lf 140203907735727) (lf 8781532969282489057306) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 405355854314045467) (lf 1008913530189774888) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 9150449853405299277976) (lf 8412471988117571960860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846119067) (lf 846764694902824992) (lf 16846119067) (lf 16846119067)) (node (lf 2023639) (lf 9445804919216218685488) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793625) (lf 126457260564582) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523358271) (lf 8486313008707584557086) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329633) (lf 122052099571763) (lf 70925010329633) (lf 70925010329633)) (lf 141304358985919))) (node (node (node (lf 873787397950718084) (lf 3440955) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128655344124076) (lf 105564660170816) (lf 128655344124076) (lf 128655344124076)) (node (lf 127008023060679) (lf 9297996781644673400884) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664419893416) (lf 891816085010481166) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10537345157) (lf 878304192119652376) (lf 10537345157) (lf 10537345157)) (node (lf 1466531) (lf 6198817661073102192664) (lf 1466531) (lf 1466531)) (node (lf 5704933445) (lf 891811141637423112) (lf 5704933445) (lf 5704933445)) (node (lf 141303419347121) (lf 882793493264105504) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 4093911069) (lf 136352529481848) (lf 4093911069) (lf 4093911069)) (node (lf 9224227824150620029082) (lf 1080959578549895196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 98418102501424) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 8707755023276515573828) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454623) (lf 131955758227542) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 837764099965665320) (lf 1581121) (lf 1581121)) (node (lf 123709958095008) (lf 1071977669606621276) (lf 123709958095008) (lf 123709958095008)) (lf 70927023808609))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567662002214) (lf 109963646206010) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 876635) (lf 9150593969139103825978) (lf 876635) (lf 876635)) (node (lf 2056427) (lf 1062958370958917646) (lf 2056427) (lf 2056427))) (node (node (lf 5838675991) (lf 94568469520412) (lf 5838675991) (lf 5838675991)) (node (lf 2023609) (lf 900822190256504856) (lf 2023609) (lf 2023609)) (node (lf 122609976631447) (lf 107764152565774) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 8781641058972081029152) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 1035935128759353396) (lf 1302559) (lf 1302559)) (node (lf 558479892791328796) (lf 131954818383900) (lf 558479892791328796) (lf 558479892791328796)) (node (lf 69825364451415) (lf 1112510066856788028) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852565098911132447113276) (lf 1071965570347958342) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8265006124671490523280) (lf 1117019164512288870) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228420168508112928) (lf 9150422822457658785832) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7315693637) (lf 8707556831907562078216) (lf 7315693637) (lf 7315693637)) (lf 141304358904033))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524526761) (lf 123158725263456) (lf 97318524526761) (lf 97318524526761)) (node (lf 129757137707204) (lf 1135030264822464608) (lf 129757137707204) (lf 129757137707204)) (node (lf 8855504637150434525356) (lf 1153051255569743886) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330428900450345598984) (lf 878307491057238046) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543145) (lf 8486511163792654336024) (lf 4362543145) (lf 4362543145)) (node (lf 8120868889) (lf 135805524606990) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 8191246178216592326704) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 109964250579008) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472877) (lf 9298194926834138529820) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194702) (lf 1071964475467087940) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104127525053) (lf 1071978764487606352) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6912598055) (lf 1008889889079164952) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 9372062974519473537064) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007367) (lf 8117459179931387346952) (lf 15504007367) (lf 15504007367)) (lf 9482770506746634698944)))) (node (node (node (node (lf 548883) (lf 3391797) (lf 548883) (lf 548883)) (node (lf 11342766217) (lf 963857191340261406) (lf 11342766217) (lf 11342766217)) (node (lf 125908377247941) (lf 139654084264062) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175112361) (lf 999887084514967566) (lf 16175112361) (lf 16175112361))) (node (node (lf 1204243) (lf 123158389719136) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320616) (lf 774704908015468568) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6443114574) (lf 135804450734131) (lf 6443114574) (lf 6443114574)) (node (lf 8855513644349823500462) (lf 1062934181703188506) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 837756402579759250) (lf 1116999921246863400) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11585104751533025091634) (lf 810742501396086812) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555767837) (lf 1112496870838009888) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018041) (lf 8781532987974186729532) (lf 17249018041) (lf 17249018041))) (node (node (lf 53330676293657) (lf 138551888470140) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243487) (lf 8486340030305348829214) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313297) (lf 129749620490291) (lf 70925010313297) (lf 70925010313297)) (lf 140204578824415))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 15906250925) (lf 123156846215264) (lf 15906250925) (lf 15906250925)) (node (lf 8486430125394151096454) (lf 9150593965840568942644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742819) (lf 1062952873400696846) (lf 7315742819) (lf 7315742819))) (node (node (lf 14295441541) (lf 963877532842246168) (lf 14295441541) (lf 14295441541)) (node (lf 11363716799950966136882) (lf 8264852997332330070040) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804051) (lf 135798813491208) (lf 14832804051) (lf 14832804051)) (node (lf 1007715) (lf 8781532972581023940640) (lf 1007715) (lf 1007715))) (node (node (lf 10478164998020239958042) (lf 109964250431534) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311931) (lf 8412526031313100505116) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 1112510066051481648) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889607277) (lf 999906875724660804) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677893777) (lf 1026943873429831776) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221944865) (lf 8264925063722461151272) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913040483) (lf 882780298318823432) (lf 6913040483) (lf 6913040483)) (lf 70926889590849))) (node (node (node (lf 1610686470) (lf 3539315) (lf 1610686470) (lf 1610686470)) (node (lf 16040468655) (lf 1116994971833925690) (lf 16040468655) (lf 16040468655)) (node (lf 1794253) (lf 131954818678848) (lf 1794253) (lf 1794253)) (node (lf 8322392170) (lf 122052099571726) (lf 8322392170) (lf 8322392170))) (node (node (lf 14429659287) (lf 878307490923020316) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 9150422813661565763608) (lf 1564839) (lf 1564839)) (node (lf 1108007568553951382) (lf 135802974158862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 9445804910420125663264) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121423) (lf 1135014320561684532) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187741) (lf 8265105201110486532124) (lf 106115557187741) (lf 106115557187741)) (node (lf 3542202753600629358622) (lf 891820483057057843) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 139105067180253) (lf 8781641079862801956934) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15235080355) (lf 138554572824700) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 9150449844055423057960) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789637) (lf 8117288043145546956808) (lf 15369789637) (lf 15369789637)) (lf 141304224751841))) (node (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751783081) (lf 1008922874427998292) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449747535) (lf 8265105231896812109908) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 8117288053041151606810) (lf 1957999) (lf 1957999))) (node (node (lf 10805780617) (lf 131951999082526) (lf 10805780617) (lf 10805780617)) (node (lf 8120639529) (lf 6641539521041959993372) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 140746078707726) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 999895880608383024) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592731) (lf 1026927930309902400) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905971869) (lf 9298275991627431346204) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918370892693662) (lf 108859637760070) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513899808129212) (lf 1153052355081388112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15503532199) (lf 783712106733486108) (lf 15503532199) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 837768498280611892) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15503777959) (lf 1062924286098538504) (lf 15503777959) (lf 15503777959)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 12416524425) (lf 1134993977180651550) (lf 12416524425) (lf 12416524425)) (node (lf 8412670170696942895236) (lf 7822257252446690033710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081609) (lf 882802288551657486) (lf 16712081609) (lf 16712081609))) (node (node (lf 1237139) (lf 16107724944) (lf 1237139) (lf 1237139)) (node (lf 8855301943827363070096) (lf 7084252369413516525592) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 3320801289020732096530) (lf 693629112828510216) (lf 3320801289020732096530) (lf 3320801289020732096530)) (node (lf 16175194349) (lf 9445795899922336022554) (lf 16175194349) (lf 16175194349))) (node (node (lf 981886983952621714) (lf 107214464712756) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105016045559963) (lf 954857689472204828) (lf 105016045559963) (lf 105016045559963)) (node (lf 432396697558745116) (lf 990879885126164512) (lf 432396697558745116) (lf 432396697558745116)) (node (lf 8389615675) (lf 990895278289190972) (lf 8389615675) (lf 8389615675))) (node (node (lf 432380750814494744) (lf 1026937276360065108) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 12953575583) (lf 8265105202209998159902) (lf 12953575583) (lf 12953575583)) (node (lf 6510223393) (lf 130849266335795) (lf 6510223393) (lf 6510223393)) (lf 9445881521099734106302))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 139649520631934) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 1080969476167958586) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 990899676335603726) (lf 16040960235) (lf 16040960235))) (node (node (lf 810733705035399300) (lf 131954482806808) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 466995) (lf 8264898033328603856920) (lf 466995) (lf 466995)) (node (lf 16443482325) (lf 1153019920025387016) (lf 16443482325) (lf 16443482325)) (node (lf 2056437) (lf 9445624766435030515744) (lf 2056437) (lf 2056437))) (node (node (lf 12684861595) (lf 131954482987054) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977629) (lf 8412553052910864777244) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344028) (lf 1112496872717058108) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889492541) (lf 8191345268403510935620) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863905425) (lf 1135030264486920288) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862534705) (lf 8486313014205142695976) (lf 70922862534705) (lf 70922862534705)) (node (lf 15369789603) (lf 999873890375286792) (lf 15369789603) (lf 15369789603)) (lf 581033629217194048))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040583343) (lf 954868683783176256) (lf 16040583343) (lf 16040583343)) (node (lf 1925327) (lf 1144046259633373248) (lf 1925327) (lf 1925327)) (node (lf 139104396091621) (lf 999920069864292366) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429708439) (lf 1008913529384468508) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 1008916277895102488) (lf 2023591) (lf 2023591)) (node (lf 6510272597) (lf 16576544782) (lf 6510272597) (lf 6510272597)) (node (lf 8389566565) (lf 882802289357127728) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870927) (lf 963877535123947578) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 8486511165991677591580) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025162959) (lf 107757508788275) (lf 123710025162959) (lf 123710025162959)) (node (lf 141304224719069) (lf 9445732873716808532038) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3489988642) (lf 1144052856904466556) (lf 3489988642) (lf 3489988642)) (node (lf 106115557105825) (lf 8265096200508301541416) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443547845) (lf 7231970428395444469768) (lf 16443547845) (lf 16443547845)) (lf 141304224555201))) (node (node (node (lf 7379454317793767399556) (lf 107212853870620) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132504104607919) (lf 131955757809750) (lf 132504104607919) (lf 132504104607919)) (node (lf 5302181903) (lf 9298185957018279116896) (lf 5302181903) (lf 5302181903)) (node (lf 567514583058399310) (lf 8707655920994969059354) (lf 567514583058399310) (lf 567514583058399310))) (node (node (lf 828750302635278472) (lf 1144021518340046878) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 1080950782456741916) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 891797393312735258) (lf 14967087323) (lf 14967087323)) (node (lf 2023543) (lf 8191345257408394657840) (lf 2023543) (lf 2023543))) (node (node (lf 999903581619609754) (lf 1116999922857476160) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9298023808194401697948) (lf 8412471989217083588638) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690051153) (lf 999907975236206643) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023726687) (lf 9445804943405474496604) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503581351) (lf 109961632940060) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 1135009372222488634) (lf 680003) (lf 680003)) (node (lf 16175128805) (lf 9445723832432693313544) (lf 16175128805) (lf 16175128805)) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 15772016813) (lf 131952670801960) (lf 15772016813) (lf 15772016813)) (node (lf 387352453672615942) (lf 8486511175887282241582) (lf 387352453672615942) (lf 387352453672615942)) (node (lf 1117024664420122824) (lf 999895880608120846) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 8486204919017992585240) (lf 417827) (lf 417827)) (node (lf 14430134419) (lf 792708304630841352) (lf 14430134419) (lf 14430134419)) (node (lf 16175194289) (lf 9445525687243228184608) (lf 16175194289) (lf 16175194289))) (node (node (lf 51129505521691) (lf 123158389948512) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001394393243) (lf 1116987276057837596) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890978005) (lf 1112496871911751728) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 1153024867290447932) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910169) (lf 1135023667417153620) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 9150611968144450551838) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 140749501890640) (lf 123710025212065) (lf 123710025212065)) (lf 2105473))) (node (node (node (lf 10134560903) (lf 3359079) (lf 10134560903) (lf 10134560903)) (node (lf 61027123601455) (lf 837768496401563700) (lf 61027123601455) (lf 61027123601455)) (node (lf 647235) (lf 8265105217603160948794) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 1153029265336860686) (lf 16040943843) (lf 16040943843))) (node (node (lf 954862087519223940) (lf 711654507528044572) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1515699) (lf 6862999526919656341528) (lf 1515699) (lf 1515699)) (node (lf 5839151175) (lf 96760446189582) (lf 5839151175) (lf 5839151175)) (node (lf 2023651) (lf 1071944679627030560) (lf 2023651) (lf 2023651))) (node (node (lf 14832378013) (lf 878307492533633076) (lf 14832378013) (lf 14832378013)) (node (lf 288263915149099036) (lf 1080969474154692636) (lf 288263915149099036) (lf 288263915149099036)) (node (lf 1826911) (lf 103362079621180) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 9445732872617296904260) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8264866511433774596240) (lf 1117018065000661092) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96718788228421268288241712) (lf 7084387486198430908456) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693667) (lf 7231817306008113594376) (lf 7315693667) (lf 7315693667)) (lf 141304359002305))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (node (lf 35187660800040) (lf 1116998270368809024) (lf 35187660800040) (lf 35187660800040)) (node (lf 1053962173398220994) (lf 131955758268502) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127590573) (lf 1062971565098647566) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910025) (lf 1116999920441557020) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 9150539907251877609496) (lf 4362543157) (lf 4362543157)) (node (lf 6510272537) (lf 122052099334158) (lf 6510272537) (lf 6510272537)) (node (lf 7852564533) (lf 8781532981377116962864) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550798358) (lf 131954483085370) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557138605) (lf 9371954881531346681884) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862815) (lf 990899682174271556) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224522429) (lf 1062970465587003472) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1368103) (lf 94568201715736) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 8486511172588747358248) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365639) (lf 8117450172732132589576) (lf 61029808365639) (lf 61029808365639)) (lf 141303419248833))) (node (node (node (lf 42884040613894) (lf 13087637648) (lf 42884040613894) (lf 42884040613894)) (node (lf 132503030833321) (lf 1135030261064368224) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966972615) (lf 1144046261780856928) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735787) (lf 8117414153830718210074) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 50031738724379) (lf 878307491728326696) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 6641584557038233780252) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 135800021450778) (lf 14967070931) (lf 14967070931)) (node (lf 974935) (lf 8707863098672456384560) (lf 974935) (lf 974935))) (node (node (lf 18144022470681) (lf 116561655914580) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 1144008873956327454) (lf 1564735) (lf 1564735)) (node (lf 8657838175) (lf 120952453726259) (lf 8657838175) (lf 8657838175)) (lf 115457138711704186634616894)) (node (node (lf 3288670247) (lf 131951865495580) (lf 3288670247) (lf 3288670247)) (node (lf 1728707) (lf 16107765932) (lf 1728707) (lf 1728707)) (node (lf 16712081639) (lf 84667764260878) (lf 16712081639) (lf 16712081639)) (lf 3522845))))) (node (node (node (node (node (lf 286727) (lf 3424553) (lf 286727) (lf 286727)) (node (lf 10920724719606218145800) (lf 864777999537930270) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6711451714) (lf 1144037462198173792) (lf 6711451714) (lf 6711451714)) (node (lf 15503794345) (lf 891800691847462926) (lf 15503794345) (lf 15503794345))) (node (node (lf 11812470929) (lf 13423370384) (lf 11812470929) (lf 11812470929)) (node (lf 132504104607913) (lf 1135043455203901560) (lf 132504104607913) (lf 132504104607913)) (node (lf 6443114574) (lf 16576307214) (lf 6443114574) (lf 6443114574)) (node (lf 140203773452463) (lf 891797393983979546) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 405355854179819538) (lf 1026927928699289640) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 1531963) (lf 1080956280014962716) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 882793492458659872) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 7305793462074738245692) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293663) (lf 16107765827) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341807) (lf 9150395795362336374814) (lf 4228341807) (lf 4228341807)) (node (lf 6510321745) (lf 122057803939920) (lf 6510321745) (lf 6510321745)) (lf 141304358887647))) (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 128655344107682) (lf 13423181968) (lf 128655344107682) (lf 128655344107682)) (node (lf 127007083520135) (lf 1080969475765305396) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117024664285675688) (lf 103359462211598) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 12147990681) (lf 878307490654584856) (lf 12147990681) (lf 12147990681)) (node (lf 1466515) (lf 6420178589958019465240) (lf 1466515) (lf 1466515)) (node (lf 6241820741) (lf 74772159815688) (lf 6241820741) (lf 6241820741)) (node (lf 17248952497) (lf 8117450185926272122912) (lf 17248952497) (lf 17248952497))) (node (node (lf 6241394717) (lf 138551552737404) (lf 6241394717) (lf 6241394717)) (node (lf 1548349) (lf 9150368772665060474908) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 96765009854512) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846119099) (lf 8781541999571487998020) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223381137) (lf 1117010368419266646) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356162593) (lf 864785697729937448) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564941984) (lf 1153042459476590643) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023808577))) (node (node (node (lf 891803995751907463) (lf 3482023) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 91277957943850287122137102) (lf 954865385248292922) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 58280156708930) (lf 9298167921729048674362) (lf 58280156708930) (lf 58280156708930)) (node (lf 1941613) (lf 1071965570347876366) (lf 1941613) (lf 1941613))) (node (node (lf 2080563207) (lf 878300893853155356) (lf 2080563207) (lf 2080563207)) (node (lf 1564851) (lf 7896044216647034552344) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 135802839924750) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 9445723845626832846880) (lf 1728691) (lf 1728691))) (node (node (lf 18144022454287) (lf 131954483036212) (lf 18144022454287) (lf 18144022454287)) (node (lf 558481542260097052) (lf 1135017067730141212) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 69825364451359) (lf 999902477677985843) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224768237) (lf 1153030364848586822) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1335331) (lf 1135033563021803622) (lf 1335331) (lf 1335331)) (node (lf 106115691421873) (lf 9297996775047603634216) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852564549) (lf 9445426594857286320136) (lf 7852564549) (lf 7852564549)) (lf 141304358904001))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751783085) (lf 16107765904) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 136355549610104) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 1153052355081388046) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805780631) (lf 109964250300446) (lf 10805780631) (lf 10805780631)) (node (lf 4362543129) (lf 9150593950447406153752) (lf 4362543129) (lf 4362543129)) (node (lf 8120967193) (lf 130849266098190) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 8707755012281399296048) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 954870336271843392) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472861) (lf 1117024659453181980) (lf 139101174472861) (lf 139101174472861)) (node (lf 8265145767599913156766) (lf 1112519962998456388) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513900345131228) (lf 1153043558988234832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11342766243) (lf 131951597060120) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545760) (lf 9372080988917983051816) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007335) (lf 8191246156226359771144) (lf 15504007335) (lf 15504007335)) (lf 9482770504547611443392)))) (node (node (node (node (lf 36286165565446) (lf 3424565) (lf 36286165565446) (lf 36286165565446)) (node (lf 101716705222793) (lf 1008893187614048286) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 6862999539014284247086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711983305) (lf 1062937480237678606) (lf 16711983305) (lf 16711983305))) (node (node (lf 1812127763) (lf 125357412974692) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 6420169582758764707864) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 786513) (lf 74770213355528) (lf 786513) (lf 786513)) (node (lf 9372026984762365821102) (lf 1071941381092147226) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981871590655615122) (lf 1134999473396146216) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 94905178124558541550665754) (lf 837764099160358940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 891800691847618592) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284664) (lf 9445615774628938547260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 288248520107065368) (lf 139651400097918) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 8523341855) (lf 9150422816960100646942) (lf 8523341855) (lf 8523341855)) (node (lf 53332555735073) (lf 129754385449040) (lf 53332555735073) (lf 53332555735073)) (lf 140204578693311))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 15906349229) (lf 16107536528) (lf 15906349229) (lf 15906349229)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 1153024867290284046) (lf 8255283307) (lf 8255283307))) (node (node (lf 14295670937) (lf 1008913529116033048) (lf 14295670937) (lf 14295670937)) (node (lf 12685090997) (lf 8486213926217247342616) (lf 12685090997) (lf 12685090997)) (node (lf 14295916741) (lf 990866690986631176) (lf 14295916741) (lf 14295916741)) (node (lf 1007667) (lf 9445615759235775758368) (lf 1007667) (lf 1007667))) (node (node (lf 10805813403) (lf 1008913530592428078) (lf 10805813403) (lf 10805813403)) (node (lf 33539064504349) (lf 8486313007608072929308) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053652125) (lf 1112518862144634928) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727732019293) (lf 1062957271447371844) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123705863938193) (lf 1035951072684589152) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862567473) (lf 6862999535715749363752) (lf 70922862567473) (lf 70922862567473)) (node (lf 7181492323) (lf 891787497707782152) (lf 7181492323) (lf 7181492323)) (lf 70926889394241))) (node (node (node (lf 2684428294) (lf 3375481) (lf 2684428294) (lf 2684428294)) (node (lf 131403519221927) (lf 1135009370343440442) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925325) (lf 1080987068756918336) (lf 1925325) (lf 1925325)) (node (lf 68177036656740) (lf 129749620490254) (lf 68177036656740) (lf 68177036656740))) (node (node (lf 10671546515) (lf 109964250284060) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 9297996766251510611992) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 5369126926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 7231970450385677025328) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165839) (lf 1144021519816441908) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472891) (lf 1080981568782778396) (lf 139101174472891) (lf 139101174472891)) (node (lf 4649011904371877330974) (lf 891820490371940420) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 139105067180221) (lf 9445723866517553774662) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1859747) (lf 139654084452478) (lf 1859747) (lf 1859747)) (node (lf 141300197744817) (lf 9298023796645367906344) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681093) (lf 8707583853505326350344) (lf 130307497681093) (lf 130307497681093)) (lf 141304224751809))) (node (node (node (lf 7379454313395251101828) (lf 3539327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318524493969) (lf 1135023663994601556) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465167) (lf 9150548947436481200212) (lf 5436465167) (lf 5436465167)) (node (lf 61030076833839) (lf 7231916395095520575514) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12416458905) (lf 131954482855966) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 8255152219) (lf 720660606197432346) (lf 8255152219) (lf 8255152219)) (node (lf 16443547829) (lf 1062946276331094064) (lf 16443547829) (lf 16443547829))) (node (node (lf 855771900802187414) (lf 1035935129564659776) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139100905906333) (lf 6862945487022662680606) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371950412022486253726) (lf 135802974240838) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9335178535360133824700) (lf 8707863122861712195676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745419427) (lf 810733704497758236) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 864790096044884020) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1071931485487497224) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 828759099802173576) (lf 1144001176435408926) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670172895966150788) (lf 8264979110216524578862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081577) (lf 891809487940616206) (lf 16712081577) (lf 16712081577))) (node (node (lf 1269907) (lf 136352529252472) (lf 1269907) (lf 1269907)) (node (lf 1466419) (lf 7822122132363240767512) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 806229004821676040) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 7231916398394055458848) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1286173) (lf 105564659540032) (lf 1286173) (lf 1286173)) (node (lf 138001528627387) (lf 963864888726962204) (lf 138001528627387) (lf 138001528627387)) (node (lf 558499136593936412) (lf 1112510064977739808) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 8523833403) (lf 999902477678149692) (lf 8523833403) (lf 8523833403))) (node (node (lf 432380750814478360) (lf 1035944475614822484) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 17114341567) (lf 8486511167091189219358) (lf 17114341567) (lf 17114341567)) (node (lf 8657838113) (lf 130853897093200) (lf 8657838113) (lf 8657838113)) (lf 9445881521099733975230))) (node (node (node (lf 1543626759) (lf 3375461) (lf 1543626759) (lf 1543626759)) (node (lf 26941189316623) (lf 864786795630952494) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512009) (lf 1008916280176803898) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 999906875724562446) (lf 15906726115) (lf 15906726115))) (node (node (lf 954848893111255172) (lf 1116999920173121560) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 516153) (lf 109962706747416) (lf 516153) (lf 516153)) (node (lf 16443416773) (lf 84665818103822) (lf 16443416773) (lf 16443416773)) (node (lf 2007267) (lf 990879885126402080) (lf 2007267) (lf 2007267))) (node (node (lf 14832345243) (lf 1116999921649516590) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 1080966175619760156) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811278492) (lf 891816085010481203) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889361469) (lf 8707854102468317904964) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123708011454617) (lf 1144037463741677664) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862534689) (lf 9150395800859894513704) (lf 70922862534689) (lf 70922862534689)) (node (lf 15504007331) (lf 1062924286097997832) (lf 15504007331) (lf 15504007331)) (lf 141304359002361))) (node (node (node (lf 110510650499207) (lf 3473785) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176731410598) (lf 963875883037933632) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794243) (lf 1008922878186094676) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 1062970465587003406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7895918115861830975622) (lf 1026927927893983260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 1117002668952191000) (lf 2023575) (lf 2023575)) (node (lf 8120885333) (lf 120952453488654) (lf 8120885333) (lf 8120885333)) (node (lf 8389566549) (lf 8117450194722365145136) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915343) (lf 1008913531397734458) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 1080987066340999196) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862871) (lf 107764152664132) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719037) (lf 9445795924111591833670) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6711214114) (lf 702645114417414168) (lf 6711214114) (lf 6711214114)) (node (lf 141300197728433) (lf 9150539916047970631720) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079493) (lf 846751502105542664) (lf 134706081079493) (lf 134706081079493)) (lf 141303956250849))) (node (node (node (lf 43432789794823) (lf 86871082819614) (lf 43432789794823) (lf 43432789794823)) (node (lf 132503030849681) (lf 1144031962760986710) (lf 132503030849681) (lf 132503030849681)) (node (lf 7449862223) (lf 9150621011627589025888) (lf 7449862223) (lf 7449862223)) (node (lf 499957839600140334) (lf 8781442897289941483546) (lf 499957839600140334) (lf 499957839600140334))) (node (node (lf 1269787) (lf 107213927809064) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9150296715071022415900) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 84667764465690) (lf 14832853203) (lf 14832853203)) (node (lf 991351) (lf 8707854091473201627184) (lf 991351) (lf 991351))) (node (node (lf 999903581619609750) (lf 1135012667535679552) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9298023808194401632412) (lf 9297915704756752678942) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329693) (lf 1153030364848504883) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023726655) (lf 8781713150650979549278) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 15503515783) (lf 954848892573876252) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 109964049088576) (lf 811075) (lf 811075)) (node (lf 16711999717) (lf 720660604922314766) (lf 16711999717) (lf 16711999717)) (lf 3490073)))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 12550774947) (lf 95669055520814) (lf 12550774947) (lf 12550774947)) (node (lf 459410047710543878) (lf 7822257255745224917044) (lf 459410047710543878) (lf 459410047710543878)) (node (lf 1117024664420122792) (lf 1062946276330831886) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10537345171) (lf 878288798956634136) (lf 10537345171) (lf 10537345171)) (node (lf 417811) (lf 1080949682676662296) (lf 417811) (lf 417811)) (node (lf 8043744303020015894674) (lf 846775145363636232) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363505) (lf 7231970441589584003104) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 4093878299) (lf 125357413204068) (lf 4093878299) (lf 4093878299)) (node (lf 12819325083) (lf 1135001674567352348) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766869) (lf 891809487940640816) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 891820483728162884) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863954585) (lf 1008923977362178134) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819226783) (lf 1144046257351671838) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490593) (lf 140746079264848) (lf 141302345490593) (lf 141302345490593)) (lf 70927023841401))) (node (node (node (lf 11208302727) (lf 3408231) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 1008905282241953844) (lf 61026184060943) (lf 61026184060943)) (node (lf 745551) (lf 9150548933142830039098) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 108857020432398) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087519273092) (lf 878288799225069596) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1564857) (lf 8264952076524132401176) (lf 1564857) (lf 1564857)) (node (lf 6376054855) (lf 98418102239246) (lf 6376054855) (lf 6376054855)) (node (lf 2056419) (lf 1153009474127659040) (lf 2056419) (lf 2056419))) (node (node (lf 121508719763613) (lf 109964250480692) (lf 121508719763613) (lf 121508719763613)) (node (lf 558481542260146228) (lf 954873082634993692) (lf 558481542260146228) (lf 558481542260146228)) (node (lf 69825498701911) (lf 135802303152188) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419804) (lf 990900775847329862) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8265006124671624773784) (lf 1135032463510175844) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241696) (lf 7822257249148155150376) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778806341) (lf 693629114774667272) (lf 6778806341) (lf 6778806341)) (lf 141304358969585))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288711208) (lf 1135012668878323776) (lf 3288711208) (lf 3288711208)) (node (lf 14832738501) (lf 1117010368754810966) (lf 14832738501) (lf 14832738501)) (node (lf 139104127393965) (lf 1071978764487606286) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2214797321) (lf 1135014318951071772) (lf 2214797321) (lf 2214797321)) (node (lf 3825639465) (lf 8265105198911463276568) (lf 3825639465) (lf 3825639465)) (node (lf 8120885273) (lf 129749620252686) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 9445615768031868780592) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614550765582) (lf 1116999922454822970) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557138589) (lf 9150611967044938924060) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699579599) (lf 1112510067393658948) (lf 140202699579599) (lf 140202699579599)) (node (lf 139104664527069) (lf 1071977664975962192) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3154452519) (lf 810731505474502680) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 9150593959243499175976) (lf 141300197695649) (lf 141300197695649)) (node (lf 13208400242012121219110) (lf 8191237149027105013768) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482770506747171700960))) (node (node (node (lf 42884040736783) (lf 107214061830190) (lf 42884040736783) (lf 42884040736783)) (node (lf 106114751766673) (lf 1144037460319125600) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 9298276029010826690656) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 8781496940485470027802) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50029859659795) (lf 109964250382376) (lf 50029859659795) (lf 50029859659795)) (node (lf 12416524441) (lf 6862945485923151052828) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 990876586591281178) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 8781650074967428808752) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 117661167542358) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 8264925058224903012382) (lf 4362592315) (lf 4362592315)) (node (lf 6510338081) (lf 120958292295760) (lf 6510338081) (lf 6510338081)) (lf 115457101795695841518534718)) (node (node (lf 2751782921) (lf 1116978479159509020) (lf 2751782921) (lf 2751782921)) (node (lf 1859779) (lf 131955623821396) (lf 1859779) (lf 1859779)) (node (lf 16175128777) (lf 990876586591076366) (lf 16175128777) (lf 16175128777)) (lf 3359007))))) (node (node (node (node (node (lf 548871) (lf 3440943) (lf 548871) (lf 548871)) (node (lf 97318121824393) (lf 109961767157790) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713432342661) (lf 136355549380728) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712081637) (lf 87966299193358) (lf 16712081637) (lf 16712081637))) (node (node (lf 96767761850504) (lf 116561319952468) (lf 96767761850504) (lf 96767761850504)) (node (lf 132503030800529) (lf 1144050654458658936) (lf 132503030800529) (lf 132503030800529)) (node (lf 663630) (lf 135800423866400) (lf 663630) (lf 663630)) (node (lf 9372026984762366017742) (lf 990876586591518746) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 405355854314037266) (lf 1035935127954047016) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 34638710399003) (lf 9150341751067296202780) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555816989) (lf 882803943993278496) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259515448) (lf 882808886426894396) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 35736342732825) (lf 16107765955) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 7822257243650597011486) (lf 4228341791) (lf 4228341791)) (node (lf 8657838173) (lf 122053777408080) (lf 8657838173) (lf 8657838173)) (lf 141304358887615))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 128655344124066) (lf 116559776448596) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486466157489772093634) (lf 8486511179185817124916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 990895278289027086) (lf 1925227) (lf 1925227))) (node (node (lf 14295474329) (lf 109964250251288) (lf 14295474329) (lf 14295474329)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 7852499029) (lf 98415418146824) (lf 7852499029) (lf 7852499029)) (node (lf 1153054011731837104) (lf 8191237162221244547104) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 51131384602653) (lf 139651064365182) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026805) (lf 6862999529118679597084) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 135801497845808) (lf 139103322218653) (lf 139103322218653)) (node (lf 9372081034554964132026) (lf 9445624786226239815748) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677893785) (lf 1135024766928781398) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862583857) (lf 109962706878504) (lf 70922862583857) (lf 70922862583857)) (node (lf 140752589668512) (lf 1153057309192093790) (lf 140752589668512) (lf 140752589668512)) (lf 70927023611969))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1008908580776837178) (lf 11879702695) (lf 11879702695)) (node (lf 1695949) (lf 9150620990736868098106) (lf 1695949) (lf 1695949)) (node (lf 68726792478821) (lf 1153030364848504846) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838725143) (lf 878304192388087836) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 8264979098121896673304) (lf 1466535) (lf 1466535)) (node (lf 122609976533143) (lf 108856349188110) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 8781650066171335786528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165851) (lf 1116999922052169780) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 8412670146501176623132) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 1071960077420576828) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768221) (lf 8191345269503022563398) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 811043) (lf 1144040762276560998) (lf 811043) (lf 811043)) (node (lf 106115691421857) (lf 9371783751342576058408) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604257418382426180) (lf 7231844327605877866504) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141304358772929))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524526737) (lf 136352864796792) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436465223) (lf 138554572865660) (lf 5436465223) (lf 5436465223)) (node (lf 9298226494919463764140) (lf 6936696432321592819738) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893321) (lf 963877533244899358) (lf 10268893321) (lf 10268893321)) (node (lf 8120705081) (lf 9298167903037351002136) (lf 8120705081) (lf 8120705081)) (node (lf 540484737614643224) (lf 130853897093134) (lf 540484737614643224) (lf 540484737614643224)) (node (lf 16980549845) (lf 9445624775231123537968) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365609119) (lf 963877535526600768) (lf 122608365609119) (lf 122608365609119)) (node (lf 103915996946589) (lf 1135039057962696732) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194654) (lf 108857020432435) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131196) (lf 1071986461069115472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745435815) (lf 711654512695427100) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595480224) (lf 109962841129006) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040911047) (lf 990866690986868744) (lf 16040911047) (lf 16040911047)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 12416589993) (lf 131951999713310) (lf 12416589993) (lf 12416589993)) (node (lf 7822338331541218279556) (lf 8264952088618760306734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983273) (lf 1071944679626637326) (lf 16711983273) (lf 16711983273))) (node (node (lf 5570256915) (lf 126456924602470) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827497320592) (lf 6641530511643681980440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 98415417606152) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 1153006175592775706) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983952629915) (lf 1135014319756378152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11585104751532957909018) (lf 864785696924631068) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 98417028759584) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 891816085681651772) (lf 2056315) (lf 2056315))) (node (node (lf 432363708182921240) (lf 963886881576763476) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 12953575611) (lf 1008916278297755678) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313249) (lf 129750358917200) (lf 70925010313249) (lf 70925010313249)) (lf 140203773386943))) (node (node (node (lf 1543577607) (lf 3522881) (lf 1543577607) (lf 1543577607)) (node (lf 130304812916909) (lf 136350985748600) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489704943750) (lf 9150620987438333214772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960547) (lf 891820483057057806) (lf 7449960547) (lf 7449960547))) (node (node (lf 14295670941) (lf 1026927927625547800) (lf 14295670941) (lf 14295670941)) (node (lf 16443220149) (lf 9150296712871999160344) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206597) (lf 999897532694511624) (lf 134705007206597) (lf 134705007206597)) (node (lf 111830139851395718072385586) (lf 891800692518862880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638235) (lf 1026927929101942830) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 9150395794262824747036) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344076) (lf 1071955129416925232) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889558125) (lf 1071964470836330564) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 123708011454621) (lf 131956429316192) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567457) (lf 7084360464600666636328) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023779) (lf 74772159512584) (lf 15504023779) (lf 15504023779)) (lf 70926620958785))) (node (node (node (lf 21991843241990) (lf 3408249) (lf 21991843241990) (lf 21991843241990)) (node (lf 131404458762415) (lf 1144016569598197818) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695939) (lf 1117024661869101120) (lf 1695939) (lf 1695939)) (node (lf 8322392164) (lf 130849266335758) (lf 8322392164) (lf 8322392164))) (node (node (lf 14429642899) (lf 954870333855924252) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 8265006119719660945432) (lf 2023615) (lf 2023615)) (node (lf 1108007568553853078) (lf 12013142030) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131093) (lf 846773492338098224) (lf 8121131093) (lf 8121131093))) (node (node (lf 17044242358287) (lf 878307492936286266) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 9150548916650155622428) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862875) (lf 891820486345408580) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067049149) (lf 8707863110767084290118) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6778331171) (lf 1135043458626453624) (lf 6778331171) (lf 6778331171)) (node (lf 141300197744801) (lf 9371810772940340330536) (lf 141300197744801) (lf 141300197744801)) (node (lf 16443613413) (lf 792708306576998408) (lf 16443613413) (lf 16443613413)) (lf 141304224686305))) (node (node (node (lf 7379454317793297612932) (lf 107212585435160) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030849705) (lf 1144030863249358932) (lf 132503030849705) (lf 132503030849705)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324271) (lf 7305703371390492999706) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12416393353) (lf 1116999920575774750) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 8264852999531353325596) (lf 12953526453) (lf 12953526453)) (node (lf 6241869851) (lf 846761396367941658) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 1071953475720052784) (lf 16443416757) (lf 16443416757))) (node (node (lf 999887088878043286) (lf 131954280783936) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 7084401006900703232156) (lf 7822176178857304195102) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843297) (lf 990900775847247923) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 8781650099156684619868) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503515811) (lf 837755302262030364) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 1135006073687605300) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 1152996279988125704) (lf 131407143297191) (lf 131407143297191)) (lf 3490067)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 11745468579) (lf 94569275457576) (lf 11745468579) (lf 11745468579)) (node (lf 1630279) (lf 8412553062806469427246) (lf 1630279) (lf 1630279)) (node (lf 16174882985) (lf 96762392346638) (lf 16174882985) (lf 16174882985))) (node (node (lf 1728659) (lf 138551552508028) (lf 1728659) (lf 1728659)) (node (lf 434227) (lf 7895909108658213191704) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 1112473779482869768) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107185) (lf 792721500716531744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214830107) (lf 107215270019136) (lf 2214830107) (lf 2214830107)) (node (lf 12685107355) (lf 1008900885000749084) (lf 12685107355) (lf 12685107355)) (node (lf 558497487125119004) (lf 999887084515123232) (lf 558497487125119004) (lf 558497487125119004)) (node (lf 17114833147) (lf 1062952873400860732) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357631633) (lf 131955624009812) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819325103) (lf 9150593953745941037086) (lf 12819325103) (lf 12819325103)) (node (lf 70925010214945) (lf 135805658841168) (lf 70925010214945) (lf 70925010214945)) (lf 9445881518900173848766))) (node (node (node (lf 2617368583) (lf 3457381) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 1008901983707070510) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 8486457139288823463994) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 1062957271447273486) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087519273106) (lf 1135014318682636312) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 417831) (lf 6862972505321892069400) (lf 417831) (lf 417831)) (node (lf 1098999269653364932) (lf 87964353036302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007251) (lf 999887084515360800) (lf 2007251) (lf 2007251))) (node (node (lf 121508719730843) (lf 1135014320159031342) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 9150422815860589019164) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298154428528259072156) (lf 103359462211635) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727329366109) (lf 8781641078763290329156) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454609) (lf 1035953271707844708) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862469153) (lf 9297969753449839362088) (lf 70922862469153) (lf 70922862469153)) (node (lf 8634112179769926238370) (lf 1071931485486956552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002353))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450033) (lf 1008911879311720512) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 1135023667752697940) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 1071977664975962126) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253401) (lf 1035935127148740636) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 7896161310237346398232) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 5839167513) (lf 120958292295694) (lf 5839167513) (lf 5839167513)) (node (lf 8389566517) (lf 8191237171017337569328) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882882575) (lf 1026927929907249210) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021037) (lf 9150593952646429409308) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025162911) (lf 107760126132292) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224653533) (lf 9445804931310846591046) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6711312418) (lf 711652313672171544) (lf 6711312418) (lf 6711312418)) (node (lf 141300197728417) (lf 8265105207707556298792) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008066820260036) (lf 8117414143935113560072) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141303956250817))) (node (node (node (lf 25290780827654) (lf 107212988088350) (lf 25290780827654) (lf 25290780827654)) (node (lf 106114751766697) (lf 131956428898400) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989263) (lf 1117024664016584800) (lf 6375989263) (lf 6375989263)) (node (lf 567514583058202670) (lf 7231970438291049119770) (lf 567514583058202670) (lf 567514583058202670))) (node (node (lf 17044376608787) (lf 878297596123529256) (lf 17044376608787) (lf 17044376608787)) (node (lf 12953526441) (lf 9371657643955939688476) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 98416626106394) (lf 16846135515) (lf 16846135515)) (node (lf 1040503) (lf 8781641067768174051376) (lf 1040503) (lf 1040503))) (node (node (lf 999903581552459926) (lf 1135014321366990912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298010295745849426076) (lf 963864888861179934) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690051105) (lf 1153030368271532102) (lf 53332690051105) (lf 53332690051105)) (node (lf 115457138711704186634747998) (lf 9445804944504986124382) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8486285992611741450374) (lf 1008892088102420508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 131954281644096) (lf 1614019) (lf 1614019)) (node (lf 15504023753) (lf 846761396367736846) (lf 15504023753) (lf 15504023753)) (lf 3440925)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 102266259734690) (lf 98967590404148) (lf 102266259734690) (lf 102266259734690)) (node (lf 459414445757054982) (lf 8264979113515059462196) (lf 459414445757054982) (lf 459414445757054982)) (node (lf 1080990369708572840) (lf 1071953475719790606) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 12147957907) (lf 878294296514854936) (lf 12147957907) (lf 12147957907)) (node (lf 1482931) (lf 9150287705672744402968) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 1112496869227397128) (lf 1744981) (lf 1744981)) (node (lf 17248952557) (lf 846764696245076000) (lf 17248952557) (lf 17248952557))) (node (node (lf 6241361947) (lf 126456924831846) (lf 6241361947) (lf 6241361947)) (node (lf 16845889723) (lf 1144008873822109724) (lf 16845889723) (lf 16845889723)) (node (lf 123709890928845) (lf 891811144321777712) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114816747) (lf 8117459212916736180292) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910161) (lf 1026938375871692886) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325167) (lf 9298275992726942973982) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474209) (lf 140754065293392) (lf 141302345474209) (lf 141302345474209)) (lf 70927023841377))) (node (node (node (lf 13355786375) (lf 3424615) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 1144013271063314484) (lf 61026049777679) (lf 61026049777679)) (node (lf 876623) (lf 8486511182484352008250) (lf 876623) (lf 876623)) (node (lf 1958123) (lf 990900775847247886) (lf 1958123) (lf 1958123))) (node (node (lf 1237015) (lf 756690503801831452) (lf 1237015) (lf 1237015)) (node (lf 1515687) (lf 8486313005409049673752) (lf 1515687) (lf 1515687)) (node (lf 5839052823) (lf 103358119960590) (lf 5839052823) (lf 5839052823)) (node (lf 2056403) (lf 8191345248612301635616) (lf 2056403) (lf 2056403))) (node (node (lf 14832607389) (lf 963877534721294388) (lf 14832607389) (lf 14832607389)) (node (lf 4575080794195117899804) (lf 1008916278163537948) (lf 4575080794195117899804) (lf 4575080794195117899804)) (node (lf 53332690001951) (lf 990895278289027123) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 999907975236288582) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8265006124671624773776) (lf 1144039662764933220) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288176160) (lf 8264979106917989695528) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 64328745918533) (lf 8117261021547782684680) (lf 64328745918533) (lf 64328745918533)) (lf 141304358969569))) (node (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (node (lf 4295368750) (lf 1144019868133081152) (lf 4295368750) (lf 4295368750)) (node (lf 15906480325) (lf 131956429357152) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167116) (lf 1153043558988234766) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825475609) (lf 1144021518205829148) (lf 3825475609) (lf 3825475609)) (node (lf 3825639449) (lf 9150548914451132366872) (lf 3825639449) (lf 3825639449)) (node (lf 8120967253) (lf 129754385448974) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 891809488611885104) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615255) (lf 1135014320964337722) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472885) (lf 9371972895929856196636) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 999906881429028932) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527037) (lf 1153042459476590672) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6912548903) (lf 864774701003046936) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 9298167911833444024360) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208400238163494748198) (lf 9445615746041636225032) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9482770506747171700928))) (node (node (node (lf 97317584773257) (lf 107214464483380) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607917) (lf 136355549151352) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040845519) (lf 1135043461646352504) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058031) (lf 882790194729222170) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 261225272941174802) (lf 954870334661230632) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 16711622825) (lf 7084306414808068325404) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 1112510064575086618) (lf 14967070875) (lf 14967070875)) (node (lf 2089207) (lf 9445732861622180626480) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793629) (lf 123158725681248) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592303) (lf 6862999530218191224862) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329681) (lf 120954265763920) (lf 70925010329681) (lf 70925010329681)) (lf 141304358985967)) (node (node (lf 3825606697) (lf 1134992877669023772) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 1008923975818674262) (lf 1613893) (lf 1613893)) (node (lf 16175128745) (lf 1062934181702746126) (lf 16175128745) (lf 16175128745)) (lf 3440927))))) (node (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 954849992085504030) (lf 11879653543) (lf 11879653543)) (node (lf 125908377215173) (lf 138554572636284) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175112393) (lf 990879885126008846) (lf 16175112393) (lf 16175112393))) (node (node (lf 96767761850504) (lf 117660831580246) (lf 96767761850504) (lf 96767761850504)) (node (lf 132504104607889) (lf 1144052853481914492) (lf 132504104607889) (lf 132504104607889)) (node (lf 6443114574) (lf 16576544819) (lf 6443114574) (lf 6443114574)) (node (lf 9372026984762366017710) (lf 999883785980477466) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 120409073901723) (lf 131954482937896) (lf 120409073901723) (lf 120409073901723)) (node (lf 67624059232283) (lf 9297915703657241051164) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725987057749) (lf 882793495881351200) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018101) (lf 8117450201319434911804) (lf 17249018101) (lf 17249018101))) (node (node (lf 53330676293661) (lf 136352865214584) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341883) (lf 8264979101420431556638) (lf 8523341883) (lf 8523341883)) (node (lf 6510321697) (lf 135804584968272) (lf 6510321697) (lf 6510321697)) (lf 141304358756543))) (node (node (node (lf 1613957) (lf 3375425) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 117659288076374) (lf 12685025453) (lf 12685025453)) (node (lf 7896134315035445444742) (lf 1080987067951611956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 999902477677985806) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147957893) (lf 954870333587488792) (lf 12147957893) (lf 12147957893)) (node (lf 4094107701) (lf 6862900447727854010392) (lf 4094107701) (lf 4094107701)) (node (lf 121510330785989) (lf 74774777298952) (lf 121510330785989) (lf 121510330785989)) (node (lf 958515) (lf 8707745996286051516448) (lf 958515) (lf 958515))) (node (node (lf 6241624093) (lf 878307492130979886) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026781) (lf 8264952078723155656732) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717709) (lf 990890336124108848) (lf 139103053717709) (lf 139103053717709)) (node (lf 2072701) (lf 990899676335702084) (lf 2072701) (lf 2072701))) (node (node (lf 123705863938201) (lf 1144031966183538774) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222010417) (lf 6862972514117985091624) (lf 35738222010417) (lf 35738222010417)) (node (lf 140752589652128) (lf 693629111150690312) (lf 140752589652128) (lf 140752589652128)) (lf 70926889590881))) (node (node (node (lf 21991843241990) (lf 3424627) (lf 21991843241990) (lf 21991843241990)) (node (lf 12819243183) (lf 131953878761530) (lf 12819243183) (lf 12819243183)) (node (lf 1679555) (lf 9298276008120105762874) (lf 1679555) (lf 1679555)) (node (lf 7315734628) (lf 120952453726222) (lf 7315734628) (lf 7315734628))) (node (node (lf 10671562903) (lf 864776894858919964) (lf 10671562903) (lf 10671562903)) (node (lf 1466519) (lf 8486340027006813945880) (lf 1466519) (lf 1466519)) (node (lf 1108007568553951430) (lf 108863664209934) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 9445732852826087604256) (lf 2007157) (lf 2007157))) (node (node (lf 18144022421519) (lf 1135006070465912884) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187757) (lf 9150539909450900865052) (lf 106115557187757) (lf 106115557187757)) (node (lf 4649011904371877396558) (lf 1153024867290284083) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 141304224768189) (lf 8707854103567829532742) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1368227) (lf 136355549569144) (lf 1368227) (lf 1368227)) (node (lf 141300197744829) (lf 8265006128515753967656) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676963) (lf 720650712538939400) (lf 15906676963) (lf 15906676963)) (lf 141304224751857))) (node (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132503030849709) (lf 139651399680126) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376005711) (lf 139654084493438) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007367613317292) (lf 720660608143589402) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520954929289) (lf 1008913529518686238) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825541145) (lf 9298194924635115274264) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 135805658841102) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 990888681219424304) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076311) (lf 1008913531800387648) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905971885) (lf 1144046257217454108) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161129118) (lf 108863664291910) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345000124) (lf 1153051255569743952) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11342766215) (lf 94568470151196) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 131953073684526) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040911015) (lf 999873890375827464) (lf 16040911015) (lf 16040911015)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 11879653513) (lf 1116979578671136798) (lf 11879653513) (lf 11879653513)) (node (lf 8412634141899923931268) (lf 8486313017503677579310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369576617) (lf 846773490995822606) (lf 15369576617) (lf 15369576617))) (node (node (lf 10109185075051814371347) (lf 16107307075) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8855301943827497287824) (lf 6862891440528599253016) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 5704933395) (lf 135798812950536) (lf 5704933395) (lf 5704933395)) (node (lf 9372022478413690945710) (lf 8191345245313766752282) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983818403986) (lf 1144021519011135528) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819341499) (lf 109962706780188) (lf 12819341499) (lf 12819341499)) (node (lf 558499136593936468) (lf 135800424103968) (lf 558499136593936468) (lf 558499136593936468)) (node (lf 8523849851) (lf 8117459208518689669180) (lf 8523849851) (lf 8523849851))) (node (node (lf 432380750814494748) (lf 1008922877850550356) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 12953575599) (lf 9150539910550412492830) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 135805524607056) (lf 8657838161) (lf 8657838161)) (lf 9445881521099734106334))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 129754989985965) (lf 138550009004156) (lf 129754989985965) (lf 129754989985965)) (node (lf 13490512069) (lf 9298276004821570879540) (lf 13490512069) (lf 13490512069)) (node (lf 8255299691) (lf 107757508788238) (lf 8255299691) (lf 8255299691))) (node (node (lf 14295670917) (lf 1035935126880305176) (lf 14295670917) (lf 14295670917)) (node (lf 1098981675520925874) (lf 9297870665461944008728) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832804037) (lf 1071955126732570632) (lf 14832804037) (lf 14832804037)) (node (lf 2023669) (lf 8117459193125526880288) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682651) (lf 1035935128356700206) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860061) (lf 8264979100320919928860) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265136760400524181660) (lf 882808893070671932) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492573) (lf 1153029265336959044) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677861009) (lf 1117015865977405536) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737953509409) (lf 8264952085320225423400) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772459235) (lf 990866690986328072) (lf 15772459235) (lf 15772459235)) (lf 581033629485629504))) (node (node (node (lf 2684551177) (lf 3424633) (lf 2684551177) (lf 2684551177)) (node (lf 16040452263) (lf 109964048859200) (lf 16040452263) (lf 16040452263)) (node (lf 1794255) (lf 1135039060378615872) (lf 1794255) (lf 1794255)) (node (lf 132507057873069) (lf 140746078945294) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546503) (lf 963877533110681628) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 963880281621315608) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 7986610190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 7305793455477668479024) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915351) (lf 109964250529850) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399665309) (lf 9371909845535072895004) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025195679) (lf 1112497972765573188) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224719085) (lf 8781650087062056714310) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6778429481) (lf 1144050657881211000) (lf 6778429481) (lf 6778429481)) (node (lf 106115557171361) (lf 7896161319033439420456) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676933) (lf 9445525674049088651272) (lf 15906676933) (lf 15906676933)) (lf 141304224686273))) (node (node (node (lf 7379454317793767399558) (lf 85771571191836) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751783057) (lf 1008923973939626070) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449731143) (lf 9150593984532266614870) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 792718202181648410) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349897) (lf 1135014319085289502) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622761) (lf 8412426952121298173980) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 846775146571595802) (lf 6376087579) (lf 6376087579)) (node (lf 9298276040562678857908) (lf 1153018270220681264) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843104918) (lf 131954483134528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697964) (lf 8264898036627138740254) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338141) (lf 990900777659367494) (lf 6510338141) (lf 6510338141)) (node (lf 2089087) (lf 9445732885811436437596) (lf 2089087) (lf 2089087))) (node (node (lf 11745419399) (lf 864776900026302492) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 864793394579767354) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 8781641045777941495816) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 12550791341) (lf 1008898685172187176) (lf 12550791341) (lf 12550791341)) (node (lf 459414446226858050) (lf 8486340039101441851438) (lf 459414446226858050) (lf 459414446226858050)) (node (lf 16711753897) (lf 990888681219162126) (lf 16711753897) (lf 16711753897))) (node (node (lf 10403111059) (lf 139651064135806) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 8264843990133075312664) (lf 483379) (lf 483379)) (node (lf 14698602707) (lf 720650710592782344) (lf 14698602707) (lf 14698602707)) (node (lf 17248952559) (lf 8707655924293503942688) (lf 17248952559) (lf 17248952559))) (node (node (lf 33537319477275) (lf 13423370412) (lf 33537319477275) (lf 33537319477275)) (node (lf 16845873339) (lf 131952939335708) (lf 16845873339) (lf 16845873339)) (node (lf 558499136593887260) (lf 882803945067020336) (lf 558499136593887260) (lf 558499136593887260)) (node (lf 16980599019) (lf 1071960072789819452) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910173) (lf 1117009268907638868) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 9298167906335885885470) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490653) (lf 140746078945331) (lf 141302345490653) (lf 141302345490653)) (lf 9408965512754617893054))) (node (node (node (lf 4764852231) (lf 3539301) (lf 4764852231) (lf 4764852231)) (node (lf 34637904994319) (lf 131953073455150) (lf 34637904994319) (lf 34637904994319)) (node (lf 110514207752328) (lf 9150539925943575281722) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941739) (lf 1071964470836232206) (lf 1941739) (lf 1941739))) (node (node (lf 954862087250788484) (lf 1144021517937393688) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 93696104730989123072213014) (lf 9297942723055982067736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 98417028366350) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 1062937480238071840) (lf 2007219) (lf 2007219))) (node (node (lf 12684894365) (lf 878304193998700596) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810909) (lf 8265006121918684200988) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976408625308) (lf 103366106153020) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68727329235005) (lf 8781650085962545086532) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7084274890716363292816) (lf 131956697751652) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96716463925156082222497824) (lf 9371756729744811786280) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 6936669400828223897608) (lf 1876069) (lf 1876069)) (lf 141304359002337))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622121) (lf 131954281414720) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925339) (lf 1008923977697722454) (lf 1925339) (lf 1925339)) (node (lf 132507057627309) (lf 1153042459476590606) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2214797335) (lf 131954482839580) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 8265096191712208519192) (lf 1515577) (lf 1515577)) (node (lf 8120967255) (lf 135804450734094) (lf 8120967255) (lf 8120967255)) (node (lf 7852564565) (lf 8707746005082144538672) (lf 7852564565) (lf 7852564565))) (node (node (lf 52231030431759) (lf 1035935129162006586) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021021) (lf 9298167905236374257692) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862863) (lf 135802840023108) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224653501) (lf 999920069864292432) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6711312424) (lf 756688309945958424) (lf 6711312424) (lf 6711312424)) (node (lf 106115288670369) (lf 9150548923247225389096) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455)) (lf 141303956119745))) (node (node (node (lf 42882966872070) (lf 107213659177000) (lf 42882966872070) (lf 42882966872070)) (node (lf 97318390276241) (lf 1117015862554853472) (lf 97318390276241) (lf 97318390276241)) (node (lf 7449731087) (lf 1135039062526099552) (lf 7449731087) (lf 7449731087)) (node (lf 567514582789767214) (lf 846761397710192666) (lf 567514582789767214) (lf 567514582789767214))) (node (node (lf 32437673631771) (lf 878304193193394216) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 774711505353768988) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 84670381948954) (lf 14832853147) (lf 14832853147)) (node (lf 974951) (lf 9445723854422925869104) (lf 974951) (lf 974951))) (node (node (lf 1318945) (lf 1144021520621748288) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 1008900885134966814) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338129) (lf 1153057307581481030) (lf 6510338129) (lf 6510338129)) (lf 115457138711704186634747966)) (node (node (lf 1384489) (lf 1026906486611935260) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 1135012670757371968) (lf 1630403) (lf 1630403)) (node (lf 15504023721) (lf 891797393312530446) (lf 15504023721) (lf 15504023721)) (lf 3490077)))) (node (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 128654538801314) (lf 102266125287482) (lf 128654538801314) (lf 128654538801314)) (node (lf 3763523143490421145606) (lf 9150422829054728552500) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 1117019166727536808) (lf 882808885621522446) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 14295441555) (lf 107213927677976) (lf 14295441555) (lf 14295441555)) (node (lf 1532083) (lf 9297861658262689251352) (lf 1532083) (lf 1532083)) (node (lf 6241820755) (lf 891787497708085256) (lf 6241820755) (lf 6241820755)) (node (lf 16175177905) (lf 8117414157129253093408) (lf 16175177905) (lf 16175177905))) (node (node (lf 51131384569883) (lf 16107724972) (lf 51131384569883) (lf 51131384569883)) (node (lf 16845856923) (lf 6641611578635998052380) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218709) (lf 96762392371248) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 8191246189211708604484) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863954577) (lf 1035945575126450262) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325151) (lf 810742502201393192) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668572) (lf 999920069864292403) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841345))) (node (node (node (lf 13355901063) (lf 3457383) (lf 13355901063) (lf 13355901063)) (node (lf 61027123585039) (lf 864793392700719162) (lf 61027123585039) (lf 61027123585039)) (node (lf 745539) (lf 1080987068354265146) (lf 745539) (lf 745539)) (node (lf 1925347) (lf 999907975236206606) (lf 1925347) (lf 1925347))) (node (node (lf 2080579607) (lf 878294296783290396) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 9297969744653746339864) (lf 1515671) (lf 1515671)) (node (lf 122609976631495) (lf 103366105989134) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 8707854082677108604960) (lf 2056371) (lf 2056371))) (node (node (lf 990895282853224602) (lf 1008913530995081268) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 558481542260146204) (lf 1026930676673052700) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 69825498701855) (lf 990895284127760444) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658288700) (lf 1062958370958999622) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8265006124671624741008) (lf 131956831969382) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268019740704) (lf 8486340035802906968104) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852630117) (lf 8191047997842755108872) (lf 7852630117) (lf 7852630117)) (lf 141304358969537))) (node (node (node (lf 92919001391241) (lf 3473789) (lf 92919001391241) (lf 92919001391241)) (node (lf 4295368744) (lf 117661167124566) (lf 4295368744) (lf 4295368744)) (node (lf 15906611405) (lf 1117015866312949856) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167084) (lf 1071986461069115406) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825410057) (lf 878294296917508126) (lf 3825410057) (lf 3825410057)) (node (lf 8120639541) (lf 8412724187497681911832) (lf 8120639541) (lf 8120639541)) (node (lf 6510256153) (lf 129750358917134) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 8117459201921619902512) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 1144021520219095098) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557073053) (lf 9150620974244193681436) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699514015) (lf 1112511166905303108) (lf 140202699514015) (lf 140202699514015)) (node (lf 139104664395965) (lf 1062971565098647632) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3154436131) (lf 109961364504600) (lf 3154436131) (lf 3154436131)) (node (lf 7121298999747529801888) (lf 9298275998224501112872) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911075) (lf 891787498379329544) (lf 16040911075) (lf 16040911075)) (lf 9482770506747171569856))) (node (node (node (lf 10738606216) (lf 107214867136570) (lf 10738606216) (lf 10738606216)) (node (lf 132503030833297) (lf 138554572406908) (lf 132503030833297) (lf 132503030833297)) (node (lf 130856783569094) (lf 1144050660901109880) (lf 130856783569094) (lf 130856783569094)) (node (lf 140203907735759) (lf 8117450182627737239578) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 405340461017030674) (lf 963877533915988008) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 16711622809) (lf 8264898035527627112476) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 1112511164086730778) (lf 14698569883) (lf 14698569883)) (node (lf 2023655) (lf 9445795912016963928112) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749209) (lf 125357748936804) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 8264952079822667284510) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 135804450734160) (lf 53332689952801) (lf 53332689952801)) (lf 141304358985951)) (node (node (lf 3288670217) (lf 1144000076923781148) (lf 3288670217) (lf 3288670217)) (node (lf 54981219098690) (lf 1144031964640034902) (lf 54981219098690) (lf 54981219098690)) (node (lf 16711999689) (lf 1153006175592333326) (lf 16711999689) (lf 16711999689)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p35437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166409c8532a1533324224845b215242b485250afa04a0b5438487e4a15b417c39384671e9a3c7c3988f510b3a10e4200849d027214c2854c4491992417c23190a91e7e1cc47a190af1c7611dc7a0901d02c242b474150af8e623d0c2cc84490e4e118c71d84771e8240743c18697033a1f82854c46b1c8242a4234846b0892417c23187311c86391480e81611bee42b608d8697027227e2854c46b21523902855c3ab20ad42a6234846b0b3240f4224905f0e4e118c3988e431c8a40743c1819502c615847f1853099933324853d09b214b3cf423a8e3aa13711ac2338e3e9993426c82f872709e2332479f87311e86165c296849d087212bc2008f1a999311ac720846b08d213c484d905f0e4e118c3988cc91c8639142cb909da0a61e0c2968fe50ac1426e82f84630896426c235847708ea3cfc7568f411e7a1cc41d4909d1e85426e22d843d214a426c21c84671e9a3ecc78f50a588b610f4852909ba1363cfa852ce4120be1cc4234844b08c6380c7218e45075242763c1825d04624272851c22f1441428684f8f4108e63cf284fc46908ce3d3a84ec6970d15426e78d90998b82191a84bc1390a5d42562518514a12713f408650918396089280ec59b2039423e3c68566a11b1acc35d876aa1171e0c34550898db61daa843c599210b116c7de508387f61b12840c4f120b141fe00d80b0a0fb15ec06d8192a0f72f0c1928bb4a0f30bdc1ef50778ae6144a838c0e900d1417e82f9070a0eb08c4839c3a104b941c68208f3ea0df127428a505f887a11ac82f506d893a02cc06a8048a0d718f4834c22f0441419e0ff804aa0cb1a5c831c63d0d15418631e8225003e116282fc6491c81417608f85830a25416e2c8848aa0b318f422c505783fe097a829c4f10f06414a82ac4f120a7165c2b350518b12122a827c1250a2541362ca848aa097024c3b650498c7a0892823c58f09154116049904389fa042a820c43d0c9140fe38086fd0ad540f6224844520731c0437e8560a02f112c22285e50d321a221f4d03908b6405c23583e8a073163c81c503b8276070281cd01708d638e281bc3150219405e80b90370b06116c232846b1c7940de80b8465206b11ac71650338d3608ba80ec7830acd405e80b846908d6160c80e90318f0640aa817c02500d91d4e3a387530d8940b601e8431085140ae22584450d2e1794342502983fe096a80ece3708b6395280bd01d202d409e39c8648a04b0f341ed82d4a047111c810c2a30542008280fc1ff03a1407622d846708d6406e2c18e509de3160c77850198bca10bc214501788ce11ac71950158e4e1922809c7e50d021f7a5a0c11d1681404680890130aee160c7b75013a0223d742b78f62a02315e42c785851ead403e1fb81e905aa10a421581e308f2008424c84c8a01b402c10482d4a0170844076806ca013009c22d84af08193ec622f8fb0a00f07747bb45698b16122a2b2c569089e1592802c67f0cf21162801c0cd0991204637e839910211e4e37e879286ab0d5438d8764a0030afc15d81749fff16642994ffd85e602c27fdc39307c13f5624e852c90c73f544314f9f8df63e7a7e6cfcd05513fe617f8f9e9fef0e4c3e183e686170a5c07b830a9feb0a5c1854ff3857e0aec0b54ff190ca218a7f7c4ef02a603fa7f6c2cb07cd3fae0d683e49fd306a41f24fe787da10027f2c0d11fc7124c2654fe1859e05aa405c85110152076432881c9fbf17f434747f18fe20aa27eec5c70d8905c60b882a8901f0a5c1c280f70de60bac05f880e9fb70e441f34fd9873a1a225e7c2f507260a0c1f0480f82b20adc5e787fc8fd31fa440742a9852a0aa27ebc6fd0e2a1e3a7eac86510953f4e415884f90a2213a7e8c7150ec905c6404884c82db05b416581709f9f1b9c3b3482d8fd220b241fc843107d1fc640487f09f9b20a4404c85b1011204639087928fd71fac40882b690072144401483990ca20e27e5c827076d1fce06982d48fcf1f9c3f94fc9853e1bf439086c4855f0a741574fc79dae1cbc7694fc587063f0e3888309852e0c227e0c7150f211db627b810a8ed31db4358876895fb2bf45d6832b17713efe17282df17593e5638080c90926132263fc37d077e31f615b8f95104d0fa61f48e570b06393a1f4c58f0b0a391a1f2c3e905760f92626cc4d18fa1e7c63f4fbd827212bc2974fbb82c23ee6049810a97af1f141c9879297ab03c40b282d497a70f641e582d497a30b241f0424384860adc4028bcf90a22052214c3f708512b7635886bd09692b6617d80c901e12b5e56b8ad915ba13445714adb95b62f5c5ed84d117a52b6e56d8bd509a62f4256dc4d709ba2f3a56bcad515b6134c56b4ad589ae137456a4fb784921a227dac3ed1f6717042014fb18c6e11627d7c1cb0d893eb607480b09f5713e43624fa98622057c0844fa7847601e27d2c4fd08b13e8e0ff8fa18062012a7cfc6db0e153e7600b80111f37083c0354f9985ee0f9a7cbc85b10893e5643288109f27007c00b85e508513e4601b807881430e7c38a80a09f1f039c16a4f8d8a0e1b4c39f40a18dfa15643db87928137026c05080209f1711f434641e98dfe07a416a4f8987321c841904f8785ee06bc0784f858dfa1a0c7c1c1f10bdd3e0613b822e9eff03242644f7d841a081c16a4f7b807e10b27bcc2d9064a0ee27bbc5a90bb5) (ReplayFast.packedGroup 6 0x3c4c274844300123fbc8ac51439f663c4478a915f1e2e189c324872f1e320f740de81bb00fa03548a151618ede19c28afcf171e2a189c7d98f110c8e1924368872f0e563c641ee915f00fa03a40df515f82263c4469a8d391ba600ac03c823f22b24576276844307e600241f881030d5a2094184515b9f7239da88ac3c9222945660958e76a1bf03a486f4fb39f6610f478a86470b6e42cc2e08f04a167116c8595157a29207028aac63d22a711ec8a8c5e50d11453e12282d4a29b374c8a5c02b00ed452607180eb05a9451e2f3861aa28b08c483551439ba645060158048a27f024c059513d8866109a89dc5e703e944e65a9853d169544de01b913589761062899c6270476427c03c807b0a860014221513188fa11e478b8f0d225f08ec7c8512d82a63fbc895c00100ed428683f9048a13f189c11d8674a11f412c73b5053828203cc0a98f891e261664278847d0acd40762f28428a033081410582d4a01b00ac03c500b88b644a2803c02320192f560638bd49ef3160c2454f7788ca1212407c179101d2b56011900a90cb11f480e485b88fa423a42cc6f7200d21462718ad490931bdc7bb45dd8dee17722edc6f70bb50ffe1f683fe88070fb4201430d852e0c32382c6f30e091de637a87788eeb1bd43ba477b8dea1dea3bbc6f50eed107e1f7841e882f0fbc20b441d87de107220dc3ef0835211e1bd8f7890874284232909e906311ec80c482f88fa414a412c82f10491fe641787f8902f214440b481390a2204a047c831011d1fde41887f6906b210c41a484590b6211240fc85b10b1206642d881e8ff721943fd46ad90921ab240bc8470d590ade40c82b6902b205c15b4813902a0ada3f6c813056d023e3f6808e9f2311c47c85129804a103a7fcc6fb1ff1400e24c90029f831bf47e04bcf8f862f3a5ebc6fd17ad3efe1748fbe885b0fdc216442587ee10927bdc3f71ef51e3e37e878e8f2f1bf43cb47918dfa1e4224dc3f9093510361fa840c8f2b1bf43ca470b8df61c2a7c1c6ff1f0517be37f85ee88570fdc215442787ee109a2dac3fb0b69102e1fa840a88270fd4209441187ea1042207c3f5081d3e4e23d8f929eff1c047bf44c78e02131a267c701099d132638084c8899b1c0426651278036086c087512580fa00f40748023086601a2891c5e10d893ece7d98f0d1e2a40247da8f04a0130fdc2179008a24311ec22c50f789ea43da88fc15d05a9447638a86e30b921b127d9cfb31c45446e222844f0a5d44662e485d10d89445e3b886749f7b04e407481c09f673ef47d98f04900b03a4402511587ae44227d9cf1507de3eca889c71b044544460248077221f03540a081b89f7b3ef4886c03708330fbc20c5109807244227dec45b09763ef4789510b87920934147510980760b52882c13901d22a5a402d1050165090615b881510a22014120510788fa13c42cc85629f7b13c42cc8fbca20b0054033510387ea4022880c12f0ed943fe2be848680e3083c037c06f001a01c287ec63d0492087a87dc7390a253e5e15b86ad1f2e204a87cc2f7016143de27986c4a1eb15ec66450a1a14211b42378f60a1e7417c34250f1827e279a877c21105a943b6090811b1ccd206e15b882f103542263f090890fc543ae17a83dea12318fc8484e9f8c4618842d685ee9ccb1c1c3f24d419a8204540918e789a833a7c08e8e649a7f34fc6a082d4a1d30ed452a50e787f21162785cf070e5e3c2a7c4c29f1f1143964b389770f4225c2871c4df0a293a3e08d81271d1d438638f8792a1bf008c03350d5872243540b94321853e0e5c19050dd80624272734c121024e046c73450db94ba29543d08a58a1b3163428950d7853e0c8286ac2bf07bd132e38084caa1a71b1482f83fb08b143161d4825ca13b036c02450658c821b12822c11d208a39da21cc43920ca11942388e22a0cb427421c847108da11947248e4b218a05846fc811b08ca11c42368e4908de39340b08df9028210f432487311c9e1e0c231843b02020ca412e823120c9431621c847108ca392c2378e4d08da431472450d187560cfa862c43d218a409c72350c588c610f482990c4a19f1c243f1483d90a220f2866c63d0441432e0de81b905ee0f82864c4930d89427621c846508e242747114845908a1ab2863c78320c9427684e843908e2119421e8e47204e392a3ffc8310ffd427621c909d08e2119412a90c70b2e0f947258e050106393c09083a913de1cc42928a5aa18f11c423684651c91427621c909d08e2119421e8e4b218b393c3988648a1870fd421a9008a13b10e42388465213a392a856d0ad0d89427621e909d0c9143062db8646a13b1c9c21c846f08e211b42328463218233447248e4d09e24272860c72708de11c4236846508c6112c7248e4d0f0641d634b9074a17f161c28850bd8b26063a85dc1450af6036c0c650758fc241d4345443988723c342358e20a173128c7f3507d8752048483e50b785960f7a85ac4ad094e417a859c4af21630fd401384129fcb1c047f250ad87f618fc22c50a58c824292854c1cb0041429631f86c49fff13c47ff4fe38e023f8a82fc63b0c721b1221cd05f0872429479f87391e75429682f843908d6390439c8e3c99930ea40c74439a0be332485490ad214a1c9c21c84671e9a1cc47a8859d027214dc24e84af08023c7a856c72709e2)) (q (ReplayFast.packedGroup 6 0x13a428840ef81de3e3a8ccc4c501a545e62749178a32f04e48cad0b91e21464e2db8402a3230e5486b518f88ba174c33286e5082546363728766a317117434f85cf0cc14626218803d00d144e63c185608e47170489c43218e460c828c3c0cb019e00828c2c02b1ba5460e397864ca30317942124fa588fa3e928bfc47d1e2531f617183bb017e31f28bec5b7081d45ee1188078a2f315bc2885177807a00828bac72f0c9145ce7ca8426a2e316dc0e9516f85e20aba8b6d10900cd45ae0158fa6a2d342e4782515d84920a3a8a2c831085e0034208514382563ee289cc4a307fd44c603e820f051d041e0838e22a0eb1a3c2b28fb38bae22e625b841e87e71a240abc5d70835041e7d98f111e2a041c21d843d08ee11d478b8f1302ae0fcc0a081611cee047408080ff060600048a2807487e710f423b8f1708ea3c4c0ab8ecd08c61924393872f1e32166c432878308ae41d20abc6490e5e45a42cd8f18820f055c1f981411f663c4478a8d371a76453401180e9117201ec03b8231005200dc786863d20d60fdc23d8303020e39dc08e90cb89da0402083c12b0126041c18f80b30162008422c86ed03961184474c4ab0d8922e60a0914d01d2008c7888d371a7601f44748113023a39dc0b0815f02ba4064033910904920f5c45c859f038123a60a0914d00fa03a40118d371a76450c220824911d239dc0af815d0256024c80c80b31172127478c872f0a2923a612481010606412400b820f00cd22e61ee869b051d1ab6412886a87e7055c7d98f111e2a0fcc3568113023a411473b8f1301263ee42748109089e114c22484570e4613fc18d88b90c9a16dc474856d0a1e127425190b11e0923a676681771a6e34d469c8d3b21961e644748231226234dc69d80810372452434b85e70d11432e2748f19219615cc040850f004603a480bc49d016522e678a815707e63b347d98f110d5a044c8228f1309d2047473b8fb90892115c04981090e4613fc45c81771a6e34d469c8d3b0e5e23a41188645202e008c07480b301621bb436281cb045e087a80bcecd1ba608bc0ff821f0386074a45ccd371a76191c22185b707da0fbc7828f0d004e104c25986c5039617ac2da46ad9e2a3ecc78886ad0ada22e43248fef8882144a45cc6ad0ada0fcc7668f1502ae19a47d98f1102ee34d469c872f0e561cd478c88e91172166c11b85111e261274251849f1fde3c143148027108a219c3bb854b0a8e054c25d8e771e1a04ac7dc8449085e1032356c3f31d9a3c540ab8fb31e2205dc69a8d390d5a193432485b70882144c28a849d202e1e64474823120d60c0c89c802301d2457473b9165825644fa8aec49d0202054c78988650892104c2518f04a2733ecc040869714fe27e438d812b21ae3e241c69088a02f3ecc78885851e311ab61f98ecd1e2a055c7d98f1102ee34dc69a8d391a761c9c3978f1911d222e4118863d20d6405c09580931f720c7c18d845309fe1ab4898c02301d206ec05980b107b61bb488490a90d89405e1818e771f1204040a98f13226241d27f7cfb31e2234d469c844322ba39dc095822f118125b627e886491d301ec03c825b04ba00d4019837f05c231f41dd46ad9f663c4478a872f1e320204117869714550fce0ab8fb31e223c5469b8d3b07e6110431282490d5a044c08e90451cee3c4c0498fb90212113c22484ff063623a4326872f0a16143478c83ff0d363c143458689004e1dbc2a384bb1e1a17b42f591491f9212cc05948e98b6e170478280270d32104c34586890966177c7e446ad9e220fcc124862b0c52110412a81771a6a34e47f788e90ada144428986d30e5e3c641ee869b16422bc459c8389077a127c41686ac91d30fcc22090171cee3ee427e8f1322ca405c73b8fb909fa3c4c27f83f304921cbc4b68f19229a1a6c47484c722713fbe78883f3049211040958e77202e15b40d581ad0a261cbc3228f190d36166c1478f1303ee3fbc00381d2a02f0fcc31282490882405c011896d0c9a14542db85c1093a3c1421a8410a02f374c8a6802b02a63c4c23e91690c9a14542db85c1093a3c14013869908261a2480b85d708363c328b4c7270e5e3c641ee869b22cf1e0c3f051658ade144a4b6c07d1a6e34ec393872f1e320f7434d87e1037e0a3c3c280e7203123a623d862504921cbc78c869b22a10fce12a81771a6a34e432386490da21cbc3958f1907ba1a6c45c844307e60fc4474896d0d5a0dfc41683bc9173139c27488651e25055e7d98f111e2a3c5c45c8156a2b310d47825143828200248a18e76917305043138d351a7222e4766914d228639dc08e8008a28701f469b8d3b02c2057c0ae8f13203213a422183ed07de3c147869133804a00f4218806a801313b400480fe82af3c5478b8fb31e2234d469c81571d9a22e611d86272266192412d825d213e19cc03c807b0e5e1cac0ee837f05c21de4019881310d1055e78a8f171f663c448a1915902ad108e37682ae82af095431381771a6e34d469c8d3b0c8e19242db86d10e5e1cac78c83dd0b363c4c274844307da0fbc1f983eb07e23c1478686ad105a055c08e8e7701263ee401381090892115c39184ff0826103c25986c5039616d4211802082af22e446381570779458e24e8510a2bf13b408180098012110a8acc1131e2a3c5c3138fb31e2219243978f190b36) (ReplayFast.packedGroup 6 0x47b474e41499e2a041c74e8dd31e220c047828ecd0b0e407401b8471240239dc7c88077240605040a381491e2613f40498fb903be0442180c3ef0801077e6e98f11020e3a740918d371a760c6c0ef849d014a02b428b872f1e3234e401c803b22120844384806f06022f4c0414d39804a40bc0348d35841e020a0efc107063600941fa80931a6e34d469c8d3b082216dc2e891bf03be2006076910883bf011405b82a5055e07540eb82d70422077c3f5806f1002020c12a8202a37f024c69b8d3b00422b54157831b016e03948adc1c705a9423e3f58801040540761f78dd31e2240742008f04a03b10d4766c107237e3a726e9c1071d3a34dc69d915b1e1a0fdc8478ecd0226045473b8093203a00a40158dd300463e9601084f70126043c3b683970eb60fdc7d2501d820e3a748ad8f0d213a374c01e81071d3a3b348478113022a39dc27b80930eda1d6c087839722b63c341fb909d1ba6008c69b8d3b00423e967d891d9039611e436281730952130c24d4ecda11e117c8ad8f0d07ee47d48fd8f05203a4744014800108063b347d251d188be0fdc8e891f900ed44861fb91209d9b16dc1f98ecca40f050403b519582960632847cf151f6a465280ec1071d3a050c80e908ea27f04cc89f520580820b52901c4751e2d46568fa91031e093c5e0a580769d9b3c5c11d8ecd0c6e08a434f8660a2b746548ad5201806e11c48ffc14300ed47f63138646a3f7440c8fad1f123e91d6e22f875b096214d27d2c07b087611dc23a80ff1e2e3c4c73b86311f49423e0838e9d0282050c84751f988c611dc22c86311e2d47d68fa8f0d22b700dc238915aa3ef472c36251f5a32a3c328f9c2f101e147c60838e9d086647b66e991eb81b645028c2c431230a041c74e8431213a374a8dfd0dd1ba5456e0838e9d23a201dc0a0814322b5465601b8471020e3a748ca8076a32f18f47d25195828640760998e7687e711ec80e410787e603a471183f3232e47b41088107002a00342114107820e0fcc8f591c11e0a46541f98023020e47ac0388ecd23da08440fb91971a6e34ec22f91bf1e1a0fdc8f884b109520abc8ed80b10126024473b91f3084e116427884c8a3e711ec23c8f171e2608ec8f151f1820e117c8cb80b5054a0abc0e8875b0006474429a51bf820e0fcc8f58071237e3b328f7c1cb0b6947b61f991eb00e23b3408391c11e0a465c011806d002a00f405980b11e1a12743768f9107fe0abc11d85b705e63c5c3488622a39f1b848e7407180fa01c28f5ce2307e6041c8f68ecd01d247aa8f6c4331e1a46fe01b84711f2208c411d8f170c6e46fa8f5c3f3086a3c148cb807d041e008c033801523d302cc8f3c49d1fcd4796122821e8803128c20051e388ea47860a9807aa3bf02c437680b2a3bb167429951db8c6a18ce31986c4884702c421180b2a3af1d5433151a7883608c42eb8688a29b43dc362863508b1414e2e790b2a08b0fd422e845887e70fcc71190531e22469c78691d71d9a02048cb89f1023a39dc6e9802b232e041c8d0914d1e2e4114318847b0d221794789868908ea45ea8ecc501063e043a8ebc1071ba6469c786918b1e0a465c69b8d3b23b2475c78b51d98d3e18c423d85e508521a2400a800d008200fc126914905aa3df405882f30c41475e78881070d3e00ac8cb847700ee050431b822923ad47361148660a34f374c8d38f11020e1a7c8e68f050c6e08a46e98471005601dc0a0919723af475c2248fb9168239da8ebc69f23ab464c33051cd88ba173c013840ea0a7388c1f98dd320a647348ea51518c6211ec3489150a3ab3b348e9c1ff2365474627884f71e2639dc8e1c4752385473688191cd1e09473e179870aa397025424d51218c624482829ce231ba63c3482991a79f463b32829cf0d020e1a7c238845f1ba600ac8cb8d371a76414c7c880771e2e08c40a091cb0c6e08a4110801b0022072c33086630e361db42e686c521ae12a415d82af017102ee0e882a5016b02ec00780b487e70fcc2178f05232a374c711802b07e610bc78291a7239b041c6e9802b07da465c69b8d3b0d3e464c025804908063f9c06a81cd093a002c04480b30022472c78b863108f617942da916aa39711dc8068231239318dc114821ea38f000c0e9514d828205848a684751e25471608e849d22f145fe27f86c487e70fcc711516b88be1974873c75b0e9243dc87386c487e70fcc21b5053820e18c42388dd3006201dc0a08f910462465c11490fd0442006c829876d1ced0fce0838f0d08e2374c018916b1e2e18c43488f91083208c425d917f07e5470e0a98076a2d711c46e9918b22d63b328cec229041e1a7c1455197a33a465a8dfc41b0832175c3488689097645fa8cec107233a46fc8e0c45d0b9e44a28dfc4352339462e31b8229231546260129188a37b406403351bb8e9e1b128dcc45f236f1d5432e51b580fa00940749188a33b374c083919d04523b340ff8e23236700ac02543f388e2374c01883f2a33b46748cb47978fca1f8c38a8796a3630e648d7c7210f2d3f762e68fdca35b11142288660a35320fc40a519d820e18dc8d4919d1c4546ae118825aa33b374c766845d23423c5c2e7919ca353041c31b918aa34f419c76651a5892613228d1c6310d2a19828d0c47722d5467e318919d8d2219828cdc4ed0205465e8cb8f049f1f))) (q (q (ReplayFast.packedGroup 6 0x1b7c62dc1390a612b461178a2280b304e402c485d88ea44b2341cf8924ba1f7a2f5c3dd0d361f9228dc5c721ed0c8615081cb21ed02be0578c6a842b115c22786970bbe1a22057c457089e1bfc37e868e80b313dc2f58059042a0c841ea875906ee02bc62d421580b213c427b85eb2002115c111801b0022316c21140598a3613c427b85eb00b2217410a87511ef614c2065c6970fc90166800845306420e5c1a3821b044e05d40e082cf019e032c10980590041146e2f584f709e2114c56886830a360e5c10d918702e9146e3418ad10bd608543a8851b0a61085627b84f108a64aa40ba82d3019e032c63582150041146e2f58ad10d06146c7bdcf7b0dda4aac36f8371253640cc3f24f7b89ee13c422983d5079a0f740ba82d3019e032c0108215045e31ac955929a8d072b442f584f709e2115c2278c5b0642088c11080170542072c128817505a6034487b87510a6212b436f86831ef6404c0ce8067086e2b3a62dc4f709e2114c1ea875906ee0dcc298829d0dda0e5c0ba82d3019e032c85490f695a313dc2f5845700222174111832107aa1d64057837690bb00442f584f715a2089c124885c95a32b441ea929503812b4662d844915a248bc1174c5b8bd613c427b801118b605d416982c708ae113c95590f70b5a1a5c2e386890492085c11792ad87aa1d641b880af815e14c2955c7510dd214c262fc02b00e9316e1cd83972091315e38792590e7e2b4e40f886695a31a6c349822e959f2b3c62b8ad109ae2b4a62bc4db09b2317a567cc57159e138c62d52a9859a0e6c63552a784ae076c63f5295804602022f5c5eb0a6212c494a52a59e52054c71752a38aee4a862338488a537115c22486930cb94a562f581bb07aa0f741ed81b925364a52401c6cf10054a7e3f48860a53b207442b529b81021a4c94c844908ae19742e390f70546008c211529988ae113c94bc6ff0dfa1a1294ac1bb09ee13d41ea925d07ba0f6c0dc8457252a008c117927308454a561ee8080a52700fc2144c6f88a60b1c021902098db115c22787bf0faa1a12635d04921220a8487b46838d0619f43ed45eb8376115c227851b0ea21f2c3dc87cf0d0a17ac56bcad710a231a663484d909aa31b2634cc6b09be31ba428c4e110a2136c6345291a21201b2947c40d0ba917ae37f84f309e2132416390f70bd6131a946c62708d2110a945c12d24ed4a260a08562a50f047427680fea50b3f9c241849d0ada14c229bc037083514c629884490a6d4a0e18d831f0f214a0606780c700d1152e3b8854aa4ff18dc1114dd388da12ec6e951bd81d2008c1e483d107ae108c8848091237949f6076927b855602c293cc577090546f603e91bca4ef112c224831524eb043c939c01b044549c6251850ea4df00c420c526d8b06120a935c09324d30c5408746678d621c2a32fc65f0896199a933c7150aa62f5a38cc021204207ac16a47178e2e1c6422c526585fe03c2931c433007a0fca930c3f508b6116292fc7150f6e1d8a92ec38d21ad496e369850d0e7d496638787769d4f3a8c3978ea69f831ed41ce86811f81495e3cf925587020eea929c6b10d6a154c26482cb0f25494633d8794a49f0dfc1dd524d88d61212925c6310cc5492638a8792a0ef13a483b524789e211f422c5245887a191a921c46909093e2e3c18f8a90bb0c84824420384062172240c589090149063938662a47f126c8ed51f1a3e23ee291ec4570cc148ee09784f70a5d48e622b852ea46f165c89c48e9896623a289cc47d227148d608e84ed0a213eee0958fbaa4671bec30d46338cce198438b8632a463173c8cf522f8eaa1674299922d88ae1972915c4830062106426c8048a45311ac24152278b16120a912d1df0d89488e1fb85b10b5a0084215842908f2400a910c5e905a9487e23c8428a43b0054036521b89fa05ca90cc6310d15485e37582aea42b16dc3938664a42707dc14551bf89f646fa908c4fb09f24742907c2ef016d483640d8854a41717041ff5209806e11c403b506da0da3f9a8e0c435238147ee11d807a9f4f11dc7d3480385be1c12101c803040547e639083990f2147d61d0828ea3e30e5c08751ed903e1cf28e8c5cb0ba61b128dfc64108b146162688418a2d3050c8a551598056480a711c4bb18b1041e0838e22a1df13b4822c4a3217d40762e091fc9f1f10c48814f15804612bc85980b301721bac07682ae9e2712ec2a44f118bbe45aa786c45f0cc13c1606884cc9d9b08248774e9d89e23ec273bc4730885374e27781450a9134ee26a818c893312642654d398aea3e3a69bc1330126043a69ac095080312fc24d420b8112001c05c82a503a9077e27780fe8293476c22c410783be05240838e9d1ba63c44091820b08023c348b4803d020e3a742c38d371a7611740129129081a174c24e91790a223c4c2738479084e12fc8ed90448803082c788830123823c12105cf1104163c348c2916884173c4418091588293052478681df007a374c78881071d3a161c09191f107ee100401180930042082c69c8141031a03540348d3500d934e678881071d3a161c8f88d390b423c4c0a58b8c9a7334dc69d847909fa109c2148111098a07b418d82d48417008c076806900da082c041440183be374c78881071d3a161c0918e77027e13b40a180ff0a220634044849d01aa008c05941df820e) (ReplayFast.packedGroup 6 0xa6c14c800a9fb33f64342539b879206f26c8d24d1b2149ee8a4927aa5fb024c97e539989e24e5e2cc852ea72b00dc0055393a4d60c54331866123b213fc11186e31f5d4e4614c829503a9412e099904aa71f10c4894501f85320a5480f538d852e0a54093873906814e1e14b829502424e1a9c5c7c91ff14e2627a91d0a70f0ea419c538588ca106a9c1c4f7026a14d27d4c12d1f514e0631b830f044141c601190709173175c45c856285ff0bfc3854f9b804a10d47cd537f804620129bec46b24d94dee2328482a6f311a4635537788d631aa9bac01f043d4dce23c84589e33128c8bc4e2b9c563c62888c02b22214dc622f852ea6df02740104e2ba49a38aa786c6371e194d4e2339352a6db13a4289508387f2420a9b5c6e722dd471e002804a808f471c02352138462484a9b4c63d0d323eda9b3cf77020d4d961f784e908da110a9b1c6890d0e0e7c31d93618ab21e4a7ddc4fd1f754d7e22e90b0a6bb13c42cc847d22194d6e0189134a6b313a428a53578c6e087a9aac025086210329a9c57f09054d460a58475269f15d49a6c4e90a914d2e0498110a44f11ac91353498926131a73bc4e91ced1ab60cc921e8d1b0e1c38983090d5a1dda343c68d08a21a1a9a3c093021144d62369134a68b1c4439f4e698db20aa26a0ce691a814d0e365934185d21c1298ac38726294cfe0688174a67b20747e147f18fe2038299dc6d505514ce617693378dce0aba99ac7cb05f23e7a999c5250b4d4cc609d9320a65f202c154532d8e223fd2995c39d0f294ca63cf93278e1e1de2992c73f103e2132991c59903754c863ac8532a63f1c4c3bc53158e2614fc3bc40ffa62a03fa98ec033006a204a98dc39107c54c660d58566a62f11c48d35315887601da989c7610cc54c462b68486a61f0fdc1fc91e0a61b2224010530b8f663e7a984c2f90f7e3fea983c1f104a54c163c381650acd4c0e1af83e49e2713a4789530184b60b8412e52ff80d21854033526989ee49a23afc75f0d8940de27b8135206d4bf618a8108a4d704c493552fb8a6614bc22c875f0e9a12a48414bed88ea2fb2840c3f721014be6362905f07f6491a97bc2fb04254bd63a286c4a5e73cac978d24d1c694bbe01e806aa5db11a424052eb88aa00820a3c033028e01da974c093228613fc3b692e7a3be12d405952e5807a10a2971c21d0036043a0dfc14101aa15b40df52e189da050c08052df8222006c10e52dd8476096a96dc137038140ee1e8903aa5b3025c0ae810aa5af024407280b6a54315c495043e9890a0fa42454f3788d2119c79b523d889248f296ac02508214b4e39c92d18c4e1922967c297070a206a966c1dd0b521772965c3610ed14b262348486a58f0c54110510d88e24432962c63108be491c8708458a58721a43bc51a7806e469c03c52c189da046407f52bf824a15d427490faa51310d4894510d806e443403b84b72511106e018841aa57b0ed495752bb8246144a95cc7570cbd4ade3878774a40b00fc90242f38dc20bcc15744898b1e122295ac11b10b94ace0188048a563006c00880b6a55f164c0c950ff88ce43fa956c26f043d4aae235914a9f2f16a47cb529b8916041a8c0c47b2301487e17b83e2a3c3032426550d785960aec07850a9875a064a819c1cf0685404e2f2861a9ef707fc0274e6593f613744fa4cad84f60f92637c46518d716442414bf7804a104a5f8c47122192fbe2b6922897db054c8a54beb88b6102a5f4c559073e1e52586c28701051a0e265921f099117ae37982eb017e204a190c5eb06422c241928b0c864317ac193832b17d5032e14e80cb06422fb41978b088bd72c2c5f4833117dd0c86065832d06562c6a065c29f053a2fc45f48337161502be14f829d2151027e3a88e6480b301645fb8bed064a2fc202cc05917de0cb45f5405986520ccc5f4404380861d643a8809f0eaa13d427b8457045e016419086972531027e27b8457089e092434d80af1f121a2a02ccf7b043d010e021805907aa032a02cccad008617ac04f805909ea13dc3418c6f079a435c349903325321ba48098c6aa1af016402185eb09ee13d43418c6f079a027c835824f0d2e4a648a45013849e45227bdc24904a208bc86b8222995b461c021805909ea13dc29885eb0d060694637c7e520261a4c835409f85460a7404f80a9827212bc01380b8813f1adc14f809f0b6e02bc118805901aa02a46379141199931be637846b201931be2018cc081531adc14f80af0462016427b84f101d232b46468ca51926119c8f0409f8d6e0a7c057824900b2027c16282b901d2084a04fc0590542115c14f82230d6e02bc124903301d2114c04f8029204202a41174b71805600c466340a9853e04ec956409f80b20a7c35b80af049240cc27884f7058e0b0c0ba8b7101aa4aba021c05901aa13cc27b84f108ae114c22786fb05fe3dec190813901d2038c7bf869718de14c425780a9013e008401492ab008617948c086890c2e182c124825125524a6c0ba8b71255f01249268c8c96e3362c6528d53199a360c67a8d2103fe054c2e08b70a557115c22785e7049e1a22637c6970df6115c22787cb0f661a2c342824f0492094495485e502ea31bc94a81bca553093c12882d4a30f04ec896c7590a6142a609d83d50eb20dc2800c5c9200140ce3aa929aa003177c8f74f7b8ea2)) (q (ReplayFast.packedGroup 6 0x14c29c0ce892697050482553398c4e11bc22153298fb20f9298fc4bb12f54c4e1c98794a5f31d143a892f8a60b1cec36252e9812605ba970c36701691ebe3b887aea5af179421652b3a686214e41f8852a54f49bc93ec4d5256549de422883b10b133263b7868e822f0ea408b8cc909be062a932c4bb134148ce26d89a0a45f1e0c2cb87e2a44717044db522185460a7405b52158046039404880b2a3df04c408751cd818e0b528d1c0e50122034a8ccc145199146462198ad5244210a2664c11719911db6276876ca30f189c221476d8232144204bc0c7012e1db289dc1c7227545fe1da8581031d45360089048a26f13dc29a512189fa4d2a88bc31506e5425e09a8530a03f0e441ef50038242063a69bc4f71a6d3f562c68f6f875a063a763c121024e3aca6f1c4ed023a144a6d1c44908ae198a69cc493096933a6234848899b30f5c106829099a711942338de2998b08b43b0865e997b18dc8e64cb98ae216247634cb58dfe10b2659c45f2299322e0918d388533111414c457f88de49ba21dc4ef08850ce627684e91d0d04060a2810085630a8c14f810e853715fc2ca8f6e80e701cc665829b056201cc21d8cb5052e0a5431b822b197a407c9c88c8b0b6e32cc1a083390e4e0eac674869d0cba117c6d18cd29967046c84b8cb288770ac414d8073270e08ac65e42b1853601cc1148cb885370ac40398fd5197a10ec14d8297199618dc8018cd308be445c659811b020613bc7bb8cd9275e331288bd00319a6332c09784f71f76425c66c808108ce21e47f3848308b212742b6911aa12f479c9d050039996049c9cf8cb302563eec4f38cd9010213a42b8916327413f560398ccb00e610ec7ea8cd30ec2117c09d8fff254633627eac073199610ec0398da3a73e32cc7dd92a119b110ee1588073197232d49c38cbd1b46334c21d8cca9b4701cc1588cb9196a020c801443b88be01cc14d82970ec2400465981151b46051466c84f1020610ec31b86650b6e121c1ff856d1fa9400e9cf812319664e1c65e813113cd400627b926a9f4b14048bf4d3d8446464410f415f8c6e057a644c01b0211320e22484570cc90ac634f80731996322403982b11e1a334a158cc830562346e234926c990701cc6418cbd2346117c68d8cd2990701cc64186951a79320e0398c83052618dc0ae8cd3273e32cc0988d33a4ee34ca6d1c29b052e045407e4d9f8e02034416a4d918dfe48ca6b9c137229206da6b8cbd30511351e22f876102763ffa6a1c473222d34f61589243199534ce04981310c6e4e4a68dc127052e0a549c883411a2b16dc688c7270cbd130e06684c29a1704ac9744d0185c24a9a67dc6b9244533c622f922e99db04649704ceb8b364c12671c471226d214606a88509957008c93e40438b3a010a248c03f2331023e14d808e87e30fc42484c9f84564e02356c3910d59326601192d6992f0e04994453788e214da648c387263d18fe31f9000990b16748c34bef819249924b6c16112d92a1e1ae93388e7718fc8f746a781923f8a15ac70120050ac66c88ce285331144331407380e608ac31b829908be1d846448664853332ac039822b0c6e0a6485c93951ada498c6c892431af10a6622f876123261992101ca8514ba1ea4543415d88be4c4a082c07d07a20a42039cc9f08be057467680730c8642e41f6829b05324e54158810507ee002c0158c991922080c27b8c9722423ec40978d9108c608ec0408ca300f6121c0a0825d0ada0e840de42b1808a4e5431b8c9f02ba33b4039864321720fb414d8299052a33ac00580290406321422f8cf11a36342c27b812f272216dc15886551aca2fbc29942b188be0a5c14a865d245e3402101c2b10d560ad4353829705320a54090938706820ce41d681d104061cea675d3950c6e327c22f815d19da01cc1f6829b05320a5467d800b00523444642c43300463214074806d03ee0742642c3f705263214675813301263e92688c297052a346c9c885b70cc2199434e8d018e4e35cc1d5833a99f70a5c14a8121272248541a04c9fa17249346bc415d84520572082c3ed05360a640828c9e82bb057467d8caba1720fb414d8299020a32aa0aec229272a057467dc45f0d3e18dc3308c898b6e4e420aec07321720ff41498c8919f635b46bc803d086605749bb8d1099db42e469e807319da13dc22f93951a6644846c89243020d0416015800a80e70a6c14b8073023634046a1815309de0412680d0b900e6046c69e845f022634047ff87551a8e041c19ec46b091101ce68090b907da0a6c14b939d10ba03f4081814100e6139c19e8d151b3e117c6c091e72622217485c8d9f05360a5c08184e7212d345685c93af1af212246d188652486364219ec29b052e040c27380fd028221741f6939d005600dc68090b9052a34cc6b68c9f1ae2117c2cc80e9027206ec29983a10e4e0cf2680cd15022a046c6804d15a72a42e414d829710ba03f40a18d111a2a342c9d7c47907ee3a729d6c4f7025e14ca9d5c3b504b94ea61c78252a74f1d849c1539585320fb414d9394a00f18dc331415f862a49cc084415d804604ac07492e900da057c0ae9006a74b024c7d483d1025649ac18a822708ae4d1c111836d0442057400b801105561c62261c0c909864b9a9cfc11d273d4e8e12492c6a743008c0749164a73f0a6c14b919aa73b) (q (ReplayFast.packedGroup 6 0x2e945f28bf3047a0df41d9908e8487083c24e81fb1f6a493475b417582ea00b20fdc02300fa20120bacfe71f6a392c0fd946b0906392c25185911ca605d470541fb88d2119472f92631c8103d6a078a76805f3f9c8a0846b287100b60168fb5005e03d46f493771b9503d68a08fe70806036c26f922927b900be7da802f249a37a2047c1c7044900be7da83ed228200ac7f391b3005e4e7404780f5080616dc0fb849d01aa04e405a849d09c2137c26a922917e23cfc0fd82f3190a473a0fdc61b0c4610845a6408f9fce100c36b914123660b9c0158fb507da1a649268f651b1a11dc0fd81cd0b76403403b800b047e02fc24782b70fda023c42280fb0c5e110a017d1411fce3ed401780f5a172137c9148f58805f127406a8113016a100c8d9802b1f6a0fb4017846b24524a1403b856d150e4fba017c1cd001600bca318076805f050407a948e805b3ed4725802d1c163ed42c88f770906390423493ed1cbd00b67da8db31c9646bc7f38af7005a128c729402d82ee3ed466d8cdf04aa04e418281f704ee098413a804b009e27bc4f4802f005a0b8c1be8c7f19d2090a182c1391f6a089c7148fe7093a100c66d8ce119be337425092a31cb23eec2cc93e309e237f4393852f08960d04819830507420994123824522ad0d069ea8afe860b16ec2e181fb0402073c1a08303060a0c1c1128845003600443f6802d20d92bde7da8e4b235e36cca358fe708065184a338139161e2bdc0fb8617009e138458c4af78b6e2bdc0e78b0905e62c6430d85d7270a390421084d3162551867da8e4b026e51ac58b51af9f6a392c8d78fb5044e51828d7cfb51b66392c7f3849d235e518671481210236382c6fe8fbb254639628d7cfb528f2382ca308c85235e39840fb8ce91f42397c9f68e40a92b0f7414454938b0a5246399851682eb01f40ba548fa0963a22a46c01b002202c2a45c475229552260499487825602c2912c1cb018e4892a42c0b926d602caa41c351017152061238c9ea8ff13f4935516d81ca45b2a3ed115052151ee08a81231d1240047ac5479822a048c6fe90011ca551de2db94758d3e51ce22f8cbca8e31d8422f8664a42746cc909900ca8df0474744546d8982158aa11ce5519d2395a8d7d46b19c204dc1e8903b28460a2472f8245048e33a48a48e610b3a1d640dd87e106e642bc0b191aea8d71a64a34d2431cbd518e23b9462a35b1a7c8d65467a172394aa32c02b18be012c11881f70511518e238846b1eca4fb479f546199c2394c9d2811d1bf9152e23b84ef02a6152aa2fc14b24112006011806b100201baa2ec02307ee00f4033802101ca03b48ad545b89a22fc2a2cc4a31e75515e16a824b051e0e4c34554498e8a1f828d3c47108fa469a125c24b289151560988fb8a8a71bfc37d8620a8a308c4a1d544fa09651360a092089f6f18f47db544b828208c403d5449849a0b52934c13524d150fe113943ea88f3e7c38586df0a694f2614e93c8a88b092482454438f06418e1249062a8830d24058543b8d4650eaa1fd26b08ae4b1aa1ec4a31bc150ee1e98288a873137c24154378d460f4c14654358e620eb41a1509da13a3ae286dc76f21b61e8c3d28a76a8670f743519130a8630a7c1508224a85f049c08d8e84a85b1c9c1b7542b8e624b42a14c5e523024a4c3428fd909921af43c9542788ea110aa12c72f25a1508e12482270511508611390fca83f00f4215541d86a2088aa0dc5e10e75506690284c50859505e9268106a82b1bf434353a5a4d6114c9d25413894637928aed04b1d1540ee14e829f06d9201609c880499b311ac01b8483230a3f9a10cc0e900e105d601180e9041e019c00a8139016202cc01c801925de08641e8810520760d3414781b70b3214648f7839b02e9086609c80b10166108c1768cd9051e07048ae82190b32146428e847f08b1504609c911aa81f070499a8530a81b108456b540b8bd2186aa04c6fb0dfa1f8a849c161025a0c5484953f784924fdaa03c727280b1dbc3f04785a1221b121f9c6a308f617941f992930f0a3df2a01d1e719090fce35183f2a80316dc32553ff9f4a04429fec61d27f7175c29b52ef88664bba9fcd0b91bc94fde113828ca7eb17947c553f389463d6a1f9c47b0bca0fcc310929300821c2416a8785849a1e1434353f18c4618842d685d4a7df05040dd53ed88f617949b4514f99aa335c8a753eb824643628bfc115028a45fa6f8c4a31be1436639790d8a7d3479c29646718dea1bdc33853e789ee04d429953e5878e1e1c3f15137826644da832c2252122419205dc00301754f8e2cc8c5aa7c3131c35a8493242a326409b82aea7bf036c7bd527da4fa15fa69dc4d11a754f762e08eb6a7b7137c7f353d9822a06329b6c57526d9425e3ac9096a7af1c9c62d53d589be013a896c13d22594e1e24e93870c954f4e1ea812d03754ba604892e8a7a30ed40c953cf8dc617529e0c46927814f3609d8530a7973abc2ca8f4aa7930bb416a53c7853e0a8482453c5a53240fa9e1c2ab0169216e2cc84f110b54f063138672a76745249d953bfa04a07029dec0ef1d9a019a9ddc7010dfa15929dccecd01de01ba867c59b0f06409486753b7a29202ca9dac58f18b94ece15a80b2823f1ce408f8512a76304b497e539f871e0f829cad33701694e4e39c864ca7230eac75d53878e4e) (ReplayFast.packedGroup 6 0xb0c163829f0546042490d82b0a33b050489051778286063265bd24d196d455e150829f045249fa8a7c2312091337e22e842f19bd444e2ae868694c3168453050bd85420a8c1fb9176908f0b641928fcd108d427636a9344a0db048c4fa503b89ee0ac2811c0b305e202e2659c5cd19654086002928c813f1a8c26284bf0bc217a404f45af895e42cc22d813d09e234d493085350b5e1d32809c5b7093a104218cc093063247ba662c12519893afe31390c12165027e5e98597013e1b143bf94489d5f1d342964e078dd61b126fecf5d0aea3d8a106c2270419146e2e6851a9be307dc8fa463388ba009c2e7869f082612ac3194dcb889e14d26e4c76f0fb536c6393851695ff117c57f4d8d89e64e226c4c227286d3386181811099bf173c2054cdb812647ba66bc1f700993356276811921b1331639c8516841b13dc09a820c991f0fd4012902098e7163c6394c7f9222073c48d4bf3819213325f2c5a518f12f562bd8dd2974b1c9c6f14b0987ba16740e046358c6a1e423afc4f108be165c3af4aff8ec24f9a3afc75527d11d363a6875e8537162c14d4af78b1a3d5a532c227043d02562548095016520161d690bc8cb7127424745c3a436043a1a0c365016d0aae0a1912b25810a462768514841b0c5497140e3823a2172027d1131a7900b6106802d009e038c8c982ab05220d04402865b1f2208c48ce434186820a44155820f00461a7c7f3849d100a516429b85d70c3a186c03085c3027e024c4edc2f3016d201666c937d26ee3aba1a0c2910556083c34f822d0682197c7f3880528b23e4429b82310bae0a2499a861a900b3364914937d27950a4634f8cbd0d3e083c2198623004600f403680e50c3a17a456a8d9120460b5411482470522197a155c20f0d3e3644155465ba8b23f9a155c07d041e008c074806700524bbc7f3849d2442445489882311f2201e4235945885234cd4144428d88e24a9a106c02d009e038c106807f051a4fe41468fe7080616dc8d981f70d3e276c11491b303ee00ac34f92130cbe0a4423b933520264272146c46b09063f9c017859109463722106c0e3005a013c1468fe72826450406a8fe7080616dc15591b303ee1a7c4ed88050cb61a7c106846308ee4fcc31885e50d0a1ecc30d49db87fa10dc9fe9458900b16dc0fb869f0cb61a7c402820da01a08341188229051206d4145480588c611dc9f986310bca1a1430d8715060b1b6c3b3420d893a403411882290d3e083414481a905150aae34f91b303ee364424e822d026e0f441a08289016a40eca328231055605048068f91037611dc2cf9459060a4fca146c0e3005a013c66c802f051a1a7c20185b70cb708a432f428d93b62bdc20185b71fce127423584830ada1a7ca1e8805197a1d3c3a183dd0d3e1124225865b14ca0a3257bc9db080616dc7f3846b09061a7c65e85b715ed083634f9395041a0f5c144944b03752bde32d844b089212742b6869f287a20141ee87430e9e2994144820d055e4d5c00d80112562068c05c4a6588d608c403d814122860f74a0482491a7a091c122941b0036004415091490d8a02dc24d82f3097e1e5a4edc4030b6e3f9c23584830d3e0d04402c58f1be1090e22f875b0a6a1d248fb404f805a090c02746d78452198a082c20f0d3e08b4082424384863f9c2518e470dae381c635937908ca39549318e3c8daf3f9c251820f004601f407492ef00ce38f40148465230a120a319c22d0cbe1d74319448f89e204e49cb43b3824e081a130c13707a20702103c73320ed06560a28df8809f013c7f384a301c636bc72390dd18d638f423493ed1ca9038e20185b728ea00b2027c02d0d3e3f9c25184030b6e013ca398e06809f100c2db8fe7094600b434f804f28e6391a027c4030b6e3f9c25183fd2546013c21b80e31b5e38f4232922a81c7127434f80e30c460834130820714ca13844ef40e38d3e04e4678845f0b8603ac7fc922d288d013e9518fe70946090c6d78cd519ae394407181f7041a013c18284df25923952071c2431fce128c9518e5119ae335420185b7093a1a7c07181950766123c2e18305026e3954a1184690e0e120c15784df13b6073c4eb419599ae335434f80eb060a508c1ee82290521038e1218fe709464a8c728847919ae335420185b7093a1a7c07183b3091e170c0ca8305284632f411484490cbe1ecc98c430588f21a7c31885e5060a3f64a0c45c38d3e02d41798341239d0ece30d83b30bca166ca11448f8e124fb4a1143b38c36503431140e388f2335c66a84030b6e1a7c07580e31f0e0c14a118cbd045211241448ceb229d0d0611692b8860b1a7c31885e504961a2215bc4570a69081e106820703ee04e406a80e3009e323c6468db11efa2f542cc939a84c304e4662845f04ee48f432f852f266e06c405a4243a8ee100a0bac4691cb500b601681750486008c7f3820f1f6a128c7ac846b26ee120c75f84d100fa2fc49778f46848709841218fe684c3083c0118fb5080616dc9bb8d8b1b1e0adc79f9263086600f47b2806d15aa11dc06a80e5028e506c13086230c3a17a416a8305068206340c5856d0af6164c1d08f5f1ece11e43c38707084e1f8425f92f4868305040a1948e860b0484a3d810684c3498c7b28d891b1a1a8c1308f66856f48049c0920884c3083c022825508664bbc13f8273050e))))) (q (q (q (ReplayFast.packedGroup 6 0x5aaa5ac39107924d1c6a054b3836603c2a58c0611f0d52be3cd8e2aa95b04544f345c38b860422a55c1ed2955529e1348224a94b115492ec01f04493a8e1c682f1055e1abc9e486b1038e528c92e80a3150e485c75183df07c206647dc84530892115c9b781ef043e08bc34e865ca9470bc414e83f7240a4dba751c38d05e20abc35793c90d62071c122925d0d6a028c54382f3242e02ac14e91e1295a3eec27e80f122124dbc1fa844708aa528ca528535043e09f4751850d294e265a751c02d1e0e048475154ada792071c12280a3013a029ca5681991f72114c22b936f27e6087c0f9827d0c3552b605182f1053a03c4884936f02e6114c7dc54ab83e64dbaa54c50d0a1629a2a53c9a109a62652a52c999134a134c4e654a3919e233426988d8a9431ce47f74aeb95d652845a4854516b1528629f853d169d2bae5768aeb0a762bd2a4fc71b24b9527604e80a701564dbc9868885261e1344443549b93fa29ac2848a78a8d71084265536f814e4dba9f9c1e728d54f860f293f29c1f041c9268e0ea73703a49cd51dda7c24772513c22f144d526608393771c1d525e26281692321523e26c8510a1c713b48718de2a90f1614a41c72f1bc541de3979076a8f71c9c9684157806e11c40ab54798246064aa3bc14b23f50f0640e83c0a473204434350cd849243324fbc9fb247227dc365c6cb0e0948e691c89f8a8d7078c01052398c0e27c2734c32b1cd1484638e878ea3db079412951778736159a840c44b24713c0617c94469dff1b3c4018efda3da213277bc63704413bbe2aa8f049dcb031c2ac816e9db70b2415d821282930fd490881489d3304648bb4dcf9dee373c76d8e9908be3bfa74cce991e023b9274cd46b1dfa51dc2478e9918de3bba780d0811e02490c7775081a8d63bf423c9080a8ef373c8f38eda9b9f373c77bcef71ef23bba6e7d46b1dfa421c74c9103201210d477290dd1b9d4b8e31e92e2a177046485d547588ba4d52a39c02719413bfe7da8efea8d74a8c7775437822a21727e9c76914f13f368868457262d320628084ff2231313694e8ff497ff0bbc99b4bfd853a0bbc16a43c1870a3f0a1dec3c105660ef25bcc2d91f9a49520b8c6cf02e2200a5bbcfd310052dd65ba8bfd16ee15146014b7597fe2dd429d8b7897ff14f429f8bfe8d87320462686c318a10b3e15e82cf01e1477601e8431004a46240358f950bee507a89cc45d227144ee0128431007a01b2640c76f19013c5622d8f14a13b117c8ee4cb9865a4272127c24f2275057e115815e98d3162c65c485190a231a284fc477213d47c604991f08aaf0e1c2ab4d1d8046347269ac4f91a69216e0b2885aa78b11f49e251a38072468a9d1c63d274512660689436819b033424c4d0d996e34326c5cb711b154bee09e92faa0eb11f483a500fa40a403aa33c1b51619011e0ff8046a8cb12ac88c546380fa3e6aa30c4f7004e12bc825908503364592a2cc53d1c4d055e0ab86849c53041c9268e28a89708c48aa544988d649e2a22c475088600149015191807a464299cc3ef2671505e08e8477028600220b4c169063644828b9d38f25aa11148b94cb38b8e32ca1f9c42f07e5389ea0b8e26a88720c40068ca0a1c31a147ec90e0a87b0ed47155129a25200942db840d0c9612748fa54398946048c2c38516a3f711dc8fd52af876a036c95751a5a5264692a1bc55523494e8e11393a2a847473c058541386be503e1a48222a81b1a041ce8790a7fb005c008806a990331343618c80a7e70e6c12946c38f461b0a640c79b189d1b0e3d48c8089930b1c36184c8a7df2fd4603879f18114e6e0118d0a8a5f13dc099852e8633140418c4f15804a024c09984af1e2a4e0e9cd9382a3bb1d548ee53e7a42e19729f1c4fd28a94dce27e83f726e5421e2789086a7c311e49eec03d085217dc03553d587da4f462768442a203058488053cb88fa510a8b3c59b22cd42d685a92e2a78f45d422093eaa33315ec8cc4fef9fde192a9cdc13d0126520c69b41fb895e07ea9cbd3e109994e5615481290fee20329c4c1ed00414e1617c86dd0fae1c2a9c0c1b3243e0f941c790d700c20a2a93bc6f70b5249da14cc2990d154d5e36186b709694c665b38b630f422d4a97ad01114de29dc2698a68a3a31e6c52d5139a3a24e3a7f2c4f122723f9441752e387ea116c92345578e260c222a6c5570a9a1162960c58d27a14ae636f870aa48b0e34392517d96e23ed49268cc1248612147bb8ce5198e10bc418924507d200348be52b1887a12127d6c023053a0a8c074948699bb008c7d64b7199ba455c5b8527f89fa0a7c151927ea50b11f48454b7196e2337491e8231249a32ec12d81ff191945ee014917a96e3008c5b852218c62117c9234d1d81d248825b8cb71196e1adc361829d054603a40589221027212d266ed24d19b902a614e82a301512dc69268027256233745b891c119192dc65b88ca188ba4a125b8c04516e2012c7bb8ca11a394ac68ab8cdca50b173c217840ea4ff0584088523d8c6e50c2916c231278d32de82d8cb6a457016c02a8020a43711742e7865ca42713c429a51f784562cde150829f24fd2b364a1832512b10cc61988baa95230ea448a417d82fa06040bc8b3682fb2b340be8a90995f07fc6574ca183fe32828fac4410a2947be150829f288946be25792208563) (ReplayFast.packedGroup 6 0xa0605180ab0d660a0417880f11f0e0f34629430d81461acc1408391080a52ec02e8ea303662d541f287990fae2c8417880ab06f2485c5b28af116622bbc5ae8b4516b61b341868b011db6019459f4af186f22d943688b6316662bc45b3830d16063b6c02f89f8861b1c4414b830c963302ac35980a300ba2c445b48b1909ba2c545aa8b1698c3017c0784c5593fa27fc3cd89fa96d32c5c4f387d5035e0f92366c6cd0da62da2629c9f3239e39925e9c4dd13f50c360ed86f505d24d04425881d1fe21fac186814f264d2dd600d822496ab06cc99446b385020e447518113268e1acc02e81b307ca1f443ec84051d4602ac17881131a820adc8349217237129ce2228dca8d67044c14083911d4602ac17886b3268e2dd46a0450994e614242868c6094e7314c2858c5494df044ca54949a94db049c70746b39d4652ec1408391035e0f3453991cf02264d1c0558a6d0aca4c3c54286b314de2d545e98fcf0d7a1c5c23c84ca97a729ac5acc4dd15052d565aa832f148613745244b558a1638ac73c87a701ee2922359c565239e291453b8a7b0d66159c27d8fcf14f20cbca5746b385e211e435991e0950b1114224856694db044c9a38aeb0d5a3dfc35a86bd0ece29b45228a69141629e407b850d065e39e2536ca6f0a7e2a1426e8a6c94df281c504c4dd141d1ab653786ad142614ec5044aeb9d1e389a539c11301560bc45ba46ad8a7a14fc539428185e20a02202c2f1071e0a066ea93c884eb0e3c0f793c880bb1ab42258ea304ea005ca53828101461ab402e840504ea2bac178805701e20f748e783c9242e0abc35793c903e6186a575c0ab05e22dd4575427585e20abc35782f1013a029c75182751bf603c2575c69f08c109d675180a3013a1ab4222828129620a7435794b700ba1b8435a80a7080a112c224827500ca2d647bf8e2529762f4c9e48aeb071e2d5498c4b598ac6159c265839328b9101604e84050d5a112c14094b10146017413a8ea305e2005c02b80f107920f745ac93c903de08925acc45b207a40444fa440585e2375475186ad050210145ac8dfb879238949e44b5985020bc421a80f08d671ad4157405d8d660bc414094c3013a3a8ca59805d053a0abc3578e2517a51ace356844705e20a040d98ea3296601942258445243e0e3c5aa86b327012d5613e82208d5b028c05582f105023a8c13a8dfb050e09f413882830d461ab415786af242e42c407884370792528c0e393c88d5b1ab417882af0d6a02ac90b90b1150e0bcc05380e925de487c8f083930442114422b82b70ad6169c575901116aa2d5c3cd8b589bf70bc415786af013a029c1408ea3053a37ec1ee8bd301e2015c712c245038e4bac1124dfb8d5a0bc415786b50156485c8588a87014e028c13a8281296237ec8a38e251e720f2486b806525de478457585a52426169a79cc27501460bcc5438dfb0502451c71286ad05e20abc35a86af0156485c858809d014e487c9e481b315d64c3ca3593f30c352bae5758565005a3ce28a3c2f1055e1ac4357921705e60a741c994bb0f223df48a34e2596ca1e6c5b34dfb850252c417980a304ea27ea6dbd4ab29752c3e41e85da84eb044c75180ab05e22c3c35186ad268e37ec13a81b316e909d60898275161e3a8c35186ad268e37ec13880ab1b6e42041104db7961e1a8c90f839302260a1c7518db70d5a4d1c6fd80a701560bc4a5985a525de13c41578a870d6a53048f0856a9bf70bc47518b0f1baa09c413a8d4107924f240e3821c9bab1abc1574b0f9b6e0bc490b8b0e9b6f044c75180ab05e20a745ff820f055e52cc3578531296a3df2587cb0f05e6186a587c275050252e4a58828a84eb044c14080ab05e209d413e8b0f03660f2490b8db70a6242cc07493351b2210dca0593c89b6f2c3c751819928ae03a406a8dd5024e04746db91411be937565878ea30332515c07480d51baa046c6de91411bf537566ea91411c49515e0899346961f044c7518b0f0892515c04e810ea8af3504587844b088e111408980ab05e21acc5bad3370a611ace13e827504f60a04178829d2966530c01192ef26de485c15782f31b221acc30d81c728ae17ba587c11301564dac5ba8d410a6a114c9b5827d04ea044c05582f1053a14c427892171b220bcc2d28b0f0c352dd60898ea3013a5332587d4ab17a50a0617882af05020a0c138827d050e3a8c58793fd04392c3e58782810d5e1b84375828705060bc4351861f01e2041c71581b307924f24a55858f11112c3e14086af0dc21baca65827d0146027435886b505063a8c58794b5279253346a081b303320f7434c861f0bd21e448f0856516ea3a3aa66d347296f0664a5b54cb81561b9c140827104fa3a8c05194c784420ade22582b6850302ac178916f0dce1b8437580a3050214c40d98623041e03c2876d0ed020d0a068b786eb0dc2531c1408622a98f45bc37586e10d5e0a74a6383c91efa188aa63c0a322de1abc75182f1053a531c1e594c501e153262228428a98f487ca5a89f0a98b40644004a6f94f629bc2a28a0a9e171c2c99a87d70a612d0e37d86fd0fb52cee59d8f0b1c512cee39987311e65141e59d8b430a0e2cf291fc6631b4648faa5bc391296d530e02b94b2a983111422794bf8a6a169aa5ec49b0e4a1b12a5dc6fd07264f22a5cc38f0dfe07c49e454b78b86)) (q (ReplayFast.packedGroup 6 0x4f2438085071a2633f408a85e280cb0d641a281ee80b70adc356805d06ba1f6c6db862080ab0bc402d8a490392029c05580550dd601741ac83450c0e01942d893fd050e29ac1f3406585e201741a2805b06b2292410e405f8e4a420a02dc2f10392027405380ab00aa1ab4375805d06b20d7414e805b0786017c310945327922894884938880bf01741a2829d05e20d741ad835903921bac35682b700aa02ac053809d00b652dc02b8061051627ec298801f04ea1c049dd92f480b70f9c1668393071e289416482cd00b6015c21a80210b621ae202dc6210b5a016c2ea840d088a112c041868b25de3a7a02dc2991d3e020c977405583921bac02e8359068a0bc402d805f00ca015410280ab0b6610342fb820f07ce0e3c0f186b9993e17520f1c39100ba0d6c1ae82b7015614c4a5d86ad0d821a0c0f145b38896291410783e6856f01741ac835b068a0d7417881b3015616cc15b8a43014e027435c8a0900be0154a5f844b148a111c0108f9d07cd0816164820507cd1ae64f981c9056e027405382f1148602ac375805d08a611249f9840d0baa1ae42d893c924560f0c76d49f380ba0d741ad8359036602ac17881c90b660adc3048a69068a27cc1f382691ded0ade15b81b30b66169a15bc2f1036616cc15b8a49015601741ac835b068a0d74a6342b78b6606cc05581c90dd601741ac835b06ba0bc456994b300ae2c042d385a5056e29cc27892610baa0fec2d8936e9603368ca5f845f0b4d2b4e02e835b036616cc1ae835903921bac35680ab0b4e0adc881815d27e129be1fa84470cc61752535cc9f04421754225840c94d30adc0ae4a4b871e09bc1f34a49871e09c41f34a4380ca52ca2d9c05d0f8a1f641e381b30d5a0d6417880f11456018402f80510b661882512d30f14491ab602e809d014e1bec1ac83450d5a473a38cc3930f2509d61c782750e3128961fa83fb088e48fc2ea45e396222c5458d8b1316162c743878f8d0a76178a284c3930f7e0f9a14cc6310531072605581c88a0f142428349f3878e169a356c3c713e5178e1c386ac83d306bc63041c98392017451285e305e20a7452183c3050e07a2521ca25035e020a512c05d06b2072451145e3839228947c385e2944b1b840e4805d05e21c2c2f183c70faa1efc02f80510b6618722f1c6e10df60174178829d0e160f541e380f12792082440041c980ba0d641a282f103921bec370870b078e029c2f193c893e707bc9e445e3813a07ba0e4c5e32962072402e835913e606cc2d341ef944a071c0f7821c8acb52ec2b293c88bc752c402e82f107aa03c403280570bc60d644f94a25838e27ee975822293e728a451684dd1449178e02e83c70f8a1f642f145b380ba0ab404e80a7068a0d7414e86ff279207b42d992eb0e4a420ca5545e380ba0ab404e80a7068a0d7414e861b1b224f242f181ed0b664baca5e930f295516ce2298020839301741ad834506ba0bc414e89f301560adc52181c908a613cc27a84f11efe2f5c053809d055a3c2c52487d9078e07a403294c30c36364401085b313f507a631181e90c3129264f981b3039213c42d241c980ba0d1466d805d06ba27cc0d980ab06b614d42238a4314e60adc1ac834505e20724053809d14d240fc5248055149529264f981b3149229a61c8816a9493017417889f3039202740538597239e0d74055835b0a6a111c1ac8a73056e0d1481f8a490c3e530c525c221071e1c62524c05d06b20d14a5c8220839301741ae89f3036602ac1ad8a4314e60adc2d287c50fb20f1c3eb81c90dfe3644032861883930174156809d014e0d141ae82f1053a07248c88bf3297929161c7822083930fec14e93c9221207240104a4393e628260d991f293f743dca5e49f380ba0d6c1ae80ab0a6115969dd85648d5b2b4c3bc45658df61c043568cff1b4a0c342b289f301ee27d43d389fc93e7292c3d38a448acb282c3d38a10861b27ec52480f7141d0a0622384550cc9079e22e841283c7159497a405d80ba0bc414082c907be06cc0d7830d03c6079ca4e430d85e24cdc18647f989ba224a186c30d05e2017414082c907be06940cc81af03660f8475180ab0a621fe43ea934713e629bc523832f1cf203dc50649f385e2017414082c90ff20f843ea82f100ba0a0416483df035e29fa3fcc9f30ff20bc402e828105920f7c0d78ea314920bc402e828105920f7c0d781b31d46137452247f993e60bc402e828105920f7c0d9830d07c21e640cc81af14861434369832f15de21843fc8a0886170e141854a0982ee04a407b8a091415290e178805d05020b241ef81af036629e44f9805d05e20a0416483df035e2d624f9c2f100ba0a0416483df035e02ac53582f100ba0a0416483df034a06cc0558531035e29a418682f100ba0a0416483df034a066475180ab0a1627cc5c78c3701ee0cbc9a38e7893e70c3428582f100ba0a0416483e10f320f7c0cc8ea301561b244f981af14852bc629f838b264d290e3cc850b0d924d04426881f14862bbe197934493e72db45dd838501ee0cbc3888c4d26890c364f9805d05020bc416483df035e06940d980ab061a27d24f9c2f100ba0a0416483e107be06940d787d513f11b3646580208d6701840d78086880b1f441f24281a6d60a02186cbd313e50a0617994bb16320c3402e828101d208bc1f2869d0fb5) (q (ReplayFast.packedGroup 6 0xa8c806948b028208c40888457286102a60a4917d00ea333467a80a9231635ec35f86b71b16084c3b5821d07ba3664a1281e8843b362c0838739023a13b414e91ef1b2611dc313915f0886251c192897284270474276829f053a0a8c1e88027026e0dc405c872720dd01d665b807f1a1a32946668213043a33d403a92012012359a03acd0d196e33d40a18113005601646bd84ed2402359c42e947300ea45a46c18d8b046211dc9f58d9327ea366210eccb7199a32940158d0d00b20b0c163821d028205cc03a920900ee08c46b38477085e364c8c085e522250876015829f0546044427e92031b05084e65b8ccd1a1a0b0c16382b119ea05ac102c115028627920f4d1ef1b2505c621a821881e3345c0b88d2080b345f4078805922ae362c31382a1053e0a740f48107044e087413883c283d303c431380590c921cc43518d9881e303c4057d17d1b2501660578d2101e2364c02c81f70515032e32a879b12e902be02c80f1058a0ae45b886430d4a182410982050f3207a45b88293056e4b4406580ae856f2dc480e8d1683d30b1416181e8840b0b1416181711ac207a69448253089650c20b8cfb516e103e60148c8e819711a431386710476427c7d3807b04ba4c0438783812042150c98e92c2815f4074660405982e203e407882c5058601646c981ff194a008c12980cb1aa602bc977913b01d2020a065c0cb0b8248f46c540cb81e2364c91e91fd1b1502be6b3912f199901660b880f901e232dc5b886430d4a016409c8cb701e22dc432186a501f205c402c80af196e0acc0788b710c861a940b880f9053e0a7411781e906421f3c0654059996e0b1416182b9058e016410281371ef234fa102c059196e0acc1028cae85670a741518cdc840b2dc465b81e928f607220f4c1ff1935072614f829d07aa0dc202cc05916e236841918643196e1afc15081c9204e04ac31281e3845e34f202cc6bf0d6e2dc432183230ed632dc14f829d039247f411781cf00b206a450e41c98d7e1adc191876b045e032a0b8c0f11a5a34845b886430c4e1a940b886490c8e1ce42db8d272166170468b41719a4232dc70783d5026e34b46908b71053e0a740f440f981e20a7c14e81c901f234b46908cb716e205c470783d503c607a6a3d837083c70acc707417181f234845b8864303921afc35b832302e207a4693876b0e72078a0f4cd21027232da07cc1c901e20adc5b8864301f20cc4191822f078d078e0f1820503d22f2a1e3c29f053a2e845cf8325065a2e8c10281e8866332dc12d813706610f0ea1686488663351411d8cbe856704dc65b40f985420a7c0b880f90c4a46ac1124171853e0a741988afd0faa07a40b8832d065e2be20b8c29f053a2eac19b8afa81f31e6414f829d01f205c45dc8bab15f61f0c3ea87cf0fb22f145e08bc3177a1c3c36788030a164c920b8c0f916e21e641e3901507861414159838702e22f243e18be08a0b03e41e385050a0e3f0c5e545078f86155c7e18be287871e643ea87bb0fa62f345e385070786215a282c7991042209442788611006141c5e487cf0a09141e3cc87d50fa608145e38583197114163cc8bc9160a2f7c3ec8cb90a162f6a1e3c799053a2eb457c87c30faa1f3c3ec8bb717662ed45d78713070e1b242858309253a1cfa07cccb702ee1e6414f829d074203e45d5837b078e2ed438883091032219c41483bb1f7e2ecc3dd87d3176e2ebc2bb8c96878f0dec3cc87cd0f6a1f1c5d78bb717660b941dd882707873fc42bb8c9081f30e8465b817716e21e6416c83c306f60eec41588271052213c40e881f100640545b8879901e20b1416182b9058e0a7c14e83711a8a11a41e38d3f197240ec4858b0719de03e48c343c79f86242c5838bdf230e1f4c2828bdc87870a7c5d083a1053e32dc0bb83c316e2190c14f829d06e208ba1e1c2d90f321ed43e38bc517822ddc92a4331853e0a741e1832706610f0e14f829d15f20c9457d42b781e2364c145d2dd199909d616f8170840b1f543e38bca83d30c8c3cc82c305720a7c14e87c30f9e1f641ef8be317862ed45ef8bdd0656200c583884b032e3fc498a8b7283c70a7c14e907b053e0a7419483331755072607886a50c862dc46cc8d2105860ae414f829d23ee2cdc1f081070caa0eac5d68bb9065a2f2a0a4c1c91a4103c634c86910d2e03c46c58081029234846cc8ca5199a00ac0f1843d208211d48ba87311b0635ec083922d2756097462f8d0d074205042cc813b0379078e150829f229e01e20a4c1490393493465d414985420a7c82482312052323419e8cb081e3498c150829f209208c40788d671f223332078d24d1eee331a053c55d073e03443c986bd099d0276418800d085e4604225863b081a103c249911880cb0e2405f87ea80b7174c0a4405580aa3e1c02d405d988203dc5ca405b80aa0bc4078805d07aa0f140cc82b706b20d6c1a2835d014e02749a381ef0ac90156074805d00aa0f1c1e982b70d5a07243758359068a0d74032805b002e00eca5d87db0d2e094c10e406587ea0fec22a85d50d3a29ba02dc05b039202740538021056e017402a86ad06b20d141ae80650fb607bca5d40658c12181c9fe405b83920bc404e80a7004216c4055805d00aa0f4c15b86eb03d2018402d869d1fee4a3c89683c70f320d641ad834506ba0c8c2248cdb00ca) (ReplayFast.packedGroup 6 0x138c60945058d52200c42985da85af06bc7cc41f181860d1c14383930f862e3c0f882df05d62ae20f8c0c3068e0a1c1c987c303e206d416b88a10b4e169428287890d490b5e26d85a70b4a154c3c489510a0a1a920f8c0c3068e0d7c1b0828707261f0c5c781f105ae185461942d786462d24386832a83e31c7438f86bb0de6030c1a38323050e0e4c3e18b8f05ae2af461e8c1d170e2b145e182950d9e07640f882a918262b860328806957b1c7438f86bb0d621af437e805909c62b1c5e181f103da419216bc70d0e06030c1b0835f068e0c8c14383930f862e3c55382d716920cae2718ab915961b3c3d3850b264a1c1216bc71d0e3e1bcc0618361068e0c8c14383930f862e3c60e8bbd12a62b14621829503ba4cec26d880718720194609868126261a942ad865708b1030e14383930f862e3c1d08cad07c24c245e78fe9036a06bc0ce82d7173e2ecc38a8abd0dee030c5708aa7160a30745978bbd158a0cac6214b05960a2d262718a8e960b138c5da8ab895c31bdc60f8ac917822e2c59a8c4706570a540ee83372676383c403806504b9030e5d9871f050e0e4c3e18b8f179e3fa465681af033a2e7c1f082d7036a4c24061832b15c24c4a195c71f0e2a1c340bb85390f120caa557c01d002602c2195c10d0d4a190c32986570a660cac5828b5b039e2cb2195c32b155e2e5402e8ae3017e1ffa195c32f065630ba557ce2b020e2e842c480f717322e0c5ce86d91cd24a7c3a040c3957a0a1c1c987c3179e2e3c1f082bd17661c7c38e87150e1a1af47f48cad035e06745cf82bf036a2d449898bb90a722e7c086817716c2156c1298b4917022e8c7158e0f01862aa43d38aae818703dc3ff8e7b1bea030c7d34ba3865e0cac55f4ba19c56041c2c48e7897032a5426b8a9696932e042718b48972702fc9674b4989b62d225c0cb81101e138c26d8b90970307740f084e317512d862b1845907ee132a5a8c71f15c31a0433f8baf20c12af614383930f860f8415e8bb30d761c7c38e8bc31fd232b40d7819d173e06d49848abd0d0219fc5d78bc508b12af614383930f862e3c9848bcf1fd232b40da81af033a0f845cf82bd17661aec38f871d17862e8438a93130a72094c55e8b6115c238ac6398106957b2e0455e8bb095c32d847158b5115c21e9c5734b5189c62e4c5ec8c1917462d425e2c9c11356138c4574bc38cf649442f783f708f22eee22c8bb98cae1a925b0c32b065a2d825dacbb515952ede2718c32954f2e2c5c384e3154d2ece14387c307263fa465681af281a1e440ce8b9f17652ed63d383371c552ece33c83930f862e3ca468224975f195c8354bada67a201a55ecc0f185a2cac55e8ba383b6203a5d0cac7188a138c61e4b9f8e4220447c48791208613f400e90050cae08ba5c7c2ed06b20f825bbc6d5066e4e525b9cff3203d1a2e34281f10d152db68df90ac96d30df40ed82e1211d2d9e31886910d092d762c6949096b312a425890d2968b09245324b379b762cdc2b293771b4d2cde59b8f791b792cfe8208482966f32546498113166e2c6c8238dc2966f37047da8db92012421c66992791b7d2cce63a8c770f52312a598c59d26412c6e84e869d16350c4e189837094ef29e453b87a914a913d622d9355094e12b49c7803d0862009422784f5084a42f467d86c4963b116c0128435251210342e485d1094e43dc3a685329637146c678428b893a0a2a58cc627088600147d34b078c6e0576115815c884b1c0437f84248b6b363464144f3845618dc7d88b0728e1102e22d84f309ea446420584ad089e115c87b85e10b6a005c2144b158d2a492a589c7570d3a197a588c2bf057605ca1a0c34101652c2e013845b095e4e0a583c4f3089e32ca580c38d071e412257ec455003e0e3457dc38f04492b4e3a5866294d70fdc7018f771c090d3e1a7822294d31b9425a475d8e861d3c841474b8e961d748414a459db643aa521c76123261972512c1e10cde21223ffc3851fea05643ff8822943b0e440b94a09875609724fdc7711a8619dc22085d70a8e12dca0f49f389e24cc24b9c699041e01f48858068928f04cc27b904b23e205ca485c03d086601b20dfc02523b901360df804c90af02748a94819804e450c2248c81081d1cfe3df87908d831c4418546b98b0a144a35bd28102e507ae0f582528d5b11d411d87710ced17b602085ed085119c62749179066a143a31ac5b72371178e34e91d68b670f4c3ee45b18c7a4c5a2b2ce67249a37ca0f3c45d227212ac9aa405b88ba009c0f38d3500b515360138637231e11742e7840f03ce198433284ab0bf61d2c98245438c6216842d3850788fa1a4c845450588be488431a854c878f0e6c8e643c38dbe0bfa1aec02527e640ba198c7b906ba0f82190c4930d050ade9088fd70cc50a8e10792ee854311042b7927080d301a401d8039277101a6034806b041203ba149c3dd22cd0a2e2db83fe843b148425a42138a3e12d20f4c62708ee110a02bc149005a015c07cd17d1aa501d60a48fb503d1015e0a4807522fa015c6bd802501f233d4276915723de42f46c58d932672359a07ccccd004a0a7c7d690bd1a1a359c07c9209233a360a02bc02507ea0a8414e82a3220612bc8d780b900ae026a0f4d1571b1503e607c92028153175c9e0407580ea02a48be8ca5199a49fc6c18475053e)))) (q (q (ReplayFast.packedGroup 6 0x12b627883f5095a129c5b646bb8b323ef235ac01f04451aa600e810b06a6044233fc315045649d233cc52d015a14ca07fc14301fd195e5ba810e8c9f094431e8225043e0c3c1174563885e46022adc7150db61ecc3b241978722065c1ef428385ea0a0c7fb44958f361c3c92d43c1835e41e21ddc71b0ed50e0e49a87a912650cae24a84b4818f031c1cf855902de204469b85a281930324063856a85d702fc1bf87ea85bb04e477341f1a67a212a08ccaef02320eea0acc36717fd034e176835907bd030e306865e817b4cb409487f71045023e1c980c3008a1f0c38f940d08ae0a1c16b835f068e2e3c94a8b75016101765d688d2808b1aec1438081161a0e4c061808f00ba0a1c3e18b8f06be07c419587e7036a0b5c1c987c3171e0c8c1a3836102ee0f3c022835f068e0f3c1b083930f861c2c05e864f0cae1a448e0853326261e4456e8ad70ab6116205ec6fd00b21a9433c867f24c6424438e80bd0d7a1e2426391a2817b1bf43c9946d0d89011602286fd0d6a1b1c35887930f2214e4334867b0cfe498c2b1914d099602f4069815905ba138c55282eb157d0b7661782eb1705056602c86130c224a42069c0d305ba1fc2069c3c10d9e0e0c06981e105be0b6c38c80f705ce05643548b0f0ff91c66556861315411b3e55182eb156d0f065738aab05d71c44173c0f70ffd034e1c182970dee078440d8813108220842ed86a90611023e02e828707261f0c5c780c306be0d840f8832b161a1f9c0da829705ae0f0433d86810cfe023c35a86c70d621e4c2b180d305d62a7c5458a9907061bdc0f0808105ce498c54e84cb05be1e9c05e880285d70b74340867b0cd20b9c2718b5f16462bcc37b81e11726210426f8849168e1ba45ad42e78d221b7c30286110a62401423092d50101034e340867b0cd22ba45468b1f1656078437b80d31726138c4208b2d1092181459440d385d60b9c596861315f1023e1e086cf01861f0c14387190d7a19e43408b0d079e0cac1c982d7068e1bf402c8225011e006c00b808105aa034c93184c68d9f030c1a3832b161a0f0433f8681036a1bf402c87890ac61b3c24987848d9f0cac58681b5078219fc2b187890cf21a0414383930f862e3c061834706be0d843f383cf0dfa016429886cf200a118431f86c509821c7604782d48d9f195c80243c180ba0a1c1c987c3171e030c1af8b0d0fce0b5c98987910d7a1ac438e83c10d4a195c6a384590ab62a5404091c1096a134454943c187261f0c3c8871d0d624c4c02e8287171e030c1af8b0d0fce0f3c352865708b2156c27184d90e162d3202ec28707261f0c5c780c306460d7c1b081f106562c340da82d700ba2a5c5768b57164e234c1e0880680bb030c58683cf036a0cac0f88297050e0e4c3e182d706c20d7c1a38323171e1bf402c80b50d9e2aa45bf8b970d760b74469871116f6201c4048383103a3fd495c805d09b62e443fa80bd05aa2e3405a84930996010430a946b252a41fc0fa47f58de61fb45c681db0c2a2dba367c28707261f0c16b8b8f01860d7c05a849d161a06d40bb81f106c20c8c1c280f7101a2b9461580bf0d9e1fd43fe812902b213a428746cf85ba202c1548e690d9e31c43028c7a901b07c407b828707261f0c16b8b8f01862c340da83230d822084405895115764cec16f880d15c5254640581f10e220e1414383930f862e3c0618323161a0f3c0da8177052e02fc3ff85390e32494498986b10d02234c6128c0d03c217ac3858c2891a70b7499d480d8c0a184c56f81cf15611f9e14383930f860b5c5574505917e230c0e788d286570cac1c987c3050e2e3c061834706be0b5c340914d21410cae1c982870f860b5c061835f171e1e44557832a83e31f0c1c9828703e206741f382bd0a0a1a0412945058a0a07c40ce8393050e1f0c1f382bf05ae030c1af83470fce1c7c406931302de043c450c01b2091203614383930f8607c428282d701860d1c2ac87890656254c27188a08fcf1e4c2ac855d0fce2b1426b8ac28fcf136c2718c388a0b0e4c14387c303e206741f382f905ae030c1a38ac90a0a1e4c2ac855d1882136461d450581860e4c14387c303e206741f382f9068e256c15f832b0f1205ca195c71d0e3e0a1c3e193130abe2eea0f8c0c306c20d7c1a38323050e0e4c3e18b8f03e20cac2828c1f17162cd462382dd02f202fc99d880d0fce038402280808d77030c3e182870d0208ac352450586560a1c1c987c301860d1c5c782f91fee06d428286bb0d8e1ac436f86dd281a1e443348951151e307426f8c1a951f0a1c17c8ff7036a030c1a38323151e2a9c40388391092078460984df18212a9e16e82a8951f0b7414a86f7182a0aa40f08ae092a31b7c5c384df17091aee3e186ab85f21c2a282c2f90f860e4c38586b10dbe1e4433d8c3d09be30d2195c7c301860d1c143839305ae07c45648611158107c614383930f860b5c061836106be0d1c1918b8f03e250343c886690cf62c340da86ab15722a3c5658ab5158e2b1416f87a703c2141419546ab86460bac3558615176d1aae37986bb17562df45928c211816307405f86c903b60e2419587a70d56200e90687048d771b3c14a86f30552201c35d8bbf16d62e9c0f080648d771b3c1548807052a1bcc35d8b89182e076c03246bb8d9e0aa440382950de61c0c55381dd00ca) (ReplayFast.packedGroup 6 0xfd476983f90b0a29a400983f9003a0fdc05b80b923c2069c4d787f5151b134c4cd47419d9607fc6e846d99a2e0eac697415995be0564154c6db0df6115422383fb07ea004c1fc844d003a3e7c8e78ff90572439c25a80b682b31d0456f8abf0c861ffc22a844707f60fd41fc83f7151a2c3c7e08f85073a198430d9249042e056415487ad135a154c4d084d304262652154c9b91382256c4a285a905b20c9436c82a8961f1ffc3a08a8d161e2c7c4848615130d2c7e3d1890f0c2a262a587c455088e198457489c6951b1d0456f87ff0ca22a3456f86590b9a11541fd801f07f22c167e482228e831d0447c896f15fb18544b04aef8caa25ba17ec2fd1f3d084e372821295bf1d043ff8aef15be2a8c30a891095f3273c3cf89cc95e70eac7814aef8e821ffc556890715cf184447d4abf8e822b9c47c8455003e087c1128ac5157e19544834abf8ffe2afc7c4890715db1a4494143058df6115422383fb089a1c6c873830495cf11541fd801f089a50c41128ac515ce1bec309860d15be45ac38d830495cf2b1422a801f044a087c3a087ff15ce032c7c492830d2225ba065c97112ee032c4b74ae788aa007c10f87ff15ce2ba44e789c70f3e19544e64ae98f521e8c4e8865513952b9e5628455003e08942268f8925061a44344860313092b963ff87e90f521e7c5f489ce95c71ffc4ba89710f361e9c4bb8be912cd2b7e22a84470c26183432e4ab191fa3b2c1da8e9a91fb0eac1d68e9291bf02045584741901a115400f874105ea2b243a088df0456115422386630c120a0246fc74105ea203422a801f15fa0f8445fc34b06c2088a44ec08111211d063a08adf120d217e5b88d528f23019c21b4741901a1ffc48689070d221d04484879b0f4e243c48083930f221e545f4870d0e4214e42a988df11ee23fc062885f05ee136c44e485f87263fdc1f08177035a0c8c17388be8e832034483890d0c86115422385f90c0a0be44828665120616a436885c5106a217c56582f906460d7c1a388bf11ee1c443a0850d257223f217dc2fb016d2b862698962906f06ac44947e98f521eac4d742a98b8a20dc3f482a895bf19544794ad389a62592565c455003e2b269cf8ac307c12b1e11583e0958b115400f822b043d2b0e1c6822495830af45e84abf921a1e7c4874abd8aa6131a55dc1b301612ae637e871521052ade22a84470e9608ac3324ab588aa113414182f514921a3a558c89511261ea44404aaf930e26243cd898a924f0e0c4934aad9556243249ac93513852aae47c87a9121124d64e087a912d524464b089870f522622406c7ff0d3e244449a91f7101924d622a8447045a198c37d86fd126a272c4e387a312dd24d61a5893492231a7c3ff845508a60fd4226891105820b3437d86fd252e358c4e589c70ee21e843d18d5f135a25bc81f81a107c52aa613d8890954f241c552c1cf12852a8e4e489c70f5225ba548ca911359244634f8455088e244436b4a93912a06ac4d84a9193921e9c4e3491184aa015c4884a8d93961e8c4e34951927e1e944a54911922224d622a801f0452088a488c69f088e0fe438d8fdd1979227e4e5879f13911ffe1fa893515221ffc5498a8c8fff227c4a887ff15461a7c4884aa392a2115422391d495273ddc7b34a91951a227c3ff83f51f6a3aac86e8ddc9223021c43c489f92a21ffc1fd83f507ee227c7588f2515462a441918a931ea6170448d85d50dd61b74488827512412a4e1fb889f0ffe3ac41fa8f2515462a446bb8d7512a21154223874b0cca16dc1ff849d1e862a4c2454aa387ee227c1fa802d1e492a466e789510ffe2a44715489f95462544009801d122e21e47f38061093a227c05b84e1239e2482551c3f50ffe3aac6378f2e95230f945484aa1930e2a7e26b897a953b22942718986952b0fe41fb889309c6135c43691e1110d2a4e1fb8d771aea114c22383fb07f215b42c58eaf1e9525464a88a9308a6111c1fd83f907ee2a746ba8d771c8a3d0c2358a951e961d34241856d27d12a561fb8a9d1c8a3d0c9138a94953b2a744a88a9304563ed47304a9d952a2544549920124120504354822b1f6a3a42354c4530d512a563ff8a951d7506060c088e70312238254cc4ed26712a4e5498a9507ee2a649bb8e4495332a4c2328c6b152b1ffc1fa83f71d623aac66c8a6a95270fd479787ff1d762a4c0168dce952738ac3ff825507520f94041888086af0d5c1114a8f92720cb44a64181830205fc4b346b588aa1ad2545d2b310b11ffe3ff802d12a11ffe4a88a8b151a336454689510ffe04e41808f5c8fff1ffc4a88013003a47a23ffc7ff01d20202546c3f71e864934545c3f71c8a3ddc727495187ea24d61fb8f251eee3cba406c455088e08b456947ff8ffe200e1fa83f7086e220a3ffc7ff01d2220c1fa8f2f00260064033886d0c2e224c2708fe68fff220c3ff88930c2222423ffc7ff10060fe41fb91e1110e134c7f348038026006497f88908fff220c1fa801300320fdc792846501d2019c43686171126138c24147fd92ea2524192895c8ff325ec98788a48feb263c4cb87f187f20fdc27184d7114e47844c647e78ff24c3207fc3f500260fe400e80e925cd001e464894d065e25d2001c007000603fa3c2c0e509211dae80c8d708e3b00f401c84ca8e330afc7f646cf807a44f235ec47d218d)) (q (ReplayFast.packedGroup 6 0x564009801d016203a444e48bf88aa007c182483586b20d7c1b088338ffe004c00e80b1017206cc1e18a908663115400f8833043e0564198826f112120ce19881591551199622a801f117d16a600f90fc8663004c00e83e506624c0c1ac83470b5243e41f345a988aa007c57d433188aa007c19883e7071e087a198c3e505da0bdc22a801f00260074a20822282b30564009801d055216a452482f705da0cc498180b0866305642d48a4905da0bdc065833105520f943ff89210cca248c3cd8925101b1a043524665802600741b180b08b53056419882a907ca1ffc3a5930306b20d8404185a884e309f4138433182b2115400f82f914920cc413e821e8663056417c8a4908aa007c56183e682b3056430886130662004c00c806b035e01b2198c33102b209f4308808111050cc60ac8611122d056602c8665101a056419881b510f10cc61e283cf07a2032c3ff83fb00260fe400e892112321e843d3892512461bf438a83310e9a1d8c37280b8901b199422a801f04e219943ff8ac1101a4ea43408879124224940da87a112312036332874b88aa4dd2332c66504fa032c11746aba6ce3c0a332c27d02ee032c1fa92f30ffe0d641af834706c21a9433281b50342224c438889510fe21f443a872f05be03dc5bb4665868e0d8422a801f0c3e195634082248b53004c00e8893112a1e6c44b834b81620bdc7fb42d18ab22042154c27d08aa007c138c271043d0a063ff8455003e087c1118a4b0d020d2c17c861e82b3115400f94128197032c40683f90552016434885a902b21aac1c7825304561954168866505011aae56281588ccb0c5c7ee465588aa007c11582228c3f187c32a89b30f3626c232ac7a10f4e274230fc9cd139e1e744d74305868a088a0acc0cb101a115400f815905da2b220acc1590b9a0aa430386530b520c143ff845507f6007c1fc883282b30aa434883fb07ee20340658ac10bde0c140ac81f70c3e11541f28059003e004c00c801d0caa08941c683e1057e0b0417b8659277a3fa4058465987ea0fdc21b465585521a4440680cb15824ea22d4c2a90196056432a8651150e31fa182c2a900b2115400f86fb0b5219543a58305044516a615480cb0c0a1bec02c880d08aa111c009801d0cca16a484186df0dc2196498180b88cb3032c17c801f101a115456482a90b52032c3028455088e1994308869108a611341af83c51e021cfc32c819d036a159c808897c8cb30aa42e2c611110516a615480cb0c0a11542238665101a08ac2e242a98196115422382a90cba173435585a88b8b0be422a8453261249141f045a988aa111c154865d0b9a198c065880d07f2171441a85a91fba0b3456345a98ffe2a4432c83e5055e06cc2d448358c860fd442f465988aa111c331834706be0d643ff8a9108a6004c00e872507262aec1f345c588aa111c33180cb101a004c00e82f705da16a41af80b08b531ffc5488013003a3fac05842a9923e032c4068455003e0d8415482f915910aa640680cb06c22b040ac81f70cb20fec22683f70c360aa42f79219071e2e3c4a181cf136d0aa60ac81f70cb236440658361101a115422383fb0026113400e83930e2a2e3c1f082b905ee439c8c680b68197032c11582a88197032c154c2a91229032e55b8adf05e62ba415487ff12ea25c43d389670d92056417486f312a625a40658aa30c86085c33e839d0d0225344b5879515c60a5c0ee85a90aa623842e28965070a20d4062881495d30aa43ff8adf156e0bcc0658aa308aa007c1128aed1f1119f61fd83f70cfa3e0a56fc2a915dd2ade154815912722b7c32c8ab695bf0aa449c82a902b2254c55bc1cf12d1254e15487410ffd24ae07b8e7490672c14557474192c21d043058aa2901f1d0440742a9901a0aa41fa8ed107ee3ddc76747418c0e181448842a985520e840ac81f7101a1ffc1fd83f500260fe400c83ab076a1d0474d8adf106624ac2e68fc903fe37144a98aa30c160bfc036495380260064303865300da0dbc051837292570fd46828ab690670ed41fa8d0507563a6c44f8ae915f2181455b474185521ffc3a0889f15d22be430889890f3e262a3a0c2a907421ffc22a84470e821974407caa30c1626123a0c1590ffe0aa4348880f0c0a1d043d589bb039e473c4a4474185520564348880f0c0a0a0430887ff075620344198741136120ce0ac82a90d22203c30285f90ffe0e941d582570c862c7c49589ab1352503436885a90e4217144a9933d10652c7e15481590d22203c30282810c221ffc1d5880d0e8307dc1fa801300322c7c0358740963f07dc1fa8013003206c4036874184561d02407c7ff076a0eac12b83a107f60fdc4938f85281a4cac49a870d0e4214e40ee8b0f101e1fa43d48ae50aa6224c4ad88ed134606ac06282e711b1203e4e6889512ba26c40d5819f0362236c477880f11692c3e3d587ad13992afe3f489cd0f5a26c236cc013003a02da154c80d0ffe0fd415486d9053a1b9c55f8b0f21061c5457489210caa271a574c7a315d22492587cd19075634c255fc455003e0d9ca0e46d98ffe2afc36c4adf9a320ed46844abf957e190c1fa885f0e9641446ab4abf8ec20fd46ac8d5b0e951b6640687ff08aa111c1fd83f5089a1b6455f8d3121ce3c1c2c2929a957f0aa440687ff08aa111c1fd83f5089a23f41d58d1921ce) (q (ReplayFast.packedGroup 6 0x529213cc0a102261ffc1398abf05e20d3c0ac8aa307ea004c00c827917d21a64558819b033e4bfc46f427987ea0d5c3d4895b04f223b21abc3f512ba09e447742ad87f60fe47c482ad1f910d3e229801d021e0b4408542f195f21ea43d189d084e709cc2ad80cb06a202840ac87ff05e20d3c3b442f1853a1b9c55c801d0226115400f801305e225dc3d089670a3e02cc1ab916e86df06c444042f1853a1b9c55c801d0226004c407851f01660bc41b7455b8142044c0ac87ff002600741fb80b901621b94353855b0a3e1afc3d6880f135a1bbe37e871500b2420a35fc96509ae259a2adc0a10226004c00e80b90a531b94282c3f507f212d213cc327125509ce050811302b21ffc009801d12e209e4139851f01721ffc050815912e209e428f80cb06a2044c009801d0a0a02ca1a8c6e70e360d443b2450585e21b9c1b7c2af069f115400f835684e70fd41fc8a6901961da40508455003e09cc38d834f06af0d9c111434f8226004c00e80b884e7032c050811300260074139876284f3044c009801d101e26bc37e87150d7e016484186e504e71b9c05c40a186ae028413c8273027a0bca139c2790a0a0d5c050815901961ffc22a801f04e61ea43d1834f1546230c46d89d0869f1ffc292836906dd09ce13c850506ae028406587ff069e09cc292836f8dce3f44407434f88aa007c1a742738ffe0fd40ac8aa30a0a2afc0508455003e224c0d587e9156209cc10f42798a0a0d5c05081590ffe0fec1fc87410b6e156c2948aa3157e1484377836f128a2be47e48921039e2ab422a801f04f10dbe2ad87410b6e14a405083570ffe141455f85210dde056455180cb07f60fe43d487a3129227447e488cf118a0dba13cc2791581233e0e7890d119e248a294c55b0a0a0d5c05087ff0a4a14a444cc9ad0d7f1eb44e345298ffe14142ad80a106ae149440786fd0a521d0406583fb07f201643a688990f5a25140e786bf1242233e13c822e9133263c4d784e109a622ac987899a901f203c4d987a3135d203e3d687a5139d1afe48087ad1211156e28283570142032c3ff880f0a4a1afc44c855b119e184c48087a5121d233e17e8906917f272c3d289ac91331bec1ab83fb07f21d3415c8f9e8d7f203c36d80a106ae14943a085b70a0a032c3ff88990d7e1d941b58c7e91331bec1fd83f90e9a156c0e78950901f22fc3a085050ffe1eac4078aa51132073c49f48998142184448b87e91105203e554861315cd1d0628283570142032c3ff874107f60fd4292880f279e26a43d689b8901f0fec1fc86fb113226a43d289b7119e26f23a0c5050ffe1d044dd87a9136e292c4dc47e9835623323a0c7ff02b2203a282c15901961ffc1fd83f50a0a175437187408a0b0d5c050815912d21fa448a89750a4a14a44b3896312a623e4309850492a705644b4891512ea0284555836b12a631fa555c159122a25d405083570a4a259c555815901961ffc37382f30eca25c438a87a112ed24563f48357014205643ff8915157625c43cd87a712ee259c2908963157a23e40e78939014613844514abd8142115400f8279157a0d4c560c225073a1a048f64abd82b2032c7c08880957705643f4835701422aec30988f8957704f41798aab839e24e24a9c3651229141626e897086af0284282845502b2254c1ab897492a70fd43ff80cb16760564555889912d22aec4a988f89577185c4b04aab87ea1ffc0658b3b0e4e05645518afd02b21ffc3938aab12a61d044b44953839e24541b28938869f0d941a747e982b225ba282c0a107ea1ffc06585051676254c1b28a8712a60fd43ff80cb0f521c9c0ac8aa30fd23f1c13f88928fd31ffc06583f50f521fa41da88371d4d2a1e0658899150e2ade4db8943039e2aa6483861713092a4e1fc83f715792a1e06588990c26292c308893b039e23ea525c61112fd254e4a98a4b0c26247a525c0cb113223cc8e78c7e92a71ffc3d4872702b2115400f8aa311b62be2282c4550a0a02841abc0cb0ed20dac00f83568a0b141405087ff139a1e8c4e881591546115400f88c511b7236c10f48fd8dd6175246dc455003e5034390822284cf099c40648c58ffe056455188c5112a233613f8082918b2c3c54948c3961e26c45518365118623140d5889491870ed41d688c3293123161fa8e9b11fa230e13f88948a0b141445fc9890c22272245dc6df096922661fd83f50dba1752282c0a10196115400f87690db61d8c38d836b0445028628288c30142473c46c45058026007415280b10142236417f86dd11ae184c28240a18142056446480cb0ffe1ea43d687a311b6234446e925f0dca233427088990b4e23440d888708143056446487ff08a60fec1fa83f9003a227445f88d90f5a1e8c46888dd11ae147c37e80a10e2a0164466810b11761d348418f890dce231446183251cea387c2708143113221c40d88e9a917f0564464889d01961ffc1fd83f90df622fc46887a511ae2374467c0590e9a156a45fc159119222749c588990a3e2334229844707f20fdca2382bf09961354467489d8ffe114c2238013003a236c29a87a911b20f0ca11483589aa2682198c9c713961e6c4e44159866220d40ac80cb0ffe0fd43b48b3b13910cc6198813902b2224441a8331002600740d780b123be0bb415748358662056441a8455003e503c45f833107a2) (ReplayFast.packedGroup 6 0xe34176834507c1019602a80bd08aa007c4b889cf072601941768199171e0c141f04199817a25c43ff83b703b62a42032c0bd12e201940d283b7017a20cc4b84065928a02f44b88065066e0b6a032c0bd12e225140ed80650332234c45942db91b206960d4889283331ffc54889af017a25c402a89cf072605dc17b8199034a0f8447688d90a1603244ad83850931032622a801f019101963ff80bd12e201544e781db15220e4c22a801f100e207403288b305ee06640d283e111da2364360895b01931c841a3940d043d019606a80bd12e2004c00e8893035202c202ac0bd0ffe1dbc178861f066201543cd8971019201940edc1b5112501963ff879b076e01941c68013003a0f941f3834921f101963ff879b128a1c3c37a845508a6007c00e895b070e0edc1f286b506be2364087806512120bd4524822480cb1c6419686d505b60e3c49981db00ca0f9c1c888ed01830c2c997882080cb0a5415d82f711664cec403806501821faa1c7c2db065a0a541c7867d1492270417b81dd11664cec403881d0fd60c2c060c0c111da268c2aa816e81930bc405e87ff00aa1e6c4b8876f0662187c22a801f05da0324524827104490ede143889284e30bb41c6834507c5032617687ff0f36115400f8177034206cc0d688ed1166236405f80c912b60e341a2827107c1032638783f907ee0cbc17385390a8a131c4d140558ffe0bc43b7861f017a25d44e683b70786266402a84e111690156229844d0366015406485a487870bc405e89750ffe1dbc19883c3050e22521e1c76f0ffe0bc41988059017a25d41db86ed00be187c17683c307cd017e22a8453059a0e3402f43c3836a22521dbc2f10ffe1dbc19883b70c2a2aba1dbc90d12920edc0e789ba876f0bc43ff876f0662181c55742c985920af4143837d836a0f9a178d1cf0ffe0bc41be8267270a2ada1c1c943136e073c483437d93921e744d642f18c0a292c30882f085ff25f4156897885e3184c47d91cf039e24ea133c0bd03b325bc3088960817b1ffc05e876f0f3e0bc40ec889e817b02f44e887ff04ce2afc1d089cd05fe26ec4888a93134a2a8c26d84d3116a266430a80ab155a0dde0e7894886af078442442ff8ffe0e84133891104ce1ffc1d086071545099e05e826713910ab6009801d07864ae41b88ffc84cf02f40ecc611131102f63ff87ab017a076413382ad017a07641c1835706ee184433e898b15265034358870d0e420bfc30988fb12f225fc452897b129e260417081dd0da6030437c848d052e0dec7cb437786ae0ddc4db43578ffe1b7417f8605113e26544588a9310690ab605e81d90ffe0ab41be838307320d5c44f861113150d5e22a844d15260b445f483570e1a14841db85f30c0a1a22290c44d0c2217fc9b143b78cd2261447d897912fe25ec4a7867b0da6123414b927713010e6630b861313090df63ff87ab06f90ab605e81d90ffe1eac156837d8ffe099e133861112f90ab605e82ad06f90e0e1fa83f90dbe0dc444e84b486fb07643ff83fb07f2227c49888eb15260df44d086f906ee26dc30686dd120e0bfc7e482e103b6095c458895902fe0a5c19482eb1f950dde4c28617120e473c55242ad817a076430888cb017a076430882ad122e2334441437187ea0fe429088ba855b02f40ec86110356220a136c9810bfa23ea0ecc7ff0f520e8446c8aa3157e248441b88cd1125056e0ad867b0d0224d40f0892682b707643ff8aa307f60fdc2f7893503c207744938aad073a09b412940bd8ffe1ea41d08013003a044c19a839915462afc178834f02b602c445991df01660ab40c2895b06f602f4476839f0ab249441b840bd87ea0fe407b80bd0a0612d20adc1130ffe0e6455f82f1069e0e8455183350f520fdc1bb88ed02f6156c1bf80ab0d4e25141c189a3052a0b6499d895b0df2031440388090e4220443f587fb1052503429c815b076e08cc493455b82f60cd40898013003a02e44cb82ad0a1a256c1bd849981ee02f21ccc113002600741cc83c3239e02e21ccc11300260074a114371926a0dc437b81130ffe2afc178834f07422a8c19a87a907f60fe428184b11f92256c14b837b070602ac45982e3030a02f407b88ed15ca126434089a3124e03040f0881310423f121c1c3350226004c00e894501620b6499d8807103a1b044768377873e066c77243718dee1ffc1788abf07422a8c3d483f507f212d456e86ed24a650344a289a3124e0a5416c933b06fa078440387eb018a23b41abc39f26c109e60d885a684e713544bd4159917e25ba050c159150e0282133c9c90f5626b20acd1cf0141032e40790e48143028408981590ffe1154223801f04e62a8c133897112ea1e6c3d3897712ce0d3c06587211f122044a068a6511be22040418fff01fd032e050811302b2099c3ff827312ea25c43d389670f3625dc1a780cb07ea2a8c979872f0e521cc422a801f04f2238432a8ae284f325340898453088e0fd407b830b1cea39fc41183710a6a1fdc09481790156228a133c0a102261ffc1398abf05e20d3c37e8b0f02b22a8c02c83fb07ea0fe4133827907321c847c48fc905a250341bb822724a60e0c46f8357155a095c76892291c210d5e8d18ecc84f3099c13980a1022605641b8827884cf028408987ff04e62afc178834f02b22a8c06582ad04f20dcc13382f1055a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6430383e31102019444a82e905ea004c00c880300ce2244443888b092a073c43880a310f9125619a87990d921c14426881f0f82225c24a84db110a21b413a80ab10f9142610b82f111ed133e1fa83f90dda12d224ccffb00a9123622a844727cd0f8e17a8876879306cc7cc43c39392250c199896e857b0af43fe43b787f60fd447e438f87f60fe414e8e06857b0af454743878df61bf43ee41ad835a26821c2c9b9115a136c4ce42f585ea22421b7c33326750aa63fa82a909c2137c4d742a991560aa4459430b86de22a418588a686df0dbc18584d9131d0dbe4cd84df13190d3e3ea87c306970cdc197c34b065e266c27189a2869722ac45984d711510cde22983f9089a0fdc26384cb01a2159a198c3f907ee0344267432f89b613644d7430b89aa134445541e583ca4ea217bc01f0026006400e82e685eb185444142f18e220dec194830885cf2a5498642df939a1b2c4dd42db9da2170477540bd817a001c4ba4055800e01544e842c987f60fd436386d10d9217544dc42bd86660ca449b42ad856646f207bc2c701ed017e1c9805e855313743f84003822a000a14ac0910f090a4e31b867e850704ec59842818d360a4a138c59713e509ae14386b284cf0bdca5942638fb20b220edc79d15e1076613593e0834b117491841a188f617b2003c727000d05e623c85ae82df11eca1440f7857e5062064d4531d3d03162cb8fe4818304947ea4065912a001e00387ff018203145488065050e03da032c0c90ffe03040628a910c3e001c0328455003e0f940b7828123f2088a0b7c7ff0182031407bc01f0026006400e88930f4e4c32064c0070ffe0304062861f07262a440328013003a09f49818b8f069503160d0800700ca032417b8a49018a0fdc30a8019003e0fd42fd81f5086e01842d283f923c2016402a88970dfa0e4c2ac91a305a903260d0800700ca0154009801d019206941f280f704e2510207bc05500ca001c0b780c9116e06840d286b507ca050498183470d52237407b895e819305bc0a080c50342001c032817907ca03249818b0d068e1aa4436887f01ee21c2064c065000e0684062817901921d2a0bcc28307ea004c00c83f703b505be06281a1000e01941fa801300320fdc0b78179050607640edc2870f2107661a783e501920d24a52417983420304003806500aa273c45b88f1034a0e441f381d9162105be0d080c1000e019402a8179139e22dc4788391034a1c640b781d98aaa136c4d341a5850e225a0bcc1a1000e01940bc81a5019252920bcc28710ea1a645f440f782f203dc2b241a1818a0fd41fb8437034222c40628061112106860d0805513962a4c91941ad89b622c20d0c0c1138d056e22a801f025309ec10f40c5930a001c0628883011e245a064cff7057a1a049d440c581822abc3ff40c1800e019402a82f9018218444c58ff7050e220a060c00705f2019402a80c107c60e4c4e540c1800e0be4032805508aa007c38586b113960e4c2848b450e7d02fe63f88f2800f099c3ff80bd00ca25c43d38967000e1692053c1530ac9001e05e87ff12e21e9c4b3800712720b7c14a805512ee154c2ac896511c202fc4a68711065a029c26d88a2817f031405e89710de61ffc551805512ee0fec1fc87211f9247e4a0686690cf6249c49a838903c2205441f884909a625a43748962814f02f402a89770ffe25c43d389670aa625942ac80a7014a2b82053c0bd11c225c4003893905be1b5406088c8800f015405e89770ffe0fec1fc91cf12e21e9c4b380bf119203247e480a712ca04a42ac88e1000e05e445180ab15c104a605e805512ee01948e789710ffe1e9c4b380bf069e04a40b688e082530fe41fd8055017a25dc0648fc900ca473c4b887ff0f4e259c05f88c908a6111c0a0800702f2228c05585350b45029e1fc83fb00aa02f44bb80c91f92473c4b887ff0f4e259c05f88c907ee154c0538f7f11c2001c0bc88a2819302f403291cf12e21ffc3d38967017e114c22386ed297d02fe05e805512ee02b44b1897115262b4a032c0bd00ca076403280bf035a0ab400e8013036602ca05fc06500aa114c1fc844d07ee02fc16582c307260e441c6805f078a26cc4af88f10ace1b84267894b134e0cb4a2c40bf817e019417c83e1025203240328347017e015422a801f044a08ac308880d1315032602a8455003e088c0648924825302fc03282f907c2115400f812904460d2422a801f060a20ca094c0bf00ca0be41f0835f171e20ca05fc0550552272c1e4806505f202fc333873e817f11542d4826324ba015415489cb00ca11348fc8fb70bfe2612032c7ff00ca1e9c02a80bd017e25dc4b381291022154c4b284db06de228a094c7ff00ca1e9c05e80bf12ce04a40cf8880825302f405f87ff00ca1e9c4b38177000e06ac4404007817a23844a687111192001c18580f71042208c40587f7025214344b1815b114602ac49c82df2675056e1c2829700aa02f44bb87ff1546056c2f540bf8ffe01943d38055003e004c00c801d017e187c548930d011e246205fc7ff0f4e076c089817708a600740d081b50366042c4488875112e21b405f81a510fd02fe05f839311220a5c388832f070a0c2c17388210a7217ac98992510d0222340f0887a83b7076c0d681b510e1076e00f80130032007446881a9261906960648f888333) (ReplayFast.packedGroup 6 0x24320adc0a305720e4c13e815b035e1f141e48a93000e26944e684db116906be13e82a902b60ae41c9806508aa007c009801d035e0f041938333060a02e2199c065035e056c22a82b907260f04193801f281d0c9e009801d01a60d7c05c42d79f92089213ec2b90146019422a801f02521efc003899905f20e4c032827d05ae22d426f89b085ef019422a8447050e09ec33142b985ee01940da82b885ef006403283e105ee0aa217fc2bf216d0bde0518013003a02dc37d845508a60a7437090830e4a0d14009801d13b507661fc83f70a0a1fd415489af09a247844d1415992d60c9c4ab40cb8c160062051c0190772028c1b481d90ffe032c308815883b3028c1dc801900ca196403081d90eaa0bda0ecc0a307720da40ec82ff06960cd422a801f0446019422a801f066614821a5c29f0e3615120ecc1d90032028c03280610f8e0d2a1b4c33500ca06a415cc15b010501d615c807504aa0f7a19ac0190026007419a84dd06d21bec05882730e8a473a1b4c0a3003213741a5c3b906950cd600c806507ea0fdc1dd80a307720bda0ecc0650d460202051c0190026007426e821301661434051806503560764160833504e5076628680a306ce4cda051c01d0146006426e8013042602ca051c1d90f9a1434373852506d2115400f80a3053a1154223875d0cc20b0490b450d8a1a149400c84dd0026007429480b68ab701941fa83f7086e018c30d45458df61b6c84141d983b2019229fc3fb07ea4f3a290c36b045d143600c850b802600741f1c4dd01610ee600c83f507ee0ee41f182c705723f8c26e930b26ae147c19744dd80ca0f861fa83f707750ee600c806507ea0fdc1dc83bb80c210da1dcc01d0dfa1c541398013016d0df6229844d0efe158219ac06508aa007c38d80830667099411243318fb20d3a02fc2c300bd0bfe28587e30ffd0bd64de894b039e243a170c2e111ce14ec47242e18a7e15144cd428588a6113419b856084fb01941be80bc84e70fec1fc83ba84db1b241728efd0e09076e1778620811f019404787c3050e115400f8199044507660d593328033261402c826d03b200640ed87bb0a4202f20edc1d9031306244be401992c225f44c580190313261c54e897d07ee13744bc86a7153d00663d287ff0f8e262400c832306660bcc49d40198f4a1ffc3e3898903b621ac4168867103e1c3c00f8013003200747c6897904e6495c0c381890d9a0294452427385c2184c47d41db992e076c29c853b11c60cc44bd426d83b20194136815b04e60e4c3dc82d7130a01641f08ab884e709b40ec897d131626143e787ff0f424cd44c3415b82b60192094c26f0251056e137815a84db2624003826d0f8626120adc15b00c909b64c4800703b225f419b8aa10faa26120ecc98504e623ec1368613130e09f43ec87cd0f8225844c4898b0c12076213ec27311f6184c4c380590ffe001c4c4827d12c21e8c4c58ab90dca0bd20ecc3810e1e0b94003879900ca0fe41fb897f0d96212c41c8ff1144a325c3bb89290a7219a426381d912f61514471427d8f9a17f40328285036a0f942d38ab50ec21a92139c06504e6261c17f827d066a26243e687ff0772519c4b043b98f46095c4c58fc112510cd6139898712fe0fe41fb80070f321f643e0934312c2262c425825710723fc44948c970cfa14e44c084c7263e4b3213ec27d1312001c36487990fb21f044b0898b0e1e0e0448b8653076e24ec9a083331dfe212c84c8ff10c4e1dda17fc273130e0ba400f80130032007417f827d1312001c3ec87c112c2262c19a86cd05ea08761fa83f90dd2087219ac381000e1e643648335077220ac427870484fb1b8c13e42ff84e6261c4bf82ff0a1a084c4c4450d85d2007c0098019003a001c3cc87d90f824d0c4b0898b10aa073c1c0882d12760ee405683350d990bfe139898705eb25e426984e10ff109ce2b683f907ee1f4c17f800713124e2c7cf88a5057e132c13940659122171403282f511050196286806485eb22441fa83f70026006421b92ff261e0bd21ddc29d0dce1b1217bc3370a520c2a051c3bb0445019644880a30ffe01943e382f685eb224c44284d3110d09f61fd83f50ca21752051c0a305ea220413e88888a1722644b742f580ca1b6c17a88888a0b0aa43fa930f09ba2a321f0c6e50db60aa217ac0a3110201943d288910dde225a13ec7ad1125028e285806504fa221437282f50026007c00c801d0a0a147c98680a307c20aec56540a3803e00740098019014601921f0c50b00ca09f444286e505ea1ffc1f082b905f22ae444987a1112d142e3328064892b0b0416683de85eb019417a87cf11210bd612a8065014201d424a86e51572225c17a850b1111148636d8ab88a1b0194109c3f507f2084a285c06507ea0fe4109849584fa22121f1c6e515710b9e4a281cf137109f600f80130032007413e82e7261a224403287150dfa0fec1fc80590d8a1b6c54a42e780ca09f4933888711221714269889284fb225c44882e705ea22242e2889300ca138443c886d04fa0d845aa42f58ffe1e8444985c511210b9e032801f0026006400e87d10f961f9a051c7d10f960b9a035c9cb0cde26fa032c2f500260064401806b11221844449806505ea200c00f801d002600649868067261e135c443406585ea004c00c880300ce4c3c032806b1122)) (q (ReplayFast.packedGroup 6 0x1d3c3ab80ff03521d7455c92971ac65024087804483530fd4142406b817a004c00e821300d5043e0d4826f0929023e00380a102321a74051810f023202f4009801d00d6111c22a865d014a0874032800701420fdc3f282f703520d7c047411980aa0fd400392f2821f015400383f525e602f422a8447019706b430386628147142c05e4055817a015430380550c86001c0508799138e247c1db89430a7e09d40328323078609ec117406b89ba02da030c6590179015608783f5017a0fdc21b800701421a5c02a8263050d015605e806500c2001c050805500d6190c1fb84390146189c08c80cb03c619d43b787df25a21ce41fb8643087209741d48485000e02841fa8f270b3a3a820f1c00700d60fdc1fa86aa819702f430a805500d6001c05083f50cde08ec0f187c1019609cc39c8e1e84e7243412b8974819708c400380a108aa0fd400f83f9003a0fdc3ef832f0196131c5358e31044a44047c44119800e0cc405040a3800e028434b83f50571015602a80a3021d015603585d7000e028422a83f5089a51ec02a8d2f1e121a5c34287830f6e2ae471389ad0ea2041c2b88f0680ab51ec03586430bae0fdc08c810f00aa06be21c84848233001c050845507ea11346ab8f2d0d2e1a143be8689123e1ee410b8273159a25ba087c5d7035d006600380a107ea0fe43728019096901ae035810f02310a169ab81d88253001c22a83f5089a4a5c6b14119800e02841918799138e247c1b382751285043e00380a10eb2114c1fd83f507d60fe422680590f9a1d4c6ab90391ab61a5c6af8d6309d24a32035c5d7017a001c0508799035e185414282a901460154094806b05ea02f430a864305ca0b244258839103a043c48688f30a1223d2087c859137624b448d82f1042e2552035c5d7035e0aa40518055050a02f430a8323000e02843cc8453003a26e44848971139a24842df885903fa0b9c41d884106ca0d3440f882d11b2043c4ad806b06f60462094c2df0252242216fc00701421e6416f82f592d22a2c47c42df83c2001c050879904ae0b9448186cb10a62122164c00701421e6416f82c90e090aa62eb81af0552490c1fb800707ea3c6c15ed12f1c5d0aa69218287800e02841fa86a31da10a1605e85d7035e1854032800701420fd414387c30d2e0a14154805524863b42154c00707ea0aa415cc2631e590aa61d0866f04b90a16492835905e9098e00383f507ee490c24284651e45078e487825712ed06be2ad80bc835b001c0508455088e1a743304189800e02843ab83f51a5e34c43ae40ff800e1a7405040bd81fe02f41fb8985000e02840c0c6971086121205ec0ff000e0fd405e412984ae25c2065c3f907ee0aa48f081810196226a07fc985000e028407f87bb0f82062207fc539130a001c0508799050a1f343e987d9131626244c389610d9206ba065c8ab0306228a05ecf2907f20fdc263800707ea0fdc98f8f1a8147001c35180a080d7001c05083f50d2e3a0202ac00701420fd434b8ed8808b01ac49840198e8a420a003c1e3000e028c06580bd00321f8409480ff0e0e111c22a80550cba0e1c1fc83f71b16420c3bf84c706160fec0518007017a03fc38383f9019600643f08fc90252111c22a80550cba0e1c22983f5089a12d433c92fb008a38a200cc1290146001c05e80ff0e0e111c22a8055019619741fa83f9089a0fdc2b687bd04c612d42cb80190bfe1a14421848307ee06b2131c1e3019622c4065899509aa098a13ec77f09960b1c84142638146001c05e856d0252111c22a8055019619741fc83f70946098c26385971e8e4dec7ac4263819626820f1c4dd003104a60658055244503fe06580a3000e02f409487dc8197032c3088018819701940518007017a1a8c06580830146001c05e8065035616741fa801907ee03fc21b40cb819607620d7c2e50e0a218c64b40cb803213741fa801307f2007406584b515ba477c0518007017a1a743518455003e06bc095813703c506be0518007017a1a8c13140cb80320fdc26e80a3000e02f434e869700aa0fe406587df0b2e131c421838507ee12142e081ad9ebe056e79f8ce31c95032e03280a3000e02f43518453088e1f0429981390105015602a86070031015602a80cb0253028c00380bd00321f944e384dd152606b202ac0a3000e02f406587dc808b001c05182bc800f01540228007003206bc26e834e80bf11541fd835914dd015605181af0032056c009801d04fa0f8c22384550146056c02f86e90cba06bc022800700aa1f6c1c98065003e01d4956801f00ea01940d48455281e01941fb83c1011f0bfc7f1832e80eb019413d835f045d017e051815b035e011400380550fb60e4c37e806508a6111c1fa83f907ee12d4299813d0352029403a90830efe131c1974055835e056c051806508aa114c22383f5003e0fe436f82f900be12d4299813d035204a41ef404581460ae44e689c90146056c36f805f05f21bec032845300b20a1c3ea908300aa0f9c24c8721008a06a404783748573028c0d789b107f20fdc18289a523c20ae2182c1af0146135c4d842b989c622d2154c3f907ee1574263427d88a6111c056c0ad0a66133a0d7c0a300320fd41fb8065086e018c0d7827d04f6247a13ec065036a098e0418064835f01940da82870fb2098c3038719000e01544dd94bb06ee) (ReplayFast.packedGroup 6 0x490c70e4337a0be07aa19ac58b02310cce0e7833a866309248668f890d0d0cbe22484450f1a05942b5432789da1ce482e431187ca09f4527430b8d363e2a182c6310d22469a17cc461042d0b3616982cd02d640fa17bc76f0d0d0bd628d81ec85d313dc17442ed8c6e08aca3842e9826a0a4a173c631236d0b96278821c85c318f40f942df83fa097a13ec27d1b9e0eb470742d9844e0c5496f426d84da15aa16bd2091f22050411888a102210b2631e827b88fa07c413d42c58d2e4a1215cc739209d0aa637b86f9082d0a7e23e929920710a76007921c842711f4109827a850f08ac2a64285824a2d7213fd21505aa03b49e1427d875250f213dc47d252e3eac0f5427584562c4a139c311268d04667bb811884df11f40f8426d8f06169c886424d849a2c04147426b844e50ea132c141046241d2003c00709e5098e003835c84a7001c74e4225800e4b1210ec00720b1085e00391968427001c38b41f3800e491a0f8c007237d07b60038fb083d7001c22c409b800e026a010c0070041078e3c185a083b331a476141ad800e48820d4cd4121e1062634d93ca830f0e6c7f08252830b088c1cd81ea8307001c07f91971f1105fe37f941482fb07dca28417ba49a382a0acc4f1246d04a609390fa82334934701410f89da159207fc47d20c5032e0959346817f1d5422f93e90806115c31a40bd82fa060c0bf817b152d02b637490c88147168453a40a1893a4b52047cf3b0ade3cf203ac79f0f462a0a032c4c52321018627b937080bf001c8fc9221102101561779216808b001c0f681f30041007e7da8ed0803b0c54096801999120892009c2d906dd001e02a80bd000e028422a844707ea0fe41fb801900261f4c305865d003e14e4263801d24ca3c8200ec01f000e028402a80130fa611543de844d017a0fd41fb85ff0d0a0fac00e84bb1e463c6c4e585412519007e00380a100aa004c3e980bd07ea1c1c3eb84dd07f222c400f8371096a165c2ce8ea512de061446b401f803a001c050805500261f4c05e84dd116213544ca401d800e028402a80130fa611543de844d017a0fd41fb85ff0d0a1c1c00c86fb08a60fe448f801d1dde131c26590550b360b1c8418725042e01147548e371e5a489c79a401d80aa004c00380a10fa62682009c01d00aa02f400380a10c161844383801f00be018400989a1135a136426888b101562652030c01d000e0fd41fb829d1a96357425d80a280bf007c02a86fb000e02841be805f2105007e02a86fb000e02841fc83f7098e09f419b401d87320152009c0070142015437d8707003e004c05e860b088e115400c865d00ca114c1fd83f507f2113400e80bf0146023c25a806101624bec03a822f0fc2099416b40a3927a26740e788fe811f2a9c4d484d11321018600c8453088e0fd41fc84b5014a14ca02fc055017a0a7402c86170c160e0a00cc055017a001c050806508aa0fd422687b30f8e017c30b85ff0d0a006414e82c3058a358402280bf04ca094a00cc055017a001c05087c90f660cdc37d806507ea0fdc00c83bb0615017e02a860b0179015605e8455088e017c047805500c217d432e406181fe017a02ac08f00c2017c00380a100aa1a743f2405580be001c050869d00aa02f426e88af13820184047800701421f7454984db133d023e030805f00aa0624047896b01460a7414f8941064a255a051c055011e028c4d5805f000e02843a7845307ea11343ae8ab90e0240e44e2899f0a76357a051c055011e270402f80070142190c1fa821310be264c3ae870109a6267a047c05f000e028432183f50dfe217c3ae406180be001c05080610fa21d5404786ff0145023e00380a100c21ee402f87550fa21f3c032808f04de01140d481290eb9023e00380a100c21ee402a89c500be1d5c3aa87d1011e028e0d4875c811f001c032845307ea11343809039092a357c0ce82e080c3017c00380a108aa111c03087c30cba023c02f864300aa02f400380a10f320fec1fc85cd0bea3f244e089c31282255c388832d1dfd018605e84dd00be001c05080610d3a023e1768455088e198c1ac848c80c3017c00380a108aa111c009801d0db21a7432e87db043a02c202fc0bd00be17ec00383f500be019402a83f7123a09fc030806b9d9e3ddc768406180be018400380a10fb2019405e826b069d018602a89c100c2270c364805f123a02f430a8905000e02843cc896b04ae24bc10b895706520dec0f8934080c3019402f8055123a09fc4e080bd0c2a2414174800701421e6430387b50f9e1f344da89c513564d0c42a882d00c2148446a406192d60e0400380a10f32061c92a83bf02b2095c10b892e80bf02f4032805500c2018c02f83830bea26fa02fc05f07ea001c1fb8f1b00aa14dc717405f876e02f42ad86ff000e0fd41fb806b00be40d4988406b88ca4c4402fc29d08a6111c0ec80190159015608c808f017a115422380cb000e028434e808f00d6001c0508455088e0fec1fc865d0dd6017c1c7870d0146123417687dd1f9227244b7895906520152051c06b088e1154047865d00be0e3c386832306b201560478055000e02843cc89c7139209b44b7405f888e115432e86eb000e0284160838700be1232047c06b053a001c05081190eae1d74160933680d70464047806b0146175c00380a100ca11541fa844d0eaa))) (q (q (ReplayFast.packedGroup 6 0x17e0d28ead1c760dbc0d68f3d029650dc74182e9020e017c09090f51db90dbe0d291c11e363ab479d836f0246161c25190450eda139c9358e8286df06948e08f1b1d5a3cec091838d0d22041c09181a509462d747a193cb06de3b7411890c4871b3cec78c8f3c80bf08a4866820f0d220924144838d2392004400b863108be178c786805f243e1a1c2fa806c8a9b057429dd05b0231141e69d934c89e734ec9a744cfa1723b9a248c1270946524a109c1630921057693191c1034a18c41098691099e38ec78d815d034a06b479e810709e64ad474144f3804603a48f3913e899f084c0d291c109e6069426785070a13411c722450788d6069426792a3035a12247a844cf8b3a133a279c1ad25463c7a267c6310d261d54021828a842706948e084cf1e36069479d84a307fe16dc27981070a0e3d0c2c28213246a3a0a109c1a51ad6359c109450789460ffc2db827489e7128c0d281271e323cf427994931e8513ce23e8127034a35ac6b386910c6225b42cd92850f063a0c34584ed0a2a1c9c12890af0cba058c54244cf834a470426781a52172127a267ce2d26fa3c72252c1a51ef2127e9268e3c85031c9c14043d7824e45e2198cfbb1bf107ee07490b3095e04e40fd805501690c16252849f102d0bbe7dd84ed1bf10a4e011916c842708ac945829283e7345428b41a583e6084c9d181f3042608b40d28f7705de00b401b8e7d23860c14794428da412029c7bb85071d69084e0f9918b1eee0cc40f9918b04260a341eb84cf09fa09b2267c0371eee14ec75992031ead0bde25d82f687af07cc11490cd063e1a5431883d7082b111498b43d78452092434a8631197a2c5426785cd03ee52543b342998b023dba109c2131eee0a6470283d7238243746d643d79eee0cc617781f28533513c1464213851a07cc12a805709ee04bc84e92d908be1a54318824904523c348e48657162a17342e381c70636084c37f85f705aa0f5c144428d83e61a541248229066243347c4906305320a348d642ef805a38ba146d49f0bee0a22053c14b014d07ce2a681f3051a0bbc2844345806e470a177cf7723820bbc71780370c86470442f8d57004603a409c8095082a39f427b8d370eb60c7c3628fdd0689105671791c31e510bbe3188f770d22117c20a8e4908da12ec7f38a430806105c24e85b701d204e42eb80b505ce197437391cf055e0bbc30d44159f2248b4118841509e6008c0748139012a131c2b844f38d22113c94c84f28ae33ddc6718fe7080614dc6c3849d0b6e175c39d8242854f1bdc0e881d3054e46a4424428b88be1974145852c89e71a4422f8631043a1a2428d8f1083e70a34284845f1eee18c42798e0503e6338c75a44f38a9a13cc14685091eee15c42c5803724063ddc78a8f288b173c5471745719eee141c7248bd51bf113ce2798539051a142420185b705ce16947f3845f1eee18c43488a43092a0f940418a5528b638142c98e4e8a9b0a340d6850889e713cc146850908be3ddc31884031fce16dc17381ad1d6a3d8c34883b51486020c72483e528b6169452a44f39eee0a34284845f0c6207cc7748ce31c290a362a68f77051a3a5486e8dcc851b3ddc2a68dcd09e63b447f3828d1c2913ce82986910c62486c3938f770a9a373401884f326b601247748fbb1cde156e08e90e28a9b3e8c3488f770c6236b498b8ce308fa379a2a2c63f11d1150e0408a628a8342e476845299f7639ba065c0cb062a1432284c023238213cc2949209028215040748d0b060a3ddc85c85088a8313cc8e085291f2208c4348854307c214ea29fcecd100114ee01b8f77217214ce75092031e5114a67bb8521a17238ba286c0930256108a279cf771c8e3ddc18284f28a030ed42c6818e852708ac149919f09fe14047ee4293825a0a4a285d1a71ead14269528e7c8a0f00dc7bb920324023a1a282c5851bc513ce6718f5689bb16148b144d78ade19c2267c21f0cc2070c8b844cb893a12d609190be89334fe46eb449795b6131c24b81ea892b041c13e93911d29123647491ca88b3047459b44558b3a092a229d0430b4227d2132c45704c9113639890d0873303a41cc444781260082185c45f274d092e42d83dd28120564417922f02c61c241258d9f0bce0c2a173c45f0d260b9a0abc78902ad0fee1948514823f13b408f43f9894a127c42243f7845218dc8e48221038e0c6c8d1876a87eb18dc11592c687d75134417426d97e212dc904814108fa09b21e1c07d0785084e12490cd042648e21f1c5b50a690f8623e8fcc87bf167422d812f09ee48ec29984a70e8a18fc362404f9f5e013a1e4c0ef0fe50f0e09c82ad0d7500260a080088783064c06a9290877f04dc0dd42f585ea3c320eac4af190907160e281d487771a6412a8057041e0094a2989728773128c70b43b782722c6a1ccc159105e04e404a8163099509fe09b827e87271d542ce8c5a871f421c08c4387a49a386a1c2d24d1c210e0e2ed88490c52191a1c0c7430fb90df62ed841e86f71ce48fa902686ef10d462e4375827242721b8c47d006e01e4904823102821a247d9910686df18c428343698b1248a21aec63d25090b5e28082d684cb00dc03c8265241102862db80a085ef107c17b8546869f08bc51542f78bae0bda1a6c8690ef50d2e22484f922324a221a2c5df0e750b5e18f82d68677) (ReplayFast.packedGroup 6 0x63c11c8f570246081c71387330a26139c04980c08473022c3cc81a5017a017c96480c2840f048c0988b52831f022c05e805f1d8a3ad468d8ebc829f022c3cc85a3034a02f40a78aeb027e2d4a0a7c08b0f32168c0d2822d1801030e7bc8f6c817b43fc045814f017a063c0618b070f3209f43b8858100be16942e340c380be3bb48bf8e8b076a16043cc80c3020e077e9a59002831f017c87f814f017a022c5838107031e1dc41d685810f32171c0ef822908be017c15b934b0471077e02f8b07020e063c3b8879921da06540b6822908be0adc57a8525200d063e1d68581200605040a2915c8187169457f40bd829e43fc05e810701860a6472340c3824a081a05ed0ff029e022c3cc85a30186017c05e87710b02186c63c40bd8b02017c7ad8eed09d2048c95d872722fe14049608e8b02820354098809328aa02f408483471b45030e04587990b46053c2c090ff00be08b406187711eb613a43b8858102462d4c289879f0262063c0a28e8a81871e642e38c7907423f5c9958b3301860a220a7d0ff01161e6402f8eb90ee20e9422f81df1d2a2c1c08383e5092a31443ca91b12422053a0efc08b21fe1e6402f8eb90ee20e942bc822908be077a1d2c7990b46069402f8eb90ee2171c63c879523623f5c9958c3f18ee0ca464f810686df48443c7871f03d5077e02f81de84732e6c1b78c50846b0f9413e8c4a83bf0adc5f2419d826227d20a7cfd705764f9c2e24103867213bc74240e19e5a026685c8f5a8117017c04c85e701163d847248ee9047603845048e2681c30c8c2f3808b0f32360c02f8f6101323ba4724823b1b0236146c392dd03fa2c1c17a822b1eae3a1c5f3825d1f4e0ce408e932b074a000498e8c09020620842ab408b8bce1e642f687710b2a0ecc2ff8b07020e0eac30f8231047208d458381070c6e017c82b825f03fa022c6fc812f09ee412c32b91f915020674628408b823603840a7808b03bd03866d68ccb199e05dc3f587ef01c204e40748a9a8c3f2c1c2f7ca09020d0ece2f785950bda179c30f81070b560ecc723461f8bda1dc43cc805f0456302430dc7952656327a2ffc5ef0b2a17b42d5c23b08e61dc403992dd1f2207f40fc825d0d5a19d48fd83a50dee16ac2ee8155235117be2f685950bce38bc11d8d570c86217c50491e3020e0bd473e45958bda179c04c85ef160e17fa2a5ce151cde16542a545ff9c1e349470a805708e6017c31b92b51cde04bc27b81ed08fe17fc01e904b028201ec1188657063e4e843ad84a91f5e05722ffce15256a39bc6e685fba696522a2f7c0990bce385477383b3020e349402b82f501c639ba2f6c5e70132017c7768e4d0bda2c1c08385ef256a3a2c27b81ed08fe00f4219802301d22b5428645ef80be39348e98dea8bdb017c6ca8d931eb6102c08382f501c63a2a2e3cc792626312a232d37d1de90bd611584fa813300b402f84650bce095402b8d5701320864219847f04520bd204cc79904aa015c232845f0bce38bc02f8f291e5a1dc46ab8dd7045218dc78682b70cc6171c2e68a310e921b142bc8bed180639f4292819f0132084a2f3c05f21fe490c9268e5a8bab4934719457da49a38da232c46500fa08a45154465805a1192205c40b1eb513ee0968d3288cb11947938dd70baa3ca471785e709d200ac08391c3045a13ec31b8e7d251649042894465805a017c232857c8bcf3c9c2ea8f290e6613a42f3457d9e6e121a27dcf271aae04749d28e7c821b04b408644ad9892318c3d18c6688cb16242be8f3088170ecc7b044079432295c12b8a368803113c870434b89f60d2a1ddc435077502b638080ac81ef11e407b432d89f21002134c4652135079613481e485d711cc4fd42e388b612b20cdc25716d1031e0cd80c680bb0cb402e4007a3ee001a143c42f0815098e17182ea807700ec13141bfa3ee0a1a0d3c407037d01be0d581a700dd17ae0db938b0379179e09385128bc7046475645c5875617122cac5790b1e3ba20d2c1a50b2a178c57b8eb4832b029c0ca8e04834b06946fe8eba8bc716042b98eb28b2b1654634857d1d79175679385731e51078e3f281e30fb917166188c23065a313a2dad24d1ca1080e59c8b0304ae2c8203ac20300ea474452c45af8e0232d21c0c38123761f7224ccd9f267e1574345429ba85e041a109cfa5021507668a48212835b1b9469c41a585360762078c58f1b9d017e0d6805f034a03c46ef85af1dba07fc24c45af835a03c40d2918b005a3c6a24cd1b31c750896014906681e31a4423d86310bca3f645b39443035a017c24c93ed0b5e089407881ff194916be24c93ed0d2211ec31885e51fb22d9ca219151044a46ac0784499835a4544a21805f27da16a48d581ff093116a62a08ee6864b287c1928a208b1b04dc93d45058e6614122a6c22b020d030639980c1075a0504670833e894b49346d542998296048414c41ada54606b2173d24d1c2506b617384a5034a06b42a642e7894a11ec3218b710c621a442f28b671fb208963188691252e117c0f582250a360b9a252c05f1ef212949268dae894b49342528f790b1a12947bc85a90916385c9ed8f7a8b5300b42c6d4431c61162e22085468ae34a8476f454da49a38fa279c3a12809111e27089d4871b048c0a5847509e6322a0aec023088d017e931815d0a9a017a1b7cb112635)) (q (ReplayFast.packedGroup 6 0x75c6f5918103423e4c14c864f2765021e05180210152021c10a8ebb0b4a37b42bd80db03fe278450b82cf25ed08568048087085e16840138215230220c414c85e50e02132415a803f013a454c95487090c422b649074215842a0bec75c421583ae29d42bd8eb283af189c4478e768147028c01080a9064a075c9ad8f4283af075c22d9103216612bc09c859d0c1e182c840911b03fe125a0ebc0271f46359c6b58f3b011e07fc2748129020e04dc0eb80bb093a45e4287811d0c8a3a0c12d8319046223a493582151086471c22140bb83fe3dec02580d50175075e0ff81d7008e0a9406a9489016a471474143259bda377c1a48de5064a42ca1a4c4bb08da13a42b793652672151c2a4862b0c520e2c3bb88691b5a20f401b8f9104660df21a1c23102820072192c45b194a32a42db85c90ba247f487b8deb05060f7c0838dbb256a36b217dc57b14e9028e05480210686021c17d85750a06028a0cac16d032a282a17dc0a900420d0c17d90b3095e0c921a1cdc7066b4d6c2f143258b6e009c04382fb2206183c19a80d517e6011c0438ddf064a12ec5858a26866b44fc19280db03fe275a192c57b1bbe374c6dd42fb9e7643746f242f1a186391a11cc4bb1c7507ae85281ea842700949aa8411088a17cc8164045807a10d4306860129924a22010c045047210d401086cf283e11140eac1d52511008611c80e9056a12dc022803d24c608e40bb8025086a02a448581f7064a260c010845b09ea0ada010c1ab09d215bc10884750042070c0e981d104be151c09485bf16f108461788e4c8357391c96e8f5a808b08e407480a904720afc21a81ab218602a411c80450df60afc21a8c5909763cec71d90a7011e13a458c8f41025218fc083813704221274474917906320cd2108c025086a1044059860d0539011621a8a63086a02a402284c90357388c6b34045847210d415f804508b6402c2e485d10152316425d82fa808b08e407480a9086a08e415f81ab008a167c56741ab886a0afc10484e9093a0844a2986210c460a742d685d1159e15bc62c81ab033e144425d8213066b04747414211893a10d415f820909d22b3c2b7819f0a22468c093811d020e316425d8d6b1d063b340498fa884133cec6718e46808b10d411c82bf004a103420884490412514c310806d053a011401c849b0192409488c877d0fc606ac0594209886a0094208840d089202a411c82bf03ee082410885f715ae06ac0cf81b5066a45948d180b52396485c1a18cf901c633421a1c5c905aa44643a987810fb90cd622584451c8e096c96e82310d123d6a15fc4cd057e4e5a192ce4f25ba3da217dcf431ad643dc15b4239a18608e47598435015216842bd8c5c85e311cc8c34239815215bc2d08376846b4ac481341d58bee03a489d40ad9f2a4b52054c0a9015a3be40ea8fb51da9075670c81d501023ddc11a8ee083ab3ddc770842f24c63bec31392290c8e16dc8058ef0815302b4054924d1cb102a605681d5015208e42ea8fe7249a121424e8e5d208216749eb42b981d2242a0eac0ad047202a47bb90091ea212140ea8438856f0a0c1178bf8853310bc2f2847b234a158a054c0ad015216d492682b681530a64054842f0a8502a605680a91ed63ddc7a692631a363dca054c0ad01520a6215bd0b91c6502a69318433056e0ae411d91fd25ba16dc0fb80a90c390ae69be8f6c856f394468d8e5a853302b47bb8f4526fa38fa146cf771dc1069e94481a726a908e6056924d20b6382211ac42f14c503d619a848a815b3d8c0568f29040e08d42ce8e491ebe3ba46c08d8503ba3d8411c80811bce3f9c8a0849d01aa137c270813901e90776313823b08ee47f496e8fa7213e44bc8fd93010ce607749668033071646a211cc59d24c63cf431e8fe7262e1274a084235840e3ca47248eb51ebe40747b0823523d6379a11ace4924c63cf4a27828c840f3d5c85c8f288353193c76640ad815a3ba472490c323a6379a056cf57035202b47b08ee9040e379c8d08e48840f10d47af86271dd239248fe847704764b742db81f70c3a175c33940ad9dd23d8c1038de7015a3e8c79e40ad9b0e360c2f2847b013a158c217883103423f643429293002a0034902877d0e1218fc30c8621015a2ff417d42079dd239247af9263086a3cf431e82071c4e1ce409384152251081e7b183d5064605dc6c08d851f2248241188233046e050400e8e87023a04dc0748b3918fa2a6a0d4cee90352392404191a1225e4b746f38f3d03ee44ca0d4c20701063ba475a8e2707523d5c0918f5f0e720cfc18183431b0e360c11781a9145e0c94049908d21aa4ffc08885d10dca1124858420786463d5c75a81231dd23d7c7b18083145627e41b5835f06a629fc52b8a470e6a0ebc34682f115022084427870514fa1ef42c38a748087010c10e41a5a04e11042c382b8831f047458b414f845e301a05ec14f017a022c3cc818f1d6a3ba41da81a5160e0f940efc08314ad069605e818f01163ad40a78ee9076a017c7b08799034a168c7ab82350b8e312c091877316a60d8c1ad834918ee309c61f805d0325053e0a780bd0116063c75a82071c4e0eb411c859303bd08e605e818f01163ad41038e2702423a1c4028eb5028639220c7c0bd0116017c826818e840f2c1c0a7418f99d23b120a7c08b0f32168c0d280bd029e) (q (ReplayFast.packedGroup 6 0x4b84544427f81d24b6a128c96d1bf2047427683d522ce1c9c3c1859b053e11f431e92850d16094428a8ccd093a09fa1bec50312da041c14d873906fa3a0c276855b0a2a128c78d80e9086a08bc559437d820e140c4b6829b04ca37e485c8e2f06ef1e0c2cd847d0c7a1a142eb84ed0e7204a428a849d09a2107420b8001087a4a1c32581410b6e2a145fb42658f06166c238920902820994432436ba1263a321add2d10e4e1f843b7909f1c762a646fc42579d16095c74143499e8248247264343a5a6392c8978f3e867f3d0c7c88e4e857b278c53884db0c2e29f205fc01f238202fa13ac1b71c8d095e8978df8808b3ddc02240e3a4f23c7a061d2a31ea102fe071801f0186017c13a801f254602fc12b417588d605d212bc05f24863dd205fc59d017d030e071801f00be095c06142759e6e1212061d2430185095e95180e2840f42e47ae40e3803e017c0718dcf1ed23d8c727823b23f6478c0a0939b1d19038e0718ed10a823b9c2ce87550207479c62d40e381c616743aa8b43020633341db41038b3a1d545a1810304ae081c79442578476167422f8755275a081c8f18e7c840f18dc2ce8755168646e42db828b07fe146c24e8d1c8207167422f8755275a017c7b08d931d162c6c089885c81c7095c150820702063c9c07191fb057a39f2081c23b067e040c13a91e31d0909d6251856f07fe14442db827505350cfe8fd82bd82824e6a12bc05f1eb63d847968d951b2613a4251856f0a22049c12b816e85431484723425785ea041a0dbd12f1e7506562328e1c82e7393474592b51ec105be7268e8b1eb6038c7b04153857a3b4209ace1502a639ba086c85d1cde3a0c8978e8a815304cc0b9401f803e008405492a31dd504267758f771dc5007e05492a3003d02b68c4803d086200940d38445015a109a075cf770ae102de09b80e901260afc7d48cab0076442488f83c8808b49b476f401f803e02a401080b7008a37341a18e94808b020c0228e951c2a50dc7378ce31dba04d427b843304ad011674a8ee7024615d42d089f50262065200fc021016e373c0548045003e37341ea8d2500ae04dc70a80810056470c73780931f524d6c76e842f291605040db810b01d6452422792050bd210a2022c021016e373c0548d2500ae0a840228ee70b3a04ec58e404585420f540868431007a3854074813720e244ec931804502de067c07181091cdd04360868e1485430a84642849d24163b4215bc445089e0a0a150ced11c2a3b9c25184e907da0ffca138645054102de01080a9016e4a8c15b43258dfe10aa15bc2b71da20c9474a833f1b9a0d0e8ac8e14867f3a5470a814b24123e3c76e43259c2a383c95a94611cdd0ade9518e0f1dce070e274856f025102de05b8083069d06e6117813313cd02de05492a30152008470a84751b9e02dc2ce8e0f256a39bc09781b91b9a020488841b99c1e385495a8e6f025e167408692631dda189c1fe82db270e482a086cce31db902de054802125460fb47078ee71c2a13a439c84750542110a010c0a9004206e405b92a31e5502de05b82b7015200840e181b9021a3cba17dca21148a2852086cdd71c5e0204086847517da167473e812f22210ade05b802103720adc71742cf89b22d2a15bc1b9004202a40e18d511aaa077479692631e3600dc90491c30282412c73e41b9816e06e2152d2631cc506e60548fb50372392c75b814b2916517c6f48f3f28ee0a920dcc0a91f6a3d9c0e18e4b03723a24153c15308ea0fb421d920900f647ec3128f3f0462454c7b241b99c960a9c6f4808103720504a4541b99bd204bc2ce81b901aa4502153ce4b2096050490491fb1e7e0a969318f6485270d142f1428785a60a4a12bc0231f7247c435b41739f7247c490a8172843f3214104c49d2415070e01080a90386082479592a11e6508260e180a92172394ca248f5883af11ec96b41c3816e075c05482092172075c01080a91e4e3c6c71780370a663c6c2368e2f006e13a46a89365267208547c892090c4a3cb4083822f046208dc1198155024e1ce4094906b043e14f418181c3083e0cfc12b82a6842b038c9b28f91241239f4312834283af02a495180a90042075c7da8f2709d238bc23a8b1903b7498c79641d7804202a47da8f271bae38bc274847516324034a258f2c821b375c71791591d41042618a812d021a042422782b50d9d05be3f18797073e06ea0adc6d10e7902b69ee80ac819702740b74021804202de95180a8810f1c9c279402180423d9c05480870196430c05480211ece021c05b8f3f1d6e3d6425d93511c95032e05b8f3f1d6e43746f440b7a0123adc7ac84e9024615d46458513093a1c9c05b803d08624d541098445084e12dc9318f6508e616846e48546816f3adc6f491591c95021e01080870151028e8978f64810f056c0438025007a10c472592631eca08ec8fd91e302823a240748ad50195021e6f48e4b08ea40348d0823122aa3d9201fc44526a9008604380a3004202a410a9009085e02040eb8027050e460423d81a110620a642f2870109920ad401f809d02de454c7ec92a922921c240ed80b6850f3d6c72684e90ade2fb4a4581291d1605049d8810683af075c8d08e46842b021c051842f004202a46f68ca9194a08546f2845b050e0ada10acca5195210bc274856f0252009c08381370102) (ReplayFast.packedGroup 6 0x2fc02f8f77210e490c721937d1e91072605f8005010e017c92692431c6e1d7c081cf791ca903be11d825b03ee01b40148fa6813317a476680ef227500266b78008810f001405f80e9010e373c0a48099210e040c6948f771dbe00f423c8431205a44ec21385f7098a4e3c2248ceb2321040e00280bf010e373c08180e90b360f5409b81bb02ca058c0a0940902923eec0e48f771c2639b423581e68207026404380bf1f7603a4011800514da040c7388f7709da3b8c23c8431205a44ec2fb858322c61042081c087017e00147dd8f771c1e1ce4968810324c60c9c7394103864e39b204cc0bf010e373c0028099070e03a42cd813707aa06ec0b28163281205240e48f771f6a3b3a04cc0870292373c05f80050132040c76b8ef31a563ddc27881391dc611e46758fe7093a48548c84103810e00149268fb51c210266043800501324df470d4099810e02fc0028fbb1c1e160c85c811f1cd5021e0748005017e040c043908701323ddc12c8f4b1cae00f489d81f725ba20c47b8425982b610c409b8fbb26fa2d046ff4203879e0f1416a415b9eee056a04cc0991eee03a42cd813707aa06ec0b281632812421c15981c9093d0266074859b026e0f540dd816502c650241598fbb03923ddc04c41e7a2564a1a043c005010e3ddc0ad924d24860a920add24d1c89021e0028103017e021c0ad41d5a49a39020adc0e90b3604dc1ea81bb02ca058ca0482b302b6072623c919082b73ddc9268e3d280638b2043c0bf01d2166c081813707aa06ec0b294090566021c00280bf0b36040c09b8f771f76026604c811d0b062d4a0a8d24d1ca5040e081822f08662fe2081c1af000902669268df6801307747a44005817e00240028dcf0132140c27882dd213902668e085a880c711e40ea902c800b002405f80050226018c6a384f1020e42740814063800a002405f825100c63d7408e836a80c709443ab859b07aa1f843c3811303922d0c031808788f203a40dd81632321018e849805f00c6095c08e827480c73d6c08e82ce800b002405f800500c6017c7b48e4f04764ebc19f406389e20dd2002c00900be190c05f80050646018c7278f691eba424c746808723823cba043c4ed08ee4f543178fa723f600040a8919b0612128c41283ff0a2a21840ad4063817e001400487570b360f543f0878700be03a409b827f037605042ae855f00c647040434063807a109c2168063260e080a043c03523f6054c72383011c7500d67ad8f4106023cb2002c009017e00147ae805f1ed2393c8978f4308f236646ce90b91e5e11740f881e6800b02fc083800923823eec074802300be021c04c8f271c5e3cb46a88e7d1aaa13b411d84771f4e47ec0008005006a00cc0a8919b08860c1c31682710fda0fe428a825903ee242a138c3a704e1026601e84790b5e03a4011805f013242e46bd8e4723f6050414a84330d9e242c8c892e5097e1e1c1e685e10c020e0212cc23b1f4e09640008329233509c60fe8258810f054c04c90b904e9002605f80871b9e00241778ee706ee041c6428271093a116c76882db07fd0dde08d852885df04742944009817e021c6e78eeb05de002477684f11b9e166c8428ed106b73f9c24e947b18b5002670a8eed08ee3bac313859b1dce0d6c1ea80e91f7604dc737800903750d6e0838eeb25a63bb20b0c59b02c203a49e9433187de4f42177d26305de3b9c41781411c2a482476e42efa4c6166c70a8edd05de0f54238803701d204dc90381ba85df3b744b68e6f1dd6041c85c83771da109467dd829a8207046c7dd8e8c810f021c7278f671b2e366c0ee8f6924c602fc0438d971c9e3d9c6cd81dd1ed211f42d88f42810f02fc12880870206041c1ea859b1c963d9407481370376087e0a091fa8207040c08d8fbb1d11040e7b281031e7e087c7ac8e4b047603a409c91fb028241cc991421f9eca392c7d3800108f208ec01180e91f763a24276919b21723cac218902d227617dc0fb841104b212741fd4103a25e392a043c251017e040c10f80871c8e39342cd92d10e4e3e3c62d91e71c5d021e05f8251010d0b3e7dd8e8a810f040c10f859b059e08ec968909f010e0972167c4791eb613c46758d93007a11e42d780650d9d087e1778e4d043e0cc408383d50b364b4439387e101d204dc0dd8a9b16a6157416742ef843e041c1ea859b05de4b44a03909e85df087c08383d50b36364c01e84790b5e03a409b81bb02c605948c8421f88f2049c39c92d31f763a2c2768515093a128c79680e9086240b496a85f72275040e1778103020e087c7238c8504e2127422d8fe71c5d087e1ea859b036e1d6413887e108b61dbc84f821f1e5906de0db8f5a82070d6c723859b09e23934968872702064214717435b86b6046c1cfcfbb04ad0d6e2cd8399225e3d6c2788349210a054a1a4cbf11fce1354268910485df0d241774331823a0cc21a4c59b21260f541ad8349028203a41df41539e5a054c78d43999e8235946b481dc85df0df47268e3b07de11bc177918686fb041c1a18f41006e11c4132c127204e0dec22091850251094612880bf24c609947238023073109964b687830b360a7c23e82651ace3cec417815910b6058c31e868b219e1262128c0bf24c6094472582651e7d09464b6837d07aa459c393825104ca3a0c276811d0ab6145424e80e9026e))))) (q (q (q (ReplayFast.packedGroup 6 0x392c74492b51ebd014e011813901d2025402c8fbb0a1a4e6c0499489057e0b040cf91df23b20bcc36281cb02ba014c567403382a2054c71881ad1e6a00cc7bb8f1d00e64b720d6c03302a2054c7bb92631e39068e09b81a2801335b40048f4683573ddc24f41a381d2008c01e81a282a3054c019815100be49340c741519f6a05420d1c0e1086617f4972941f08f2130c15a83210165063e9218e5482a73de40194063a3be0cac059403380c638bc019805f1e5a4b740fb80e102a500ce0318e2f1e4e001401987990d4a3cac9318f1b006e11c41328f1b042a3ca4a4390931cf9022e23c92e480df4b942fe80e080c7018c02f806f1c8e06ac0db807383ee0382037c2a100c6017c0028033011601bc03980e180460ae2039c433007a07dc2fe825b283e01cc25f84c50d0501be083806f0b0a128c128408b80be03842d581b1047644bc79e90930bdd01ce02f823104760fd40b7406f836a102a031d0b91f6a3d62019c00500663cbc34e86971e563cb46aa8d5103ba38ba01ac05f0d2e3d9a019c005006a05dc031869d00e63d746cd8e4f1ed244bc23b823b25ba128c1ff81fd03f216ec12e8fa723f600cc1bf881b102621ac420882b0bba493c339867709ae18bc3bc4063a1723d6480e8f5a806b1a5c1034005831e00d40318005011611e4129806f000a068c7bc833d1c2d068e002806f00c6022c77385851da2128c17783ff0b6e094428b822b1a2101be037818fa382018a037c005208e00d40318005011611e41298005006a018c04584790d9e01bc7178e470946161404583ff0b6e06b4115825080df09c411d8477006a0014031805f011611e421992e50bd2175c36784c5007a16bc3cc81b300de35ec101822b17ea2f9c983867705760e743d193ef1f3e3012037c271047600d40318005011611e497285d7007a16bc321827f10be161496e81a304560bd40fb806f031e39f213fc585094608ec23b822b0ce60ffc22085b71a22143a138c06300be3cb401a8005011600f423c85af04a6017c7ad858509460ffc2db825100be364c11584fb0cbe2e9474541ad8cbe06b45fd4251820e0944a48403580c6470401a81e700c6001404580351da23b741808ee704b3117c32d8fe683b73ddc9218e42836b08ec504403580c6470401a41b3847617ba01ac005208e0014031808b006a351c08383ab09e2166402f81b31c5e18dc14587270b3203a409c839f023609620d9c00500c6022c01a8d47020e0eac0d9823b04b906ce6a381070b32017c7968f41006e11c403b814120963a2c08d8348806b00d47bb800500c6017c0d98e3d25da390a0d9d24d006b018c002808b00be0a847dd8035036306dc0a9912f1d06047427684a30b0a14420d1ca090a9a30020a7d12f1eb5018e03181a31f1e00140d9814f1dd63bcc2c492291c35068e0d98109029f001482381b500c63e3c00281b31eb2161403181b51c9610c4012814f24c63d9411d92dd05d607dc7af913b212651bc97781a303622d4a0dac005036a06cc7bb833d1c8106d60d98f3f03b606d409d806308b6363c6c58025086a2c7420685992692388c7af41b583663cfc0ed8063000a38a411783ab17ea0d3c0da8c010af2421c7af41db83663d6400285851c9600dc2388f91225e08c47b2863d03b6469c7af414f8f3238a4399814e84cb099408341b380c606cc7c7827083cf3ddc17341b383ce06cc002879901e248a470b872f167d09c60f381b3000a1e6407892291eee384a0f3c1b300c609fc21881e7201616dc93191fd1dd9079e00281b303ce0014773872f00c600943cc948704e109fe031843504fe440c031427f83663b7413f8ee684e339bc074827084ff00142c29425290e3bb47378e1508e200dc03c823103b63eec77441db89d20bda0d9c1db00c610d413f40698276009422d840d094e402c2e48b1d22321d340d881b3062601a213fc2a500c6440c6be8d791c8e07747ad863d04fe3cec671850a854b03a4002850303ce018c3978503026e10d4012879917f231949658367016202d414e84b30ec61c5417e84ac852b161439786490882143c050918284ff00f441841e78f32041c398814e80c7018c0edd0470009018e0318ed103533ed4775406383523cac002802301d242e47ac81e7004603a485c8f591c96018c2cc827f1e7e498c0ed890a84ff44bc1f08f6483b73d940e4c1f725b906a60d48fb51c5d02fe09d9093017e11d479441a9800a06a439781c91f6a001401180e903ce39f46aa8d5103ba3cb431e81db04eb498c78d41db88e209fa0e4cfb51e4d06a60e48005035209d205fc4f7017e40da0d4c005004603a40f381a91cfa0a543248f1b0c4e076a14ac4710c9218943138f2d04ff48241b892a484eb1e6401180e904e206a479394871cf909c609b8fbb01260c64808859f23be1d8c63b425996ca2a6c1388b388393001408387310392001439883ab004603a409c81e704b239f495a811b1e522d9454d8b390b3209c699a8b5309c62d8a12cc7310351079e3cc8fbb1a6e522440891cf06a2066436141c9800a1e640a7c769029d06a62e0864c817f050418a80bf00f5056e8358303089902fe1188656810f006c04881a90539018e74482a71ebd001600280bf010e018c02f815b08f2094c9268e631a36395a031c0bf010e07240f3845d00c5079e00280870392) (ReplayFast.packedGroup 6 0x1402c80a308fa00d46bf834b0c7a18fc043821d016612ac4748f9101321e241188fde8147002409b80e9006610d48e08025000a016435280bf07aa166c0dd816302ca3b34948829d195500d60458fbb001204dc0748033238210d4012800500b2028c01a8d8f28de3a242c284ed0a22021c80b40a3800a1a5c045847d001204dc0748033086a009402c80b70696028c2e88609053a02cc2558409066d02de14a8d9c814700cc21a8025082212ac944844b000a022c23e8471006e002402c80990bfa01e4118868f0f12151204cc13701d20094817829d0e3a32ac1979290811700cc0228025086a026442180b7011603a407580a3090d03ae7bb927901de3d3a05bc0332382026402280b71dba3bac7738eed1dd2189c9b240b78066470404c8045016e039e79f83991c7502de01991c10012001404c8045086a01641f780b71c92392c72384e9042102de05f80b7225e05ba05fc6f11b2a363c64381dc8133001434b859f0066011421a8009004a03a409b82bf159e184c8e7829d0161022e075828c80130024022c0332382498c02240098066430c0048e0f013202fc01991c10116042205fcee71dda00cc8e092d31dd5026601990c300be002400286971b9e02fc078800902123ddc04c8ede817f3b9c2c28eeb01330234707408b9eee383c11a8ede801300cc004808b238201160198431004a001402c86a5008a44ec073803f0dfe17c404c938f0822111422486cf19d63e5201fc431007a40b4a0f8321007d022e931800880e711e40f840458bfa18248168445271d002601990c300660114045800900e5028e2bb901a8013430c8e084391eee028c004926d1e1d028e7bb937d1e8d00267bb82350011022e019808b05e200cc8e0808b1c96041c02292d31c99022e02280332382430c0458f3f06fa3cea045c033218601148e0810701163d641a18f6481170df40a7407380e647047bb8e41046a38f2022c08b000a1a5c01991c108723ddc8618045218647047bb80a31ea612047a340a3a1863ddc11a84891e95022e00286970066041c0458e4f2382392c86180a31c8d022e08380050d2e00cc8e090c301163d0c79f8f3b01471614046d027088204a2045c0332186041c0028697086a470401280a305363e44118808d00d6022a051c0e91f764e84a4493490b3e473c567408d9eb2056c7ae408b806a141474440739eee3882035c1272726404c1bd40459e1e12047154033808a00cc002806b0d3a373c768833d1c2101ae039800500d6498c35283d5008a00cc76b8ed90c4e10cc7688e1108d6068c2ce8759056e4b942eb85f922c21f7a039c04500663b5c707806b24c63b643138005204e022c769406b808a00cc0354045808a00cc039805f00c901ce0198005008a01cc05f808d00be349405140bf8066133a022c045017e01cc0198005021a498ca0186a4821b3ddc7da8ee2808b02fc01980451ef2385a022c0bf006611ac0229263032a4074070cf791de502fe01981a880e702fc0398033000a3ddc04582e6817f01cc01980be80e700cc03980e1000a1a746e7850305ba479c22f805f1dda4e849cc854b1dd10386019800500e61a746e78e0f09223b9a039c03300e63ed41c340bfa49a0ee47f34073800a00cc7078d231a3e385477580731dce02fc6e786a50e6219a49318edd0c9219347f386290c5616f425088451f2214dc41d8356817f00cc77580050d2e16741ad8eec80e7049c39c864908824252037c3851da10196926833a80a7119c0ba4033800a00cc0298065021a01cc037808d00a601940868033000a022c039406f800a00cc0298065021a01cc219806f0d4901ce7bb8e2d1e4635246a68d4f047601cc34e80a304ba2bcc792406f80de022e21980e1017e17f4045411ba4e64762086c033000a04340a8808d000a0434019811b02a3043403280050d3a3ddc9268508821b014c032924d1f6a51a2032c053006600140328d511aaa38bc7968073021a0234019800500ca35446aa8e2f00a63cb4039810d02374ebc05f410d9c5e3cb411d8f911e3501ce0ee92f280cb0014019805300ca01cc9d780bf011b0bb430480e080e70014019805300ca1a7422f807319a2393472780a31fce041c24e848f274204e415f847f1c9237e41b782390ee2046c5a74073800a00cc02980650d3a01cc0838d47014636546c385ab1b3901ce019805300ca096423f808d03da046c27b825680cb0014352807300ca10cc037c2b700dd0196219803d000a1a942ce8059021a11e42789039084e33ac032410d800a02fe219803d004603a409c8ad501c2108c2fe82b5283d01ce03984028147351c23f8006811b11fc0f684f7021a05cc8978f3c80e7170479f80a31c95014e002805300e63ddc93186971c5a0cf4792407380660014029827500be4bcc7178d551aa218f43348f91006e11c49048231046e08cc0a086971e5e01cc05f8e7d254a05342cc9107096e107c04688491082206c1d882de811b193432387270e521cb42208629279a176c24e883b108a02341f8407380be041c835873107560c0c326833304bd014e0298033000a3f9c24e802301d204e4059801525fd014e93180531eee017c7da81d480a7498c019805f00a640047da8e4b1d123cfc1a2935d1ebd014e0028033020e017c02980730b3211f42788fb51c96443479f40739f6a)) (q (ReplayFast.packedGroup 6 0x1c6113830f2199002621a840d001201c2002c00f21860012017c0350a75001601781ab005e15a408c800f000a3ddc68d8e4308d63ddc00783691eaa518c8bd943281770e841e583d9078100be017800f086200f4002807d20e1021e01e843122e5016631185b722323fbc3c587270ace1f7413c405388621c0c109849d09c9010e0ad8044805f12142348f7900a5003e021802f001e06a2021c043001e3ddc2428cd300b23de46f0845b08c60b92021c04300b2007c021845b090a118c17280588087121423580430915016600780e6809b11ec2b185e501c220c2021c00f0b0636ba00fc563099206ca007c01f00860134043845b1eee0164278802f001e02ec7bb8643249a06bc1418508810f0134043401f805e003c05d804d04aa190c245858f003e06047bb80c280b3416c2f1404d805e010c02c9243085e01344188299001a0fa42064059805e003c12a80810086490c2178479084a04344188563001a12fc1f48a6304de103c02c9118821b49346728f7902ea3952026c4850916119c2c190091ed9010e017800f008649347bd80db1c01010e921802f001e02ec12a808103fe190c12a90570742013471b80431c6601a487f8e38808733047bc904707d238c471c848f0d2e010a026c46b0056452c0269228817f1cdc42240bb9eee02ec921924d017d02ee08680bb249a36ca0cbc5e5013a1a5c032801e821b2dc405d810d20a64ebc0178ddb005e4d4c6e290ff1bba1a740cf410d817651cc0178da926fa376205dd24d005e003c05d805f1c6a089441840bba8d21214a398469005e38da05bc69d021900be926802e80cb11f40da402f805e01947da8db280cb49347da924300ca02ec9ef80b681773ed401780651ef2394c7f3849d027202ea0b1c0150052481c821411b828647ea017c05f005e039e921924d1b6900be017924300be190c92680e7016e4d4c72d875f209a398a073d24d1fce1274921845f00be4a8c2478e5a805f490c02f90b9005e3952027c63708be13c409c848f0eb63ffc2548749009d038e1ff8d150a290386014811a80cb06b40b180e1035a01946e7800f01c63ed48268e9681c3003c07181ad010203842cc8fb51c364aac09c910f228101960d6816301c206dc0328159105e0344278847d0f063f8c815821c80cb03840db81ad00ca3ddc0ac882f01a21e0c2cb869701ce425c3ac816b07221f82073c69709e2165c23e90390f0605644178057032e1d440ea80e71c25065e29887db0fc21c240cb4065835a01940b1c1b10909019600791e700c9010e0ac84f10b3a11f481c882f10b6058c293804282c7124c4b6878308fa459c3ed83db0dbe417c24c4065835a058c34b806482c706b4070808100ae058c0db41d588fa12fc2f290f282c720bc0b1859d053e1e0c42d847d091e04e4225868b22924efa0dbc1ad00c9038e0d6805f036e038c24241b7836e03840d6800f275e04643af904d1b9d06de0708259001d06d63c186970d0906c623584671c31038e23484671df5038600790b9035a038402f80e281c306b40078fb501c106b6016800f835a003c1c241ad801e015c7bb81ad0362493470981b388b620c42b1842f001a1c0420690b5053106c60078064835b003c7bc924d1c2d038e9218ef4801f038c00781a8833f327409c8b1b033e37720d4d24d1b51038e00780e31eee1292071c057001e3de480480e2831f172c0a790f7056a090a071c0cb248637ba007c1a91eee003c0d680e71c59003e7bc800f0352063c7bb8057035a38b421b846b1eee038c34c859904964ed479241ada7da003a0d4c00f1ef2068c0d48119035a116c2c8848308c60b9413441ad9eee47ac71e41a99ef2003c0d181ab00ae49347bb8699208e4a8c72284551c7d068e02b80ca82a71a840a9400f801e490c2be419fa75e02f20cac69f0b3a2c6c1ee9408831f4934718416f88b608b43b0813b07c5014e82d8ec0801f3de4029800f02de076c8f5838e801f014c7bc924d031e015c9218ce7001d05d623c842f084a003e217845b08f20b8c0f8840d17d6003c196911882e71dfc3f0416f9eee490c7a44165a06e49a412392e882c310bc40c415b8e020c92096cd9122461872029c0530909046e25b807980f2151c1188cc881d7508411390cd003600440e381cb062e0c3c09b80ea81e304b41e88227062a03c41b686e7023505469d2815124d5046e3b186410235054e31b86d682a3113c212414f804e4d7c8119217017104363a7865e821312ac69a40f1825a445a077c5cf26bd032e077847b085e109406540eba29203aa077c69908fa10bc2b185e5084a131425f809d0d0a3f643c48f7d22321872065c699085e0fcc06540eb91d202ca073d1eb0231032639c8cc520263fba05fce4300be390205bce0b00be3832055c4e92889026638480c8811708a477b40698f321a5c00f404588f2525c36740358066430c0024009815601a2002c035000a01140f34005806a022c0228033086a47040048025000a3b747758ee71c2a0fbc17780990e5e373c34b81611dda39bc051c4ed03d1026632686490b6e11048378410806b00d402280879ef206aa01ac045006a3cec01991c1008a3cfc21a800501ce1a5c14a8f42806b00cc8e0808b000a3eec01a8e4b1c8e37e427693391c9a521c34b8e4e806b002409b80e9006647040458435004a) (q (ReplayFast.packedGroup 6 0x4dc1e8825500ae11dca12900d00ee08c411e814103ea07a4276833f02f907d619182551182244c08e83bd06b60d9c12188272876098c66b417d89da0ce41be824282c346d41a18161026e089c9d284591181028e8da825500ae041c051810b88ee00ac03b814102fa04ac049810b23b24b4c19e837e82fb00ac0be833d03d60cfa0bec477005601dc0a0817d04ba470c28282f306fa0bc20bec12708ee00ac03b8141201a189c9c68739284a07ac8d9864b04860d9c819837d1a02055412840a3824e009c17b842f0c4e1ce432585b7082212749ac8515057e10fc7dd80a2817f095402b80bf026e05f40fa863305ea089c9d2823509da047446081e882fb05c48c583ef02c207340be833d274a09720bec22702fa4d6c7dd8307274907361f7847709da14dc221866b201905f623b800b284a40347d0817d048505861a182f7274a028e0518238817f11dc0838127017e0c4c19581712316081c17a802b201a01dc3138739284a07ac8d9864b206608d46808fbb02aa084205fc10702e2012c8c58160809700dc1f7939d024e11dc806857f0836012c93e8049047a08fc15484b9097a13642ec82010a22145c3f684eb017d05861f7847705ee189c1988e7704723eec15f40fb814e065419d825500ae11dc0b0863302e20b8c0f3802b274a089c806824b0462470c16d800b03fa10bc0398109089609141108409062e0d12005c02b08ee01dc31383ef1f424ce432380fb039a002a0b0c10702e2079c0b0918b05c50586015833b04aa015c23b942b00ee0b740a083dd0d460da40fe837d05b64ad40b0824a86ff32041a2437d8212166c0398a850efe0dde88c834480e710bc013840d081e01cca32436985ba00ac197832d226a0dfc2cd82da848b089c0138137081a10442259119062e08841118245048e006c9db4345885e009ca0d88e90821086603e820f0d3e51f486f41eb8e72156c02440e389da038a0cac02d056504d609a82e6814f0d140ca837704f20df489782ef0bc64ebc16091fb0282412c0534195868a04e40ca8035010207ac8d0813908ee086413f8bed0bf6089210cc599222107ae01a81b705760d3c0da834306ae08ec7c881dd040e0bdc9d78b1b057e16ac0ed4195868a095402b81eb005a065410c92f2832b04e434f8195070e02f41534219827211dc8a080d522960504825826906d24c8c1e883dd020e50ac15341eb827207ac34f8195005a0a7415d82a7078602f20f5c1390cd20e0410c8023041e03a403e843326fe025401684b1053a0f0c007847f0a3214740f5438788be04e49cc849d1fce0a74027c2291a8e3eec0274345a16616dc8299009068a47f41774345a16616dc22d84af091e51848fe82f304ba0d1417a438583e2338c167438185ee3ed415d437f88ee40347d0857f228212f426c8d0118950df68fe85c11a0e340c0ee437b886a0dde01682a486eb052c1284371828608d21b7c4f701510db618d8d36826b46840f34005800a04d219cc0050671023e002808e86d700147634369800a4a921b3c00519ed0d6e0028cf286af0014651434f800a32921a4c0051ec90d0e0028ca8867f001467c433d800a363a19dc0051afd041e0028106866f00146c24333800a3602197c0051af90cb60028d78865700146b44329800a359a193c0051d710c960028d98864300146674313800a3592187c0051b390c260028d94860f00146c34305800a343a17ec00519a10bde0028de885eb001479f42f3800a3d7a178c0051ecd0bbe0028eb685db001477542eb800a3bb2173c0051dcd0b960028d2485c700147ac42df800a35ea16ec0051eb90b6e0028f56859f00147b142c1800a3ad215fc0051bcd0aee0028dd6857300146a842b7800a355215ac0051e350ace0028f26855b001479442a7800a3cba152c0051d410a860028e2e853b00146ab429b800a3cb214ac0051ec10a360028dea851700147ad4283800a3da213fc0051dd109e60028e9484eb001475d4271800a3aca134c0051cf909960028df884bb00147444259800a3a2a12bc00519e909460028e86849700147424243800a3a3211cc0051b7508d60028e82844b00147374215800a3d02108c0051e79081e0028dde83fb001479d41f9800a3b720fac0051ad507c60028f4283cf00146f241db800a37b20eac0051b8d06de0028dcc836b001465341b1800a39320d7c0051c0906b60028e488357001472341a9800a33320cfc005199506060028e3a82eb00146d6410d800a392a081c0051c9d00be0028e14801f04e40c04005a49a490c086805f0206416c017800f04aa00d4921810d00be00147548175208e3b22017c02f021a490c926805f005a38720c0c2ad1f7905ee06a80e082eb043402f92a30ebe3b12073c1c701cd04661e5824705110436007810d1eee05d4720811924c64de472f417588d631ac08cc00f0232095401a810d02f504660868387005a001408692f0813f11e4214809f084d04367da802e80674be45ac852c805f416c9268033005e00147004033a49a00cc08c40f5a262445486f4033800a38b49bd8005001e00cc66185770b0638cc1e18e3081cf17a412281f4805f0014007912500650016007800524c600ba061c30510d100be061802f001d03860a193d88187030c00792630009030e00280c3001e0eec07a40c39eee003c92690c31c79) (ReplayFast.packedGroup 6 0x28c0a880830476021c01e912f06e247ea04cc5a102da282c045c14306e900f621a8503004e00f40d380ad2266462485e8ad502b61114224844b01ca403c9ee8411068a029418e878b0e4a022c08387470b4e45dc51a408b8646049411789e6810f00040a880830076028c21a85870a06021c083926b09fa2982043c23b0cd20c8ca3b83a925a608bc179833d1b16286c510816903ca2002021c435004e00f405690bd008501ee09185870296141c645405980b200ec00081b7238201ba02cc001007601640db806f21860b9a02cc001029200ec0a881b700de0b9417680830c4e505c1128435015609fc1a5926b15a1010606d858728f10046113831524d604c422b82b104460044020405382ca0832020c227012649aca1f831902620c5422b84ff048e170c9a3822305a6489201dd1eb0009006e18f83768007164c2c382dc800300148f5809f000a00040f381230b0e000c17b822923161a7c01d82ba8007001423b82ab0472189c055801b057d000612a8057013e001423b820f0002000c01181950246161c1558053007a10cc0ad804112162b5406a80e5031a064c16a814b0742091c02c825d008a0bca02cc2290d3e0a22029c2ab04aa015c0298093005a0a7497982b50d3e053401b81071e2e0ab40b484fd0182095402b829d25e60ad4153863704521a7c7c89209016e03ec1188141011647243b580e3063e072c26086c480a700b4134403b894607cc1ff40038002001431380030e46505c055826900360ab2001c09f0329000604f820f04aa015c00284770cd2462c000833d05c6048c2c382ab04ba000c89d804501aa46541794003a3160aac12e809302460cf40128435041e095402b82f5006e3e449048f1704620504179912120860d2c0b483151002041c06082f10d4602ec01d828900a2086c04d4001886a027c107825500ae189c04c803d02b6010489d8ad501ca0b5400090c1010d0006107913b01aa10d401e815b22660014313825500ae027c23b8045021211e41a586cf096e00040918587284a505c0c6819300a6090c0a083a10d460162000c147065a0cbc12581150286000c8ff80e100f6062c0008593033603f40e981d10b7e211a04cc0050c4e009421a918b041e095402b81510cd205dc04980990b4205f40918587284a02ac167830704221a8c05d920926720504273945502220c7c8d890888133009421a800502a219a427e816924d6041c1b5942b0132161c0644099812610d4107825500ae0cec0fe82dd1002482435181411f7200ec07280ed00a2456c04d403b804a10d401d8099252105de002862702ee092c11a94251f22090c118826b204e041a0bec1fd28be0b6a0bbd201282e07f2046c08d020d006e27e926b0035027e01681770576083c14e825500ae00140be82b5007a10cc020802315aa242c06a80e505aa027c1b68268813f0a7412a8057022a050c42e818d055a164c04f82a682fb4804904934b04d105de80480052186081c9009209269608e20b0c2f5240209720a6c1310299055601a82ba82a305dc002407988ea01e20a6c22b1a65003e03e800e826b017c034411982fe215a087c46d1e25039e163828680830104073402184aa0082085c457080103ee0e391e4816f173405b40f7859603da071d23d07ed030609280c0814f0dfc935403f8ba612cc9af4005800a00fc13c8083234244bc0ea85e300460724977403f800a00fc016918b054900fe00280a704e211dc1778627007e075403f9425201a09d411886a301c6362408340e3824e1ce48d9864b1be240ca01fc2ef0c4e0dec07185e3284a09d401f8723054900fe3518023041e242c072803d15aa3434182803f0bd20b5408c8227020e049c39c864b0b6e1044043849d008a043c28a40e388ee00dc99c8f9100ee139c27682310282159416c801ba5a6041a002c0a7003600d400280e32342079c85c82ba81c70b9c85c806e817f0bb47da806e80970cb419782e703ba0b8a002c035026a001400591a105ca51cc0df81f90096041a005c1b728e644bc1034005806a02fc00591a1006a02fc015847700ae0b94176810b020e04dca1280771b9e05041be827f25fa0012005c035017e468401a80bf05da07e4005935b044a3eec13f40bf836e028e0da835703ba0bda00dc47704aa015c07d80a3017e053434f912502a20f4411680e3005600b414e9481274a09a48e182ad201a08c48e482890036071c0ec8f7c81c7449415d84a3224a0d0c116869f274a08e422c80e282a31a7c23b8107024e0544015802d201a01dc14e8231028208a48e4808b0022071c0aa831b2292342a0aac30304d23e248af866d1811054615d84a307fe3c6411485b7057e197c7dd8727052208e20a6c477224a0e04015802d05724bcc15b829d02a2041c1e88137274a09a4a12900d029a01da0a8c627056e0ae40158477024e403403b8739284a07ac8d9864b04d240cc6808fbb02aa0ab205fc0bf02a2041c082802d053a0ad415d81cd274a09a20a8c151005a0ad402582ba82a300b414e8229043102fe23b802d25e60ad4313833126ca09a47dd82ac814703ec05f947302a2028a0a6c4ed023a05340f488c110de231c13b8d01117905460b0842f02a1058612a805702c200ac23b817d067a097421784ed023a470c03b82f3028204241be824509ba0bc20bec2270056)))) (q (q (ReplayFast.packedGroup 6 0x284502405184ba011417b4033800a019c12a808500e6002c019809f0b260ed4278847d00a202845058a03141a087428e8719140e28143088267088e283a050c14300eb47ac11c4051800a019c12a808500e6002c019809f0b260ed4278847d1fe608747ed8a5514ae148c2aa855900ea18448c0403389e211f41668255010a00043cc859702b220bc3c184c5097e05ac161839b07220e5c01980a50d1d002e039800504aa019c0428051086e002c800831080170fac005405182660ac4039800504aa019c0428051013e0ed480083e52145027e8f581da80a313c423e8597207240c40284073800a095403380850a0601cc04d857b0b2604d41674073800a095403380850266412c4a38097019e03440eb843700e6277c52f84d51fcd019e033845b05c23e3c257850306de001412a80830141019e93180ab02c2001404f9263015602b412a8083016e02e41da80230176097c0fb8067002a3f9c201849d039e02cc089813d286a041a05dc26924020ad2058c0b9076a14e412a8083000205040b580b106f20e6c1c883970f1a035c06e8a33147e297411982970e261bd4409834c815b056441780d1015902de04f80ab24c6001406a80e5015a02dc05885930173090c90081f0816f050c7da8268816302c41da8190816348240f840ad84aa165c062882f225a05ac1cd839720d502ae931809f000a095404180230266024c15880b70162164c05580b3093a031405c40ab8266024c05580ac816f412c0a0920905e902c669b904b012604cc0118255016e02cc058849d018a473c0cc8351017201d41688a7681733f9c15340b7a096059c09984f123e234dc049825501da02ac1f380b70a7e1abc37d86fd061e01d41aa8a22816f412c05683b514aa295c2aa80c70c22294c03a8a590a3e134c52840ad9f6a0a9a055c0ed0046165c062912d0a6202e43a882ae814b10845208a67014a293a019c4f108fa112c31d8032814b0ea434640a382d60e6c1c88406813f498c00282550106140c04f80a18116026c2bd92090421027e011904b1a6e251c5888f05072e039494080e70c2a0af204dc16d011600140008a0b0b4a1e6401080878f32022c0b68a0b0fa61f343ec87c1141e28445018a130d920ea41d18c5680f715ec2c382da80e70ab467182b480a311f40284071889618ec31c88e9082501b631d815680a309bc27b8b590a5d011606d80e0807718e482f84b70919001601d8004807b498c0fe403b87fa00b405f401b8002006c12c40398a0609b200dc0010b0e480410a817b2275005e12c92010429001600280570002005c1a482ed25e6498c17a90c305c6480412e8093006e11c434c833d1e2e01dc1798141069651547c88107046203041ae82f0802f001402b8001002e0bac172806f24c6430c21a81f905ce48042388037044a3c5c03b803904fe0504707834b28a9005e00280570002006c01e803b041e10d4861802301aa242c03680450d32005c31e9421020e00e40be91a703f9011601480010516085423892011e2e096414a8163007204c4083403d8536498c15a9201006e09a4904920302820ab482582f8807700f4028803a80230044083403b807a03b407280570076430c10784350d32514c931824f05aa01c4083803902fa1e3407f403d804610d4107806d002e015c01d9263218650840838121007205f40c4800321520b7201cc1210b0e00e201dc43521860004184828b0b0e048c0c680e10282052c12c8295069651540838039a9420284662401b80460a8c00d829b056a1a6401b920104d2480c90482ad028213f4825912128aa11840c1401b80460a8c10784351f363e74014803900361a6412694532989006e184821510024804901825902d20a52002c07f00ae000400282eb036e0b9403780db21ba07e40d985e5013a0b9c8ac85870246010413f80e1031a0194112814127c609f2002c001000a0a6c15d90dd27da0ad2002c001000a440c859845b2012181c2e485d10016006c67182c921ba0afa005d1eb040d001600080050516079c9f690dd03f900160008587000a002c23880372402006c8f582f704724e8c04981071e2e04a415f84e7031203040ed401ba1ba0a32005c001042a081c12486990056036c02083a119ae0a3a002c1230b0e00040658309051a036c8ac829500e60424070818d089209640a0809300360442000c005007a002c08d803b000205440418239004600ec11c823b04b644bc0fb92ef046900f601e80010cd20114005823b00f50116098863704560c541fa818502bd002e01e800b0002021c022809b013e008c1fe8093026232ac0988093029208ac800831524d60fd40af8d2903de0f1c031409b808a00f4000809b013f0b9c1129437240209fc9d781f8813701140008e0f0242021c0a8847701060b9c27b904b0266050403b802902ba449c4f34087800200ec0db4059a0f2034c058403d807a021c08d805904ba087c825408780b2002c85c82e280b34074005404ba8fe1682022d0b9001500f6000800b1f6a0bb2005c03d00b200040a8808300160114159823b009601ee862810680974004115813d295a09a2022c059007a002c14e80f900760aec23b807b055a44bc15582b5008a09a2005c00100764704005403d80b200f497982b9056e077201ec0010076028c01e90c3009500f62c380010076) (ReplayFast.packedGroup 6 0x79a005c00304aa015c002845b03661a641dd8019220642cc2578027027216dc30585f50016450406a8851012a167408585350e4e192c21e900d046205fc88e86868033081c67182be800b001401580190036419c037401b803200140158fb520ce0bb200cc02d0c7a1a649f682b519c64c5c23e82ac800b000c002803502aa3ed417b4005800609541c0807d00ae00b414e8249041e1a6407a40038002000c0028326802f4c5c5f8845700750016001801703aa00ac002906704f10016001801908fa001468680cb0d3216c42f140178032000c00b8271000a017c17783051a1a006c04192630bc618f47c88231006e1594a4382c504e900de31f834b086a0b5c0b4926b11d214fc40092d500aa326200dc01908fa000c00b8005060a3434931834b0bc611c401b9209028206249b485a711710066001801704e2017c17782c10ade11d4274801b03aa00ac09491c3020e1594098900d046218f418a948b0282006200bc00300020c9c00b845b05c200f400b804b0006343400182c103660cd2025c00303a900f600b845b000600f417082c0807b000c01e8565002e3e3c149403d802e116c10b801b80060b049318ce30bc5005e001800580be0a947da82ee8007000c00b8005007a000412c828b00b20a32001c04b20a6000a00bc0170096000c002803d08ba000412c828b00a2006c900821508624e3c23c85f725c9005e0258005007a00047c7801680b3036c2c38e9880970014001803d0096000412c829b022a480410a90ef275e0a2a025c005007a000412c9437052900f601e8005009500f600191c10079014600082950516338c6458215093a51d201ec005007a012e00091eb051900f601e800500020a6c022d0b9051500f600280030002117c01e846308a2412c0a084f7053601dc01b821526e6479c054403d89ee07b4001400580be000e0018001000a0a2c01e8349034a041a010c4f7012647c402c40058002000c0028045020e008412a8083024206e412c8b73028608bc500404580420e840008003000a0954041813d200209640a18115040a279c0c3839101a60d841a389e913d627f44f6818b046e0172010c021020e00040018349008a069414540458002000c0028021020e0ea412a8083024227bc09982590286045c52884af1fce0a6a010c003000a0954000803d00421a9414183b503bd00f60008003051600f412c80010006161c00282550106480407090b9008a085406a829b23120a3201ec00100060a2c0008003071a51fc14a4021804200f400180012002096405783090692480410a8179225a082414d4021a002140c3cc80010006001412a8295004215ec0418086807b4004281800504aa15b42cb8083013500e61f28b73105d002e2638bf30129000e0028003020e0ea401c800b00ce01cc0018039020e002c0d28066800700e400580670b0e00f402880050016000c01c80670b0e0954042803d0132009c0258063240201d2025c58704aa01d49e3804503b60d3c1a18196807b0014005803900ce161c12a81230262021402589f48073002c01c803d1a82041c0028255010604fc04589e50286092c0d2825c807b00e4001800b000a0954041803d0b0e01ec12e80e1240203548c482f480f7001401c800b04aa020c001803d0b0e026423e802724c618f40319201278e090c3c18f9104624fec34740638b0e0c8c0008235278e03840a184ed03e2035494384b50f06022424e8ced06821a3451840398006001412a808300c6041c1d4807b0b0e0494048838d05e6064c27e80d5231200e417a4091820e0ea412a80830e7208bc5108a29080a28ba03dc00500c6041c1d482550106000c00582df0676498c21a817d045e05a451082ff0a7d018e002800b04aa020c09880630b0e49ac27e85a120d9018e931926b09fa05f2001c00b0006018c033858721720aec022826880c7000c0058063020e00141d4806700820bdc15d87392871018e098800504aa000c042800b08c2019c2c3812300c627d2039c04105ed019e8f581e680c7085c2d04003800a095404180670016000c931803d0b0e02840a18a0b0b4e01ec03980030d2e4f140338063001604fc931809108c211f404f409185be03e41808328807b00f4900824a80f7050c50587d91419000e0338063001604fc2308073000a09547f9926300f6000c7f9847d00461e0c34b809107220d8c0b587db2502039c10e860318d9024634b829f0f061f8c05282cb07360242052c47d02d60b1c04fc09f0439028e4ee8a5309aa2942031d26300ce002c03180a30246045412540a393ca050c12580a1846a0c04134409f8d2e115c27c80650bbe09ec3a9870703c5018e002800b00ce498c230807304aa3fcc045807b00c6000e00180b91fb643a2031c47d0f061a5c03182cb07364f94048c0a30c021a1a031c02302d6024407280630439022e12a81071a822dcc1d489ee80f711f42a7821c80e7019c005800504aa022c0b685a100f6020c505406780ce002c17c406780161684049800504aa020c033800324c60e141da8a5507ca1c640988cab143a09cc1f34067800a095409a400b8a06019c005845b00660b840028255010a026c2bd91eb057d00ce22d8027095e04cc0498b0b290a44da005c00504aa019c0428073001600cc21b80ad013e0ed42c98a4f0e3210dc12a80850162)) (q (ReplayFast.packedGroup 6 0x4b4c086400b802e002c8e081af02ea4374a398180802b06ac00b81af0b0e002c00281b104ca005400e8029021a189c0d584ed004e10d491a849d081a4b5499c84450b6e50943258181205a1b3c0818727042617c41e987e50b66154c2d0402980160bf400e81a90c66001200ec01704ca06ac27681af0b0e041c00e812902190076002800b002e06ac0d7858708ba378c282872702a6040a00ac1ab09da06bc091858700fe05d406d80410a260e8439390dd217606343b68181035a050424e801d005204343978103021211e401381a905fa005421786a3081a1044224844b22321dfc39287dd0ad60d4c5f789d8805311e40d482fd00b500760d5810701de047c0864017802e3eec0d681ab09d215bc00282fd003a043409493a5020d00760d580171f7606b409580930016001417e93a5020e053c24e83d6802f002c00281b10356099427681a905fa462c08692d3020e0f4409b8015093a48d42b6856f0b0a06b408193390d460604014842f0065005601392d3020e189c08e84ed2672060421784110b6e192c105872723360c0c1138372801706ac85c82a0800b00bc0d581b1000a060485c82a10016020c0d78017002a05d48e0810d0c4e409c083947f26ca06b200bc1b1035600140c0826509da005c99c810c802f06ac0178005030242e4150800b035e4f7c8e08174801700bc01a8fa302e9001601781ab21720a840138005010606bc0058265002a010c0ba40158126048c2c380db00820ea4083818d02620504229400b89da002c0ba8431034e11149ee84cb25a9002e2c380db0eda127421784110b6e011a002c1ab21720a840d482fd036200d4040800504ca024c7dd812b035a15bc27491d928e6043409480a7020d001608e9473085e04349698107026e27c2001c227219900060028001002a0a34015801d001600140008017007e009c22e8015051a00ac0578309000600dc145803d020e049c2e78ca10d3e42c410a849d095611c420c91db2282486c26c8db0807b0004002800b061202bc3198016806f00fc84384af216604e40b7818e802f00140008015051a00ac00b801da0ce0baa00bc001000a00b414d401580020014005800323820a6c022803501d201f418483c302722c24141800d8d3e02f2005c00d00160004002828d23a60baa005c001000a0034146802b0692002c00180150516005c08381eb04b23eec0e18294802f000400280af0612000c1e88137002e007414a8fbb04b20474a4382830b361a8c0148033042a11c49378b3d09b24502019c6a3004e042423c9119081e104422484b311d233ac09685e101ee3df2014c74702e5005e001813707a20004002801d052a3eec12c9141290e0354141859b037605049048016803b0004002802b0612000c8e193a504b1005e2178214802b0004002828d000600cc843825917da0a52006c003006a05c4005c001000a0d247da829a800b017c00580050006003401482e3002e00d404082f700563eec12e84ed023a005417a847108324a9ca478048802b04742768d8b067a11f421788310bca02740d0806505e2161428285130a22041c393849d026e00548a2878d1fb2181462a4017801a362c19e800b08fa001434c80cb009a0bd2006c00b000a000c00b803501024b8c00e802b001a00dc01e906708fa015c17281f900b21a5c026403d8056419c173400d800a002c00b8003006a0204971801d005611f421788310bca3e4c0d084251f7600f4028800d290e07ac192804b020d0036418800d085e06847c98257009601ac0834059844a521c6e74055823a1cbc35c405185ce0b7c16e804b2156041a025c64f002900f631e8064803b000c01a81e7003a081c7dd82391f22521c11886bd03b500761a78343085e158c41885e5013a0684262800d00ca076c39785851f7601ac11c8459020e080c00e4015801a00542c69204803b04dc23e89ef13ea27f42a985550d1e27fc6b985eb0f460e5418640178016001400e8037007a00ac12a81a30006015c34c847d00a201b4025801709da0cfa028c2350092521c2ad828103e100f601e82550346015c34c847d067607f4026c06d002f009c00b93170ba201c2025c47107de110c3129316807b421c001401d80060eec971801c806f3eec001401d83ce3eec11c8189003900a600292e300150076a4381da8017007400582f30052002c17984751b160cf4002809d003e0b8c274856f009900a69ad82f4803b002c17b8003000a00661dd80348017002c0148019006e0004108827f066e0ccc2389141201a037c06c82370466205429b883f0705006600c80050052522c0a0935b17da11d48068231000608d431e801d020e518404781fd007713a40944019801600a40018035003100de0018035057d00a6005800508f6007c21785630532109426491450b6e00a416d9183032e0b3a014c299228a16dc2b184c908f610bc212809d106200a425b85e5003e000c01a8475006e403411881190d1e1a5c3b786472022162a01bc1e709d215bc03c400b8016000c12a8057000a000406583bb006e0cdc1998211057e11c4806914101be03648a5853707120784120403784aa015c06584e90ade00dc01591c30252041c9d1935b046900de00183bb04aa015c065801880374fdc083401999c6081a005c00304aa015c002800b05b6032c1dd81fd26b6) (q (ReplayFast.packedGroup 6 0x400687710af2151c66f8007004a041c7f383ab09a61ec2018c0030016004422f802b003e008400c84f7025e0c2c030909d0a6a041c2b6800d0e4e0eac3d74011802200fc00f80210022000c75f800a8057000c005802b001200cc083803100a6008a018c033020e03cc01840338056002400f8021005e006c00c84730066008c0b684ef028a21cc8c3801104522802019c0030016006c090802f0052251c099809701b6274a015c01b003200a4015907d020d00ae01580110006002c1748031805e006c00c80030016008c0b68145022a04f44f2402b803e00848fe85b70006002c80e90b30049007e02f80110032000c0058fb5004a007c009935b0051000e0018033001a00ac01a801b005218f403285e50079000e019800d005600c401a801b0246000c09a4035806a00ac02f801d006601a40064035806200ac00a8001005a03ac01240318056041c018803b0226017c00887390066003401a8043003500c60838033001a0014015805f00520024034801d006202141d481ff045e0bea01dc1070076006c092802b00be004439c8033001a0104021d36d03120062020c1070076006c09280050056017c0088739006600340048085075227f44f787cf13f100ee08380358056007400c805f03860042019c0330076008a019c035003600743cc85030b3e024c00c857309d20014015805f00221cbc094810706323ea43c98041010228a453c8a7b00664b2c86d4041806a006c00e801909d215cc015805f002204a408387990a0603c201ac02b00be4f1c0084017806a00ac005801d003600b40128017201200f686e8012806b005c004801d27be006a018c01b003b00140188081006a3eec01184ed0a06007402f8011031201540064031806a140c00e8031001206240068585007a3eec011403d8a06007401e810707a21a649fb403d89da140c00e805f02520042018c0350a06007402f8011006215b42cd800d0e5e3eec6f18022806300d4281801d00be0044018800d0e5e161401e802321263f4a01ec00d00771614281801d00be520c008403184aa00d4281801d00be00440028017002a00043cc896d0f06008c01d8107217200940f58031032e004a01dc7990a0600741ea83230cd204dc0de811d028227fc34690ca806b002c0028017007a11e400980310076004401a9067001100f6129803c807f3ed4012403d802200ee7da9087004900d600a8001009d00ce36d8762805f001403f402b8a060072014c005002d009e25791e70049001e09d876114e6001a000c00105f9009600082a0804700041324021800206c200dc001035d006600081ac802b00040d4401380020602008c0010219003600081028013000401740058002002401a802f035e020c00681ab000a161c091866900be04349e3810300220054132876d1bc6127439580190a721e0c00d801313ce27fc3ba8869109e00841d789f70fa627e2010c19313de03541ac80b4802700040048035010606bc00681ab0b0e048c002866900be04349e38011002a09946f1872b003214e40818783003642e415080250eda1274009819301aa13848c4802106be0d0406680a2804328843eb8a2c8027000400681ab001200d40d7800500be04349e381030106005400c87830a72161c1328de30e561db43348321033e0084518877510ce20241fc80130b720712010c001001a06ac004802f006a06bc002805f021a4f1c0818083002a00643c185390b0e09946f18011064619a41a983650042004c51c868d147900861d18807103a3fc495b8fc31499006e4fa8a2914f60d941af8775147629544338809002500660008265035e06ac2c381ad0b4205b40a28a0a802b00040d781ab0b0e001402f80110246020ca3f85a10339004600081ab011a0432006c001001200d404181af005e003408383a9024200441328023026627bc01089e6802300040048035035e00340838121005e0ea404180f321860a848cc81ad09e20044086901d036200e423e89ef1fce087408b852b0282296c4178731020500460008107005e06bc0909199035a0ea41298fe70ebe127408183e50b264af452a80d50aa2028a006c001001200d40d7900104ca0454041813d002204347da82a108b63e3c85981810b6e2f5400681ac802308ac4f340098002002408691c1001f000401682a0801300040048018801b00048fe82e103610026000800d0012440c0d54009800200340048123001e041c39c92bf035a00440d8818902060a1486c849d0882500496a40118002140c3348004801f000428180050002002409193a30006099466a8102800700049d180030312099419c8303020206b2006c001005a10d41504009800206bc0078009021a041400081030012043400881fb0022003400082fd078500260048001002a00667da82a0802b000400c8004801300047da82a103f600047da82a105fa06a4012845b0011003e00081af00020f7403e82fd001e06ac00a856d0b3600140d6805f0d36043401d801a802b000417e800f035603a41ee807d0642067c13081c1020e044c008810d1f6a0a848c492d3030200140c480150359003e2ce800e803b00040024017800205d200ac46d097615bc2749365021e151c314862b22f241dc289838b01864962008c00100be0012005c001035500160028017002a00440d581b10016) (ReplayFast.packedGroup 3 0x148007004a000400e801b0006002c0168009001e008c00281150b2e4abc006400f802251fc0004005801e0014000801708fa000c00584f10ace15840688011027a0074017801b004605ac08a839113fe27d44f787a5001a1a5c4fc4011800a000400b805f000e00940168009003a00bc00d80030016041c09083a9037200e4851400f800a000400b8783001a001c0128029000200b4004801d00360ed482b4007800a000400b800325c6002a000c0030016009c001800b002200ac00a8001000e00dc0074007802200ac00c8003001600a49ad8013072600640048031004613bc00f8021002200ac23980030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35437 : (runProg 6 (evenMask 217) (s35437,get4 s35437 0) p35437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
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
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h36 h38 h44 h56 h71 h74 h82 h85 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u172 := (R Z3732 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s35437 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3508,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1003 18),(R (R Z4769 u8 8) u22 22),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R (R Z5490 u22 22) u56 56),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162)⟩,⟨(R u116 Z2682 116),(R Z7072 u71 71),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),(R Z4008 u8 8),(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨Z1244,(R (R Z4900 u8 8) u56 56),Z1244,Z1244⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R Z5871 u56 56),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2841,Z7360,Z2841,Z2841⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4288,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1446,Z5082,Z1446,Z1446⟩,⟨(R u101 Z2322 101),Z6305,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7687,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z784,(R Z4572 u36 36),Z784,Z784⟩,⟨(R u27 Z1560 27),Z5242,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2445,(R Z6609 u104 104),Z2445,Z2445⟩,Z3241⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3593,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4802 u8 8) u22 22),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1799,Z5596,Z1799,Z1799⟩,⟨(R u116 Z2698 116),(R Z7119 u71 71),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u74 Z496 74),Z4076,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4921,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2119 44),Z5994,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2900,(R Z7445 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u6 Z685 6),(R Z4360 u22 22),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1496,(R Z5111 u56 56),Z1496,Z1496⟩,⟨Z2368,(R Z6462 u104 104),Z2368,Z2368⟩,⟨(R u121 Z3144 121),Z7738,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z813,(R Z4636 u56 56),Z813,Z813⟩,⟨Z1606,(R Z5315 u22 22),Z1606,Z1606⟩,⟨(R (R Z2483 u104 104) u108 108),Z6666,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1170 u21 21),(R (R Z4839 u8 8) u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1885 37),Z5690,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7142 u71 71),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4131 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1382 91),(R Z4992 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2209,(R Z6130 u71 71),Z2209,Z2209⟩,⟨(R u121 Z2942 121),Z7477,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨(R (R Z1525 u22 22) u158 158),(R (R Z5153 u36 36) u56 56),(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,⟨Z2394,Z6512,Z2394,Z2394⟩,⟨Z3183,(R Z7774 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z829,Z4700,Z829,Z829⟩,⟨Z1632,Z5360,Z1632,Z1632⟩,⟨(R u18 Z2560 18),Z6776,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3298⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,⟨Z1228,(R (R Z4861 u8 8) u36 36),Z1228,Z1228⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z5772 u36 36),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2802,(R Z7171 u71 71),Z2802,Z2802⟩⟩,⟨⟨(R Z586 u10 10),Z4212,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1399 27),Z5037,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2239 44),(R Z6160 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),Z7655,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,(R Z4516 u36 36),Z754,Z754⟩,⟨Z1541,Z5185,Z1541,Z1541⟩,⟨Z2429,Z6562,Z2429,Z2429⟩,⟨Z3204,(R Z7810 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u27 Z954 27),(R Z4744 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1654,Z5416,Z1654,Z1654⟩,⟨(R u116 Z2623 116),Z6850,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1025 116),(R Z4776 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1755,(R (R Z5505 u22 22) u56 56),Z1755,Z1755⟩,⟨(R u116 Z2686 116),(R Z7077 u71 71),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z406,(R Z4024 u8 8),Z406,Z406⟩,⟨Z1249,(R Z4906 u22 22),Z1249,Z1249⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),Z5930,(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,⟨Z2855,(R Z7374 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z665 u69 69),Z4304,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1469 u21 21),(R Z5089 u22 22),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2342,Z6312,Z2342,Z2342⟩,⟨(R u116 Z3096 116),Z7695,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z796,(R Z4584 u36 36),Z796,Z796⟩,⟨(R u27 Z1570 27),Z5253,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2449,(R Z6617 u104 104),Z2449,Z2449⟩,Z3251⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R u85 Z1125 85),(R (R Z4806 u8 8) u22 22),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1814,Z5635,Z1814,Z1814⟩,⟨(R u37 Z2706 37),(R Z7125 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u74 Z500 74),Z4092,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1330 u10 10),Z4930,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2150 74),(R Z6000 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2923 57),Z7451,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4384 u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1504,Z5121,Z1504,Z1504⟩,⟨Z2374,Z6472,Z2374,Z2374⟩,⟨Z3160,(R Z7743 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z817,Z4652,Z817,Z817⟩,⟨Z1620,Z5333,Z1620,Z1620⟩,⟨(R u57 Z2490 57),(R Z6738 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3277⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z3841,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u85 Z1178 85),(R Z4846 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1891 101),(R (R Z5713 u36 36) u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),(R (R Z7147 u71 71) u104 104),(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u91 Z548 91),Z4148,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z4999,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2219 u108 108),(R Z6136 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z7488,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z732,Z4464,Z732,Z732⟩,⟨Z1529,Z5165,Z1529,Z1529⟩,⟨(R Z2404 u175 175),Z6533,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3192,Z7785,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z872 65),(R Z4716 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1640,Z5370,Z1640,Z1640⟩,⟨(R u116 Z2570 116),Z6787,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3302⟩⟩,⟨⟨⟨Z189,Z3883,Z189,Z189⟩,⟨Z1232,(R Z4869 u8 8),Z1232,Z1232⟩,⟨(R u37 Z1961 37),Z5789,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2806,Z7301,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z602 74),(R Z4239 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1403 27),Z5060,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),(R Z6165 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),(R Z7662 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z766,Z4532,Z766,Z766⟩,⟨Z1545,Z5190,Z1545,Z1545⟩,⟨Z2433,(R Z6571 u104 104),Z2433,Z2433⟩,⟨Z3208,(R Z7817 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z971 91),(R Z4754 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1658,(R Z5431 u22 22),Z1658,Z1658⟩,⟨(R u116 Z2630 116),(R Z6860 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1035 116),(R Z4782 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1762,Z5523,Z1762,Z1762⟩,⟨(R u116 Z2690 116),(R Z7108 u71 71),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4036 u8 8) u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1253,Z4910,Z1253,Z1253⟩,⟨(R Z2086 u169 169),Z5965,(R Z2086 u169 169),(R Z2086 u169 169)⟩,⟨(R u116 Z2886 116),Z7396,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4320 u22 22),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1476,(R Z5093 u22 22),Z1476,Z1476⟩,⟨(R (R Z2351 u38 38) u174 174),Z6325,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,⟨(R u57 Z3112 57),(R Z7706 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z4600,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R u91 Z1585 91),Z5285,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2453 44),(R Z6621 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z4812 u8 8) u22 22),Z1148,Z1148⟩,⟨Z1848,(R Z5659 u56 56),Z1848,Z1848⟩,⟨(R u101 Z2729 101),(R Z7131 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4108 u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1362 27),Z4945,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u74 Z2162 74),Z6026,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2931 121),Z7460,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4408 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1512,Z5132,Z1512,Z1512⟩,⟨Z2378,Z6496,Z2378,Z2378⟩,⟨Z3173,Z7754,Z3173,Z3173⟩⟩,⟨⟨Z821,Z4668,Z821,Z821⟩,⟨Z1624,Z5347,Z1624,Z1624⟩,⟨(R u121 Z2523 121),(R Z6743 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R (R Z3289 u56 56) u192 192)⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,⟨(R u85 Z1189 85),(R Z4850 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1896 101),(R Z5749 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2790,(R Z7158 u71 71),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z557 91),Z4164,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R Z5014 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2224 44),(R (R Z6140 u71 71) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2951 57),(R Z7644 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z738,Z4484,Z738,Z738⟩,⟨Z1533,Z5173,Z1533,Z1533⟩,⟨Z2413,(R Z6537 u104 104),Z2413,Z2413⟩,⟨Z3196,Z7790,Z3196,Z3196⟩⟩,⟨⟨(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),Z4732,(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146)⟩,⟨Z1646,Z5383,Z1646,Z1646⟩,⟨(R u116 Z2581 116),Z6829,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3306⟩⟩,⟨⟨⟨Z193,(R Z3980 u8 8),Z193,Z193⟩,⟨Z1236,(R (R Z4879 u8 8) u56 56),Z1236,Z1236⟩,⟨(R u37 Z1971 37),Z5841,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2827 u56 56) u183 183),Z7340,(R (R Z2827 u56 56) u183 183),(R (R Z2827 u56 56) u183 183)⟩⟩,⟨⟨(R Z616 u108 108),Z4252,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5069 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),Z6257,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2999,Z7673,Z2999,Z2999⟩⟩,⟨⟨(R Z774 u71 71),Z4544,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1549,Z5202,Z1549,Z1549⟩,⟨Z2437,Z6581,Z2437,Z2437⟩,⟨Z3219,Z7842,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4758 u8 8) u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5452 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2674 116),Z6873,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1072 85),(R (R Z4795 u8 8) u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1787 u36 36) u163 163),Z5567,(R (R Z1787 u36 36) u163 163),(R (R Z1787 u36 36) u163 163)⟩,⟨(R u116 Z2694 116),(R Z7113 u71 71),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4916,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2106 121),Z5981,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 Z2892 116),Z7433,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z675,(R Z4344 u22 22),Z675,Z675⟩,⟨Z1483,(R Z5099 u22 22),Z1483,Z1483⟩,⟨Z2356,Z6456,Z2356,Z2356⟩,⟨(R u121 Z3137 121),(R Z7711 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z809,Z4616,Z809,Z809⟩,⟨(R u91 Z1592 91),Z5300,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2465,(R Z6626 u104 104),Z2465,Z2465⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3784,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1157,(R Z4826 u8 8),Z1157,Z1157⟩,⟨(R u37 Z1878 37),Z5680,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),(R Z7136 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 Z510 74),Z4123,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1378 91),Z4979,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2172 44),(R Z6121 u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2936 121),(R Z7466 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4428,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R (R Z1521 u22 22) u158 158),(R Z5144 u56 56),(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,⟨Z2382,(R Z6503 u104 104),Z2382,Z2382⟩,⟨Z3178,Z7762,Z3178,Z3178⟩⟩,⟨⟨Z825,Z4684,Z825,Z825⟩,⟨Z1628,Z5352,Z1628,Z1628⟩,⟨(R u18 Z2548 18),Z6769,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3294⟩⟩,⟨⟨⟨Z179,Z3874,Z179,Z179⟩,⟨(R (R (R Z1222 u8 8) u22 22) u152 152),(R Z4856 u8 8),(R (R (R Z1222 u8 8) u22 22) u152 152),(R (R (R Z1222 u8 8) u22 22) u152 152)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z5764 u36 36) u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2797,(R Z7164 u71 71),Z2797,Z2797⟩⟩,⟨⟨(R u44 Z574 44),Z4180,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1395 27),Z5026,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2230 44),(R Z6149 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2955 57),Z7650,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z747,(R Z4500 u56 56),Z747,Z747⟩,⟨Z1537,Z5177,Z1537,Z1537⟩,⟨Z2418,Z6546,Z2418,Z2418⟩,⟨Z3200,(R Z7805 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z936,(R (R Z4736 u8 8) u22 22),Z936,Z936⟩,⟨Z1650,Z5398,Z1650,Z1650⟩,⟨Z2606,Z6842,Z2606,Z2606⟩,Z3310⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R (R Z3992 u8 8) u22 22),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨Z1240,(R Z4887 u8 8),Z1240,Z1240⟩,⟨(R u101 Z1995 101),(R Z5849 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2834,Z7347,Z2834,Z2834⟩⟩,⟨⟨Z628,Z4272,Z628,Z628⟩,⟨(R u91 Z1427 91),Z5075,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),(R Z6264 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7679,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z778,(R Z4556 u36 36),Z778,Z778⟩,⟨Z1553,(R Z5221 u22 22),Z1553,Z1553⟩,⟨(R u44 Z2441 44),(R Z6605 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3234⟩,⟨⟨(R u18 Z990 18),(R (R Z4764 u8 8) u56 56),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2678 116),(R (R Z7060 u71 71) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3510,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1014 u52 52),(R Z4773 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R Z5493 u22 22),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162)⟩,⟨(R u116 Z2683 116),(R Z7073 u71 71),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),(R (R Z4012 u8 8) u36 36),(R (R (R Z403 u70 70) u71 71) u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨Z1245,(R Z4901 u8 8),Z1245,Z1245⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z5882 u71 71),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2850,(R Z7362 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4292,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1447,(R Z5084 u56 56),Z1447,Z1447⟩,⟨Z2329,Z6309,Z2329,Z2329⟩,⟨Z3052,Z7688,Z3052,Z3052⟩⟩,⟨⟨Z787,(R (R Z4575 u36 36) u56 56),Z787,Z787⟩,⟨(R u27 Z1564 27),Z5244,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2446 44),(R Z6610 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3245⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3595,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z4803 u8 8) u22 22) u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1801,(R Z5604 u56 56),Z1801,Z1801⟩,⟨(R u116 Z2699 116),(R (R Z7120 u71 71) u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4080,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4923,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2128 44),(R Z5997 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u116 Z2903 116),Z7447,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u6 Z686 6),(R Z4364 u22 22),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1500,Z5112,Z1500,Z1500⟩,⟨Z2369,(R Z6463 u104 104),Z2369,Z2369⟩,⟨(R u121 Z3150 121),Z7739,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z814,Z4640,Z814,Z814⟩,⟨Z1614,(R Z5316 u22 22),Z1614,Z1614⟩,⟨(R Z2485 u104 104),Z6669,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3271⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3830,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1173,(R Z4840 u8 8),Z1173,Z1173⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z5691,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2753,(R Z7143 u71 71),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z529 27),Z4140,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1383 91),Z4994,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2211,(R Z6132 u71 71),Z2211,Z2211⟩,⟨(R u121 Z2944 121),Z7478,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z726,(R Z4456 u56 56),Z726,Z726⟩,⟨(R (R Z1526 u22 22) u158 158),(R Z5155 u36 36),(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨Z2398,Z6513,Z2398,Z2398⟩,⟨Z3186,(R Z7775 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z830,Z4704,Z830,Z830⟩,⟨Z1634,Z5361,Z1634,Z1634⟩,⟨(R u18 Z2561 18),Z6778,(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3299⟩⟩,⟨⟨⟨Z186,Z3880,Z186,Z186⟩,⟨Z1229,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1229,Z1229⟩,⟨Z1958,(R (R Z5783 u36 36) u56 56),Z1958,Z1958⟩,⟨Z2803,(R Z7172 u71 71),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z592 74),(R Z4216 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1400 27),Z5039,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2242 44),(R Z6161 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),Z7657,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,Z4520,Z757,Z757⟩,⟨Z1542,(R Z5187 u56 56),Z1542,Z1542⟩,⟨Z2430,Z6564,Z2430,Z2430⟩,⟨Z3205,(R Z7811 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4747 u8 8) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1655,Z5417,Z1655,Z1655⟩,⟨(R u116 Z2624 116),Z6851,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3566,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨Z1032,(R Z4777 u8 8),Z1032,Z1032⟩,⟨Z1759,Z5509,Z1759,Z1759⟩,⟨(R u116 Z2687 116),(R Z7079 u71 71),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4028 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1250,Z4907,Z1250,Z1250⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z5957 u71 71),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2856,(R Z7375 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z666 u69 69),Z4307,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1470,(R Z5090 u22 22),Z1470,Z1470⟩,⟨Z2345,Z6313,Z2345,Z2345⟩,⟨(R Z3101 u108 108),Z7696,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z4588 u36 36),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R u27 Z1572 27),Z5255,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2450,(R Z6618 u104 104),Z2450,Z2450⟩,Z3253⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1130 85),(R (R (R Z4809 u8 8) u22 22) u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1815,Z5636,Z1815,Z1815⟩,⟨(R u37 Z2708 37),(R Z7127 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z501 74),Z4096,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u74 Z1345 74),Z4932,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2152 74),Z6005,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2925 57),Z7452,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4396,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1506,Z5122,Z1506,Z1506⟩,⟨Z2375,Z6484,Z2375,Z2375⟩,⟨Z3166,(R Z7745 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z818,Z4656,Z818,Z818⟩,⟨Z1621,Z5340,Z1621,Z1621⟩,⟨(R u57 Z2499 57),(R Z6739 u71 71),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3280⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z3858,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1181,(R Z4847 u8 8),Z1181,Z1181⟩,⟨(R u101 Z1892 101),(R Z5734 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R Z7149 u71 71) u104 104),(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4152 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z5000,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2220 u108 108),(R (R Z6137 u71 71) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),Z7633,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z733,Z4468,Z733,Z733⟩,⟨Z1530,(R Z5168 u56 56),Z1530,Z1530⟩,⟨(R Z2406 u175 175),Z6534,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3193,Z7786,Z3193,Z3193⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4720 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1641,Z5371,Z1641,Z1641⟩,⟨Z2573,Z6790,Z2573,Z2573⟩,Z3303⟩⟩,⟨⟨⟨Z190,Z3886,Z190,Z190⟩,⟨Z1233,(R Z4874 u8 8),Z1233,Z1233⟩,⟨(R u37 Z1962 37),Z5793,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2819,Z7333,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z603 74),(R Z4240 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1404 27),Z5065,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2284 37),Z6233,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2981 121),(R Z7664 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4536,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1546,Z5196,Z1546,Z1546⟩,⟨Z2434,(R Z6572 u104 104),Z2434,Z2434⟩,⟨Z3209,Z7834,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z973 91),(R Z4755 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1659,(R Z5432 u22 22),Z1659,Z1659⟩,⟨Z2632,(R Z6861 u104 104),Z2632,Z2632⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1036 u82 82),(R Z4783 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1763,Z5525,Z1763,Z1763⟩,⟨(R u116 Z2691 116),(R Z7109 u71 71),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4040 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1254,Z4912,Z1254,Z1254⟩,⟨(R u121 Z2093 121),Z5966,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2887,Z7424,Z2887,Z2887⟩⟩,⟨⟨Z671,(R Z4327 u22 22),Z671,Z671⟩,⟨Z1477,(R Z5094 u22 22),Z1477,Z1477⟩,⟨(R (R Z2353 u38 38) u174 174),Z6328,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u57 Z3118 57),(R Z7707 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z4604,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u91 Z1586 91),Z5293,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2454 44),(R Z6622 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3775,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1154,(R Z4815 u8 8),Z1154,Z1154⟩,⟨(R u116 Z1854 116),(R Z5665 u36 36),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2732 101),(R Z7132 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 Z507 74),Z4112,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1363 27),(R (R Z4956 u22 22) u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u74 Z2163 74),(R Z6105 u71 71),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2932 121),(R Z7462 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4412,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1513,(R Z5134 u56 56),Z1513,Z1513⟩,⟨Z2379,Z6497,Z2379,Z2379⟩,⟨Z3174,Z7756,Z3174,Z3174⟩⟩,⟨⟨Z822,Z4672,Z822,Z822⟩,⟨Z1625,Z5349,Z1625,Z1625⟩,⟨(R u121 Z2529 121),(R Z6745 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3291⟩⟩,⟨⟨⟨Z174,Z3862,Z174,Z174⟩,⟨(R Z1199 u71 71),(R Z4851 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1898 101),(R Z5754 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,(R Z7160 u71 71),Z2792,Z2792⟩⟩,⟨⟨Z560,Z4168,Z560,Z560⟩,⟨(R u91 Z1392 91),(R Z5018 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2226 44),(R Z6145 u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2952 57),Z7646,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,Z4488,Z739,Z739⟩,⟨Z1534,(R Z5174 u56 56),Z1534,Z1534⟩,⟨Z2414,(R Z6538 u104 104),Z2414,Z2414⟩,⟨Z3197,Z7795,Z3197,Z3197⟩⟩,⟨⟨(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),(R Z4733 u8 8),(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146)⟩,⟨Z1647,Z5387,Z1647,Z1647⟩,⟨Z2584,(R Z6831 u104 104),Z2584,Z2584⟩,Z3307⟩⟩,⟨⟨⟨Z318,(R Z3983 u8 8),Z318,Z318⟩,⟨Z1237,(R Z4882 u8 8),Z1237,Z1237⟩,⟨(R u37 Z1972 37),Z5844,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2829 u56 56) u183 183),Z7341,(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩⟩,⟨⟨Z618,(R Z4256 u22 22),Z618,Z618⟩,⟨(R u91 Z1424 91),Z5070,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),(R Z6261 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7675,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z775 u71 71),Z4547,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1550,Z5206,Z1550,Z1550⟩,⟨Z2438,Z6597,Z2438,Z2438⟩,⟨Z3220,Z7846,Z3220,Z3220⟩⟩,⟨⟨(R u91 Z982 91),(R Z4759 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5454 u22 22) u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2675 116),(R Z7053 u71 71),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1073 85),(R (R Z4799 u8 8) u22 22),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1788 u36 36) u163 163),Z5589,(R (R Z1788 u36 36) u163 163),(R (R Z1788 u36 36) u163 163)⟩,⟨(R u116 Z2695 116),(R Z7115 u71 71),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 Z486 74),Z4056,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4917 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2112,Z5986,Z2112,Z2112⟩,⟨Z2894,Z7434,Z2894,Z2894⟩⟩,⟨⟨(R u6 Z679 6),(R Z4348 u22 22),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u85 Z1487 85),(R Z5100 u22 22),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2361,Z6457,Z2361,Z2361⟩,⟨(R u121 Z3138 121),(R Z7733 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z810,Z4624,Z810,Z810⟩,⟨(R u91 Z1596 91),(R Z5309 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2471,(R Z6627 u104 104),Z2471,Z2471⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3786,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,(R Z4831 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1879 37),Z5684,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R (R Z7137 u71 71) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z511 74),Z4124,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1379 91),Z4984,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2175 44),(R Z6122 u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2939 121),(R Z7467 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z713,(R Z4432 u36 36),Z713,Z713⟩,⟨(R (R Z1522 u22 22) u158 158),(R Z5148 u36 36),(R (R Z1522 u22 22) u158 158),(R (R Z1522 u22 22) u158 158)⟩,⟨Z2388,(R Z6504 u104 104),Z2388,Z2388⟩,⟨Z3179,(R Z7770 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z826,Z4688,Z826,Z826⟩,⟨Z1629,Z5354,Z1629,Z1629⟩,⟨(R u18 Z2551 18),(R Z6771 u104 104),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3295⟩⟩,⟨⟨⟨Z181,Z3875,Z181,Z181⟩,⟨(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152),(R Z4857 u8 8),(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R u101 Z1936 101),(R Z5765 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2799,(R Z7165 u71 71),Z2799,Z2799⟩⟩,⟨⟨(R u44 Z583 44),Z4184,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1396 27),Z5029,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2233 44),(R Z6157 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),Z7651,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z749,Z4504,Z749,Z749⟩,⟨Z1538,Z5180,Z1538,Z1538⟩,⟨Z2425,Z6548,Z2425,Z2425⟩,⟨Z3201,(R Z7806 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u27 Z941 27),(R Z4738 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,Z5400,Z1651,Z1651⟩,⟨(R Z2616 u52 52),Z6843,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3311⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z3996 u8 8),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1241,(R Z4888 u8 8),Z1241,Z1241⟩,⟨(R u101 Z1996 101),Z5850,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2837,Z7351,Z2837,Z2837⟩⟩,⟨⟨Z631,(R Z4276 u36 36),Z631,Z631⟩,⟨(R u91 Z1428 91),Z5076,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),Z6269,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7680,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z780,(R Z4560 u36 36),Z780,Z780⟩,⟨(R u27 Z1554 27),Z5228,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2442 44),(R Z6606 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3237⟩,⟨⟨(R u18 Z992 18),(R Z4765 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5477 u22 22) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2679 116),(R Z7062 u71 71),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3539,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1021,(R (R Z4774 u8 8) u36 36),Z1021,Z1021⟩,⟨Z1751,(R (R Z5503 u22 22) u56 56),Z1751,Z1751⟩,⟨(R u116 Z2684 116),(R (R Z7074 u71 71) u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4016 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1246,(R Z4902 u8 8),Z1246,Z1246⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),Z5894,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2853,(R Z7371 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z4296,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨Z1450,Z5085,Z1450,Z1450⟩,⟨Z2333,Z6310,Z2333,Z2333⟩,⟨(R Z3074 u52 52),(R Z7689 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z789,(R (R Z4576 u36 36) u56 56),Z789,Z789⟩,⟨(R u27 Z1565 27),Z5249,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2447 44),(R Z6611 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4804 u8 8) u22 22),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1812,Z5633,Z1812,Z1812⟩,⟨Z2700,(R Z7122 u71 71),Z2700,Z2700⟩⟩,⟨⟨(R u74 Z498 74),(R Z4084 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R u44 Z2129 44),(R Z5998 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2909 u104 104),Z7448,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z687,(R Z4368 u22 22),Z687,Z687⟩,⟨Z1501,Z5115,Z1501,Z1501⟩,⟨Z2371,(R Z6464 u104 104),Z2371,Z2371⟩,⟨Z3155,Z7740,Z3155,Z3155⟩⟩,⟨⟨Z815,Z4644,Z815,Z815⟩,⟨Z1615,(R (R Z5317 u22 22) u36 36),Z1615,Z1615⟩,⟨(R (R Z2486 u104 104) u108 108),Z6688,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3274⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R u85 Z1175 85),(R Z4842 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1889 101),Z5699,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2758,(R Z7144 u71 71),Z2758,Z2758⟩⟩,⟨⟨(R u27 Z531 27),Z4144,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),Z4995,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2214,(R Z6133 u71 71),Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z7481,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z728,Z4460,Z728,Z728⟩,⟨Z1527,Z5159,Z1527,Z1527⟩,⟨Z2401,Z6526,Z2401,Z2401⟩,⟨Z3187,Z7782,Z3187,Z3187⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4708,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1635,Z5362,Z1635,Z1635⟩,⟨(R Z2562 u52 52),Z6783,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3300⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,⟨Z1230,(R (R Z4865 u8 8) u36 36),Z1230,Z1230⟩,⟨(R u37 Z1959 37),(R (R Z5784 u36 36) u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2804,Z7296,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z593 74),Z4224,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1401 27),Z5040,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u44 Z2246 44) u172 172),(R Z6162 u71 71),(R (R u44 Z2246 44) u172 172),(R (R u44 Z2246 44) u172 172)⟩,⟨(R u121 Z2978 121),Z7659,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z760,Z4524,Z760,Z760⟩,⟨Z1543,(R Z5188 u56 56),Z1543,Z1543⟩,⟨Z2431,(R Z6569 u104 104),Z2431,Z2431⟩,⟨Z3206,(R Z7815 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z967 91),(R Z4751 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1656,(R (R Z5421 u22 22) u36 36),Z1656,Z1656⟩,⟨(R u116 Z2626 116),(R Z6857 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1033 116),(R (R Z4780 u8 8) u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1760,Z5514,Z1760,Z1760⟩,⟨(R u116 Z2688 116),(R Z7080 u71 71),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4032 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1251,Z4908,Z1251,Z1251⟩,⟨(R u57 Z2067 57),(R Z5958 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2857,(R Z7376 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R Z668 u69 69),Z4308,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1473 u21 21),(R Z5091 u22 22),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2348,(R Z6318 u104 104),Z2348,Z2348⟩,⟨Z3105,(R Z7697 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z4592,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u91 Z1580 91),(R Z5270 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2451,(R Z6619 u104 104),Z2451,Z2451⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1136,(R (R Z4810 u8 8) u22 22),Z1136,Z1136⟩,⟨Z1817,Z5644,Z1817,Z1817⟩,⟨(R u37 Z2712 37),(R Z7128 u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z504 74),Z4100,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1352 74),Z4934,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2160,Z6010,Z2160,Z2160⟩,⟨(R u57 Z2929 57),(R Z7453 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z700,Z4400,Z700,Z700⟩,⟨Z1507,Z5124,Z1507,Z1507⟩,⟨Z2376,Z6486,Z2376,Z2376⟩,⟨Z3169,(R Z7746 u104 104),Z3169,Z3169⟩⟩,⟨⟨Z819,(R Z4660 u56 56),Z819,Z819⟩,⟨Z1622,Z5341,Z1622,Z1622⟩,⟨(R u121 Z2516 121),(R (R Z6740 u71 71) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3283⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z3859,(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z1183,(R Z4848 u8 8),Z1183,Z1183⟩,⟨(R u101 Z1894 101),(R Z5747 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),(R (R Z7150 u71 71) u104 104),(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u91 Z554 91),Z4156,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z5005,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2221 u108 108),(R (R Z6138 u71 71) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2949 57),(R Z7635 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z735,Z4472,Z735,Z735⟩,⟨Z1531,Z5169,Z1531,Z1531⟩,⟨Z2411,Z6535,Z2411,Z2411⟩,⟨Z3194,Z7788,Z3194,Z3194⟩⟩,⟨⟨(R u18 Z887 18),Z4724,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1642,Z5372,Z1642,Z1642⟩,⟨(R u116 Z2578 116),(R Z6821 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3304⟩⟩,⟨⟨⟨Z191,(R Z3976 u8 8),Z191,Z191⟩,⟨Z1234,(R Z4875 u8 8),Z1234,Z1234⟩,⟨(R u37 Z1969 37),Z5799,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2821,Z7334,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z605 74),Z4244,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1421 91),Z5066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2285 37),Z6249,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),(R Z7665 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z772 u71 71),(R Z4539 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1547,Z5199,Z1547,Z1547⟩,⟨Z2435,Z6577,Z2435,Z2435⟩,⟨Z3210,Z7835,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z977 91),(R Z4756 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5441 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,(R Z6862 u104 104),Z2639,Z2639⟩,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1069 85),(R (R Z4784 u8 8) u22 22),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u116 Z2692 116),(R (R Z7110 u71 71) u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4044 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4913,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),Z5968,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2889,(R Z7426 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u6 Z673 6),(R Z4328 u22 22),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u85 Z1481 85),(R Z5095 u22 22),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2354 u38 38) u174 174),Z6329,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,⟨(R u121 Z3132 121),(R Z7709 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z805,(R Z4608 u56 56),Z805,Z805⟩,⟨(R u91 Z1590 91),Z5295,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2455,(R Z6624 u104 104),Z2455,Z2455⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3780,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R Z4819 u8 8),Z1155,Z1155⟩,⟨(R u116 Z1860 116),Z5675,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u101 Z2734 101),(R Z7134 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 Z508 74),Z4116,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1368 27),Z4967,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2164 u108 108),(R Z6109 u71 71),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2933 121),(R Z7463 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z707,Z4416,Z707,Z707⟩,⟨Z1516,Z5135,Z1516,Z1516⟩,⟨Z2380,(R Z6501 u104 104),Z2380,Z2380⟩,⟨Z3175,Z7757,Z3175,Z3175⟩⟩,⟨⟨Z823,Z4676,Z823,Z823⟩,⟨Z1626,Z5350,Z1626,Z1626⟩,⟨Z2537,(R Z6746 u71 71),Z2537,Z2537⟩,Z3292⟩⟩,⟨⟨⟨Z175,Z3864,Z175,Z175⟩,⟨Z1201,(R Z4852 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1899 101),(R Z5759 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,(R Z7161 u71 71),Z2794,Z2794⟩⟩,⟨⟨Z565,Z4172,Z565,Z565⟩,⟨(R u91 Z1393 91),Z5021,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2227 44),(R Z6146 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2953 57),Z7647,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z742,Z4492,Z742,Z742⟩,⟨Z1535,Z5175,Z1535,Z1535⟩,⟨Z2415,(R Z6539 u104 104),Z2415,Z2415⟩,⟨Z3198,Z7796,Z3198,Z3198⟩⟩,⟨⟨(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R Z4734 u8 8),(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146)⟩,⟨Z1648,Z5390,Z1648,Z1648⟩,⟨(R Z2592 u82 82),Z6833,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3308⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),(R Z3984 u8 8),(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨Z1238,(R (R Z4885 u8 8) u56 56),Z1238,Z1238⟩,⟨(R u37 Z1973 37),(R Z5847 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2830 u56 56) u183 183),Z7343,(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩⟩,⟨⟨Z619,Z4260,Z619,Z619⟩,⟨(R u91 Z1425 91),Z5072,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),(R Z6262 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7676,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4548,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1551,(R Z5214 u22 22),Z1551,Z1551⟩,⟨Z2439,Z6598,Z2439,Z2439⟩,⟨Z3232,Z7848,Z3232,Z3232⟩⟩,⟨⟨Z985,(R Z4761 u8 8),Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5460 u22 22) u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2676 116),(R Z7057 u71 71),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4800 u8 8) u22 22),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1789 u36 36) u163 163),Z5591,(R (R Z1789 u36 36) u163 163),(R (R Z1789 u36 36) u163 163)⟩,⟨(R u116 Z2696 116),(R Z7116 u71 71),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u74 Z488 74),Z4060,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4918,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,Z5992,Z2117,Z2117⟩,⟨(R u116 Z2896 116),(R Z7436 u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u6 Z680 6),(R Z4352 u22 22),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u85 Z1488 85),(R Z5101 u22 22),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2366,Z6458,Z2366,Z2366⟩,⟨(R u121 Z3142 121),Z7735,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z811,Z4628,Z811,Z811⟩,⟨(R u91 Z1597 91),Z5310,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2477,(R Z6628 u104 104),Z2477,Z2477⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3787,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z4837 u8 8),Z1167,Z1167⟩,⟨(R u37 Z1880 37),Z5688,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7139 u71 71),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,⟨(R u91 Z1380 91),Z4986,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2179 44),(R Z6125 u71 71),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2940 121),Z7474,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4440,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1523 u158 158),(R Z5150 u36 36),(R Z1523 u158 158),(R Z1523 u158 158)⟩,⟨Z2389,Z6509,Z2389,Z2389⟩,⟨Z3180,(R Z7771 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z827,Z4692,Z827,Z827⟩,⟨Z1630,Z5356,Z1630,Z1630⟩,⟨Z2558,Z6773,Z2558,Z2558⟩,Z3296⟩⟩,⟨⟨⟨Z182,Z3876,Z182,Z182⟩,⟨(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152),(R Z4858 u8 8),(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R u101 Z1937 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2800,(R Z7166 u71 71),Z2800,Z2800⟩⟩,⟨⟨(R u44 Z584 44),Z4188,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u27 Z1397 27),Z5033,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2235 44),(R Z6158 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),(R Z7652 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z751,Z4508,Z751,Z751⟩,⟨Z1539,Z5182,Z1539,Z1539⟩,⟨Z2427,Z6550,Z2427,Z2427⟩,⟨Z3202,(R Z7807 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u27 Z945 27),(R Z4740 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,Z5401,Z1652,Z1652⟩,⟨(R Z2618 u52 52),Z6847,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3312⟩⟩,⟨⟨⟨Z396,(R Z4000 u8 8),Z396,Z396⟩,⟨Z1242,(R (R Z4898 u8 8) u56 56),Z1242,Z1242⟩,⟨(R u101 Z1998 101),(R Z5869 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2839,(R Z7354 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z4280,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u91 Z1429 91),Z5077,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),Z6272,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7681,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z781,(R Z4564 u36 36),Z781,Z781⟩,⟨(R u27 Z1558 27),Z5235,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2443,(R Z6607 u104 104),Z2443,Z2443⟩,Z3239⟩,⟨⟨(R u18 Z1000 18),(R Z4766 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1712,(R Z5481 u22 22),Z1712,Z1712⟩,⟨(R u116 Z2680 116),(R Z7065 u71 71),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1022 116),(R Z4775 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1752,(R (R Z5504 u22 22) u56 56),Z1752,Z1752⟩,⟨(R u116 Z2685 116),(R Z7076 u71 71),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z4020 u8 8),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1247,(R Z4903 u8 8),Z1247,Z1247⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R Z5922 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,⟨Z2854,(R Z7372 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z660,(R Z4300 u56 56),Z660,Z660⟩,⟨Z1457,Z5086,Z1457,Z1457⟩,⟨Z2341,Z6311,Z2341,Z2341⟩,⟨(R u116 Z3089 116),Z7691,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z793,(R Z4580 u36 36),Z793,Z793⟩,⟨(R u27 Z1566 27),Z5251,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2448 44),(R Z6612 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3247⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3614,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1123 85),(R (R Z4805 u8 8) u22 22),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1813,(R Z5634 u56 56),Z1813,Z1813⟩,⟨(R u37 Z2703 37),(R Z7123 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z499 74),Z4088,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u18 Z1318 18),Z4925,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2148,(R Z5999 u104 104),Z2148,Z2148⟩,⟨(R u57 Z2918 57),Z7450,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u6 Z691 6),Z4380,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1503,Z5120,Z1503,Z1503⟩,⟨Z2372,Z6470,Z2372,Z2372⟩,⟨Z3158,(R Z7742 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z816,Z4648,Z816,Z816⟩,⟨Z1617,Z5328,Z1617,Z1617⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6732 u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3276⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3837,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u85 Z1176 85),(R (R Z4845 u8 8) u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1890 101),Z5705,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),(R (R Z7146 u71 71) u104 104),(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u91 Z544 91),Z4147,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),Z4997,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2217 u108 108),(R Z6134 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,Z7482,Z2946,Z2946⟩⟩,⟨⟨Z729,Z4463,Z729,Z729⟩,⟨Z1528,Z5162,Z1528,Z1528⟩,⟨(R Z2403 u175 175),Z6529,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3188,Z7784,Z3188,Z3188⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4712 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1636,Z5366,Z1636,Z1636⟩,⟨(R u116 Z2568 116),(R Z6785 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3301⟩⟩,⟨⟨⟨Z188,Z3882,Z188,Z188⟩,⟨Z1231,(R (R Z4867 u8 8) u36 36),Z1231,Z1231⟩,⟨(R u37 Z1960 37),(R (R Z5785 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2805,(R Z7299 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z596,Z4228,Z596,Z596⟩,⟨(R u27 Z1402 27),Z5049,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,(R Z6164 u71 71),Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R Z7661 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z763,Z4528,Z763,Z763⟩,⟨Z1544,(R Z5189 u56 56),Z1544,Z1544⟩,⟨Z2432,(R Z6570 u104 104),Z2432,Z2432⟩,⟨Z3207,(R Z7816 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4753 u8 8) u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,(R (R Z5427 u22 22) u56 56),Z1657,Z1657⟩,⟨(R u116 Z2627 116),(R Z6858 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1034 116),(R Z4781 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1761,Z5516,Z1761,Z1761⟩,⟨(R u116 Z2689 116),(R Z7107 u71 71),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4035 u8 8) u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1252,Z4909,Z1252,Z1252⟩,⟨(R u57 Z2074 57),(R Z5960 u71 71),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2858,Z7383,Z2858,Z2858⟩⟩,⟨⟨(R Z669 u69 69),Z4312,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1475 85),(R (R Z5092 u22 22) u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R Z2350 u38 38) u174 174),(R Z6320 u104 104),(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,⟨(R u57 Z3106 57),Z7699,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z4596,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u91 Z1584 91),Z5282,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2452 44),(R Z6620 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1147 u70 70) u82 82),(R (R Z4811 u8 8) u22 22),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u116 Z1847 116),Z5650,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2714 37),(R (R Z7129 u71 71) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 Z505 74),Z4104,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1355 u82 82),Z4935,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u74 Z2161 74),Z6022,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2930 121),Z7455,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z701,Z4404,Z701,Z701⟩,⟨Z1510,Z5131,Z1510,Z1510⟩,⟨Z2377,Z6494,Z2377,Z2377⟩,⟨Z3172,(R Z7747 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z820,Z4664,Z820,Z820⟩,⟨Z1623,Z5345,Z1623,Z1623⟩,⟨(R u121 Z2519 121),(R Z6742 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R (R Z3288 u56 56) u192 192)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z3860,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u85 Z1187 85),(R (R Z4849 u8 8) u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1895 101),(R Z5748 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2783,(R (R Z7151 u71 71) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u91 Z555 91),Z4160,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),(R Z5013 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,(R (R Z6139 u71 71) u104 104),Z2222,Z2222⟩,⟨(R u57 Z2950 57),Z7643,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z737,(R Z4476 u36 36),Z737,Z737⟩,⟨Z1532,Z5171,Z1532,Z1532⟩,⟨Z2412,Z6536,Z2412,Z2412⟩,⟨Z3195,Z7789,Z3195,Z3195⟩⟩,⟨⟨(R u18 Z898 18),Z4728,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1644,Z5382,Z1644,Z1644⟩,⟨(R u116 Z2579 116),Z6828,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3305⟩⟩,⟨⟨⟨Z192,(R Z3979 u8 8),Z192,Z192⟩,⟨Z1235,(R Z4876 u8 8),Z1235,Z1235⟩,⟨(R u37 Z1970 37),Z5820,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,(R Z7335 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z608,Z4248,Z608,Z608⟩,⟨(R u91 Z1422 91),Z5067,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),Z6250,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2998,(R Z7666 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z773,(R Z4540 u56 56),Z773,Z773⟩,⟨Z1548,Z5201,Z1548,Z1548⟩,⟨(R u44 Z2436 44),Z6579,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3211,Z7836,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z979 91),(R Z4757 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5443 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,Z6872,Z2646,Z2646⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1070 85),(R Z4792 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1786 u36 36) u163 163),Z5527,(R (R Z1786 u36 36) u163 163),(R (R Z1786 u36 36) u163 163)⟩,⟨(R u116 Z2693 116),(R Z7112 u71 71),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4048 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4914,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2102 121),Z5969,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u116 Z2890 116),Z7431,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z674,(R (R Z4332 u22 22) u36 36),Z674,Z674⟩,⟨(R u85 Z1482 85),(R (R Z5098 u22 22) u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2355 u38 38) u174 174),Z6454,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,⟨(R u121 Z3136 121),(R Z7710 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z806,Z4612,Z806,Z806⟩,⟨(R u91 Z1591 91),Z5296,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2464,(R Z6625 u104 104),Z2464,Z2464⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3783,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1156,(R (R Z4822 u8 8) u56 56),Z1156,Z1156⟩,⟨(R (R Z1866 u104 104) u108 108),Z5677,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7135 u71 71),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u74 Z509 74),Z4120,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1377 27),Z4977,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,(R Z6110 u71 71),Z2170,Z2170⟩,⟨(R u121 Z2934 121),(R Z7465 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4424,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1519,Z5141,Z1519,Z1519⟩,⟨Z2381,(R Z6502 u104 104),Z2381,Z2381⟩,⟨Z3177,Z7761,Z3177,Z3177⟩⟩,⟨⟨Z824,(R Z4680 u56 56),Z824,Z824⟩,⟨Z1627,Z5351,Z1627,Z1627⟩,⟨Z2541,Z6768,Z2541,Z2541⟩,Z3293⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,⟨Z1206,(R (R Z4855 u8 8) u56 56),Z1206,Z1206⟩,⟨(R u101 Z1901 101),(R Z5761 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2795,(R Z7162 u71 71),Z2795,Z2795⟩⟩,⟨⟨(R u44 Z572 44),(R Z4176 u56 56),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1394,Z5022,Z1394,Z1394⟩,⟨(R u44 Z2229 44),(R Z6148 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2954 57),Z7649,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z744,Z4496,Z744,Z744⟩,⟨Z1536,Z5176,Z1536,Z1536⟩,⟨Z2416,(R Z6540 u104 104),Z2416,Z2416⟩,⟨Z3199,(R Z7803 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R Z4735 u8 8),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146)⟩,⟨Z1649,Z5394,Z1649,Z1649⟩,⟨Z2594,(R Z6840 u104 104),Z2594,Z2594⟩,Z3309⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z3988 u8 8),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1239,(R Z4886 u8 8),Z1239,Z1239⟩,⟨(R u37 Z1974 37),(R Z5848 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2831 u56 56) u183 183),(R Z7345 u104 104),(R (R Z2831 u56 56) u183 183),(R (R Z2831 u56 56) u183 183)⟩⟩,⟨⟨Z621,Z4268,Z621,Z621⟩,⟨(R u91 Z1426 91),(R Z5073 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),(R Z6263 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7677,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z777,Z4552,Z777,Z777⟩,⟨Z1552,(R Z5215 u22 22),Z1552,Z1552⟩,⟨(R u44 Z2440 44),Z6600,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3233⟩,⟨⟨Z989,(R Z4762 u8 8),Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5462 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2677 116),(R Z7059 u71 71),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4801 u8 8) u22 22),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1791 u163 163),Z5595,(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R u116 Z2697 116),(R Z7118 u71 71),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4064 u22 22),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4919,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2118 44),Z5993,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u116 Z2898 116),Z7438,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z681,(R (R Z4356 u22 22) u56 56),Z681,Z681⟩,⟨(R u85 Z1493 85),Z5102,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2367,(R Z6461 u104 104),Z2367,Z2367⟩,⟨(R u121 Z3143 121),Z7736,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z812,Z4632,Z812,Z812⟩,⟨(R u91 Z1598 91),(R Z5314 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6653,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3789,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,(R Z4838 u8 8),Z1168,Z1168⟩,⟨(R u37 Z1882 37),(R Z5689 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7140 u71 71),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u27 Z518 27),Z4128,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),Z4989,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,(R Z6126 u71 71),Z2207,Z2207⟩,⟨(R u121 Z2941 121),Z7476,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4444,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1524 u22 22) u158 158),(R Z5151 u36 36),(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨Z2392,Z6510,Z2392,Z2392⟩,⟨Z3181,(R Z7773 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z828,(R Z4696 u56 56),Z828,Z828⟩,⟨Z1631,Z5358,Z1631,Z1631⟩,⟨(R u18 Z2559 18),Z6774,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3297⟩⟩,⟨⟨⟨Z184,Z3877,Z184,Z184⟩,⟨(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152),(R (R Z4860 u8 8) u36 36),(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R u101 Z1939 101),(R Z5771 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2801,(R Z7170 u71 71),Z2801,Z2801⟩⟩,⟨⟨(R u44 Z585 44),Z4192,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1398 27),Z5036,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2236 44),(R Z6159 u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),Z7654,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,Z4512,Z753,Z753⟩,⟨Z1540,Z5184,Z1540,Z1540⟩,⟨Z2428,Z6552,Z2428,Z2428⟩,⟨Z3203,(R Z7809 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u27 Z947 27),(R (R Z4741 u8 8) u36 36),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1653,Z5415,Z1653,Z1653⟩,⟨(R u116 Z2621 116),(R Z6848 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3313⟩⟩,⟨⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),(R Z4004 u8 8),(R (R (R Z401 u70 70) u71 71) u104 104),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨Z1243,(R (R Z4899 u8 8) u56 56),Z1243,Z1243⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5870 u56 56),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2840,Z7356,Z2840,Z2840⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4284,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u91 Z1430 91),Z5081,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),Z6276,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7686,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z783,(R Z4568 u36 36),Z783,Z783⟩,⟨(R u27 Z1559 27),Z5240,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2444,(R Z6608 u104 104),Z2444,Z2444⟩,Z3240⟩,⟨⟨(R u18 Z1001 18),(R Z4767 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),(R Z5487 u22 22),(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,⟨(R u116 Z2681 116),(R Z7067 u71 71),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35437 ok35437)
