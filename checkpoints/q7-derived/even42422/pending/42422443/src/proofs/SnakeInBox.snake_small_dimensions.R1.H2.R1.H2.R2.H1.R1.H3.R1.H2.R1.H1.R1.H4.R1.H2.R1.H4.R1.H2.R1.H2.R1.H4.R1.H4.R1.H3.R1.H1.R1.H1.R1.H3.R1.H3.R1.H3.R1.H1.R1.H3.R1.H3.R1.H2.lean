import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s27725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039057962696732) (lf 57349) (lf 57349)) (node (lf 1450033) (lf 135802303152188) (lf 1450033) (lf 1450033)) (node (lf 1135030266232520916) (lf 1044923081460154400) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1729453183732744256)) (node (node (lf 11879456905) (lf 1008908582655574060) (lf 11879456905) (lf 11879456905)) (node (lf 16845856923) (lf 8191047997842755108872) (lf 16845856923) (lf 16845856923)) (node (lf 9076870068535266394278) (lf 8560280145480326545468) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408183)) (node (node (lf 12684894365) (lf 846751500763291656) (lf 12684894365) (lf 12684894365)) (node (lf 7121298999747529801888) (lf 1062934181702746126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203907735787) (lf 3244397)) (node (node (lf 10773348927599370633220) (lf 792721503333777440) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 14698586323) (lf 8781370839695903424538) (lf 14698586323) (lf 14698586323)) (lf 2023639) (lf 109963243552820))) (node (node (node (lf 73733) (lf 1080959579355201576) (lf 73733) (lf 73733)) (node (lf 417811) (lf 1112511167039520838) (lf 417811) (lf 417811)) (node (lf 9371954918371161194702) (lf 7305757426680649449520) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9482770506747171569856)) (node (node (lf 2080579607) (lf 123158725558324) (lf 2080579607) (lf 2080579607)) (node (lf 68723570810925) (lf 7305703361494888349704) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835899561) (lf 1071965570347958342) (lf 136904835899561) (lf 136904835899561)) (lf 3522881)) (node (node (lf 52229017165839) (lf 999873890375589896) (lf 52229017165839) (lf 52229017165839)) (node (lf 12027664488512300269574) (lf 990888681219162126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 141303419347177) (lf 3424633)) (node (node (lf 3825541129) (lf 1044923081459916832) (lf 3825541129) (lf 3825541129)) (node (lf 6376054855) (lf 8781496940485470027802) (lf 6376054855) (lf 6376054855)) (lf 16980599019) (lf 1135032460087623780))) (node (node (node (lf 9740061028098481635332) (lf 900825489865179176) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564851) (lf 140749501890640) (lf 1564851) (lf 1564851)) (node (lf 15504023779) (lf 1044931877553176624) (lf 15504023779) (lf 15504023779)) (lf 3260687)) (node (node (lf 12416458905) (lf 16107962568) (lf 12416458905) (lf 12416458905)) (node (lf 9298023808194401632412) (lf 891787498379329544) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906726115) (lf 1044956066809086032) (lf 15906726115) (lf 15906726115)) (lf 3260753)) (node (node (lf 1318945) (lf 135802302988302) (lf 1318945) (lf 1318945)) (node (lf 876623) (lf 999907975236206606) (lf 876623) (lf 876623)) (lf 2023603) (lf 810740296400142376)) (node (node (lf 15772115117) (lf 891811144321777712) (lf 15772115117) (lf 15772115117)) (node (lf 1549304248285167640) (lf 8781641055673546145818) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 114852675792889672658419772) (lf 123158725328920))) (node (node (node (lf 900812294652502150) (lf 1117015864165466152) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3825541145) (lf 792708304429236232) (lf 3825541145) (lf 3825541145)) (node (lf 57731273482311) (lf 8781713125362212110384) (lf 57731273482311) (lf 57731273482311)) (lf 3326241)) (node (node (lf 981886983952621714) (lf 139654084690046) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325179) (lf 8781641045777941495816) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091565) (lf 8781650099156684619868) (lf 139104396091565) (lf 139104396091565)) (lf 3244383)) (node (node (lf 123705863938193) (lf 806241100657721370) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449731143) (lf 1044957166320730126) (lf 7449731143) (lf 7449731143)) (lf 16712114389) (lf 123155504037912)) (node (node (lf 12685025453) (lf 1044931878560006192) (lf 12685025453) (lf 12685025453)) (node (lf 14967070875) (lf 846764696245076000) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634747966) (lf 8412471988117571960860)))) (node (node (node (node (lf 90119) (lf 900818892124225566) (lf 90119) (lf 90119)) (node (lf 1369129474381414440) (lf 999902479355985980) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1135030266232471708) (lf 8191345248612301635616) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304359002305)) (node (node (lf 10109185075051814371347) (lf 1080969475228434476) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35738222026797) (lf 9445426594857286320136) (lf 35738222026797) (lf 35738222026797)) (node (lf 57731273498665) (lf 8560289152679581302844) (lf 57731273498665) (lf 57731273498665)) (lf 3309881)) (node (node (lf 121508719763613) (lf 891787497708085256) (lf 121508719763613) (lf 121508719763613)) (node (lf 9445602264933327044768) (lf 846764694902669326) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9372026984762366017742) (lf 3162479)) (node (node (lf 11745435815) (lf 1112492472791433248) (lf 11745435815) (lf 11745435815)) (node (lf 1744981) (lf 8117360110635189665818) (lf 1744981) (lf 1744981)) (lf 113643749955258445950943288) (lf 1135006071808557108))) (node (node (node (lf 2617319431) (lf 8412526037910170271784) (lf 2617319431) (lf 2617319431)) (node (lf 1466515) (lf 1153057307581481030) (lf 1466515) (lf 1466515)) (node (lf 9371954918370892693662) (lf 8560136023695180660784) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195139)) (node (node (lf 14429659287) (lf 1008922877246472250) (lf 14429659287) (lf 14429659287)) (node (lf 95509714830349899919622172) (lf 8560081958509419560968) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136904835670185) (lf 8707854103567829532742) (lf 136904835670185) (lf 136904835670185)) (lf 3227975)) (node (node (lf 52231030431759) (lf 1112516660436992008) (lf 52231030431759) (lf 52231030431759)) (node (lf 127007083520135) (lf 1071953475719790606) (lf 127007083520135) (lf 127007083520135)) (lf 1085498367919587504) (lf 3219847)) (node (node (lf 128104984289447) (lf 1062947929088426016) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609976631495) (lf 8191246166121964421146) (lf 122609976631495) (lf 122609976631495)) (lf 17114816699) (lf 7084252369413516525592))) (node (node (node (lf 1188972293469052932) (lf 1080969474959999016) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1564823) (lf 1112516666074136668) (lf 1564823) (lf 1564823)) (node (lf 1053968771944571042) (lf 8191345257408394657840) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3162395)) (node (node (lf 17044376608787) (lf 139654084493438) (lf 17044376608787) (lf 17044376608787)) (node (lf 4362592287) (lf 8707754990291166740488) (lf 4362592287) (lf 4362592287)) (node (lf 16846282987) (lf 1044957166320730192) (lf 16846282987) (lf 16846282987)) (lf 3227993)) (node (node (lf 35736342732825) (lf 16576544782) (lf 35736342732825) (lf 35736342732825)) (node (lf 745483) (lf 1153030364848504846) (lf 745483) (lf 745483)) (lf 1859795) (lf 864783491928686632)) (node (node (lf 128655344107682) (lf 98418102501424) (lf 128655344107682) (lf 128655344107682)) (node (lf 6376104027) (lf 8781695098869074690074) (lf 6376104027) (lf 6376104027)) (lf 141304224719085) (lf 1117015863091724312))) (node (node (node (lf 11611119761) (lf 1135039058768003112) (lf 11611119761) (lf 11611119761)) (node (lf 12953526453) (lf 990866690986328072) (lf 12953526453) (lf 12953526453)) (node (lf 61029808136231) (lf 8191246184813662093372) (lf 61029808136231) (lf 61029808136231)) (lf 3326245)) (node (node (lf 51131384569883) (lf 1080990369707769956) (lf 51131384569883) (lf 51131384569883)) (node (lf 1581121) (lf 8707908112678497615880) (lf 1581121) (lf 1581121)) (node (lf 1135039063399415980) (lf 8707908159957497610334) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3514795)) (node (node (lf 8265006124671624773784) (lf 891797393312735258) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7449731087) (lf 1071984262045827086) (lf 7449731087) (lf 7449731087)) (lf 16980549813) (lf 131951865495580)) (node (node (lf 26941189316623) (lf 1112518862144634928) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725718605853) (lf 8707709967489032486944) (lf 68725718605853) (lf 68725718605853)) (lf 141304358887615) (lf 9297969746852769595420)))) (node (node (node (node (lf 286731) (lf 131954818400286) (lf 286731) (lf 286731)) (node (lf 106114751766697) (lf 1112518862949941308) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825364418591) (lf 9445723845626832846880) (lf 69825364418591) (lf 69825364418591)) (lf 141304224751809)) (node (node (lf 10403111059) (lf 131956429127724) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504349) (lf 720650712538939400) (lf 33539064504349) (lf 33539064504349)) (node (lf 1621361843598295080) (lf 8781695117560772362300) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3522875)) (node (node (lf 14832607389) (lf 74772159815688) (lf 14832607389) (lf 14832607389)) (node (lf 811075) (lf 999887084514967566) (lf 811075) (lf 811075)) (lf 9372026984762097385646) (lf 3359091)) (node (node (lf 15503581351) (lf 1112497970349654048) (lf 15503581351) (lf 15503581351)) (node (lf 14832804051) (lf 8781442897289941483546) (lf 14832804051) (lf 14832804051)) (lf 1121531563521933496) (lf 1135009370343440442))) (node (node (node (lf 4764852231) (lf 9371756729744811786280) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675520925874) (lf 135804584968272) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 141302345474209) (lf 891809488611885104) (lf 141302345474209) (lf 141302345474209)) (lf 3211529)) (node (node (lf 14429708439) (lf 131954818678848) (lf 14429708439) (lf 14429708439)) (node (lf 103916399665325) (lf 7305757404690416893960) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925227) (lf 8707863110767084290118) (lf 1925227) (lf 1925227)) (lf 3162443)) (node (node (lf 122606352326807) (lf 1071955126732570632) (lf 122606352326807) (lf 122606352326807)) (node (lf 1035945575462789254) (lf 990895278289027086) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 811091) (lf 3539325)) (node (node (lf 1044936280432255142) (lf 1071944680231256096) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1108003719927611542) (lf 990876586591518746) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68727732019293) (lf 9150296712871999160344))) (node (node (node (lf 110511187370119) (lf 123158725460008) (lf 110511187370119) (lf 110511187370119)) (node (lf 9076653869361316282518) (lf 1153057309057876060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7852630117) (lf 9445723854422925869104) (lf 7852630117) (lf 7852630117)) (lf 3326235)) (node (node (lf 85232590957989897477251082) (lf 1026943874704900182) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523341871) (lf 999873890375827464) (lf 8523341871) (lf 8523341871)) (node (lf 1941613) (lf 1062977062656868432) (lf 1941613) (lf 1941613)) (lf 3178845)) (node (node (lf 1297071879269629976) (lf 135805524606990) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1925339) (lf 129749620490254) (lf 1925339) (lf 1925339)) (lf 8389599349) (lf 1116985074618228776)) (node (node (lf 7315267629) (lf 990890336124108848) (lf 7315267629) (lf 7315267629)) (node (lf 6376087579) (lf 792721500716531744) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345131228) (lf 1008893188418813980))) (node (node (node (lf 11544002704) (lf 9372080988917983051816) (lf 11544002704) (lf 11544002704)) (node (lf 12953526425) (lf 1071931485486956552) (lf 12953526425) (lf 12953526425)) (node (lf 108203214782563297027211302) (lf 9445624781828193304636) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211569)) (node (node (lf 10805813403) (lf 16576544819) (lf 10805813403) (lf 10805813403)) (node (lf 70922862567473) (lf 9445795890026731372552) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826438324327) (lf 9445795942803289505896) (lf 69826438324327) (lf 69826438324327)) (lf 3539303)) (node (node (lf 1859747) (lf 990890334647713818) (lf 1859747) (lf 1859747)) (node (lf 22549241934) (lf 6493974574551758274586) (lf 22549241934) (lf 22549241934)) (lf 2023543) (lf 131951999713310)) (node (node (lf 61027123585039) (lf 1153018270220443696) (lf 61027123585039) (lf 61027123585039)) (node (lf 1567320846287716380) (lf 8117459193125526880288) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 9445881518900173848766) (lf 9297996768450533867548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900885805629480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8855301943827497320592) (lf 135802974240838) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202833862875) (lf 9445732852826087604256) (lf 140202833862875) (lf 140202833862875)) (lf 141303956250817)) (node (node (lf 116558702772370) (lf 131956429144110) (lf 116558702772370) (lf 116558702772370)) (node (lf 35738221977629) (lf 8707583853505326350344) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108608659625) (lf 990900775847329862) (lf 128108608659625) (lf 128108608659625)) (lf 3350935)) (node (node (lf 34636831121435) (lf 990866690986631176) (lf 34636831121435) (lf 34636831121435)) (node (lf 1867976) (lf 1153009474127265806) (lf 1867976) (lf 1867976)) (lf 132507192107185) (lf 3539315)) (node (node (lf 57727112241161) (lf 990890335050367008) (lf 57727112241161) (lf 57727112241161)) (node (lf 2007253) (lf 8117414153830718210074) (lf 2007253) (lf 2007253)) (lf 8389615675) (lf 16107765904))) (node (node (node (lf 13355901063) (lf 1080966176425066536) (lf 13355901063) (lf 13355901063)) (node (lf 1564857) (lf 135805524607056) (lf 1564857) (lf 1564857)) (node (lf 140752589668512) (lf 8781541988576371720240) (lf 140752589668512) (lf 140752589668512)) (lf 3326217)) (node (node (lf 3825475609) (lf 1144037463540351040) (lf 3825475609) (lf 3825475609)) (node (lf 139100905971885) (lf 8560136001704948105224) (lf 139100905971885) (lf 139100905971885)) (node (lf 7449960547) (lf 8781695123058330501190) (lf 7449960547) (lf 7449960547)) (lf 3342667)) (node (node (lf 8191210140627843104918) (lf 98418102239246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147913) (lf 1071960072789655566) (lf 128106595147913) (lf 128106595147913)) (lf 2007267) (lf 3277185)) (node (node (lf 11745468579) (lf 846775148047990832) (lf 11745468579) (lf 11745468579)) (node (lf 8120885273) (lf 1071941381092147226) (lf 8120885273) (lf 8120885273)) (lf 70926889492541) (lf 900818891721572376))) (node (node (node (lf 110512261243017) (lf 1080980470076440616) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639541) (lf 1071986465699643500) (lf 8120639541) (lf 8120639541)) (node (lf 16443580645) (lf 9445732861622180626480) (lf 16443580645) (lf 16443580645)) (lf 3211553)) (node (node (lf 837756402579759250) (lf 131956697989220) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953575583) (lf 1152996279988125704) (lf 12953575583) (lf 12953575583)) (node (lf 1639378441399517228) (lf 1153051255569743952) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3293533)) (node (node (lf 123705863954585) (lf 720660606197432346) (lf 123705863954585) (lf 123705863954585)) (node (lf 6376005711) (lf 1044956066809085966) (lf 6376005711) (lf 6376005711)) (lf 8389566549) (lf 16107765827)) (node (node (lf 15906250925) (lf 999897535378866224) (lf 15906250925) (lf 15906250925)) (node (lf 16846135515) (lf 8707655924293503942688) (lf 16846135515) (lf 16846135515)) (lf 9335178535360133824700) (lf 6862945485923151052828))) (node (node (node (lf 9961593097067773902854) (lf 7084360466799689891884) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11585104751533025091634) (lf 6936669400828223897608) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 131407143526599) (lf 1062952873400860732) (lf 131407143526599) (lf 131407143526599)) (lf 3326257)) (node (node (lf 12684861595) (lf 806232303356608520) (lf 12684861595) (lf 12684861595)) (node (lf 96718788228421268288241712) (lf 891797393312530446) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13503584176538450182222) (lf 3342697)) (node (node (lf 10773132750418941853700) (lf 1112518860668239898) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 22549241934) (lf 8117288053041151606810) (lf 22549241934) (lf 22549241934)) (lf 974935) (lf 131952670801960)) (node (node (lf 131404458762415) (lf 1112497972228702268) (lf 131404458762415) (lf 131404458762415)) (node (lf 139103322218709) (lf 8781541979780278698016) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841345) (lf 123158725361692))))) (node (node (node (node (node (lf 155653) (lf 1080956280149180446) (lf 155653) (lf 155653)) (node (lf 35737416622125) (lf 990895284127760444) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008927827197329564) (lf 1062937480238071840) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304359002361)) (node (node (lf 11879587985) (lf 9297996777246626889772) (lf 11879587985) (lf 11879587985)) (node (lf 9224227824150620029082) (lf 8559982879317617229832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076843046387410583718) (lf 8707854098070271393852) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424567)) (node (node (lf 14832378013) (lf 846775145363636232) (lf 14832378013) (lf 14832378013)) (node (lf 9445602264933595545776) (lf 1071941381091704846) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140203907735759) (lf 3260781)) (node (node (lf 6912548903) (lf 1112485875721568288) (lf 6912548903) (lf 6912548903)) (node (lf 14295916691) (lf 6936768489915630878746) (lf 14295916691) (lf 14295916691)) (lf 2039929) (lf 963869285968166964))) (node (node (node (lf 1105927) (lf 6862999535715749363752) (lf 1105927) (lf 1105927)) (node (lf 1482931) (lf 1044943977214443590) (lf 1482931) (lf 1482931)) (node (lf 8265145767599913156766) (lf 846773492338098224) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9482770506746634698944)) (node (node (lf 5838675991) (lf 1135030263480287284) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810909) (lf 792708306576998408) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108474212521) (lf 1153030364848586822) (lf 128108474212521) (lf 128108474212521)) (lf 3547567)) (node (node (lf 34636696870927) (lf 999897532694511624) (lf 34636696870927) (lf 34636696870927)) (node (lf 12027736546106338197510) (lf 999895880608120846) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507057856689) (lf 3449251)) (node (node (lf 7046766601) (lf 1044933530578911264) (lf 7046766601) (lf 7046766601)) (node (lf 5839052823) (lf 9445579727140221845530) (lf 5839052823) (lf 5839052823)) (lf 16980599003) (lf 138554572406908))) (node (node (node (lf 1188963496369373188) (lf 7822284270745919422504) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466535) (lf 140754065293392) (lf 1466535) (lf 1466535)) (node (lf 15772459235) (lf 1062946276331094064) (lf 15772459235) (lf 15772459235)) (lf 3293455)) (node (node (lf 12416393353) (lf 136354475868280) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808193998979228) (lf 8117459179931387346952) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16846266603) (lf 1062970465587003472) (lf 16846266603) (lf 16846266603)) (lf 3293521)) (node (node (lf 18144022470681) (lf 108863664209934) (lf 18144022470681) (lf 18144022470681)) (node (lf 647179) (lf 1044943972181000206) (lf 647179) (lf 647179)) (lf 2056419) (lf 837761893560287243)) (node (node (lf 102266259734690) (lf 891809491229130800) (lf 102266259734690) (lf 102266259734690)) (node (lf 189124053745688) (lf 8560289133987883630618) (lf 189124053745688) (lf 189124053745688)) (lf 114852675792889672658288700) (lf 1135017067461705752))) (node (node (node (lf 900812294652559497) (lf 1135030262674980904) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639529) (lf 846751500762988552) (lf 8120639529) (lf 8120639529)) (node (lf 61029942616135) (lf 9445795912016963928112) (lf 61029942616135) (lf 61029942616135)) (lf 3195173)) (node (node (lf 1286173) (lf 1135043460572610680) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 8560289124092278980616) (lf 12819226783) (lf 12819226783)) (node (lf 139104127590573) (lf 9445732885811436437596) (lf 139104127590573) (lf 139104127590573)) (lf 3277151)) (node (node (lf 123708011454621) (lf 1112485875318915098) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302181903) (lf 1062971565098647566) (lf 5302181903) (lf 5302181903)) (lf 16712114357) (lf 131951597060120)) (node (node (lf 15906250925) (lf 1062946276330856496) (lf 15906250925) (lf 15906250925)) (node (lf 14698569883) (lf 8117414157129253093408) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634616894) (lf 1080956280014962716)))) (node (node (node (node (lf 155655) (lf 7822284265248361283614) (lf 155655) (lf 155655)) (node (lf 106114751783081) (lf 1062952873400696883) (lf 106114751783081) (lf 106114751783081)) (node (lf 1826911) (lf 8560280130087163756576) (lf 1826911) (lf 1826911)) (lf 141304358969569)) (node (node (lf 1237139) (lf 9298023798844391161900) (lf 1237139) (lf 1237139)) (node (lf 35738222026781) (lf 6493974564656153624584) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621361843598311524) (lf 8707863105269526151228) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3359035)) (node (node (lf 1548445) (lf 891811141637423112) (lf 1548445) (lf 1548445)) (node (lf 9445602263833815416992) (lf 891800691847462926) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9372026984762366017710) (lf 3285391)) (node (node (lf 11342766215) (lf 891800691847618592) (lf 11342766215) (lf 11342766215)) (node (lf 6241820755) (lf 8191147086930162090010) (lf 6241820755) (lf 6241820755)) (lf 141303956185273) (lf 1144013271063314484))) (node (node (node (lf 4764803079) (lf 1080962877890134056) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 120958292295760) (lf 1482805) (lf 1482805)) (node (lf 141302345490653) (lf 8707709976285125509168) (lf 141302345490653) (lf 141302345490653)) (lf 3318163)) (node (node (lf 10671546515) (lf 1026943872825851962) (lf 10671546515) (lf 10671546515)) (node (lf 95509714816837451367415836) (lf 8707655911099364409352) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9150666052579048063176) (lf 8781641079862801956934) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260743)) (node (node (lf 86441664369572614550798358) (lf 1062947927477813256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035945575865450695) (lf 1153018270220419086) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1153054011731837104) (lf 3375485)) (node (node (lf 128105521225897) (lf 1112518861070893088) (lf 128105521225897) (lf 128105521225897)) (node (lf 122609976533143) (lf 8560181047596826542106) (lf 122609976533143) (lf 122609976533143)) (lf 16846250171) (lf 1008892088638734360))) (node (node (node (lf 84122371432583) (lf 9150449844055423057960) (lf 84122371432583) (lf 84122371432583)) (node (lf 2023615) (lf 1112518865097424988) (lf 2023615) (lf 2023615)) (node (lf 1876069) (lf 8560280138883256778800) (lf 1876069) (lf 1876069)) (lf 3195163)) (node (node (lf 32437673631771) (lf 1008923978502946900) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523358271) (lf 8781541966586139164680) (lf 8523358271) (lf 8523358271)) (node (lf 1958123) (lf 1062971565098647632) (lf 1958123) (lf 1958123)) (lf 3277145)) (node (node (lf 10625612834976808796184) (lf 127555362160654) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12175328519692063621130) (lf 120952453726222) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1859763) (lf 131952669949963)) (node (node (lf 128655344124066) (lf 96765009854512) (lf 128655344124066) (lf 128655344124066)) (node (lf 6241869907) (lf 8781713113267584204826) (lf 6241869907) (lf 6241869907)) (lf 141304224719069) (lf 1080989265095852056))) (node (node (node (lf 11544002704) (lf 1144046258022760488) (lf 11544002704) (lf 11544002704)) (node (lf 12416622745) (lf 999873890375286792) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563847118798886) (lf 8560181066288524214332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440943)) (node (node (lf 51131384602653) (lf 1117024664285020260) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738356162593) (lf 8781695088973470040072) (lf 35738356162593) (lf 35738356162593)) (node (lf 1135037413930598572) (lf 8781695136252470034526) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408231)) (node (node (lf 1335331) (lf 1112497969947000858) (lf 1335331) (lf 1335331)) (node (lf 14966972615) (lf 1153049056546455566) (lf 14966972615) (lf 14966972615)) (lf 16443547861) (lf 1134992877669023772)) (node (node (lf 34637904994319) (lf 1071953475719815216) (lf 34637904994319) (lf 34637904994319)) (node (lf 68725718556701) (lf 8781496943784004911136) (lf 68725718556701) (lf 68725718556701)) (lf 140204578824415) (lf 7084387479601361141788)))) (node (node (node (node (lf 286739) (lf 131956429013022) (lf 286739) (lf 286739)) (node (lf 106114751766673) (lf 1071960072789655603) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913288357382577635406) (lf 8560289137286418513952) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 141304224686305)) (node (node (lf 14295474329) (lf 1135030262943416364) (lf 14295474329) (lf 14295474329)) (node (lf 68723570860085) (lf 8117288043145546956808) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789404901) (lf 8781713131959281877052) (lf 132506789404901) (lf 132506789404901)) (lf 3195197)) (node (node (lf 1302559) (lf 98415418146824) (lf 1302559) (lf 1302559)) (node (lf 15369674953) (lf 1044923081459761166) (lf 15369674953) (lf 15369674953)) (lf 9372022478413690945710) (lf 3391859)) (node (node (lf 1384489) (lf 98417028759584) (lf 1384489) (lf 1384489)) (node (lf 1745107) (lf 9445525683944693301274) (lf 1745107) (lf 1745107)) (lf 8523849851) (lf 131954281414720))) (node (node (node (lf 4764917767) (lf 7084387486198430908456) (lf 4764917767) (lf 4764917767)) (node (lf 516153) (lf 127555362160720) (lf 516153) (lf 516153)) (node (lf 140752589668572) (lf 8117459201921619902512) (lf 140752589668572) (lf 140752589668572)) (lf 3227913)) (node (node (lf 1253401) (lf 131956429291584) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 846751502105542664) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449976939) (lf 8781650087062056714310) (lf 7449976939) (lf 7449976939)) (lf 3195211)) (node (node (lf 122608365609119) (lf 84665818103822) (lf 122608365609119) (lf 122608365609119)) (node (lf 1035945575865442438) (lf 999902477677985806) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 811059) (lf 3359103)) (node (node (lf 1044931881915957384) (lf 1112519960582537248) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1108007568553853078) (lf 999883785980477466) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 68727732019261) (lf 1080956279746527256))) (node (node (node (lf 92919001391241) (lf 131954818482216) (lf 92919001391241) (lf 92919001391241)) (node (lf 1515577) (lf 1071984262045827123) (lf 1515577) (lf 1515577)) (node (lf 15638241507) (lf 8560289146082511536176) (lf 15638241507) (lf 15638241507)) (lf 3440925)) (node (node (lf 85232590957988797898440714) (lf 131956429471830) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8523341855) (lf 1044909887320621064) (lf 8523341855) (lf 8523341855)) (node (lf 68726792478821) (lf 1071984262045827152) (lf 68726792478821) (lf 68726792478821)) (lf 3195229)) (node (node (lf 1297071879269613592) (lf 130849266098190) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 15705260238) (lf 130849266335758) (lf 15705260238) (lf 15705260238)) (lf 8121131093) (lf 131952938418187)) (node (node (lf 59927477755949) (lf 990888683031461936) (lf 59927477755949) (lf 59927477755949)) (node (lf 104576584825608357357961242) (lf 8117360113933724549152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345131196) (lf 1080950782456741916))) (node (node (node (lf 1409180) (lf 8486285994806401679404) (lf 1409180) (lf 1409180)) (node (lf 12416524441) (lf 1152996279987585032) (lf 12416524441) (lf 12416524441)) (node (lf 131407277777123) (lf 990895278289190972) (lf 131407277777123) (lf 131407277777123)) (lf 3244337)) (node (node (lf 1286299) (lf 98415417606152) (lf 1286299) (lf 1286299)) (node (lf 70922862567457) (lf 720660604922314766) (lf 70922862567457) (lf 70922862567457)) (node (lf 61030076833839) (lf 9445804950002544263272) (lf 61030076833839) (lf 61030076833839)) (lf 3211625)) (node (node (lf 3020234787) (lf 1112510064575086618) (lf 3020234787) (lf 3020234787)) (node (lf 22549241934) (lf 6936696432321592819738) (lf 22549241934) (lf 22549241934)) (lf 991351) (lf 864783497096069160)) (node (node (lf 11142328850567662002214) (lf 1153019922709741616) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12839492372788973043740) (lf 8191246169420499304480) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9408965512754617893054) (lf 1008911880116764700)))) (node (node (node (node (lf 1335431) (lf 8412490009113151242280) (lf 1335431) (lf 1335431)) (node (lf 434227) (lf 990900781685899334) (lf 434227) (lf 434227)) (node (lf 140202833862863) (lf 8707908125872637149216) (lf 140202833862863) (lf 140202833862863)) (lf 141303419248833)) (node (node (lf 116560313385106) (lf 1008908583192444980) (lf 116560313385106) (lf 116560313385106)) (node (lf 68723839311925) (lf 8781370829800298774536) (lf 68723839311925) (lf 68723839311925)) (node (lf 132506789388489) (lf 999907975236288582) (lf 132506789388489) (lf 132506789388489)) (lf 3375425)) (node (node (lf 52229017165851) (lf 990890333439754248) (lf 52229017165851) (lf 52229017165851)) (node (lf 1867988) (lf 846773490995822606) (lf 1867988) (lf 1867988)) (lf 141303419363561) (lf 3252619)) (node (node (lf 3825606697) (lf 990879886938439712) (lf 3825606697) (lf 3825606697)) (node (lf 1761367) (lf 8191201130125690634266) (lf 1761367) (lf 1761367)) (lf 8523833435) (lf 131955757809750))) (node (node (node (lf 13356032135) (lf 9150422822457658785832) (lf 13356032135) (lf 13356032135)) (node (lf 1515687) (lf 130849266335795) (lf 1515687) (lf 1515687)) (node (lf 140752589652128) (lf 9445624775231123537968) (lf 140752589652128) (lf 140752589652128)) (lf 3162383)) (node (node (lf 10805780631) (lf 1135039060378615872) (lf 10805780631) (lf 10805780631)) (node (lf 7084401006900703232156) (lf 8707709954294892953608) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8255299691) (lf 9445777909713082318918) (lf 8255299691) (lf 8255299691)) (lf 3178833)) (node (node (lf 999903581619609754) (lf 135801497583630) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15638012041) (lf 1153024867290284046) (lf 15638012041) (lf 15638012041)) (lf 2007251) (lf 3309953)) (node (node (lf 12550791341) (lf 846773494955343920) (lf 12550791341) (lf 12550791341)) (node (lf 8120868889) (lf 8191345245313766752282) (lf 8120868889) (lf 8120868889)) (lf 70926889361469) (lf 7084387477402337886232))) (node (node (node (lf 756688309946753158) (lf 1008923975550156840) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 4362543145) (lf 1112519965682810988) (lf 4362543145) (lf 4362543145)) (node (lf 16443613413) (lf 8707908134668730171440) (lf 16443613413) (lf 16443613413)) (lf 3244321)) (node (node (lf 981871590655615122) (lf 131956832206950) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114341567) (lf 8191345235418162102280) (lf 17114341567) (lf 17114341567)) (node (lf 13429788191944845590572) (lf 1153052355081388112) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342685)) (node (node (lf 123705863954577) (lf 806232304564568090) (lf 123705863954577) (lf 123705863954577)) (node (lf 7449747535) (lf 1062970465587003406) (lf 7449747535) (lf 7449747535)) (lf 8389566517) (lf 16107962379)) (node (node (lf 1548461) (lf 999895882286219312) (lf 1548461) (lf 1548461)) (node (lf 14832853147) (lf 8781442900588476366880) (lf 14832853147) (lf 14832853147)) (lf 9445872510601273245884) (lf 7084306414808068325404))) (node (node (node (lf 9961593105863866925062) (lf 1008905284120641580) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 94905178124558541550665754) (lf 7305604282303086018568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407143526567) (lf 1071960072789819452) (lf 131407143526567) (lf 131407143526567)) (lf 3375413)) (node (node (lf 14832345243) (lf 1112477078017802248) (lf 14832345243) (lf 14832345243)) (node (lf 96718788228421268288241696) (lf 84667764260878) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13503516619794991923246) (lf 3441003)) (node (node (lf 10773348927599370633250) (lf 1071941381091909658) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 2752593) (lf 8191075029336124031002) (lf 2752593) (lf 2752593)) (lf 2040055) (lf 1134999474738790440)) (node (node (lf 16040452263) (lf 103359462211635) (lf 16040452263) (lf 16040452263)) (node (lf 123709890928797) (lf 9445624766435030515744) (lf 123709890928797) (lf 123709890928797)) (lf 70927023808577) (lf 1135017067730141212))))) (node (node (node (node (node (lf 286725) (lf 1008900885134540830) (lf 286725) (lf 286725)) (node (lf 1369121227842879528) (lf 1112510066856788028) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1135030266232520860) (lf 1071944679627030560) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304359002353)) (node (node (lf 96767761850504) (lf 900825490133614636) (lf 96767761850504) (lf 96767761850504)) (node (lf 1548349) (lf 8707556831907562078216) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 8781641074365243818044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473719)) (node (node (lf 12684894365) (lf 846751504722788360) (lf 12684894365) (lf 12684894365)) (node (lf 9445602264933595545760) (lf 1153006175592333326) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 140203773485231) (lf 3309933)) (node (node (lf 6912598055) (lf 846764694902824992) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 7305703371390492999706) (lf 14430134419) (lf 14430134419)) (lf 8121131113) (lf 131953476108340))) (node (node (node (lf 1006706695) (lf 7084360464600666636328) (lf 1006706695) (lf 1006706695)) (node (lf 1532083) (lf 1112518863621029958) (lf 1532083) (lf 1532083)) (node (lf 9371954918371161194654) (lf 8117414165925346115632) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9482761497348356702400)) (node (node (lf 5838725143) (lf 1008911882130030650) (lf 5838725143) (lf 5838725143)) (node (lf 68723570745373) (lf 8117360100739585015816) (lf 68723570745373) (lf 68723570745373)) (node (lf 136905372803273) (lf 8191345269503022563398) (lf 136905372803273) (lf 136905372803273)) (lf 3162439)) (node (node (lf 52228882915343) (lf 1112511162878771208) (lf 52228882915343) (lf 52228882915343)) (node (lf 98531217821735768159698950) (lf 1044931877552914446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 141303419347121) (lf 3473785)) (node (node (lf 57727649128457) (lf 1044923082466983968) (lf 57727649128457) (lf 57727649128457)) (node (lf 52232641470535) (lf 891797393983979546) (lf 52232641470535) (lf 52232641470535)) (lf 16980598971) (lf 139654084034686))) (node (node (node (lf 1188972292462395396) (lf 7896071247040891846696) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466519) (lf 999920075568562268) (lf 1466519) (lf 1466519)) (node (lf 15369789603) (lf 1071953475720052784) (lf 15369789603) (lf 15369789603)) (lf 3326223)) (node (node (lf 828750302635278472) (lf 138553499123836) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362592315) (lf 8191246156226359771144) (lf 4362592315) (lf 4362592315)) (node (lf 1941739) (lf 1071977664975962192) (lf 1941739) (lf 1941739)) (lf 3342673)) (node (node (lf 35736342749213) (lf 135802974158862) (lf 35736342749213) (lf 35736342749213)) (node (lf 876611) (lf 1062958370958917646) (lf 876611) (lf 876611)) (lf 2056403) (lf 837761894164414504)) (node (node (lf 128654538801314) (lf 1112497971423395888) (lf 128654538801314) (lf 128654538801314)) (node (lf 189124053729304) (lf 8707863086577828479002) (lf 189124053729304) (lf 189124053729304)) (lf 141304224768237) (lf 1008922874964770840))) (node (node (node (lf 122891) (lf 1080989266169593896) (lf 122891) (lf 122891)) (node (lf 8120639513) (lf 891787497707782152) (lf 8120639513) (lf 8120639513)) (node (lf 57731273252903) (lf 891816085681651772) (lf 57731273252903) (lf 57731273252903)) (lf 3227941)) (node (node (lf 33537319477275) (lf 1144050659827368056) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325167) (lf 8707863076682223829000) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399416036) (lf 8781695135152958406748) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3318163)) (node (node (lf 123705863905425) (lf 846775146571595802) (lf 123705863905425) (lf 123705863905425)) (node (lf 7449862223) (lf 1071978764487606286) (lf 7449862223) (lf 7449862223)) (lf 16980549861) (lf 864776900026302492)) (node (node (lf 15906349229) (lf 1062947930162167856) (lf 15906349229) (lf 15906349229)) (node (lf 16846119067) (lf 8191201133424225517600) (lf 16846119067) (lf 16846119067)) (lf 141304358985967) (lf 9297915703657241051164)))) (node (node (node (node (lf 286727) (lf 9150449838557864919070) (lf 286727) (lf 286727)) (node (lf 106114751783057) (lf 1062952878165819452) (lf 106114751783057) (lf 106114751783057)) (node (lf 52232909938719) (lf 8707854082677108604960) (lf 52232909938719) (lf 52232909938719)) (lf 141304358904001)) (node (node (lf 1269907) (lf 123158725492780) (lf 1269907) (lf 1269907)) (node (lf 68723839311931) (lf 6936696422425988169736) (lf 68723839311931) (lf 68723839311931)) (node (lf 1621353597059760168) (lf 8781650081564498575420) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3391803)) (node (node (lf 1810589) (lf 891787500996575240) (lf 1810589) (lf 1810589)) (node (lf 581699) (lf 87966299193358) (lf 581699) (lf 581699)) (lf 8855513644349823500462) (lf 3309935)) (node (node (lf 15503532199) (lf 891811143248035872) (lf 15503532199) (lf 15503532199)) (node (lf 7852499029) (lf 8560081968405024210970) (lf 7852499029) (lf 7852499029)) (lf 1153058410315284712) (lf 864793392700719162))) (node (node (node (lf 1543626759) (lf 9150395800859894513704) (lf 1543626759) (lf 1543626759)) (node (lf 7852204085) (lf 135804450734160) (lf 7852204085) (lf 7852204085)) (node (lf 123710025212065) (lf 8781496952580097933360) (lf 123710025212065) (lf 123710025212065)) (lf 3383707)) (node (node (lf 14429642899) (lf 1135030263882940474) (lf 14429642899) (lf 14429642899)) (node (lf 95509714830349899516968988) (lf 8781442887394336833544) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8855486620552901755048) (lf 9445723866517553774662) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293511)) (node (node (lf 88521357615255) (lf 1112518859460280328) (lf 88521357615255) (lf 88521357615255)) (node (lf 963883583378350214) (lf 891816085010481166) (lf 963883583378350214) (lf 963883583378350214)) (lf 1153054011731804336) (lf 3391869)) (node (node (lf 128104984289417) (lf 1071944679626792992) (lf 128104984289417) (lf 128104984289417)) (node (lf 1108007568553951430) (lf 8707755000186771390490) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846119099) (lf 7822131139562495524888))) (node (node (node (lf 92918464454791) (lf 9298023796645367906344) (lf 92918464454791) (lf 92918464454791)) (node (lf 1368215) (lf 1071977664975962163) (lf 1368215) (lf 1368215)) (node (lf 7315693667) (lf 8707854091473201627184) (lf 7315693667) (lf 7315693667)) (lf 3244315)) (node (node (lf 50029859659795) (lf 131956429455444) (lf 50029859659795) (lf 50029859659795)) (node (lf 8523341883) (lf 9445624753240890982408) (lf 8523341883) (lf 8523341883)) (node (lf 1925347) (lf 1071978764487606352) (lf 1925347) (lf 1925347)) (lf 3490139)) (node (node (lf 1297054836638056472) (lf 135805256138766) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1794255) (lf 122052099571726) (lf 1794255) (lf 1794255)) (lf 1728691) (lf 131952670171176)) (node (node (lf 1417261) (lf 135801497845808) (lf 1417261) (lf 1417261)) (node (lf 8255152219) (lf 6936768493214165762080) (lf 8255152219) (lf 8255152219)) (lf 141304224653533) (lf 7084261378811794538524))) (node (node (node (lf 1278096) (lf 9298275998224501112872) (lf 1278096) (lf 1278096)) (node (lf 16711622837) (lf 1044909887320080392) (lf 16711622837) (lf 16711622837)) (node (lf 108203214755541699262988326) (lf 8707755018878469062716) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3522863)) (node (node (lf 1279055281669775386) (lf 1135039062794535012) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 35738222010401) (lf 9445777875628221857800) (lf 35738222010401) (lf 35738222010401)) (node (lf 1135039063399366828) (lf 8781713150650979549278) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424615)) (node (node (lf 319523) (lf 98416626106394) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 1071986461069115406) (lf 16040714439) (lf 16040714439)) (lf 16443547829) (lf 109961767157790)) (node (node (lf 61026184060943) (lf 1071955129416925232) (lf 61026184060943) (lf 61026184060943)) (node (lf 1567320846287716436) (lf 9445579730438756728864) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 9445881521099734106302) (lf 1008908581581832220)))) (node (node (node (node (lf 548883) (lf 1135030262003892254) (lf 548883) (lf 548883)) (node (lf 132504104607889) (lf 1071960077420576828) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913148743045081579550) (lf 8707863089876363362336) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 141304224686273)) (node (node (lf 14295670941) (lf 1080989266438029356) (lf 14295670941) (lf 14295670941)) (node (lf 68723570860061) (lf 8191075019440519381000) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835916005) (lf 9445795918614033694780) (lf 136904835916005) (lf 136904835916005)) (lf 3277117)) (node (node (lf 18144022454295) (lf 74774777298952) (lf 18144022454295) (lf 18144022454295)) (node (lf 15302557896) (lf 1062937480237678606) (lf 15302557896) (lf 15302557896)) (lf 132507192107241) (lf 3424627)) (node (node (lf 2751782921) (lf 135800424103968) (lf 2751782921) (lf 2751782921)) (node (lf 16443482325) (lf 7305757414586021543962) (lf 16443482325) (lf 16443482325)) (lf 8389615723) (lf 1135012668878323776))) (node (node (node (lf 4765048839) (lf 1008908582387138600) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123072213014) (lf 135805256138832) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709958095008) (lf 8191246178216592326704) (lf 123709958095008) (lf 123709958095008)) (lf 3260681)) (node (node (lf 2214797335) (lf 1117015865776078912) (lf 2214797335) (lf 2214797335)) (node (lf 106115557138605) (lf 8117414143935113560072) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315742819) (lf 9445732873716808532038) (lf 7315742819) (lf 7315742819)) (lf 3244363)) (node (node (lf 855771900802187414) (lf 98417028366350) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15638012103) (lf 1044938474622779406) (lf 15638012103) (lf 15638012103)) (lf 111830139851395718072385586) (lf 3383707)) (node (node (lf 8560118009301034123400) (lf 1153019921635999776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8120885333) (lf 1044919782925271066) (lf 8120885333) (lf 8120885333)) (lf 70926889558109) (lf 900814493674995736))) (node (node (node (lf 110511187435657) (lf 1135017068535447592) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362543157) (lf 1071984266676387944) (lf 4362543157) (lf 4362543157)) (node (lf 15906676963) (lf 8707863098672456384560) (lf 15906676963) (lf 15906676963)) (lf 3440927)) (node (node (lf 120409073885339) (lf 1117015867252473942) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 1062924286098538504) (lf 12953575611) (lf 12953575611)) (node (lf 1639378441399517284) (lf 1153049056546455632) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244381)) (node (node (lf 123705863954589) (lf 130853897093134) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695823) (lf 140746078945294) (lf 1695823) (lf 1695823)) (lf 8121131061) (lf 131952938606636)) (node (node (lf 7315365933) (lf 1112510066051481648) (lf 7315365933) (lf 7315365933)) (node (lf 14967087323) (lf 8191147090228696973344) (lf 14967087323) (lf 14967087323)) (lf 9445872513900345000124) (lf 9150296715071022415900))) (node (node (node (lf 43433863667727) (lf 9371729710346070769708) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 5903651732698609958920) (lf 16711622825) (lf 16711622825)) (node (lf 128108608643271) (lf 999902477678149692) (lf 128108608643271) (lf 128108608643271)) (lf 3260721)) (node (node (lf 12684861595) (lf 135798812950536) (lf 12684861595) (lf 12684861595)) (node (lf 35737953509409) (lf 792718200033984526) (lf 35737953509409) (lf 35737953509409)) (node (lf 69826438324271) (lf 9445804952201567518828) (lf 69826438324271) (lf 69826438324271)) (lf 3228009)) (node (node (lf 6778331171) (lf 1112516661644951578) (lf 6778331171) (lf 6778331171)) (node (lf 22549241934) (lf 7305631313796454940698) (lf 22549241934) (lf 22549241934)) (lf 1040503) (lf 123156577779752)) (node (node (lf 11142328850567594819598) (lf 1153018270221000752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1567320846287667228) (lf 8560181050895361425440) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 2105473) (lf 1080969474154692636)))) (node (node (node (node (lf 1335443) (lf 8486276985408123666472) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 1112510067527876678) (lf 483379) (lf 483379)) (node (lf 140202699612375) (lf 8781695102167609573408) (lf 140202699612375) (lf 140202699612375)) (lf 9482770506747171700960)) (node (node (lf 116560313417874) (lf 900825490670485556) (lf 116560313417874) (lf 116560313417874)) (node (lf 68723839311917) (lf 9445453616455050592264) (lf 68723839311917) (lf 68723839311917)) (node (lf 132506789388457) (lf 1044943972181082182) (lf 132506789388457) (lf 132506789388457)) (lf 3408193)) (node (node (lf 18144022421519) (lf 990866692798906376) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630279) (lf 891809487940616206) (lf 1630279) (lf 1630279)) (lf 132507192074417) (lf 3375481)) (node (node (lf 3288670217) (lf 1112510064977739808) (lf 3288670217) (lf 3288670217)) (node (lf 6376054867) (lf 8560136011600552755226) (lf 6376054867) (lf 6376054867)) (lf 8523833403) (lf 16107962512))) (node (node (node (lf 891803995751907463) (lf 9297996775047603634216) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1515671) (lf 130853897093200) (lf 1515671) (lf 1515671)) (node (lf 6913040483) (lf 990888681219424304) (lf 6913040483) (lf 6913040483)) (lf 3211535)) (node (node (lf 10268893321) (lf 123159665246294) (lf 10268893321) (lf 10268893321)) (node (lf 9298023808194401697964) (lf 8781496930589865377800) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13355992209000642732130) (lf 8781713137456840015942) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3211601)) (node (node (lf 999903581619609750) (lf 103366105989134) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 127556839325832) (lf 108857020432398) (lf 127556839325832) (lf 127556839325832)) (lf 2007219) (lf 756690503801831452)) (node (node (lf 15772016813) (lf 1112492473865175088) (lf 15772016813) (lf 15772016813)) (node (lf 189124053745748) (lf 8560280126788628873242) (lf 189124053745748) (lf 189124053745748)) (lf 68727329366109) (lf 1008911879848329240))) (node (node (node (lf 900803498022609030) (lf 1080981569588084776) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4362543129) (lf 693629111150690312) (lf 4362543129) (lf 4362543129)) (node (lf 1099008067021611234) (lf 8781695110963702595632) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3277089)) (node (node (lf 981886983952629915) (lf 136355549806712) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325103) (lf 8560280116893024223240) (lf 12819325103) (lf 12819325103)) (node (lf 1639378441399468076) (lf 8560289170271767347292) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3162463)) (node (node (lf 123705863938201) (lf 720660610760835098) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436465167) (lf 1071977664975962126) (lf 5436465167) (lf 5436465167)) (lf 7852564533) (lf 16107962435)) (node (node (lf 15906349229) (lf 1044931877552939056) (lf 15906349229) (lf 15906349229)) (node (lf 14967070931) (lf 9445525687243228184608) (lf 14967070931) (lf 14967070931)) (lf 2089087) (lf 900812294920142876))) (node (node (node (lf 9961593105864873598986) (lf 9297969755648862617644) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 138001394393243) (lf 693629114774667272) (lf 138001394393243) (lf 138001394393243)) (node (lf 131407143297191) (lf 1153024867290447932) (lf 131407143297191) (lf 131407143297191)) (lf 3391797)) (node (node (lf 121508719730843) (lf 806241099449761800) (lf 121508719730843) (lf 121508719730843)) (node (lf 141300197728433) (lf 999883785980035086) (lf 141300197728433) (lf 141300197728433)) (lf 13503584176538449985582) (lf 3178861)) (node (node (lf 10773348923201055637508) (lf 792721498770374688) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 6107619411) (lf 8560009910810986151962) (lf 6107619411) (lf 6107619411)) (lf 2089207) (lf 864786795630952494)) (node (node (lf 16040583343) (lf 103366106153020) (lf 16040583343) (lf 16040583343)) (node (lf 139103322218653) (lf 990879885126402080) (lf 139103322218653) (lf 139103322218653)) (lf 70926889590849) (lf 131956428996636))))) (node (node (node (node (node (lf 548869) (lf 1080958479172468766) (lf 548869) (lf 548869)) (node (lf 1369129474381430828) (lf 999902477677985843) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1135028616763703452) (lf 1153009474127659040) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304359002337)) (node (node (lf 1204243) (lf 1008911881190506540) (lf 1204243) (lf 1204243)) (node (lf 35738222026805) (lf 8781343808202534502408) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 9445723861019995635772) (lf 1908841) (lf 1908841)) (lf 3522871)) (node (node (lf 14832378013) (lf 1112492471180820488) (lf 14832378013) (lf 14832378013)) (node (lf 9445602264933595480224) (lf 792721498568917006) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 140203773255855) (lf 3342701)) (node (node (lf 11342766243) (lf 846775146974248992) (lf 11342766243) (lf 11342766243)) (node (lf 981902380739747986) (lf 792718202181648410) (lf 981902380739747986) (lf 981902380739747986)) (lf 8658034793) (lf 1116991673299042356))) (node (node (node (lf 1543577607) (lf 1008905283852206120) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 1153030368271532102) (lf 1466531) (lf 1466531)) (node (lf 9371954918371161129118) (lf 8191201142220318539824) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162371)) (node (node (lf 10671562903) (lf 123158725607482) (lf 10671562903) (lf 10671562903)) (node (lf 95509714830349899919687724) (lf 8191147077034557440008) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 132506789159081) (lf 8560280150977884684358) (lf 132506789159081) (lf 132506789159081)) (lf 3211591)) (node (node (lf 52228882882575) (lf 1044933528968298504) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023060679) (lf 1062946276330831886) (lf 127008023060679) (lf 127008023060679)) (lf 141303419314353) (lf 3187075)) (node (node (lf 57728185999369) (lf 1062937480237834272) (lf 57728185999369) (lf 57728185999369)) (node (lf 103367511432038389123694614) (lf 8117459189826991996954) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17114816731) (lf 5829873772398985314328))) (node (node (node (lf 1188972293469052934) (lf 1008911880922071080) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1564839) (lf 1112511168515915868) (lf 1564839) (lf 1564839)) (node (lf 15504007331) (lf 1153018270220681264) (lf 15504007331) (lf 15504007331)) (lf 3391763)) (node (node (lf 1269787) (lf 136355549610104) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 8560181037701221892104) (lf 4362592303) (lf 4362592303)) (node (lf 16040943843) (lf 1153042459476590672) (lf 16040943843) (lf 16040943843)) (lf 3424599)) (node (node (lf 35736342749209) (lf 12013142030) (lf 35736342749209) (lf 35736342749209)) (node (lf 876635) (lf 1071965570347876366) (lf 876635) (lf 876635)) (lf 2056371) (lf 864783491727163403)) (node (node (lf 128655344124076) (lf 96762392371248) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794139) (lf 8707908122574102265882) (lf 1794139) (lf 1794139)) (lf 141304224768221) (lf 1008923974476415000))) (node (node (node (lf 221195) (lf 1117024660258488360) (lf 221195) (lf 221195)) (node (lf 94300641436780481642561560) (lf 74772159512584) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 61029808365639) (lf 8117459208518689669180) (lf 61029808365639) (lf 61029808365639)) (lf 3309861)) (node (node (lf 51129505521691) (lf 1144052858850623612) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325151) (lf 8781650052977196253192) (lf 17114325151) (lf 17114325151)) (node (lf 1080994218402152620) (lf 8781713149551467921500) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342687)) (node (node (lf 123708011454609) (lf 1112492472388780058) (lf 123708011454609) (lf 123708011454609)) (node (lf 6375989263) (lf 1062977062656868366) (lf 6375989263) (lf 6375989263)) (lf 16980549845) (lf 123155772473372)) (node (node (lf 1433647) (lf 1062946277069520944) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 8560136014899087638560) (lf 1810525) (lf 1810525)) (lf 141304358887647) (lf 1008905283046899740)))) (node (node (node (node (lf 548871) (lf 123158725378078) (lf 548871) (lf 548871)) (node (lf 132503030849681) (lf 1062952874139287612) (lf 132503030849681) (lf 132503030849681)) (node (lf 69825364451359) (lf 8781641058972081029152) (lf 69825364451359) (lf 69825364451359)) (lf 141304224751857)) (node (node (lf 1728659) (lf 1035937877001551916) (lf 1728659) (lf 1728659)) (node (lf 33539064504365) (lf 7305631303900850290696) (lf 33539064504365) (lf 33539064504365)) (node (lf 1621361843598311464) (lf 9445732868219250393148) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3440955)) (node (node (lf 14832607389) (lf 1112497968739041288) (lf 14832607389) (lf 14832607389)) (node (lf 680003) (lf 990879885126008846) (lf 680003) (lf 680003)) (lf 9372026984762365821102) (lf 3482023)) (node (node (lf 15503515811) (lf 891800695136108576) (lf 15503515811) (lf 15503515811)) (node (lf 14832804051) (lf 8707655920994969059354) (lf 14832804051) (lf 14832804051)) (lf 1153058410315284664) (lf 131953878761530))) (node (node (node (lf 2617368583) (lf 9297969753449839362088) (lf 2617368583) (lf 2617368583)) (node (lf 11363716799950966136882) (lf 122057803939920) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 141302345490593) (lf 9445579739234849751088) (lf 141302345490593) (lf 141302345490593)) (lf 3178761)) (node (node (lf 10671546503) (lf 123158725656640) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187765) (lf 9445525674049088651272) (lf 106115557187765) (lf 106115557187765)) (node (lf 9150666052579047833768) (lf 8560289158177139441734) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342663)) (node (node (lf 122606352326811) (lf 1071931485487259656) (lf 122606352326811) (lf 122606352326811)) (node (lf 1035941177416278150) (lf 103359462211598) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1153054011597586608) (lf 3416479)) (node (node (lf 828759099802173576) (lf 1071955128343183392) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1108007568553951382) (lf 8781541976481743814682) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701) (lf 7895918115857467949080))) (node (node (node (lf 110510650499207) (lf 9371810772940340330536) (lf 110510650499207) (lf 110510650499207)) (node (lf 2023575) (lf 1153042462899437660) (lf 2023575) (lf 2023575)) (node (lf 7315726437) (lf 8781641067768174051376) (lf 7315726437) (lf 7315726437)) (lf 3277083)) (node (node (lf 85232590831888008332066826) (lf 1117015867118256212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228243487) (lf 990866690986868744) (lf 4228243487) (lf 4228243487)) (node (lf 2056427) (lf 1153043558988234832) (lf 2056427) (lf 2056427)) (lf 3539291)) (node (node (lf 1297071879269629980) (lf 129754385448974) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1925327) (lf 127550328799246) (lf 1925327) (lf 1925327)) (lf 9224480056518695862450) (lf 1116985074618007563)) (node (node (lf 4094042157) (lf 990888681219186736) (lf 4094042157) (lf 4094042157)) (node (lf 6241869851) (lf 7305703374689027883040) (lf 6241869851) (lf 6241869851)) (lf 141304224522429) (lf 7822131141761518780444))) (node (node (node (lf 1409168) (lf 9372062974519473537064) (lf 1409168) (lf 1409168)) (node (lf 12953526441) (lf 1062924286097997832) (lf 12953526441) (lf 12953526441)) (node (lf 108203214782563847118569510) (lf 8781541995173441486908) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3178801)) (node (node (lf 10805813403) (lf 1135043461646352504) (lf 10805813403) (lf 10805813403)) (node (lf 35738221944865) (lf 8781713103371979554824) (lf 35738221944865) (lf 35738221944865)) (node (lf 1957999) (lf 8781713156148537688168) (lf 1957999) (lf 1957999)) (lf 3457383)) (node (node (lf 811043) (lf 135800021450778) (lf 811043) (lf 811043)) (node (lf 16040845519) (lf 1153051255569743886) (lf 16040845519) (lf 16040845519)) (lf 16443416757) (lf 123155906691102)) (node (node (lf 61026049777679) (lf 1071953476324278320) (lf 61026049777679) (lf 61026049777679)) (node (lf 1567303803656110108) (lf 891800692518862880) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 9445881521099733975230) (lf 1080966175619760156)))) (node (node (node (node (lf 548899) (lf 7084324435803647606824) (lf 548899) (lf 548899)) (node (lf 8855301943827497320616) (lf 108863664291910) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12913288357382577569822) (lf 8781650066171335786528) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 141303956250849)) (node (node (lf 98966516727954) (lf 1135039059036438572) (lf 98966516727954) (lf 98966516727954)) (node (lf 35738221977645) (lf 8560009900915381501960) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108608659657) (lf 9445804925813288452156) (lf 128108608659657) (lf 128108608659657)) (lf 3309885)) (node (node (lf 18144022454287) (lf 135798813491208) (lf 18144022454287) (lf 18144022454287)) (node (lf 1736904) (lf 1071944679626637326) (lf 1736904) (lf 1736904)) (lf 141303419363565) (lf 3506547)) (node (node (lf 26940786663433) (lf 990879885126164512) (lf 26940786663433) (lf 26940786663433)) (node (lf 1810645) (lf 846761397710192666) (lf 1810645) (lf 1810645)) (lf 8389615707) (lf 15034024080))) (node (node (node (lf 13355786375) (lf 8412553059507934543912) (lf 13355786375) (lf 13355786375)) (node (lf 1515699) (lf 129754385449040) (lf 1515699) (lf 1515699)) (node (lf 1153045214564941984) (lf 8707755012281399296048) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293449)) (node (node (lf 2214797321) (lf 1135030264285593664) (lf 2214797321) (lf 2214797321)) (node (lf 106115557073053) (lf 8191201120230085984264) (lf 106115557073053) (lf 106115557073053)) (node (lf 8255283307) (lf 8707908146763358076998) (lf 8255283307) (lf 8255283307)) (lf 3293515)) (node (node (lf 999887088878043286) (lf 135800423710734) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13490512009) (lf 1062952873400696846) (lf 13490512009) (lf 13490512009)) (lf 2056437) (lf 3441023)) (node (node (lf 1044936280432255112) (lf 846773490995847216) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5839167513) (lf 1062934181703188506) (lf 5839167513) (lf 5839167513)) (lf 70926889492573) (lf 7084360455804573614104))) (node (node (node (lf 110512261177481) (lf 1008922876038512680) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639449) (lf 1071986461069115443) (lf 3825639449) (lf 3825639449)) (node (lf 15906709733) (lf 8781650074967428808752) (lf 15906709733) (lf 15906709733)) (lf 3178785)) (node (node (lf 120409073868947) (lf 1135030265761988694) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575599) (lf 1071931485487497224) (lf 12953575599) (lf 12953575599)) (node (lf 1639370194860933164) (lf 1071986461069115472) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3277149)) (node (node (lf 88521357598865) (lf 140749501890574) (lf 88521357598865) (lf 88521357598865)) (node (lf 5436465223) (lf 999920069864292366) (lf 5436465223) (lf 5436465223)) (lf 8389566565) (lf 16107765771)) (node (node (lf 1450157) (lf 999895880608145456) (lf 1450157) (lf 1450157)) (node (lf 14832853203) (lf 8560081971703559094304) (lf 14832853203) (lf 14832853203)) (lf 9445872513899808129212) (lf 6641584557038233780252))) (node (node (node (lf 9961448981879698046982) (lf 6862999537914772619308) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1531963) (lf 6493947543058389352456) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 1044938474622943292) (lf 131407277777095) (lf 131407277777095)) (lf 3309873)) (node (node (lf 14832345243) (lf 1112473779482869768) (lf 14832345243) (lf 14832345243)) (node (lf 70922862469153) (lf 846761396367736846) (lf 70922862469153) (lf 70922862469153)) (lf 69826438291503) (lf 3309929)) (node (node (lf 6778363945) (lf 1062947928685772826) (lf 6778363945) (lf 6778363945)) (node (lf 22549241934) (lf 720660608143589402) (lf 22549241934) (lf 22549241934)) (lf 974951) (lf 1026913083681701928)) (node (node (lf 16040468655) (lf 891816092325429308) (lf 16040468655) (lf 16040468655)) (node (lf 139103053766869) (lf 8707755003485306273824) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841401) (lf 9298023790048298139676)))) (node (node (node (node (lf 10872832134) (lf 1080958479843557416) (lf 10872832134) (lf 10872832134)) (node (lf 417827) (lf 999907980940656710) (lf 417827) (lf 417827)) (node (lf 140202699579551) (lf 8781713116566119088160) (lf 140202699579551) (lf 140202699579551)) (lf 9482770506747171700928)) (node (node (lf 116560313417880) (lf 1008911881727377460) (lf 116560313417880) (lf 116560313417880)) (node (lf 68723839311901) (lf 6936768480020026228744) (lf 68723839311901) (lf 68723839311901)) (node (lf 136904835899593) (lf 1062958370958999622) (lf 136904835899593) (lf 136904835899593)) (lf 3440961)) (node (node (lf 34636831121423) (lf 1112510063367127048) (lf 34636831121423) (lf 34636831121423)) (node (lf 12027736550504854511682) (lf 96762392346638) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 141303419363505) (lf 3408249)) (node (node (lf 7046832169) (lf 999897534305124384) (lf 7046832169) (lf 7046832169)) (node (lf 5839151175) (lf 8707709964190497603610) (lf 5839151175) (lf 5839151175)) (lf 17114833147) (lf 136354475409528))) (node (node (node (lf 1122313) (lf 9371783751342576058408) (lf 1122313) (lf 1122313)) (node (lf 2023609) (lf 135805658841168) (lf 2023609) (lf 2023609)) (node (lf 7181492323) (lf 999895880608383024) (lf 7181492323) (lf 7181492323)) (lf 3244303)) (node (node (lf 10805780617) (lf 131955758268502) (lf 10805780617) (lf 10805780617)) (node (lf 9298023808194401697948) (lf 9445579717244617195528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16040960235) (lf 999920069864292432) (lf 16040960235) (lf 16040960235)) (lf 3244369)) (node (node (lf 999903581552459926) (lf 103362079457294) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 745551) (lf 990900775847247886) (lf 745551) (lf 745551)) (lf 2023651) (lf 810740295393411083)) (node (node (lf 12550774947) (lf 891809487940640816) (lf 12550774947) (lf 12550774947)) (node (lf 189121772027928) (lf 8707854079378573721626) (lf 189121772027928) (lf 189121772027928)) (lf 68726792364093) (lf 9298023787849274884120))) (node (node (node (lf 900812294115631238) (lf 131956429094952) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8120705081) (lf 720650709317566472) (lf 8120705081) (lf 8120705081)) (node (lf 1892455) (lf 9445777897618454413360) (lf 1892455) (lf 1892455)) (lf 3293473)) (node (node (lf 981886983818403986) (lf 138554573062268) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325087) (lf 8707854069482969071624) (lf 12819325087) (lf 12819325087)) (node (lf 139104127639781) (lf 8707863122861712195676) (lf 139104127639781) (lf 139104127639781)) (lf 3211615)) (node (node (lf 106113677893777) (lf 1112477079225761818) (lf 106113677893777) (lf 106113677893777)) (node (lf 6375989319) (lf 1153042459476590606) (lf 6375989319) (lf 6375989319)) (lf 16712114405) (lf 810731505474502680)) (node (node (lf 1941677) (lf 1044933531652653104) (lf 1941677) (lf 1941677)) (node (lf 16846151899) (lf 7305757417884556427296) (lf 16846151899) (lf 16846151899)) (lf 70927023726687) (lf 1008898685977034780))) (node (node (node (lf 10805715081) (lf 7084387488397454164012) (lf 10805715081) (lf 10805715081)) (node (lf 12819325083) (lf 8117261021547782684680) (lf 12819325083) (lf 12819325083)) (node (lf 9076870068535266394310) (lf 8191345264005464424508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359031)) (node (node (lf 1319069) (lf 1112485874110955528) (lf 1319069) (lf 1319069)) (node (lf 141300197728417) (lf 1044919782924828686) (lf 141300197728417) (lf 141300197728417)) (lf 13503584176538181550126) (lf 3195245)) (node (node (lf 10773348927599370584068) (lf 806241101060374560) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 14430150867) (lf 8707583863400931000346) (lf 14430150867) (lf 14430150867)) (lf 2023655) (lf 864790094165835828)) (node (node (lf 1071961176731410598) (lf 103362079621180) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103053717661) (lf 999887084515360800) (lf 139103053717661) (lf 139103053717661)) (lf 1729453183866994752) (lf 1135030261869674524))))))
set_option maxRecDepth 524288 in
private def p27725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c326f2c05b1bc70d7c1ab8363169a0f541b08b5306aa364a6f0c33b0a0536f66de854e9bbf112c26b4ddd8e1618d26edc0b7008d376608d80b70299016e02d8c6506ba2cb26ebc3ef1bab367c35e46ff8dfe1ca435e40498cea36846d54047809200040234dd384920c026e8c395071e370a6e7c397063536fe17385ee8163160405847b78f6e0a4c3dd46c78e461b1a6dec4cd06a510060b8801e80b7016c2d78401193e36fc2dc8dbd1b9b326c1b38b3c9b83192439386569b7b328c21583d51b81100602d835d080236f26e5cd7706f5356e1ea8d5a88030d741ac84011681372607d85da9b8f1b14330c6990cc110061ad835d00b616bc1aa83d5168a25145a385b9080137166e183529a9f16046a74dc38992131c2a74dc1821a10126dfcc9f0b7e32626decb450b7e2cfa6d5c2ef029d369e13b81ca88032d242158d8f0bce100405884209b4b35d46508365193535d61ad83591965016e6ba8c651aea36ac02d4d09808a01d668486fe80b7016c03a885a8d2b04bc099c0f11a6501d61a08d75193e1364381870b0dae1bfc39486710c621bf43938649167a0d9c64d83691942016c1aa807f158204cc64c84cb00ea34645d24075804a0d0c19f80e907e60e240ce820500ea033c0438003008203fc05980988c770f8406e41339aea2cf402d807f158200941a08c9f09b21bf4393863b06ce326c1b48ca106aa041c21683d5080a100c2b381330ba6132434a41338ace2cf41b38c9b07aa10b41b48ca1142e28641aa83430b8e179c6c78421022604cc097837f00ee0a0c2a781e7098e368e0b881ca9adb10bc6b645398a72150c2ec469587aa0d4a156c5e70a1d05462168d3480b735d46d5805b1b4e35d40a8405b9aea36ac6ba82ad1b4e368c0f38b3d06d201d41778341193e328426c84cb0dfe1c0c394870b0cb219c434a814b04120aa4059819304ee072c0ce801b00b62b026d1c2ef0682081c33887290dfe3692156cd751b4e0bbc1a08c9f167a13641b486ff0e063284394870b099619643388695040e0aa415681e700ea09dc11581c70396052c034801d1b4536ee05b81529b6b1ca46da4db981e201b2349c7290d2536de41e8287105d36d637f84d89b6709c41804d959b2a13626d8c0bf00b9054617780eb01ca038c1a08c9f1b6632646d884d9011a0f6c08986ff0e06037c394870b04ee196434a81509b672fbc0728ba49b632e942ed8c989b5f067c227817c9b5b0e241f94dab83a6327a6d4c3e101c1369e6ba8bee9b4b136464f42a78e161a520a8c2a702a208ac6d1c0b3012d36362f383d5021a10ac2018d8d08413686385865c9b3f1ca43694d9d833a01126cdc4cb0a1d36361c883b09aeb36346ba4d9981d20fc26cbc4d901d636563818d2b07e1364e2658352884f0f542134d8f87aa179c6c74d9187aa363e21584269b1b073c0e88c6c9b1710b408383d5084e100c20285eb1b13159c2e94d8781d60fc22edc08d0bb535d61a08d8709b21bfc3948d749b0f0d745a24d858996072a6c1c08d1b030f8406d4d7f8dae1c2c360837a9afb222c03487949af70dec6bcc2091aef357c3614d758d7a0dea6b9c5810afa10826b8c44f194d193e385864e9adf147c2874d6d8bce109a6b5c037066e0cba33bc6e50cee06741024d6988521b626b3c229044e007a6b2c19d02f1358e23b8335065d35862d784d89abf1b9433b47058d8a1b6c1b9833f07dd140e1cb83168307060c67b44298dca1c12212c429069a1092211c34f06a2108a280c5030a020d4a056c0ad075d350e2be82e11a8517be2be85ee9abb18ec393862e9ab710b420246b98d720d2a399c0450c671c6c319471d8e3a1cca6acc63d1aaf1ca437f427b843a09ea09ac23d047204d26aac69b0e6b1cd43994d5387a20494067415f82be0c1a6a8c6a50df902c60588d4f86fe0ec26a6c24d0269352e354871b0c7d352636e87270d751cc62bb844f19ed1a8635086a30e611a2e39a868a827704ec11742e585ca1432117c21b045d1c7639a871c9a8f1a7c390c7230e411c4624d852e827719f438f4137826e092409d470f8e521962377c70f0ddd18b631687110a69351622084828cfb1cbc33e4d438b5217ba33fc62d0cfe08d26a0c2250afa16a42a74231844608c269fc59904f3087413c45db87b6036a2ebc5db0a6e175a3edc7db104a0a444194d3d84be09644124d3b8b0202a41bf83ae8abf15ec2af82749a7315942ec8d378a861172422c5670bb1210e2bf818f088e1202185c84b108a0ed44214307861608e41834d3582060e5c2014d33811a036a698c10700d9216e07f806c8def024c036462b8c561bda3e4c10d00d906de05480c4836706cc11d81b684eb09d42c847c58f8a1f223e3c86110b60ed442b47c58f8e0ed43e24d2f8abe163220fc0b1083e0b9c1d785450bdd34b60fb850c9a571c2c36b4d298702153a693c02103460112692c4c506a5348e0b8854e9a43077c27346678dca199a68fc3dd0a9d34760188d1b83da01ea68cc3e106a5345e0c381b09a2b0674689c02b008901ee032807a9a2309cc0d84d0f8e5e1c4a352c7270d4934360228d0b8cc6342639486309a0f08d433d87350cfd3416018807a9a071c9c31d4d018e4e192267fc71b0cc933f622784d699f70b842d4828299f3063424041ab81520eba0d4c1ab0352094267bc43d08d5) (q (ReplayFast.packedGroup 6 0x117c1918c6508ee31dc227848c8e7b0f7c1d7464d8cee27f450080ff00da020c03f8c231566132c0ce864d0e7a0c340d98c6506da11dc19a835306320c5c24e845908a60e0428485a70a9d193633b85db18f203fc0368073039a020c611807f156600942658e49033a0084032864d172e02347288e530c62198c6cf8dad030208ac6a2809c9ca700840224e518042394268cc36f1a3139261e383c906a60dbc63a464d81fe01b40418c2300fe2acc63c85db00e60734012819d004219dc729864d03ce369e03d86430e67357c102464d804a00841e7864d0996019439980131b4e198c6cf8e489b172d7c38747339caa362c069464d8e66193272ac0210c4e18bc0224e53879e00940328e518d0a369a727c3171c9b15ac22e4e4b88960e2418d4e4982fa36b622584d31b5a0c6a723c5b709b1369e31880449b1705ac6d345db98e6382c5598677165e00946c58c75020e391c03c81250bb5391e3e480831846382c5598b2f1c8b009431f86331b3b00846ce4e43813215b4720c26b046138fe1d0862f0d4a0c826c5c36f1b1519de33b8b2e9c7b1b441f74e3b87120c5a33bcc7b1c6a308c71c885b03da01fc5598e310cee190a71cce3518f207446114e3783ae01aa71ac08310b538ce0eb806e9c63009468d4e2f86a21422716c6f50dd538ae17d868d0d3938a622f83229c4f0f3c0684e258726153a711c17108f21122710c4d91c3f0d1c1f8472981de1ca270ec3e10e153696009817c8c47179c31144ab88be12aa6c7cd570d0a0fa426c4d75806e0cdc02f40159a020f3c00a80ce9adb191c39b4d638ade08c26a9c3c71a8b0e241f74d3d9a020f3c0698015802a1a02682c463064533de6998b968e770cd4281473986da11dc28640c1804a01e205dc0bb01820942397c36d06591cb601280428e53023404c472780621c8e1d083208e3707b41c24709824a1c2438cc00b00f113f625981ed09f9176e2ed8b968e2f11dc197471580620c82389c35706e91c2e1b78d6c8e13019c6a941838aee060a37dc57719ed11b62bb846c88df15dc23744718aee11c2235c57708d50e9e2bc83a68b1315cc2c445e38aea178a2f0c5750bc10c96186832481a7019c06940d180ce034218fc30d063d0c8e1868322819f019c067407d80ca01f203bc06500ed01e6032807886430c3419046e99b4a0d5c6ba46b186da358a351c36f1b1d1a4635186908cdb1a8c33646998e461ac2323c7230c8d19a634c86688ca31a6432846458d321912342c7290d09006639480188cc71ca433146898dd21a2237ac72f0e25022639780888dcb1cbc396468d8e5e1a32133c6e504cd1b76372873a8d2f1b9434b46cf8e161ce2365c70b0d951b3638d86f48d931c6c36446a98e361aa2340c7270d01189e39386268d6f1c9c38446b58e4e1b7229ac7190a691ace38b85348d631c5429a44bd8df612f21e9c6cf07a51a2636683d286971ad41a546858d660d2a341c6b706951a06358834a84cf1a2413342358d0a08d2323c683046918a634082348113191c04440198c520062313c62700310e161b180651a0902b61c280ac9a5f15fc6a24cf984c634f220fc57d083d15ee2bd8d2e84eb15ec13a45f38afa17ca2f6c57d0bd916462bd85908b1b15ec2c645f18afa17c22c7c57b0b1d120e2bf848288ff15fc23f455f8afe33e2240c57f090112162bf8484835716040d543ad8b020eb21d7c581075d0ece2c083b2894312842af46e38e161b8a70dc01d037e037a70cc36d06a537a61ec8de89c2f111400f4e15869a100a386c6e50e19384e22984590a9d384619e83189c1f177c27e4e0d867a140a705c07f1a6138262d78e0788961372702c44b0917118c2454e03810634c2700c2350d061c8c33581f29bff0edc02146398d3218e26fec5a11bf715942e94df9899607dc0e24df78b7e0fc26fac02b0261343e11a85351a1e1a026f9c30104d209c404b4de987ae153a6d2cda506be0d846664ddd9ad2136a343c2350d461a1a325c7290c9519766ee865c9b47368c07480eb16ed368e5fe80e51761281632e8ddd00851c3e2668da28da71c3c3694a03940628141284de385ee16dc3ca4cfb844a33ea6cbc5a70bdd36562df84d88daf0b6436b813c8507089416f82829b1b0d0419f8d949b0719c41044b5f844a0a0a36bc23d060119962dc85bf16bd0ec62c083b08c9316e42df8c1086870bbc1034131816e010a043c4cf0a9d016e02d8357010e0d8c59740879b2e016c1b0836306be0d5c1aa8949169a2d4c5a88d83025e04c457d808701c603a45a58d8d085a0f5420184050ace0e442e983b10bd61082043c35706c60d7c5a6812f15f6044c0e9834306820cfc6f18b4b0b7e136437e87010e061c9c38d870b0c92199436b80cf07e6021c0098003071203fc04e8099045602fc6b28a669b07016c1b0836306ae2d4c1af8b4d1b2e0d546f480e31b162d2c0748d8315f537a602d836306ae2d440e9836116a60d7c5a68d9706aa0d0419f8de91b17363c6c546ed8e461bb26f8c4cb038d19e634c86789bdf0dfc2a74d9780b60d5c1b18d97165d379e22584909bcb069468947138e2614d26cbc05b06c60d5c6cb8b509afb35f43fb4d979bca016c1b1835706820cfc0e98de7169616fc6cb4ded81e6023404e4deb8c921c9c32b814e9bd32d2c6cac5bf1b29379e02d836306ae) (ReplayFast.packedGroup 6 0x3245f08117101e2e5a0d5c80f01e601b40408c23011a27f4500807d00f207b4011803118f631941b684cb1cf2346400f835302e20f8c2a78e8f00aa06ac196480f81e603245f08113024234cc1f08c7488872cbc4fe8a01088631d47218ab3101e03cc0468e7518e60f247648c65006e0cdc00f8319062e11142b583931d75203e0648be1088631d45978e43156604845cb813707a23b2463283371d9a10d44074ec981922f84090836700620e8420a86e71d8b19147534e43819228145f04c77811a390c6f64a05816e3b4a221cb2f140a31dc5cb80f3011a0f840398443006e3be2221ca0501922f845978c77172e02341f080f31a66044c2218c2313fa280463280311df618fc32086a91b420534059809907320e4c7588c7b1dba3ba2748c33b1d2139d62818397021a3b243e44c7781922f8408b806513fa280463b8c65006e0cdc1b58ecd065e0cb418c831718e611041d4856b07120f3c2a783ef07be1b441a984b1099200541b48c7a98ef03245f0811700620d8c03c863d0c7e19046cf86a91b4239d463b833b0a060c5c6398389079e0fba73ac0c917c227f45008d05064231ec1b78dfd18e60f3c76283ee9bfb140c1cb8dcf07aa0434201840709be0d4c2158dfc940b03245978443010a01b43e480f318e62e5c0648be1022e2acc0128a048887110c706c0f31da1110e7678b9701922f8455981170886383463283350a060c5c05b8c7307120f3c0a686d307dd383601280c917c2045c1b180c10c7e18cc77f8503004239d2221cab3004a03245f0811713fa2804706836b088631cc502c0b71b8205340018a048887140c1cb8dcf07aa043426f83530886101a706cab3004a03245f0811718ca0d8c060863f0c66383477fcc731d66000c6fa4dc586da371277ec1ed00f93bee0188d1b1d3631ea77cce1b003d346e1b48d1a9def03ec0364ef584b21622776c4b31dd93bce20284030ace16842a74ef185be037a777ced700e53bb60ef8c788dcb1b942e04eeb8102397276ec33b1db93ba65978c65006231ec7678c2303da0e1431e863f1aae1aa476e8ee78632112c7488c791dcb07447524ee38cba0532770c3e507c63b7e22a845b0a9d3b766828c769db739247538ed98c8a1b6a267c4cf06a53b5e0eb80849dab045c0604ed3804a3ab2768c1d700e53b3e0408e329d9b0cdc28140c3872e373c04c809d0ada030c1184ecb87421052764c055013138f61e78eb91a0238f2221c4430aca1172763c3650d013b161db814c9d870e247244ec181ee3afe04680de9d7b37d40158e3f86be38fa1c3c08f07520e1a75dce790a9d1a4634885349d73046c75bc3d1019d34161b08d049d6b3a241a94dc1879e045c0678dc102993ace1e781170c9a033a758cdc31a313abe28784930a253ab60908ea71d570534754cda10c813a9e1b3812100f13a9625984d69d4712fc68c4ea18346344a74fc337072e026404e80a704d6031274ec0b70e5939d60648be1067637d45594cf781922f8473a80790226045c67b45db8896176a74dc4cb1a311c5e1b68716819303fc06480729d3301fc03640c983be032274bc1df00e53a566ae804480e3020c0f180709d2705c42244e9188ae0c62747c0970ade0262141c5a505053a3622f848c9d170d84231831e9d13130c260854e9d0f025c6b180989d0b0c8c0f3845f0a193a0e17482089d0316bc1f646d58d521b52399c64303da1cca73fc08d1cf139f66f4854f09860d4a73dc4571b9d39e61f2828101bd39de0ec84e6808338c46ae80409ceb0f541ed8c75172e399e1b38e669ce7023c1c34e71864639be6a583849cdb05e4115809e9cd713140ec81c489bf115422d83131bd2101c26f83529cd30f8c2a74e67824a01e2732c4c503b227fa731c07f1cc3077c03744bd8b2a1a6425e4e5f810639760f1806e9cb70094022423584c208d272cc2e10b5217ca72bc34f09cd08d637782349cab0dfc1d74e53897e14642734e3186d238c2728c4bf0a2a139a069c3cf01a539261e483ee9c8b024c18b42dd85ba2d7a71cc4151c6f1b8c3554e2f81aa0f8c1f28d23039136b622d84eb0ace0c6a6a2c5670ba93426352862e93ff148c22b84e681db13ac1ff831a8193032442d808300fe2acc5978e3906c631940128c23068231e401080ed033a342426b405d866e00dc02e470b8a361c2c2f38e2e8843179c21040c981922cba4fdc5ad050519de05580af003d0326064811310b601fc55980831846194e72280c08c9f340c03c464d8c9e190403c45db8b5e136a23dc66302f90f062db84dc84ff020c71b425780fe216a129c1d71bf108b623b832a81932cbc63c864d01c601b4039808300fe07346118ab3004206740648017068a0c3463280ed024f05f467f870109ad03b6225844f06320cd463b40c981c601b40418c2300fe2acc63c85db00e60734012819d004219dc2658e4900ca05044fe89fb13fe28040648b971a3231d40768133011a194c1f183e51ca2036402284b5096e06fc13f86310c5e18d43318d030d9601ec03c81eb03d2049c323825308f6112c6a28181062e095c12c822d07121a641ce83c088f70c6c1cc82310a9e025c224847b017535162258313030208ac6f640c98042132c0128065018e011431b862f0c56340c352807b00f2079c0928c7506de35140648cfb1caa05ac6c24d458a26))) (q (q (ReplayFast.packedGroup 6 0x3f260d18f929f8f044c08b8f0d17453f1607f8fc116753f0e5f68fc1819201b403f8083157e3e146174fbf811a03827dec36700f13eee1bf83ac9d8f0f2476345118896373a285c511069e142a391c08d01b1141e1af87228a0b141428383529f732dcc0928be48abb1574117426384c6162213ac56104e93ede2ad822e8d431a842e04fb58ad208c22f1c5930bc53ece07380769f63173c20245638b3a178a136c56304d900b6016802f0c8d09b613685909d0b0d8c7424faf8572101a7d6cd4b1a093eae6cf83f09f5301f47d3c443040d17fe2dd85fe9f4b3c441c2425b840a096c1034fa3839e0d0a7d0c0fb00e53e7e68186bb0e253e767188d031f371aec7914f99824a0b7a74ace951c613e5e079806c9f2b073c7b547338e6638c2336c3670cd93e4e0108f769f2304447c7c1db00e53e361778dba8407080c0a7427384e606ba7c5c5c70a9d3e260108df49f0f00ac7ba87129f0b00840ce8f769f0700c46824f8186b616ec7bfc3711efb37541f84f7b805a047403c464f8c9e010a7bcc1a3008d3a860108ea088ff110423f4f7786ba00941ba8f7598f20112689c3cf022e0342684c02b1a263424682412d820a07840354077822e053c32c86570c96340c03e8077067e002c0674091812204b406d4f7381d636aa7b8c12105bd3dbe05b887e9edb1cdc2f14e858062340c3528e8500f53dae17782089d8b1c9c0188ec50d5d3da61e780e7019d37de07583c91bed3d9e19d83189c5b38b437d4f6580560c8a7b1c2f702a5222e05b888a9ec30d841904f5f803a026a7aac37b0d7e18cc0988025166d08b61b6822c84e309c41824249849208e4062488b808e220e31986bf06f521fe012835d10fb3c1c02148798cae053243bc32318ea0dd2253c4a703651f161b187148cdb049406045f187f2159c2e842e785ce17c2200c11100e509962b982650142191a1fbc3af0f890b7e012864f008907f6112822305bd07ee0fd888b10fa0a1c44141fb83f621fc149887883f70a3414d887681570e5c05541f583ea19b437840ab849610047af80ab0b9a172c7aa831b08ba14fc22081fb07b60d441a683f719f6144a0fdc1fd03f602ea7aac3510a36093c7aa8de89ebf08a41118103072e02727aec1db019127ee1ac81251e2201f2384c35d00f515be1118229013911ce79788f2880304242e7840885bf042417f85cf057d0b060cf8864849f114c2398e928497040c20440ab820602aa0dccd011a060d9c38441698a2e3caa09fc351069a02be2bf857d0a2502ae0b483db07aa0b0405582df037e19dc09f40ab858205a420083db07aa092c09f824f015e02ac1fb81b9003d0b060b483db07aa0d4416089fb0392071c113817103fa04fc1278de90803172c1ca840885830f6c1ea82ff0b9e0b0c1608409044615bc16f813f049e02bc05584009eb7009403b47c1917a1f04461c3b91185092e12582e307ed3d661ae807c86f30d641bc4ef58aaa3bd27abc35d16393d561a8834d1ea715fc2be850882d305a41cb84089ea3008472d4f4f86ba0dd27a6c039065d2ace0128f2e91ab091401e8d66919f081c02d8d5f156510062008de88c23081c221838487ef361438782271bd105a60b48351069a0fdc2e586110c1218542848f4d0f8b1f14465c8cb11aa0edc46748cb87760ee44654f4d8afe0f5c1ea83af048a37a423c83ac9e9712cc1ad86809adf179c6b74edd9dba0dda7a4c719019d3d1e1e783f09e8b0f241ac86849e8700c41914f4183be3cfe26281c89e7b194436d45a380560c82254cdd506ed09d625482748b4316842d183529e77055c09e4f3985a2178279bc339006e1c5a13dc59d04f53cd616a8b5e9e670b2c17d4f3185920bea2f6c5010bd935261ac83711a92104a797c35d1e5b0dd4773807a9e5712fc2744f298b3e17ba793c3d51e4b0dbc1a94f2386b60dd2790c7131dce0e1278fcf1b1a093c7631586ac9e3731d43894f19896216bc2744f178d021bf426c4ef19de234ca78ac42b08413c4e08680729e233b9c1b94f0f87323892786c3e11e1703cc6994f098c6637d2783cc7906e53c161ed80de8847179c21d842288430dbc210464f8c9e18ba781cd2b07d9394622b8e509e031af41b94eff8c9e1aea776c1171bfb0d746fe83729dcf19143624edd8d021aea6fec6bb1a0603026c7c11700f119a6334870699ef008463dcea10e2631e631c86c4811302243144c758d521afa639c3711baa0fd2611c4d7165f1bfc3894ab38d860dd2500c3cf0d09203e102807d0887340c33740c998e63bfc559844301c601b45978081184601cc0ef80c9006e280418c83170ad6111422e86b118f60da40f6880f00fa35647734445888a110400f8331065e0dac0564c739dfe2acc19b80c898cb357c1044be1885610125cbc36b065d03260648c6493fb39fc2a741ab87c204f2064c0c917c2110c4fe8c7301ce2e5c5978363006201941868eff1566038c03981ab039a077c31e863f18f21aa419083a118ea3a6c63d8eed1b1d27f659783630062110c0718cf70c7e1aa41908eff156627f450085031dba0e8463d8c7506de37f277fc03f0886038c0648eef00d93bee2b682309df316bc2754ebd80423af2685cd0b02f93ba62c388b49da711042a744cf87be133a764c3df07ba3b7a75dc4290d05390e018836300f10d2e354834a901f) (ReplayFast.packedGroup 6 0x3f7a6dfce190a1e3c9c1ec8dbea07b16dc1f845758aea15dc27c40fd87b603f42024dff805637fa043c1cb0e1e021a81dc3f9057d39b60068e6c8263008c0985039833a214a242c191090940de1ad903099db0d646765035844a089c6c2503381fe025a818c4b309f540be6b484dca05b0de463a8506a0571bfc1b8502983a64082813c463091936662df8d98a04b104446450238dfe137216bc2d7060540862df84dca03f002c098501d85d20aa280dc2f1180d3ae63258eb8a03312cc1b08680a01f12cc1b086849e2f0bbc80746b383a616fc78b46898d121aca80bc1e70a15405608d83d1082d06de056809d013209ac0db4d619e2640140e68d609bb70dec35f8633033a376a809c1490fc540460e68f12a01f03940a9500180ce40025f0c3d517c140360e9900b8b7e402625984d8a00f074c2df8e2181d63882802c10d080d3afe1db831e8e4b03cc75f46ef8dde1c920c1c6f50dd6060a784c7131e121afa801c1db00d540061e78f4a9fff0d5c1ac8c34813708a4111809a9aef0dd405ecd77040901ae085806a811702f404580989a1f165c6874ffd81c60fba07ac0f501bd3fee1d08fc28687074c1a14ff982363fd27fbc43511813fd60728daa9fdf074c6ca4faf879e3fba78bc4b31e2d39066f680f307b63c4c7d78e409fe33eb426e4fef81ce0fba7f6c067079e0dcc7eccf4b0d753f161b980150d753f0e08d83d10829004667f801102f93eb67d682089f7f076c07c80729f5b355c3384f71811a03cc04c40dd81f60f6c06e4f4387c23efa79dc2d906011c8e07987229dff03ac6fb86d31b553b061ed8ec09d8b0bcc0a74eb3879e0f245404e9f86b60d5c5654e9386ae0d645624e77898a39da734c35b06ae2fe2199c57f066538f61ac83d10d0138be1ad8357195538761e783c91765383e1e8811b01a137ae114822501bd37061f28e6885bb072416e81c49acb1af41bc4d3d8d7e0de229fc3651c1d111629f84449a3b039c7594d1386a238ba686c0e71b81325e74f8502992b019c69e401580ce0052643c3631d8931f61b38f7098ef31dc18d4c7181ce38f2385c36f0e1530be0738d128e4f0d8c39348d584862352055c43101552fb61718f3a825b020c0964ba386c63d0a2b1c2cd0ac5093e266824e84f70b3413d4489825e38720c1c4890305254e2668e92815b160405642a7854e254a5cbc34f09d129361ed8e1894770b5c0ff421d87921052069c221043a034a172c2e50a11284e22084990abd25ee2168402925f101c2d784dc854f0a9c039892f13d6087407180ff021603cc08689ad142625ec52682ef1a26045c6f5492f94760a9c5cb8025125e02040374b9786ba0a9c039822101c603fc08680f3135a2934759897a94a70cd418c42ab866e0c62153c2a703ae27aa153c1cd043e086c0ed81df1426295c5d1892f17da2e5c52685bf185e05ec0cf8a5306760c5c1c482a701c603ac74c89ac854f16fc10e821b05561a5c15386d90e060fcc1a384da972f08047058503072e04343e489ad0676015402b8a530a522e5c0cf87e2985f33fc38084dc97db112c2278f6714a52e8e0128021033a343410f821b1ac92e5e0718099011a25ec0728f9114252cee1ab8f64957f0f6c07e84068f3f0794037471587420d7c20a44f580620d8c7d68d1c883f31f47f78b97083e1f24643441f86e61af47f681410d761a946cf8b97083e13d45d18fc3157e0f9c07383cf07de0e2419d8337063631c421d857b0f3e0ed438a8b3a972f107c27a8ba31f862afc03f8bed01922cec08b8ff0883f13d45d18fc3157e2e5c040807f17da032459d835d022e30bc64a841f191f0dcc0118efe985f2e5c59d80c906ba0dcc27a8ba31f862afc03f8bed1676045c064835d010230bc35e86bb0c96340c03c807d001607b47b48c97190e131474b8f2701c606e4647441f81920d746178fc3157e13441b986bb1a0601e403e803103ce07b46388c971e6e0db4265852f065a143c20f88109f83064c0be4b979f8a1e5c3e4843a89eb03cc59d80c906ba0dcc7e18abf019213d4643806d010230bc03983db16763f045f6835d0d76340c5cb8c9703da347403e8c710226048406e8c8f03823f1e1b58352972f1aec68180c909ea321c1ed8b3b1f822fb42658e1918e200c47ec44f596763f045f6835d09ea323c1bb86c30d761c345cb8fc71fe12e5e6818fc3157e3a5c64a8ff3185e2cec1ae8e9b192e12cc5cb4ff383ae02040354b9783da346c68e84fb004631c422f8b9689eb0d7409083731fe20f241ae80650d7a1aec68186b500f201f420a84170046003c018839b1e8a31c427a832d06da325a7f8c35d1f862afc1b986bb1a0601e4018833718e137fe6ff83209fd700947534fdb87920fc22e1c62d0e56170a720c10d011a0f6c6f68099080e15a62b48e409f873fc47f58ba31fb62fb40788fc29fb73fc40648f07167600947ed4ff181923fbe1ae8b3a9fd73fac7f6cfc517d93fae7f586bb1a063b5459d4feb86ea03227f4c1b30ef13f9e0108fe5833a3e1a2b0c5610b193f8e6cf8d5707de0d1c26b4fe1801a05f27efc4cb0a3a34b27eec30d07920d7c3404fdb804204c234ac3e10d293f6668c8c8f1d4e2cea7ebc02b0a0d3f561f78fd386b212a27e8c88b01913f0e7e18b3a9f9f13140e24fcd8346008402286330d7e3d3a7e5c337062d)) (q (ReplayFast.packedGroup 6 0x4c609884b1052e26a4113822505790a5e6b38023044e089425989af1b0a079c79789348263012c09889a9052e23e40288e91131a24d44d184f51e4226bc0f384bf20ad0a5e0108296857b077c0e44297809606747bb89348263012c4c381cf0402090411b8301026213643818d2b09a2151c29e822504460a244cc85d903f60a5c03680e31f2e3d1c4ad42979ace08dc1228223045201a414b809685130e5c09c41318096073c11282230b5e16fc2dc81fb133226d4144895b00ce1f240348be1133e144426b86fd0e0238f467f8017000e05fc14d82a30761026e225844f1ece252a025c04b057a1944767809b11e60084113822906f61afc3198131003d026e767809a8427008c6b3409b8b22340c3c1878506ba026c48d80250ade030204dc7850f06084c07987850f06084c4bb8237048a3d3c35e8d9f02162594062809b1ad9084e06c897112ee151c29e8225044601b403981e1042617644b285bf01d61fc43f482870fed06ae0d585908f0b045c1ae82270452323c00f4783846e09141118229021a1f2404b808101891e06113822520b519462a0804a8357340c680871881b309041228225045203640d58dea8adf3a9c0898225045225c46d48a44857b012c2b782bd13320bf60eb8f12857b24d41ae81d7046e09140378073057a020407180c506e61af46cf83f501370e2404d42bd844a088c2d785bf0b6e261c4da82fd057915be4d48541844e08940ec8f3e87fb079c6c2430998ea3f5a147c4350f2d0a2607d828e8097359c4bf804b13b2008c49c826b8bda3a9a09cc10d0add012e4bf804b11fa24e41128dfd0226045c39189608097012c4e08051806e359a025c357009627444bf893906e61b1411282290c8a194438c8e4312c2044c6d4404b84d6090411b842b061227cc028804b04d625fc1128ec112c20a244dc82f301ca04e408683b18fee0a4c3f542898486090411b8541044a088c087903b20e104e61218241046e150411183fd07f241c2028c23704d610ac4f982410612012c4bf824511fa031405b8051110226e2028c22504460bcc3db87bb0f7e0a441fe87a88097014409c89f3048208dc184826b04460ec41448139048208dc184897f0446227411382230452007c49c804b0f72089c114801f06ba008c0a3875f80f217b668185918d763d3a144c289027227cc1208237061209ac11183b18efe088c2a3853d048208dc2c7843908761e1c1ea85fb0f1617b43c2413982720146042805082730ec402881390b2227644bf8241048a088c49c813d024220222c8c055013504e61d889d900a209ac4bf8241048a088c1c4875f13a216444b0813902360a24404475f92fe1e0407180e70ebe25823c0c9d912fe089c11489391db6008c00f475f848209141128229027a03622c8c3fb051d0ec6028826b12fe088c114842b13a202146b3804b12720d741b986bd0d76025c3258d0301e61c644b04289809e359a028c28900a2359a144c97f046e091411188fd018a02dc3af40518a7a08dc2a68245044600dc1d887830f02014419d875f0b220ee43c3426b84d6151c29e8241046e1fb418089b90f920a2473085d88fdb400c135c26b0fda220611b8245044608a408580c5012d21ee0f280728fdb088c114810b012e012c6b347e783b6410a14bc04b01890a3e1ed8dea851308941118289051e22b414388a2851f0894111828d0536226a144c2250446227c4528293116d09ae4dc8241046e0c04112822304d6227c4528291051e1fcc034888684d70894111826b11360a6414b87ed00d22202135c223050e0a2c144887b00d21f9a04ec09904d602727e2c0b71ef13b8e0738fc4801300240078f4a84fb3b8c02340f5811a09f407a4d6d81d635b22e7c5cf019142462df8b2f965e4022847c44b18450f4e34383d2984712cc6114f0980423c22846c4b303aa308a845c34d080d422630086cf0d8135967a28d64a10f0754842d05f1d49420e2d783f4a09f3c8c37f904ea0e741cc7eb508186c20e847eb85df0d561b8c2094d098042342281ec3cf01ce40f2684c1a31a110d2e18683c906963f5a823c5b7208d35466828d5109ad35b62df83f485db0bb46b6507f8dfa3a9283ec6c306f541ee00a86d0a0f30e5418d50738d5234f21d9c3a111a502a605483b280d7078403546e18742046c7e183d101ca1b7c370864b0d5241cc067425194b2296c12850778722023c04c4f6986d2193a38cc1170e323da283ac4cb1e4d41ce0058506a0e3022c04e822904a125ee1ea810312f541be08d8afa9287250c4a2854ea0db0d44203506b82ca027a834c35b16c9419e1b3864ea0cb02340778096a0c70acc04e4e578a46395a830c1211c8500d619080350c51417e37f8f22a02f117c80b4d2d899634b282ec6bb06f5416e0fb8d848e5b18e439650598bce366e0fb8d9aa0af089411381caa0ab16e480450538d863c8a2a2c477045a3d3428482e5075e15142f7505186ce1a02827c5b72011413669583f2a09700dc198504988ea254a494c929124e0942823c4b309a9193e012864ea08b0f241f64fd99fb23c8a821c223044a0aea387c34707d9162e2dc84dc8a4f1c3c2a741f98a4e0db423b858b1e9a07e40d450418d4a1c9a2c5c5270b1540fe31f86a90e4d162e1b684770e2e12bc7a6803b0b1609440fcc1f90bd2142a7efc36d08ee) (ReplayFast.packedGroup 6 0x847aa48a786b21bee788866c8833106412b8aba88332cdc1ae8e35185637ac1b940cb98da032c641841917d22cdc4cc8397173e25ec13385b5824a0f44440441998da0d5c1b98b370d76340c0658c8318da22744cc8b9e819731b41ab83730d76340c59b8031130e01e413381131e1a31b41ab83730d761a9459b87c5073e2e8c22f80311a061c240c281e7130e099c03c80650d7a192c6cf830d141e282c5cf83cf0e321a145f484b1087e13cc649836f1d0a144c67d85e70832107c61383ef07da038c06585950b6a3a6445388a90dea0cf418986eb090e1bec4554c2787120c5c18d849b04ae0cf2394c3571e221c6a0acc3db072e372469a81590e512f960898f0a973700c42f3836f1667143c28481e708be39c255bc35d130d28261e89080940f0d9c0328d030d02003c75349b5861a4062495c36f1add170e1e784a989520fba133cb330b8626d4133892b184e07b406485c3039a2adc7cd8d030d6e346c38d9037001a008c0008c6908be0aac7e5833708960cc47528d3b0e02018467f8fc09257075c2e1cab700e601bc03f8be50b86099c064835b06e61af435d864b1a061c646cb45c39e2631fa2c2c6bd12561aea133c0c9191a2e6c6458ab7140e2824599835d04ce32242278d1d00fe02045f28c2703a2067c4c6837518d21af436186bb0062367c6ab8d5f0c56340c35280790642135c26e820909220e7c1a384b7096a05142fe83b50b0a0fbc2e14d1d956e3b3c6138c89033e01b40718c8b1a3a113c064835d156e281c504898d06ea31a435e86c30d76355c6af862b0d4a135c26e820909221f1425b84b50bfa0ed42c2839f1c6e170a133c0c9191a2adc19d831707123d9c2258b9b1916099c5f2807f1d32382c68e80e318fe38de71c8f4e84cf323455b8f3718d200c406483571ece112c2438b9b1916281c5048e37184e07447a78f2f0d7a1b0c35d81eb03d2355c68186a509ae13747bd8ba30f8a12dc25a839f08d61bac37886f50d0e15442ad80b905ea066c1334e399fc61af271bcecf156d2e6e55b8eeb184e3a44644819f1735387e08b87d09737032455b8e9119120dec36186bb0c56340c5998b9b18d236a601b833706da0aac197844b1d192e6e55b825717ca22744cf8b9a991f19540954ab78192323c6d48be50106309c55b8f85166537ae35f86331ba306747a84da981922ccc6ac8ab683f30cd40fc4d9781e62e6a6acc0211edd342e0108d0b1cb534760e6806e991f323c7198c269a0306944454c8f956e067442d8ab71fa22f9243ec35710f92afe2598ebb1d4915262a4845c94b307440be4a559d4a356438d4a458a120b946cb49f381c60fd24f2c2f7083d27662bd8561063526d60ef8c8a935f0da477e49a99e9a39524d1c3cf024a220245bc113026517de2fb88b68a9b09142a683ae933f03cc74b4999872e390207ac3e501e926361558337006e1c562228482821f141c71b87148187023407b83970186043c55f498786e631d4393497f87923f524bbc4dd08960c6a271c31b00e6138c20344e5863613941c48e80899b0c6418b856b099925c61a986bd0962355c1cb8d6092cb0e6418d496186de144c28685e70a5d25560898f0c869f130c1a780371f9610841bf832c929f0f847e3415187aa05424a1c1cd00e524d60f28400926303fc74b492b8c96340c38c48f99a06346a456c36b006e0cbc509805e899b133422e462386de41622e4c42f0c4505a61ee83df06a20dbc2f3851702d2139c28485c91da522966e88f2691470dcc35e8d9f1aae401a241c2ab1c9a3f2a223c7e500d21dea0c7c18f088e120a44ec1171c85226e70f84da821f043c04690631d8122061b383a11c721f12404c1471e61060e2bb843d03051a8e5cb850e88433b7c15540b187aa108405886a28fe33b9c1bd459d8b3a09e220cc41b08320d4a3f6c5cd02d11fae037807301fe02123f4c025022e3474001864e8f7f00947de47bd9e362cea3ddc64b019d1ede1b782ac8f5302cc3cbc223045240ca3cacd5f20a51e360d1819f11f91dfe25f8f268b231dfc1ae82bd0f0e27942c8878b12560094796478b8096088c11480bf206516460f381ed0b211e1e71a804a8f0b067c102477f857a253a3b9c45714a519460f390348b23089c1128d8514b10ec619f8372852f115c27241dd83ba094611382251e7d026e14c88228097012c100809b03b6072e1218241044e08940e181c9099607fa0dec1a51f0d050e3de81430fe504c611282230efe1e34149879481370af402581310402090411b83010486089c11281cb0962132c2c881bd00a207fc0e181cd04a2026c4aa8f4f0d7a355c26b844b089e3d9c52a409b8a96151c29e854d076207b404d8c23128509461218241046e0914128894f03da0ec20dec04b05de132c1008243046e19440e681bd035e0a5c3b9877d833a24c23b9c04b05de073411b8243040206bc14b80850efa07b40ce88f28b23072c265859100951946042806e8b2328546b38023127a15be0f68f2e83970af402581310402090411b83011ace008c11382250396079c2b78f2f127915be1138225039607240e68d670402090c11b82ef0ade06bc14b8227044a072c0f38023033a24ac1a1866f1a061c24479456f83ce15ba221c443068515be02883b185de233a15ec227044a3d0214bc2250446205c3ed80690ee5)))) (q (q (q (ReplayFast.packedGroup 6 0x216a454c3b90f8922063898c750f8921e608b81b910f1017e456805e883b107461282350f91107620e80c88e3304841e48880883b107458d46b18996258220ec35d06e608d435e86bb0c96340c38c8f971705106e36d8661029908d611a807f083a1aec6818b1b01920d7420d8c250d7a192c5e6871917061a9411a89bd137228441cc83930d620cdc19d8c21185200c43938d0504ce3ac461646b1883a1aec6818b1b01920d7420d8c250d7a192c5e6871917061a946ab82350632112c0798073039a28441c9808d137a26e474b8e790196384c75284cd131a30b46108d191151107658d8f4f01910c2620e8508846b08d454f831901921ac461083570612032c22b8c291e0e3a82184c30d0632112c20d8c25061230b47918c230d760734800807301e62e0a184c35706e600ac18c8317137a26e435f86330612099c1b788c906a60f741ef8e13130d23262b589bd13720e4c6e146b1819208d418c844b062e15ac1c4841b184a26f44dc88c90ee6032c1c98e13136e099c1e489bb185a0db46e28dc30d62169c757802303ce0de458d8ee70e1126ee8428f23039a1af40398d9f1ff926de464823506320c5c1c9836b137a26e4613423581922a7c58d80251e9e1afc3198235066a261e6938c28846b2a7c58d8025083630947a786bb1a061c241ae8079059e1afc31986a5010a03fc35e8065137626dc6108e97061a261c1908f650196099c1d181850d2a2e0c1e790010d0a10fc11a4c97816e34341bd441b992e106c6104c97992e30b40648ecd153e34540658d1d9b9e112c80890849a2b03241bd86bf0c661dcc61480210346396c58d4c97937a26e420d8c2106da325c18b8319072a0e3c6e28be907b2384c4c688c991922c6a64bcc971635343635f86331ef1325e20d8c21066a0cdc4644c938042068c7cc48c998522a7c7e480c88837032420d826706b2261c58d44f79b26093c1ec83d71bd2384c83c441b883641d4616441b991a325c21680c919263084215837b0d761a9468184ef08362c6c042838517463e0c27b8c2906763a4429588c8992f04341cb8e151919324e1b58c8d87aa04346e7839709c6100c802842b0b4237ea645c5af2011322655b8266990703ec74b4c7f8242419a634c03118d23412599c03106c62cca63bc35d022e1d7a631c121135d317e0c781c498b3350c285471f83ee37c20c3c187003d1b960ef8e5083031b9438f417b898a071a002c181000a05ea16ec5ad05b931466288c4b033a2b72628c19f03462a92370c35f0dc1311e5e2812116011bde37b83169877046c1af8ffb021e1b7c0058eb88a6f14dc69b489b9b3e355c44d4bdda09a1c0a1a5c35f06952e4e090811717852cae7dc8b08955f042c43d49f583be3c4a091cec91d69031e0638c468007039c68681170006053432e8e9c818f031c62c812313ea3144086839707aa138a4fac12303be01cc0798b9301fe2f7459581ab86ba06aa091cc63165631dc628812300e6038c08580f3083e2e4c2df83cf0d833df47a7412398ee314463186c1155e0c640918c5f089e27d2557c44b13eb073463b8c5116560d7463183750d7a355c26e85bf13e9048e595835d06760cd45578085024630ea63bcb2b18c6031c62c8f13021a0e5c6e783d5039a112c2038f4f0b5e408a636c10b1f1d1b063e48f9700da400c6288b9301c6107c1e78e6118c616fc1f88d2b0d823d3c59549f19f3e390a3b3c4bf1e4915ee0718072818f311c1ac8b2b0af62e4c06386fb155d031e063825717b915ee0638bdd165615ec6288c4706b20f246368c3b1f7e095c5578025083e28441c483730d7a1afc6cf863307da16fc63187731a4e317a063c57b18a22cac2058141086e031c5c9876701d627c23b3c57b18a22cac2058141086e031c5c980f3011a1d9c0428c771c920e2404c80550ff131de7e98c46818f04840a0840b018e039c0dc81370cae1b443b787d1029e3f6c034810b100a0a7420f48cb81ce37622bdc57b17ba382c5578b2b188e37f4089812518ed15ee6238c7f17260d640a08c6d1876102c1bc86bb0d7e1ad43198fc30736140c1cb8dcf1d9a0cd42bd8aaf0872317c4658f7898ff31b461d8141011a372407b8c9689bf0d3426f4c779b922e4a636cb2b06be261c6234c6998ea3d3a615cdc31e4d27d60ed841e93e33efc20f487d87ca0f8c709412380560c344fa89f106e61af435d86bf1a061a943198b3b06423f5c1d18c590d2a2e4c03383cf0d0a10fc59580790e12048c2798185046b00ac0108ea110fa011411a846a984f133c709413b8aaa04ec77a424d9a8e3bd2062c23b049a031202fc037066e017402f8d3b1426412a5f6c03104d52fa622a8e7c973f077c74b806f020e021259bc38907d92aee0108d14946f0cdc01b80608bf706740cf8ab88bef17ec2fb480984ba2022508c0f318ed13f61b484fc941f01fc6dc4a0d811a3bc22cec2cd0b390e1e1ee8386814f029c5f649938096264a505c591146d27f61a88ef291531c9c13340cb819603222d5c3931c2510660718a048197032c4548abb066e140c06588a915760cdc01b841917d228445068c8306320c5c222856b06f61af46cf85ab01c6039c5cf88ab872627f22d5c33706320c5c2b58389006e11146418a11141a39241f78267078e0f3c1b58353173e0cb41bf854f0b561c92454c41917d2) (ReplayFast.packedGroup 6 0x369c01280311226014450b41018136037412182370b221344294849d1ece06ba004c35b09661bf435b85750e0e19e468181ed09fa346c03e820704b60b2c004840f005a166c7b640bf86b612cc2ba8d0303da13f468d807d040e096c2c982cb0012103c0168f6c8137040404d80dd017e28f40ce891303ba3a4419d80511416251c50b8319089629520eec19f146502fe06e859109a2026c08085290b22012c12182450f2e02fc3be8d67007a06d619a83190277112c84241318966417c7f7410181ba27b44e4859109a212cc2958101027610a436181308277136426b85bf0896373c4e841319e462722080c9c9009608d417f81010fcd026e1128223026204ec4e4804b013608d417f81b503b60aea0dac1fd0469026e09d89c90b22134409885470a7a0a1404d810d13a217642df81dc827704c406e81b50b2213442948213027507760ee82511099084e07f804a83fb0404025413b8b2203741138225013604ec25884b3142a076c0e4409b844a088c04d87db04a207f414982950fad07f6112822310460a8c3ec413b844a07f409d88330c3620d209dc1fd090e16442fa8213048209ec126828704660b3409d884b0c1a21ba13dc5f50b5e1854302860f09b21d243a3884f10961bf413d8ef51c7a1c72143c1fd042609041438d3f10990a1e306859d1a7e21c2120c4870bea1a3c3908ef50482093630c8617108d0906425861b10c1084e11188250c36209a0fec04b028217d4112822305d207f441182c5042620bc2cc82790d1a1a7417d8cf9105a185c41342138c26209a0fec487009605042c885f504aa07f416282fb0d3e1a6c390868b0e6a3bd410985af0c0a183c26c874f0ea221bc37e827b1c7a158a109cd3f10da185c43141fd85d2121c025814101ba090c1208237048a089411187d903fa20f415f824d142a280c1ad8212849b089402584311069084e11287430e8a0fa476e41fd84aa17d4302860f049906d609885f501ba08941118a3d057a282c29484b3090e084c17481b505ae050417a809b019207f415f8a2b0c0a183c26c86fd050e0954181824d907e20ec1268f328607095416282fb0d3e1a6c39087351dea1d3c3a8886f1d8e158a143c22504461cfc3a08823105a20c4763825f1e6635542b1409b844a088c143828b01350a1e11282230fae0a1c3ec42f58a8e14f408080c903ba040c2ec42d78426264c17780c905ea0ba406e82bd0a52121c09885f5044a088c08582bf0c26183c413813b10c106d610982e9044a088c2d781b50192042c15f421381ba0af4294813104260b5c252861910810b5e24385f504460c0c2fa82230c36209c16b88608607209442582d784b204ea109c131042609444268613108d094630a861b10c5084e109861b044a088c41382931069084e1128223104a0a4c41941dd844a088c6db81b5844a088c146829b104504c606e852b09a2164452089c9048208dc112822303ba094418180c909c20bc441288330526213206ec2bd14161e0410980dd044e08940da89df124e28cc4a5802506ba04c421341b5846e090c10980dd036a152c29e82d708e60ff42e9813108ba1dda1fec21301ba0b5c2398237048606d40d2854b0a7a11741fe44739392216c02542d7844e089423988fd13920b5c49c4473846e090c0da854b0a7a0894111813108ba359c01184730a02113c693881b105220dc318863700d2355c6af87e109ba082414885af05d20afc06445019ace008c4418d2688e7244c328847287fb113c3bb42138426037428083fd0f0224e21fec225044e0d8c1fe86428a03140450580510a96151c29e89c11446285c040851f0096289c22e8e0b025a113c50d85d113ee16ec3d04643870a340c35d83750f022722109c05101ba1bdc10984d10b22190a109c051042601fc0258643942e00c41b1864284270144801805b0ca2084c79786439466194432146f78f16251a031c6f700c5190e0cf8da68ba7090c1208237048a113c494450189a21464185c591139104c60ce8243048208dc122819f12510446178830a81bb04c408880dc884f0ff46d34111844e08940888d6700460ff423941118a3a04446b3802306f606740108f7485af00941fe8f2e8223012c49c88fd00421ea443f40dd8262244c28e89c9128e194401280dd033a369a06ec51d139219444a381311226146c520851514160cfc1b18a1702221b6416b8643145603747ad42d78b6e0fb419a8e3a81bb044c1b38a2f06aa089406e83d50a0225b42138117085a264a088c341044a088c2148d5f09b2391c10385af0b7228ac17480c902220afa098c51b0a2a147479b8a0b0262031c49c89c113920d740258e0b13a216dc1bb86bd0d76355c68184d9070a12c40f3905682633cdc50585470a7a08dc11382251b0a072c0f381db05ae174c02d8131142e29044a380c9070a0bc47d34131844a088c0258e0b00fe24f44ab841f149e04c42df8789050e1e424abc9871f4a27da49ec957127a261e178813089930cd411684c9062e0c641bf8e128247116c09145ef848e06c216dc2db0bdd1a8e25f86a28b4f169c68f485781ce387a1f5c3eb0fbd1c7638e856287d7215c1f588629193039c57b48ada0960cb41b68842883b10745f38b9d01ce320220ec41d16fa03a4605441d81d603945de418b8b4a3cd20c3c18b030d08d620e8bcd046a)) (q (ReplayFast.packedGroup 6 0xc463b41438286051c0a287aa8faf15ac6f747a1821a3c4c1ed82b28c1b16fc30643b1987e1e8421483b1039a077c0ed8c55046a1ea622790208f4318dc3618fc506e62a9c19b8ffe876330fc5918073035603cc5c543418b6e1e841c483b109b20d041a383771baa0fb21d8c703085234ac36183b107d91e8618d844b20460dea33bc1db04690ace04680db141a04f470d867681fb3c1415980fc8f2f078404247959dce318a3c8c45d03ba384c6f4838f08051e361ab88768f17067c575478793e2220479080a50f0d1e2622790848f0f0b3c70045a7833a068c629425584aa169a213c1d5084d1e0e7df80268f032b8456f84fd15491df664f8c8716a11d7e0858b348ea308f46e9474f950a2b7c54c81ab14dd0ae615c8fb48e9308fc77d45ef842a057a2c4cda30191154607c887a860309bc2f783008303154412f81810b110c0e0e983028b332ba455c85bf15b90b161628e2b0b31169e14d8fb68313062451d45998b320b14146827888eb321c6744109821211d22bec57d0b4d1d1e01b88ac8e8b0d7c7fd402986da00a23a1c36d1b7d1d061b18b9a8a8b0db42a240b1885602c239fc30d201d1cf60758ec4860b049401342af84d20b5415783048e5b076c67d47219a96227238ece850d7518ee1ea8395071e184a097c12f0c751c5e1af8031024201e437bcea91b5517a627086bc8323064469785088903167418c4247848e17a424046d59fae1cb435746b9862e0c641c4844b205e0fca116c33504591a766ab8d9f0b6e1c3c7234009801240222d2c5a50bb11a3e5f182f118211a361ff8844860309bc10883008ca309a415a83008c870f5420246199a0e3eda30bc01d1b0904d609a8f3a832314240c8850e8c27133c6de460fa0560f02306c3cf01d2075481783f088eb10c47d843d99f960e3c1ca82ab006e0cdc1a683d907ae0144222854e8893340c2598681001e346a1ebc5810afe0caa197c0ab08090c561eb83d91c260c541ca834d06a237a423a844900360cba302c8e511ce17f445c46038a323caa2e9c19f0ef1167676487668b37073c5844593868e13522b1c3c90abb16dc1f6454b833a008415e454781e63e5c25280848a8303e40f080728a7f16846c441c59a2e071227fc5df0a7e13fc1a3845f08260e6c825450186ba1d7a270cd9f0d0a3c641f844a583c601ca247c41703ce17742874473806e0ce4030442783a208d2210c87d1e150ff60e8830b833a1cca184c13310fa0c62181cc6d04b7073c065402784b62dc401381d116fe073c5578b7285f706943994027804e2dda17acfd70daa392201dc58710cd00e60d98852805300ec23e832e804f096c5b8803916fa067c1bd86c31abe18ac102802714ea2bcc0f68b81005236a45ba402984b62dc401c8b7d033e0dec3618d5f040a1aec57981ed1702132c0f386a512be256c5d1845f00522dec1b78961099e364c0ef8fcf07ba36b46914029956e2bca013c2f516f2096c5b8803916fa067c1bd86c31abe081410482c70d7e18cc35e86631b3e25644ae80211a4e011c0068029004e09740be81790cfe112c33d831b0712157414c829b07e90bd612d8b7100722df40cf837b0d86357c10286bf0c661aec3528af304b62dc44af895b1ba207b417a8a7517022dec265872716ea3f2c155836d131a38642b5838117d10bd612d8b7103da41d45c042d783be3f3a166c3c91c920a7c1f642cb86ae3b2a01cc03916fe0b2c3728b80859700e45bf825b16e20b2c0ce8e9114e90b2e5bb825b16e22bcc0f682bf8f2a081215ec0251d290aee1e483c10b6e066e78187028073096c5b8803916ea066c53a8021033a3e1c5bb419b96ee0aec7b3844b00722dd4243825b16e225644ae835706ea2bcc35e86c30d7600c46ab86631abe340c3528f2f09ae390c3e28ba303d607a425a80a508d61bc4343819b000a095410442bb95e600e45ba803104b62dc40f68f2f16ed00e619a8319089600e453a8f3716ee42145c04039866a0c6418b825b16e2067401c8b810e662bca156ca13092640e201cc33512be256c38b84c9045a0db401c835306fe1cf4709425b84b63b3c53a428783c63c4a12dcb7715e63f2412d40a19eee3cbc1ba887f032a068435d8d0300f20b3c0508e0084f712cc6a8425b96fa2ddc7678a7518da096c7328b7e84b72dcc0eb8f1316f216fc579835d00e6038c01081d506e61af435d86bf1b3e355c352863307ea40246ff8b811fbe2dd2128c42107263f2a126c31b070e048a122c4bf086a10ec1b78517055909061dc848e8467019482842278c063ca2112c1451e61083680987b283fb12cc1b486b883f7112c00241dd8396070e3c385470a7a089c11282231c6a15040eb8e331416070c106878318da17640ee80c88397072c3c589c8839707ec4ef81cb1ace026c1218245099600f419a8477045a0db470c8317061239520e5c1fb13be072c19a88d48397072c0e689c90b2227b40fe8ea50427112c18c41fd939210a43618f2313d907ee2a5853d090e07ec15e845c83f707ec227830a83f7090c11b81af0f1a026c43241dd83aa07ea04dc1dd013607340e541dd8a82026c0e68227044a282c0ee81d50192070c107806a83bb07340258101810601ba04dc09b03ae026c113822500de083c0e140dd83da0da46d3409b8202272406e8a3d0136064c4a381ed06d2) (ReplayFast.packedGroup 6 0x916013804b05ae0f3c122899117be2c2c074835d06e612a435d838903720c6c2ce8bf2848b13c40ef8e9701c614140138031079e113438988810f1a3c8435d839b08be079c68181b91be209147218cfb0226142c21285171831141625f804b13121c4c55b86bd04ce367c2ce882489e30d5c1868027079e3a440338b09162603a438986bd03be166c0cf87e71632145c27042d79d222fc45878be318160d5c01881df039e067c6d381e705ae37c4122818f19f6142c28b83070d1e221a242c45f12c10b7625f82dc889b16ec360443f9efa1c4a16ec5170e810afe0138067010a0afc16e8bcf17b62c1c5e9823517b20c3401883cf0b7e12cc7a58f1f0dfa2f5c26a844b1ecd0b7673482dd081b2fe45ef8bf102622fda16ec02700ce0c3409d83cf05ba1ca458486b316290b761e78beb183e065607481d3032904ee6078be3181a0b740e9813b1ecd0afe0428e91057e2f3c5ed8b0718d22f5a15fce91081a2fe45ef8b0b17ea07b40e7819f057d10360ef8e911cd20b7420681e7090a3e94171440d804e0f3c1868e9701c613140ef8e9100ce0b5c0bd884319f60b8c018840d087e1c6c0f6863d10e621d42788684887f30740cf871311021af436184a91b3e18ac1da8de7104910361e98f1f039e2f9a1e9c1cf17d50b8e58b859b1626118c0cf888f00ae207216ecb0f181e13d460541ff85c635340ff41c985ba072216dc64d1c4d06f62ce831a8343113c0cf881a832b16fc1ba86bd1b3e355c1f981779c9613720bac3c91fa60fc2050c44f0c1900660508cf7003205d44d089a5037a08042608b1282eb028416d8cf7003226844d2803f1e462c4c0f78c0b1f2238445f3844b211902261ab80a306e500660de82fd037a006416d80a1011205ce0f0810b00e5028e010802b061a05ca044c4ef19ee0084100802b06ae0c34044806501460dcc0b9c6bb043e04ae35d812b0d4a15dc59d40cd8c4e3a6c67d40a389de266c4cb84c081131474010802b06ae2c3c58485bf03aa0dcc35e86bf0d2618cc02281d703ee1c7c768819304ee038c80e821680330b6c0de80a10032404428285111845010e0f0840080330b6c01081bd014200ac1ab830d02e605dc7918b2f18463e1c3de86bd0d761afc2ab844d02ea06540d085770d4a18cc2d18043014600642cf808900ca3cbc39f821f03e20df46874089861a195200cc02b1e461afc319804306ae1aec35285a30146340c3de85770d7a0c342df8997161e01947978e430e7e00640f8839f019a02220bbccf706ae303c4d689b1087e2c5a0b9c02100560d5c18681d50a0a12cc7918f870f7a1af435d86bf032a06840bb81730aee355c68186a50c6613542d180430146167c32a80651e5e390c39f8019043e07c41be80cd081a165c0f783d28cab2c3c80087828b3f2f8c4c281ef1611141610089ad1362130458b4423867a0c5a16dc2db05fa06f216dc423004206f405082db18f6306a16dc02106ae078c28286031ca612fc28c82db00962c4c49b8ea10b3a18cc69e8b108a0b0d5c41485050b3e34244d289a106e607be032802106ae0c3435e86bb1a061a941c28e431676168c7c381ef09e607c405281a10d0a3b1c3c3459f9f92307216dc2db06e514165898d09162d10fe1b9812b80ca00840158357061a1af435d86bf1a061a9431983851c862cec2d18045030a0b3c05281a10c8e1a1c32a86f108d610fc3428f45079e04aa16dc02b0d761afc74287090c660d341b785050b3e01140c982da884702840de80211f0e06540d0882f0a3a20d41ab87130d761a942d1839b1a0641cc60a836f162a390c3848e850226108a41ac1e31ca10b6e10b860905b520be1ab87130d761a942d1802b0d7e18cc02180a31a061af43de8577061a399458a89a7181a307c03283851c8613cc0f88f450d0a1e1e32383cf191d099655989f1059e1ef4232802b1e3e1c4c35f86330d8618ac2bb878703e6069c335804704ca1242384c02b1a061a94384901716751f6e1e485e906f106f641787db17b206f4050871320e61af45ea8d5707aa3c4c1cb8dcf200a0734704483387aa3c52418c0850f910ee61dc8490905f1f6c05081bd005639ec5eb8ea11a1218bc5ed86a50efe141c5ea482d85e208223edcfe70141138e0ef87ec89bf140c1cb810d1b9e137c27141bd837a02847f38bd917a61f6c4c0897d09822c1a3edc30d1e461aec80080271f7e08d42139090837b02840de80210dca3f9c63d8bd6837b028401087db037a34247f28bd69053303c6848c0a8fb7115c3ed831b0042012c7c38713033a1af44c18d9f12ca0e4c744882783be209618d838900e613ac0719082837b2f6c0de8c1c8fb700847f28bd28fb331e41bc43ff8b7e13646c6902a81430ffc3ec84ef040200844c7898b16160d7401280a0898300941ae802101410ffe5fc8b0b09822fdc1ff87da89831f642598f230d7a31b46ab81d717be3c4c0ea8d9517e10ffe3ec8e691322012c0f1852308ae0ffc18d84ed098613042b38e248fb73f245fa47d98fb62f3a1ffc073063613ac1c483ff17e20dcc6ea87d890471af43618d570cc6357c40dc4dd000a0a6c10447e786f60bc46bc47db833a00847bb8b0a8fb3038c1f787ab81e61b3e1e780268c4f0dbc6cd4499811a007a110c6cf0ce9087e10f82210c4d06360c684991a5d051e7278318828b))) (q (q (ReplayFast.packedGroup 6 0x53c05a80b9076e046401a46f186ae00643788e9106e61c2438e899f17191c762c28b248e130d5c1b98e910e121ca438e8731933e2bfa38ec35706e61af439486c50cc21aec35286c31abe367c18680e71f5e0b3c2798aaf166913ce1778fa302a613cc75f47098d8a198435e8d9f1d221c245e48551192203ac7b981131e16354c50847099d2216145b446f180320d5c1b986bd1b3e1bc419e8f09062e0e247d7899f15051bc61ab83730d7a367c22b85cd898a209a290c5211d221732290c59b08ae2abc29084c51a411486290843b06f60c1c35f86330de23e2455246f195762ad417781cf03be221a2e6cce51896173479146c1806227c4135840d881a3382349c2ef13c91a3e1e383c90ece314c7f38ae28cab0dbc7a98d1f06a5193644e81170ded188e2d78c728b9b1aec681871b16b1166e56e8fe71895165e6298ea3171915a628383f1078e0f3c1a9836f1fb62bf2283c0eb1191141607580e714f113c60428e60897b3dc42b48dec890b367c57a83cf059e0fc425881df1df111366cf80e7079e0b3c25e83f0881b044c08b8f0d17810b3e0338a00835b0dbc267419586de1c7209dc1e708be1ac2098c5e70869018e0d6833b00c5006607687c901da38cc076806f03b604c45e7801902761134242840c827704c45e78019090a04ea098c0ed00de076c098801909e212142828507032a0b3a283c01917a6195422641958d260652282c48509e203b400c8c0d17b23e5c0ca44f1826200c400c84f10a0a1a3c5ed450589e2134409d801889e303b4730801902762f62122c51f0c4504c60768e33160e04c4636864c826304c45838b0b00322abc25f8e91048a34642cb4131960e03b46368e61026112160768e60803303b400c8a5f151e2a4c719806d01c601bc7308a99090a076c5464485951616fc7a7843f0d7a0d1c6ab8fee88ff0e5415fc459063503b607682fd18da03b4040801915262a3c52f8a8d057e2a642df847f153607542718485152d138e389844f2045121676880e303ae1c7c28e8f4f019a1af454a8d9f1fb511fe54682e38b7e12cc0ea905f09b10afe076808100322a4c547830d14be0d7403288fb0096078c03980e3057e2a6c28c8e530b3a1f6c54a42bf80623c7c7328a9681db0afc7c880ed179e2c1c01882bf010a08d41718bd9156e2f5423f907517b511fe78f8f2317ae1af47b38d570896075475242e380623a445eb81df1f42009c2da8bd50efe3c7c5ed40ed857e3e4415f808501da2f7c58582e317ee0c0c23f8bf909963c9c5f983790d7a1b0c6ab86631abe37840d08bf488ff0d744c5905f20aa40241ba86c30d7602fe6af870d017d0b8e5ef8e9117ea067c0e782e317f20dec3618d5f04120bc42718bfa85c72c2c282837a81db0afc076848513ea00c42658f2719120c0c171902d182611fc60a448581da0d5c15f8085161213c458a830306ea1af435d86630d4a12142658f271622141c006800102fa067c6f08b1289e32c243bf8e9116222c4c2cd819f06f61af436186bb0cc6357c35282090a0e0bc40068001163205e43f685cd0a2e0a6c14c8069100103b604282bf01da27d427882e30e520c0c60e8c1f08ff1c4c227819f10450b8e0428de1057d03b60428b09162e03b458a83031e461af46ab84851d4903b604282bf03be131474b8e9101da11fc17143458b7240ac26e42bf98da0afa093c017068a049a242c44b089e3d9c58942bf810a0afc2428bcf160e267c167c03117b21a3c5e982350b7e00c41ab83751e5e1af435d8d571a061a947218ba3059e06140f9866b084e1bb439884dc8d1f3c7c5eb8f670896109c8424485857e0214242813b081b1954326868f0d262f7c18185bf06ba0dd420686bc8d270d741ba86bd1b3e355c349830307a716fc1e946939d363222347cbf71d362adc60a46558c9a2fc41ae83750d761a9474d87c507423022326cb0b161e2c2458a835706063c042df840d9b3e355c1e9cfef09ba0d1c2258b37063504ee20681311cd204ec27883d3060639a41ba86bd0d76355c681871b183e1ea460e43d389e23d9c22583750d7a1aec6ab8d030e36307c1e9902089e300c45f580cb09e219267b386278896167e0e8908482632c3c5848b1702622c522cbcb0f16122c4458983c90e261af43618d9f0cc6357c2cd84bf033e1f9c1048b190a2e1394225800505320a6c1f8450583da2f7c3618d5f039e1e12278cbeb1e3e2f9a242c99f057f021401382bf048a11345e78b0717b22f4c11a84cb01d200c42428f2113e21e340f3812508be25845ea448597a608d42df8f6708963d3c213889b0d7911361228027089a0f3c0ca8bdf17ee2c2c16bc0e90b7e1b020cac02706ae065424284f101d20d5c1ba82d709960d5c1ba86bd0d76355c68186a5070a2e8c0f3845f12c2305460981d30f5113c607483cf06760c5c1c484a99bae3d3a242c02706ae065401880cb099612a44f88f210f1a2cac0f3848489530d5c2658f6708960744307841f0a3600c41ab83750e821aec1338d031ccd06561e78b09032a2c52226c245004e2fc45878c0d006211344f88f210f1a04940f3845f0d623022226cbe303a62c3c0138f670896132c018835706ea1af435d8d571a06137473386491812146c3a04245804e09145e78b0717a608d41e780e9089a031c16e8bd507373d3c16bc1b90d75) (ReplayFast.packedGroup 6 0x11d4648413f803206ac09f8ecf171904fe018835704021ca44518377179209ac5ce86bb09962f0c68181db070a079c62f896080c70064022819501ea087c1ab833b062e0e2403184bb00620d5c451837704d61aec6818e43022604fa031c33b062e3d9c22c8453089606ac02580630a0e31b44b18427046a42142e08b9106922e2a283c389035600c41ab872911460ddc0e8826b0d7a3f8c071807303b6259c1338349174111d674d8266843f03d400c8195008a11d410f44b99d9e3efc11a84270799087e10f8ecf1649087e1ab88a3043d11d600c835706763d9c18b847509720c5c1c4835709773b3c7df82350b7e03ac63944b98712112c02588a306ee074435e90851fc6038c0398fbf12822ce443e8e9b056511d619d831707123d9c22583570972018c23a8af489730ddc0e886bd1fc631b4283447581ce170a1e6c5bf06e61af46cf8d571c4101ae040806a827f3efc786826681eb0654022801901ea04fc1e68ecf18b50f3600c8c87003206ac1e685ed1c86044c03180f308cf02346c08c54879b018c5c7413f83561ca409f8cef178e3a6c23a413f80960cec7b3845308b20f343948f670bda390c1c2811303ce04fa1e6c3170712119c3948c870799119e44e8ed91f5d04fe2338f0b027e21f2233ca5b08410f365e5897906922f12031c08100c503d60ca804501ea2d9a15fc1db019503d607a8ecf164d03d600c833b062e3d9c025895107120d5c1c98e1306e61af43628d9f0cc23ebc580887d01ea0afc06542f7872603d470942bf97ca3dca0cac0450032065415f82f71d9e312a17bc03104d633742b78ce51d3612ea15fc04b057e0cec7b383170896114c22c8ecf05ee27541e68349190e31221e6c3cb210a313a1e5cc6d084d0bde7b3845908a6112c19d83170062012c0e8826b14aa1b0417b83cb148e0f3443e80f308a30acc03943cd826e2eec08b8771100e01a40ed87d301ca099a1e5c4cb06fb0dbc267865485ef00c4135844b06ae146c17b8ce306ee1af435d8d571a06137444e85b917763efc13342f78926146c265845908a60dbc74d84cf06a60e042be8e130a2629444b981e705ee045c7d4434986de364c2678d28864700c4753889d19be34645df42e398da032a15fc03104d6337c38986bb1a0622742cb8e42832b01145ac8b5b1d9e2c8400c8f67089607440ca908516b906560e8833b1ece112c1ab84cb06e61af43618d571abe13746368b31068619940f3851b0f6e3fda0c1c4350f39011600c8195057e01140188f0915d231dc54183411572060c1718aea830700c474d84b8808b29b400c830d00561c4c01086bd0d761afc6ab86a50c662cec0228b67030618b410fcc6d1669060e6cf8c6d166a07542df80eb09e6226c1a483cd0796114410f8182857f065400c8f0915b9065600c832306fa01947848467032a0afc79186bd0d761cfc68183c717ca390a15fc34100320d5c34781d50b7e228c3728e9b086a1bc40eb871f11260a042d28845057d1bc66438aa68dcb3834556468f957a3a6c5f682668d1316fc18b83190d0b0e242258ddd1ad90d062a080f9010a01b20cac03118ee06545438f230d7a355c3168c6d14f106560188c7706ae132c0ca8a7903aa228c1a08a77151207dc4958c871501065626581db00de021428e8c871e9e065454045c1a0c23b646fb446780321d3c2338aef0e5238345554467990e3a6c572437d80320c8c1ab830d1e120df42338fed1e461af46ab85c114c229742a08a630c5b0754805462394ee3efc213900b0469170600c8357061a3fb44518a5d1f7e298a233c01906ae119c7808d9f14e2298476884cb18da03cc53185bf0ad11486636823489e716fc6c3446780320d5c10088a3010a400c531437d80323c245374323803213cc2908f0915be3d3c1918ae100621aec6818ea7113a2b6c74d8a7e864700c413584b3123224740328357061a3c8c35e86bb1aae1a1468186a5113a3d841918a7f06fa119c2a08ab503aa3a9480484510b661a222cbc955177d1486018804b010a3c2448f8aa515be01bc13581db15b62ad42218ae10a2b0dbc1278d9309db133c27644438e3607b422144f380323c2453444ed87ba0a5e70981538636259471240b5816a3bac0a98297016912e61358ae2852f00641ab84b9067a0dcc35e8d9f062e0e247d78f09052d12e60f183570a46115c03983b7863613b407183890c450a5e2a38a8282a702d477580b5003239940a9837a83cb0dbc2d0865482a72d6435d8d03113a151c5de40b5816a12e400c84bf06ae012c14b8e9106e61af46cf8153050a079443d882501f21d7c01881ab0a022e4c4ba859c82a700640a98b25190e06ac2cb4153803213cc075835706e61b1433086bb0d4a1af46cf82ef1ee6054c28a87c5076e0fbc1e38767133e2e4a28ac01900961cc44a686e11f5e2d841c481bc89e72cd464381ab04ce3a8c5ce429780320d5c14b833d0d1e0c5c1b983890d7a1afc6cf8633155e0fbc075823515762ae214bc019097e0d5c28a83730d7a367c22b8e51052e139418d81e50b5e0f1c1e483890ece31cc0758266897302d400c84b91d222d646438cdd1d4612ee0a28bbc8973012c3728a490366314419e8481086a214205ac0190de2148201acd9f061a039c1e78faf059e0fc41c5838d097212ec279862d0dea1cac2e082f71ec6)) (q (ReplayFast.packedGroup 6 0x3cc0ef84c5076205145c443b19b5a13442c88aaf05c6022427a87f11c86418444e840d12e62eec2ce82a709d50b8e04480a381060c7402282571c6a166a044c0a301120ec40418ecf00623c7c1ab831d04ae00641b9826b0a0206ac36186bb1abe340c3528ba308be0b8c1e580311e3e0c7412b801904d614040d5835706e61b0c6af86bb1a061a945d1845f05c61af46cf8d57027e14841ab83730d761a945d184650aee1b0c3158d5f0d7a198c0188501023e047412fc44f04be138a171c38503ce044c17180f3188e1ac45e542e380e607341dc819f1ed60b8a1dcc467171d097e0cf8209000a124412f821b0c31028e05183b101060d5c18e8e3500320dcc0d58f090d7a38442258ed101e6042c53c80f50e9d0a161dc804681470ec41ab831d014603fc079810b00320dcc0d58f090d7a29e43a782559b3e355c09f40a3810606cc04483b106ae0c740518e1100e6112c0e6837502771af435f8d570c663a8455584dd0b7e1482051c0890762020c18e8713033e220479086bd0d861aec2bc81eb03d2198c6af862b1a06390c0528e1100e6112c0e680050922082410d855504b218a433e822f04aa0a1414c8d39088d022618e804504ae0c7402280ff04fe0c7402283b1010603fc0a08065063a028c5548c5b1c2201cc22581cd18460222051c35701460dd435d86bf1a0618cc38d8dd115d5028e0a08357156e0dd427780650d76028c68186a515c60e1409d8ba28763020c2ea862d0062175478f8aaf06ae0c74775825700320dcc135850103561af436186bb0226367c6af86dd1a061a941c28ba303ce117c2e682350b8603ac25f83b106de0b7428980b5018e17742ff43b184ae0ec45c580f3086a1fe22e6c0311e3e13442c88aaf033e3e5413385cd133e2e822e6cea312ce16742e6462d80623c7c2688591063a185c2528e5d1c6a03cc076826b03563c245408a8711ee167470846179d2e03fc27845d5863a18b22d9c0d312650f4e788889c854f0b740d685d481070c74243804504ae0c7424380451c6a0c74243804501fe3a5c30b85b3054e164404183d3125a2adc28a8ae48c2f195415385b30b22020c56f8c4d14962aec31786a50a2a1c9c66f45b38e260a9c35f8633063a121c02280ff1d2e10fe5938abb14dd0a9e18e8487008a095c18e8487008a03fc13f82a687a7020c18e8487008a05042d942a7863a121c022808302820a9c1e9843f039616cc47f8515156e2a9a2d9c4ef090e0194044443f81fe01cc0e6835706ea1af435d8d9f1aae340c3528e431746044c22f84691fce31b421f86950e162a2420f8535879e3662276c389142110fe55b843f04ce0e242df897688d3355c1e08e4b0d3910fe55b843d083e1c2c133443d8b7e1c3c7f743d3854e020c1e9891b123e2adc28a8ada87a7020c2778fe713a6273c26042a7863a121c02280ff00e607340418357054e10f453083730d7a367c6ab8c6d07a6298a21ec357061a3f9c0e5893b06e61af435d86a51fae2c8c34a836f15ea0b3c258839f86a6093c27642a796423f9c534412b87be0d4a041c31d090e011412b82a7010604ac32a8aee854f0c74243804501fe09fc18e8487008a095c041812b0caa29bc3948aaa8107020c18e848703df38d40224083863a121c022812b010607bc07f8e9914e22ab46368f4f156e2af435e8ae70b7e355c34a8fef054e2a1a0f7c25715c1020e095831d090e011407f8e9910b6020c0f78073039a12cc79186bd0d76355c68184d90b7e098438d852084c331b453141ef94d21ca4552412b825600ac18e8487008a03fc1ab885b00e6020c0e681ef1e46308c59787bd0d7610f42ab857708d21a942d1843f18da3f9c11a8b21139e16cc01083a3073e3cbc7bb887f0a6a07c41308686887f04ac0f7831d090e011407f8073039a2cbc42d80830b7e31b47f3823483df0c74243804510b6020c0f78fe7189d07be18e8487008a216c041814103dd0a9e1a380e9087d07be1538fe70c2d04ae32a831d090e01140a0885b010604ac7f38c4d13ce278c59381ef1e9d04ae18e80450282295c5b6812b19cd195618e84870c5b24c40224617965204ae0958f4e8bdb044c08b8f0d177d04fe09f85db9c9635b22e1cb911e1a315a2e0c0851f2d164e0758f8c827f16fc2c984f2808b011400c813f20ea17046438f4f1e121aec681889d1c86170c3d08de11725170e3d08a808b8341d41ab801906e61aec35a85c31bc22d843a285c08b8700641ab83730d761ad4784907514d61d143d08a5c8b831e8457f45978962043478983971b9e41b40e685da89730f546c9413f808a12e409f4195872e06522bec1cd0802109a25ccd1d097112ee7898dcf039a423a25cc01909723c2425d89991bc205145e444bb9e9e1aec681889d13322a1a25cc0191e1229c46f08b68832b12cc1ab83770d7a355c39f83c71ac104fe0228019027e065425c82fd1ab21ca45558de118b512e61ab8cef0972378457744b9804202dc327811713322f2a10fc03104d62b941ea89f10226045c7858a84832b27d4022413f93ea04fc5b38de114dd04fe7848018816b1a4c06382f30469011605a804481eb07542df80eb1135038635e85b71b69018e72183850226079c30b80e0808b0064022819501ea087c031813f09760d5c25c4507879a08d225dc03106ae1ca4451826b1f7e) (ReplayFast.packedGroup 6 0x3a14721834d116d04ae261812a84cb3eec469425f886202ac69a4259897e14640fb81d91cee3f3c30187ed0aca063c0b8825884b71a54591425983ee1c7c0f28c5884771284312422f889612aa10fc28d058907be235832480c70f9403141eb8b8e10120dece3f15750656202838f1f150516078827e82873efc23a40638502018a084c18f08cd03f6055810881db22944bd40a5973e2c9a048c2770e3d022611a8045820a3e3a01ac10510f500ce01a8999006500f66e48e41011a0f6c789810d0f92382c048815702b6025c07e8e1b1ac6007c11d803c806701140528045005600cc01a8e0301da02248168b22811303b455b808881db054401a4089806600d47018089008a276c4eb84bb098102260228089014b00d4281831d007e050a044c033011200d47018b8f164e05442da8c54808b00cc01a810d0f920c740528019009603b40a28081008a24ec57a80670a060e5c6e78e75032a01540478b29013e1c4c2b686bb18561ad43a28b22808b00d43e48145010203b418e80a5003200cc018826b008a00c401a871313e23c7c35e81171722355c5c585971e4d051605280350a060c740a1c045090e0cf209dc10d1dde1f22076c31d014a00640198089006a1f240768081171e051459340ed811200d410f8a6e814b00cc01a8e0b1c06298453b81510b6a2a9a019c03513323f9c1ab83750d761a94361862b1abe1af4331831d006a022405280ed00323c4c0e680451b9e112c01940ed9e2607347058a6f072e373c1ba844b0d7a355c26e82610b5e16e4125843114e50296076813b06ae0dd435d8d03063a1a945d185770f8a390c05280311e5e07a40f580351e260734022835706ea1b0c3158d5f0d7a198c6ab8142827700d407680311e5e07b41ab83750d76340c72186a50f8a382c0a88ba30aee0294361862b1abe1af43318d5703d207ac78981cd156e04ec0a1c1a104bd04ee78981cd021a248c5718ae7124a13dc1cb8dcf1c12422a076c089006a0c740768019008a020e0cf8f910106032a076ce0b02a22b9453785b51509028e08689350f92140c1cb8dcf09be01543a4809e811327d401ac0351d9e00d404480a301da33dc53440ed9d9e05cc09d8357063a38d400c83730d7e18cc35e8d571b3e050c09f80ec82873a84537413b86ae0dcc35f86330d7a0c3455784a503c6038c07980ed1d42367c52e8067079e0fc427085bb0a4a29ca076cea114c5028e01a831d03dd00d601a80a3011203b45ad87130d761a94361862b1abe1af43318b21063a113c0e88cf7006629a412b801881db2c8418e8aaf1662067c30b82570032020e6e58f94806b03b4044808306ae0c7401a813b04ae00641b986bd1b3e355c0a18b27027e14820a1c0ed06ae0c740418089006a04ec12b801906e61aec35286c30c56357c35e8663033e050c7ca810b0436032c22780328287020c04480ed006a01cc0e6806d06ae0c7409d825700320dcc35d86b50d4a1b0c3158d5f0d7a198c6cf804b033e00cc104844b089e0ba418c831b12ca254402a805707120e4c1068faf0a522c046e18d1916c610d41e48143059504ee1ab831d1c22112c0de83730d7e18cc09d81cd00e6042c2138ea11555086e0e8825a80670d5c0cf8f6b091a00142488209040a15dc232821b0aaa096411782c70cf619fc01983a3064106f638986bf0c660d5c18e843f037a03fc00c88a31fce09820dec7130d7a355c35f86330d761a94361862b06ae01cc0e684dd0b7e09840d282850b4500d6076808901060d5c18e826504ae00641b986bd0d861aec31580351d2e03cc557823501d61a946cf84d10b220d5c1868af5037a3ebc5948e8b090a0ed470241bd955e08d407582e3097e08d40758af50ad206f42dd8517018d0b8e7518a111d862c8a0dec4bf12760f3c61d84e50b3a2c8a01ac083011203b41328e9701c603cc1ab831d04ae00641b986c50cc21aec35286c31abe1af42688591155e067c7ca864b1b3e13442d9893f12822bdc01a83cf1f5e30ec59c8389037a099a132caaf063a384449880191d2e038c079826506ae0dcc35f86330d7a367c18e8ea114ee3ebc1c4842284cb0d5c1b986bb0d6a1b0c3158d5f0d7a367c22584d10b220c340cf8fe71f2a409c2468905157a241c4808a7908c216741e78faf04ce0fc42ac8fc3074a1132076c08901060c740228257164a3f9c536408981da0b8c044831d13e238d400c81171da203cc67b8ecf14fd03b604482e3063a099412b8019028a03b4079810b17122e643898323833e1b0c6af8f9481db0224132831d04ae00640a2803101da2e244f8808d205a044c6c08c4881db020c04482e301da099418e8257003201cc0e68c6d006213d43f88e43070a41840f3840d09960c8c389878d0d7a1b0c22f8d570cc6357c4b083b18342099a132c08301120b8c076831d1c22112c13280ff021602141e9806e84cb020c04482e3063a38442258073039a31b413283cb0761138e0d08ab4876303b404483b087a70f4c132c9cf04ca2a921e9c1cd07620f2e3898cf70d7a1b0c55a8d570cc6357c0d043b19fce2b7a076c2e30112020c18e83b1094a39747758e3501e603b4268859106ae0c7470883d314fe34241e5446783ee1c7c67d850a879729fc5e08973004216740d18c7d17750ee6010811703460b7a1d8c089063a185c12b80191d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x13438a86e880b304c465f8c3f19963324636853904ce34e40cf844f10ca40a40d986fd0d4a0c6c18c8b4d090609d402c8c9b11d622a43e54131999a32fc61f8ccb1992333c09882670b7e074c44b819f089e21a447681b304ae084421a823a826304c40228434826301146658cc9187e067c0e8813103660ade0ed881e826333240cf8ccb03a2332c664844f11b2224442f84a1118204c402b82b700d912160d9828d10d512061b48ed488cf1b0c35d870d0d6a119a05ac307016a22ca23dc033154111d65738b651f9233aa235c34d14890c060ce878a830317f40c0421184220c02105c5810fad07261a881c883cb0d5c0f2418984160622233c36509fd1126032844888cb00a44b04315866a0c5202fc31300bd07f603281fc869f0cdc1a7446183ca3732226cca5174e06e459f443f80322fba211c15f20de2c32098c6250262187a1dcc6050bee238c2fc88b48667160419940df811a370406f42b9811a036e6e080da85231e9c3e783bb0fa906f6150829d113d0426450888d05422312014caaf0052077c3f581bd02110a2614484de837b06f41dc41d9804a0d9c72d8d5d00f506f6557820103ba0db40ec418b837a0de2084c2910316078c28c81091bf10a56012826a8523078c1d2428b8ef2207c41c80690fc60a441458295105621244348269057110765528a7714c20964553440d83be0eba147c085051d0f2e576819f018d0ee60148616875f01bc03980f101090e96079807287030e2425e4321801a3672182c19d0ef10b1e5c6866d1649076625f85191ea6366c0ec871f1cee0c8467d42c586ba340c35a848f1eb1089e07481b8840700940d8c7d91a4d017679b805c80a7045c42b8069100900a602980510051063e32c86570c96340c7a4416981ca06e432b8ff4805300a41b68168805312fc70c8eeb1e6e00dc7e58337070200a43974169866e0f5c24040539d22014a038c11702422ea2029ce6300a601c464e8eeb03be2abc0388c31033e2fbc06481cf05de05a43bf87ed08720c1c443416980e22fbc61880c905de286450b8b3d193208846518169193610d40d8405380a6398c00c8071031e2c745a1819f06f61b0c6af8f95155e2cb20d8c88702421b5c402418f9cc60064029807103be01bc74b818f155e038c0ef801900e206c40e7837b0d761b146818661133e2e5408b82031eb106c600c81b10efe1fb418380b50872221a0d8c01909a2164403881b11d46085c0b48307016a10ec4434217943a06ac4b541b1886a224428b85ef016a221a0c7c1df1e26267c10c40538a3207dc0ec871f1cd6063c696850b06de2e5c1708d43058a182411381b1042e014c02b83171f761f02153c00108f508f60d58b94843330cc0d58b84836314640fb81d9043100a60148d3b146e06c411e83ae80bb0cdc02e8d750052344212cc0e9073507961ac835d168106f635e8d9f208905a625f836f02d20d4a048c38d07161a62038c1bd0402077418e807104b20242038caaf00e206f47758547037a0c740c54071837a0c7403880f103150636721815f00660f2c5ff418b8a3207dc0ec84670e3e33ec6cd86a31cae062c0c68216837b24c427889f51d2202420c8c15f100900ae01581bc82bf04841824133969e161c5aa40ef811a03bc74340d1820a0322048c09100660b1c0af8c3d09a2079455781e31c6a1294729860317fa151c0718565054e2ec41e58cbf022e0f44068863c8123057c0ee83a500620d8c019831d058e04cc28c82dd03220ee45da8cc9155e078c72f8125083a02421dcce5f07720d8c019840d1522324c013440d8a3200c4753863f0d522e8c22f8aaf03c6119a1dcc36300662b445d983b917fd06467088455097e0dbc7a981910bd63c3c21142dd9cbe151a099c31d058e38440af81dd074a0d8c01989cd15460a340108e5b05be16743178113187e340c7f5812517a22e1c7708132858f3bac0af81dd074a00cc4e68c41081a2abc12b859d05ba0c6c2b080c7058e0c1c21d8ee8881b0e940af8033187e095c16dcc8717a1024604882da879700c40198ea7113a2eca0afc033074a057c74b80e3155e267c07f80c9176219345fe415f874a00cc0af8aaf01923a5c07183cb176a03fc3268c008797038c75180f119921c5c600415f874a077c74b8e61155e267c07f80330192073c0cf815f004e08844d18c0705ba2ffa0afc201010a00cc06482ef02be0b7421a888d00ae20620afc2010796057c02b881687a700d4042879e87970324100815f058e073c44243a589a20792192c33d00710b163038f2884430bc42dd8587105a088430041e580662d441628033097e0c9428c8eeb03c63cac27385650896070c72f807308aa2d3c5338b0d01c603cc0f280211d42068c57d8b4d0c62046c32586631b4a3ada1d1c65d1b750c964988033161a2abc192851703be2abc0648949128e12fc03984e701e6167457d86e116990c965868b1f01920bbc5a78b55060e10ec4ec8ee886433b841a942cb8bf608d2163c2cb01910a3614682c715a50b8e4208855053e1f72165c0b520362f42163c28d033e2a8a162c033058a2d440e68033097e14640e18dad1ca6180c22a810100e63bac0f28b4f1696299c586854701c62d347508afb079218c408d80d18c96024406842c580662d440198b1f155e073c064428d833a068c62042859a06) (q (ReplayFast.packedGroup 6 0xc540f58e1280230cd418b838906321164229844b04ca06dc0f783c900e607340088367045e28fc51e8045019204e43688d03044e1efc5dc81130571099656b8acf03a212cc26b87031a5604e402280c8845f112483f401180222d4a0f7c3c901c6041406481d30b7e1ae20dbccc507fa2d2a053c335014e021477b813708461db2053c435010a3e5c0534139879216fc1f6402b80c6013409c81b703de041c03981cd033a00ac6518a1714322cf43998195194107be0e8819d004203fc0158a17143232640228b3d08c20f2406487330b7e328412781ef07120e6478783ed01be1b441138ba483df28447cc8ba481bf0a0406f41b7890e2b6448b8ac112260e840db8acf14ce00c40ca8ad70e3618fc3548f60836f0f2402280c90b7e299c03281ef0da214d41f684ed14f904e6031804d045e11fc1328dcf072e043422981b7005604e46518a191bd240147398f8a845f0994117802b087d08be1328273079206740e88435045e0e2475e80b71946011c31886370c6a367c6af86cb07da0f142d785831d0618920c3c187035d08be18d8317094620643ba8069045e1f7a139cc991d7a2ff2132cad9122e2b044898a9104ca11fc6e783971332114c53e8de90dc2173c802426595820e8421a827305a6112c132831a85a72a4456083a105a631b40648a110dc229f2169cfbb06262342139c3171f7622f2068c1cd03a60344039401186ca06740108127002103163b08775018a09ca10fc0b31cd907be35a86a51a060e841af83c91fba26d42098415096e12d416985e10e6e299c3768031070a07a40f740119d4a2afc00887008327087c3c740a7826e108c3b74063809a0cec19483a304be018c1f38ff680c7018c79b83a308e60d9c39d843517fa331409081d1096607b44098193014e2262239cde116950ca612b84728017048477f80c906523efc005803118e22e92239c33b062e01347dd8de1086a08444698401074210fc0908c6d1dfe0322200c3a116790ece0e681d308020322108c43504210ca676d822f81c603ac7ae8072832707b419d84730326081406e86710cde003400086630d6e05f411784fa84bf0cec12f8a371f9634ec82584951ecd097e2508f6684230ecc64c404d809a084412f832918a62a9c7e48b228653095c0198c351d9a00cc61a8305866e3fda108c305009a08445728f8516c5084602683050422097c0d984bb033e214c19e8853008a099c0e9828b103e07040dd81bf01ae1e2423a40d786da3864287850d0e5a0ca406b801e815702ac70c44bb95c6169c0108f7716c10c1612b821184be01341088c1519d20c1425d43b1822e3fd2182c033131a32c2108c04d04be084425f42758366174a108c21104ea2a54149c1b3010a0c1213ac211010a09d40c18ef7026e1dc408b8d01150108464c6837b0d7a1b0c6ab86631abe08441498f91076112fe026803304be32bc4c68ae31bb6304a25dcd0115c909d66808a6a84bf013413a8c5504be12ae0198c35066a0c64225831707e6315c247cf2309661af46ab80ff1286135a13ac04d006609d412f873b1c16287c65a8a21158a2d04012856f032a32ca13ac25f009a09d45b1803319620e8c7c28ae4874701fc031427584be01341d18274890740a4334800487470cd418c844b062e0fcc1d1859f19c10e8e18c844b07460dea1f9c33508ee0db44d4822c87471af40228d572052099a13ac03304ae2b147c28b4080131b0c00486ba84bf013413a825f00661cec61a43398afa421212fcbd51646097c55380851dda3e5c5c5425f8066097c61a4293839a074c200826684eb09d4142cde1106109d611d804d0422097e19c8ff6847702140c14211803207940198ca519622d04451826703563efc5d440bf9bb60062031cf671e6e017c7e54009817e0022026c04d187e333c0318211020e382c5a6807315a200940e6823b199a067406e423b946228bc0cac107086211fc12784f70156065470a4211999630fc5ff8de115a20744010819d1f22099c17782090ce618cc6fa873b1935018e0268ccf1996018c61f8ccb04ae2b44022826703a606741088ccd0e662d32108cccb197e095c5688021187e06740228267169a084419a8e5b193618c431784cb1b3e0a1429a8bb2842332fc0228267146228bc18c831708a6084407180e91e1e39fc5d94211999632fc61f825715a2011413385bf0632132c18b838908b2114c5a68a31145e03fc78785e50422326c23b836d0a110846010819d1666396c3fd834d0c6216943928d9f1c3a0fca031ccbf187e018c636826715a232fc5ff8c3f05de03ac010819d169a0e8c72d418d810a400a031c33b062e07447b3845308962ffc5188a2f18da099c787868901ea18f403184b31999018e79b8c9b169a018c0c6404d809a30fc6658cc9047633347c8826703a608447058b4d05f62b4211dc04d187e333c7c8825f0423332c664844f033e099c0e98bff05de08243388d570cc613740028293054604346e787a10fde1fd429b8f3482630db402cc0ab1b25013602c84ef187e332c6648131009a14e469c819f089e21940d9855f090623a42318c9a826332fc61f8ccb1992013413385bf03a6225c0cf88690366095c5ff821105de22ea026cccb096613bc65f8c3f199207440cf844f1d4a10a40ed8fbf00de1d543a9881f112a387434181b300ae) (ReplayFast.packedGroup 6 0x15b411884390b5e08fc11c826916be187c04385dd03ce40541a18b9482bb00040068daf18d5055606b815d06763fdc0cb80d702ba0cec18b804d1f7605520aec197001601340ae843506f200cc35e86c31aae198c6af8c6d044a00641bc86bd1aae367c35d80330eb61d741ac83c9037635947a58b2d096231bc2c2812103a22e54162889101e60d34159415d832e013406b827302ab3a64507807f00de05043cd879d02aa058c0ae84330ee21e4c3b1841104ba1e94303872d03261e8a112cc670342329a0cbc0d71d9a035c02e807f0609035e005804d01ae065c131822500320de401986c50cc202fc7c88ab11ff2266453d422586b20ddc35e8d570066041c03981cd08fe373c225845309ba16bc2818313044a101c21888d5145237a2131ce1104c600641bc80330d7a1b0c6ab86631abe376c5638f91156206860e981a084c7112c1ac810700e607340d9803306ee421435e8d5709ba16bc1318acd159610c419742638066067442f843116923f2465d4225820e01cc0e6831306ea1bfc160419781ae002c02682250526006401981971bb62b0a0cbc01906f21af46ab8d9f0066012c1e4813f04f2098c0cb8ab1086a07440ed889084c7116422983790d7a367c0198389057a25fc7d789f901c622ac5ca41978066121c18b849f0946125c21a875d0eb6237442f88db119a3f642a98263032e1bbc23742bd871225fc0718f8e84f30c6c1c4843504f10a4e026800b01ae0d6401983770d7e18cc1498ac30066374459f429386b20ddc35e8d571b3e00cc0dd8293008a2ac2149c35906ee1af46ab8d9f03761afc3198033008a0a4a15bcf8516590a4e6e88b2c84f31d743ad88d90316134c6b24225809a002c06b81b30066089400c83790d7a367c6ab8293158e2b0c09f81d1033e0adc5584225801600cc02680d7008a08941bc86bd1b3e355c33181bb05962ac463581d1036200842278fe0844b00cc5618ca71f922cfa06bc22501ae09e419a8317045f0214117806c84f3035c112800b009a0afc0e88f9106b20ddc35e86c31aae198c6af82bd0596021413c8ef702be04dc3b842c9872e0b0618d8e0908110af60d982bc857f035c14942bd810a1de206bc2250e7608940838073039a002c0268359036601141bb86bd0d861aec6ab86631abe1c3468180d7033a0b2c13c8065079610c4098875d06023f6415ac4fd081e26ba13cc1a114d9035e022810700e6073442f87e30412081421881e7083e0a2c281829f038206fc06b900909ba113c6794225847601340058359008a089419a8319062e112c1f9827906ee1afc0e88633210a2d746e88ae084f30c5c1c4831908960de44bf86bd0d7e038c6cf8d570c6601cc0dd81cd210a2af46e88b38844b01141ac81b3044a31441bb885f0ef21af436186bf02c2355c3318d5f0c6601cc0e682791ba2138c56e427996b20684598425f889e2d62112c3c9036601141ac83790d7a1b0c35d8d9f1aae357c0dd82cb0e9a1d2c42f87790d023d2c0b0816502b6059c25884b700e61f8c3d988031092073412e82c9044a081434d81e70d161cd413c85e1107221ac2d481bf05c217cc06b80388423113c53641bba052392c21e41b7833e113c52c40c5889e3f8469340ab89921512005c04d001602ac60180c50efa300c19b8b5106ce04844c68f3704be335c63186411b421b8c7668c03198610d47b9821d0196230c0ed857b02990316005804d01562b540ce80c515aa300c05b819d008e18d46d08f1313322edc7fc82be818b2b5460180b7086a021406240d181e63704228401f806e0e0c1bf8747003d02ae12b800b009a2b540ce80210156327c7eb86af0c72396c5a840ab95aa00840ce80ab066a0c5c1f98b51057a335a055cad50042067403181cd141628e46688b5106ce0bec0ec82df19ae079c092836d099638640228bb70a1a0f9423c81531c9a2842031c0ff00e5004627681388017004415a828d0366002c19280d1103e06dc108804501920a2c0dd81c1037e20840558063103e2d5417d885301ae336a031c01100160ad40db843100c502ae56c8a6703da02ac56b421199aa2b4c5a787330262334a0dbc2b5002206cc146800b01a20c9419480450192084416081b3051a207c42981b70516132c0dd81bf01ad08460648acf05a608421afcd3910d10ca60688cc1008a0324160c5bf10d234e418d856705810c9600882b5051a0c92169cd390b7e21a2160c5a505150ae603f805c856b095c00542739f760eb4015831a84cb4104368400b84ca1f24005808484cb0044005843500c706cc146885e801700444c6800a80bb3f2c155805d00bd002e008804d00c6002c0368183045f0fec3ce400b80c63eec0058c01087e0e8445f831300ae0842005c0631f760e241cb800a8423113c160400b886a0844469800b080108360908efe80c7018c3e4818280c70c5c18d844b00ae018c11783b304ca01a4106843f161a16d439380270d4e0f6c6ab892e841b0c5c02a8057041a0c6a132cfa1084604dc403420d833e207c034820d013e212415a82691df508be0318435033e217a0f7c1371025029e19b88c080c7300464e8c87169d00ae29d854880230134031802b066a0c6418b80a707e60044083838f00e607340f7822f033a1ccc51f8a3d03d6336a117c94916aa251c0f541ef95b2245c48981eb8862))) (q (q (ReplayFast.packedGroup 6 0xf3c1ad8f231fb21af435d8311061e367c64a83f11a7e16f415542b19a1a3c8a155c5b10d210a56262894e852740340f687070cf20d0a134c0eb04d109e616a82d91e8509ce0cf844f1fe109a609086f718c5098e0f3845f08c909761b584ce849712741554247872e092a117c5bf045d08fe1ab8f5684770d6c594409986b202620cdc5bf03363fba119c35d06f20f2422486ba846314bc014852c82470dac091422f87fe36341a38f7e83df0dac309418183da119a09ec58721120dea07dc033167d03de18683cf0d021b4429a40d1806632aa04cc35d20d1023e58f8125170d0136026800b011e310c04c80d1106200cc7668c3681a3310c04c8bd906b2034455583730d76340c7f58b2681a302645ec8c4d13d2077407b8c37006e0cdc7e582ab164e0e242b5844501a22e3c07381b90da23eba07bc03318850266621835903ba095c5558033186e2c9c0128f4f0d76340c07f866d00f201cc5c781131e161c8c07b82b10132419207bc3e513d2284478789e90362316c43e9048817703dc09e40a783d616fc05d408f802e002c026808f014e03ec41880331d9a2c7207dc0a701f620c4766803302423e4411a8999021a04dc5c280e50fa503ee1ac81dd030202141b9806d1dee03ec35d4181930600647e582ab07b20e3c1ca844b1b8a2f6c79190850d7607340398fa101f7038c0dc8026814f2f4458f82db18623b345518085016e01b407180fb10f22e1a047c01700160134047803303022f4c5908435014e0a5455240a7814e30ca0c0c08f002e01340058181086a029c11d4177a10a05dc4bf418180662c7400c89bf138601f411a8fbf0431023e00b800b009a272c4e38bd1187a2c7c03e8121011d04e67df81ee81773efc11a407d86ce0f246fb807d0da212cc503407d82420f246fb80eb0da21b6c68186b5140e19847538f7b00fa105c25b814f005e3ce416882ec802f002c0ee80c7009a005c09c8181045e02ec06d8431020e0d641b986bd1aae01cc0e682c881b727545908c4f1e461aec07f8d0300e619b43df8045039a2e240898a11210a02341cc8fc90896036c8248c4a817708bc0c0813106da0d644ea8b21004a0dcc35d8d030cda1efc03d8b890226079c078808d1e161c8c1a883e30a1a143c39c847908fa091c6a080bb1d1d060611782b9154a10c4083807314c207340328131155a3c8c0c086bd078e355c6458404845f08bc23d8359006630cc58e83730d76340c3368999170908be7058a0f18662e242da8b20827301340058139018d07f60c581f38b7e02220f5c3790d7a355c6cf83c907e2062c071838900e60c6c0e68e068273005c1bc86bd1b3e0f2402282350b7e04e41f88177839a15ea09ccd571b3e16fc0bb813882df0ae41bc816f0d79076619a83f3062d05be6cf804502db0f9c11a8011083904a629a8b8481230d641b986bb1a061af46cf8033007e2c7433687bf170a044c07f8723075e024404cc0b3004221fa048c08d013241941c482b1027208d201cc10700e5005e03181db04ae2a8c58f8025046a27340ee81d5002e30f42188107012230c401c847f066a0c5418c840508a6171c3c84039954631040d9828d089e349c318803910ca355c18982c0812316d44cc8b86802f2a8c01081d5045e30c400b833506320c5c225838907e607ac2598c44802f0f24551802103aa00941b389c713963104146844f1a4e076416f8d0b0c6218bc31c8129002e05b40b78d9f03fa08cc0f98139096e0244335422f9fae16d436a86a7170e02cc6cf8f71071204e20f5c5bf032f377409c419380420b7a0c1c57f066106063ae8fd882cb26bc207844882c710e405a415b8b6a10fa09ecd33141a022c09e407f80fe36c206fc79506f5023e0648fbf010f04dc21a881280af13cc6b49028803b0ad4224400b80160074043808f00ae00cc06bc0831bc232da041ce0b0106006202bc08f010e0074505804d0016035c00c80331952289402b8cb706763d9c18b838912fe03ac07380cb05ee2eb202bc19f086a060c42f80571fed035e12b808f810e0074005803315923e145a24087810e017403f8ecd0609021e00e8a0b0016023c0438335062e08bc19a8319062e0e3c08380d7125a07ac57840d787e60cd4460837b08621aec6818164810f023c00e800b1062021c578843101ad021e1bd86bf0c661b0c31583970366021c06b80470862058c678408f809a002c00e8a0b011e08ec19a831707e6064c1c4831908a611644bf837901c61af435d86bf00da367c68186c90726056c4968a6f15de384c0f689fb01be2a120adc389208a0fcc19a848702ca1d5c3ac88c11aca056c0b38595102222c41668181118e0ef4305902483272b7c5ad854b19cd05965b78e3119e9023e00e808f086a035e0d9808710bd023e005801d009a035c0d98087011e217c0b2815b02ce1ecc401884903262ba47c28b6683271d2c3a6837b0d8618ac35e8d9f02c60e241898865032e064c56f419786f61afc31986bd1b3e064c6e88b5a832735940c582cd0b2a155c350880882c70c6c42c844b02ab0eec24840d7810e00e2047c1b30ef2021e0ce819f15d1007606b81551bc2002c026819701ae0554705801906f21aec35a86c31abe1af46ab803300960d647c887c91e26043473a89991b9e140c1cb81cd003a023c225853700aa027c16084dd04da) (ReplayFast.packedGroup 6 0x27bc260410186ea1af46ab8063039a03bc0f9900881df3f2462d409d812600d41d7812f02020cd404e80b38956315204ec3170712040418c84530896073404e81fd18c102760789085008a00844f481dd10fe02cc04e80ee820307342948101025904be078894f038204ba096cc5518ae413c02641018a520734012840b009a06c462e904f18b500d60ee8773006a08d4206812d04b2040400dc1df003504b67e48b8c822b0d7411d410196463f2462940938126045409e803314ca07e453d8101156204b40ba4101879e00a456481d70e3e040413b8019185e3cf427941f994ca00a4564890d121205141a08019156207e474d8ac483f303ac0fc807c827b00cc09e8acb14ca29ec0fd8ac91e4606ac35e80191b3e04b429a8ab083f7397c0bac1ab003104f6019814500320d045658ab105ba2b2412a8f22822b024c0ee8115041e38d40fd8a5f027a05cc531413d849a02ac53685bf01d605d4535813d048a29ca0fdc17306ba38d41078029052a07ea066c1d7019a1c7a14ac2bd041d093671a802907ce0af43a7420f94e20d741268295157a04b41a0820f15350a5671a8a9b04aa0dca126ca7115de397c54d81ab0a8e2a1a10aca9703562a0a107c1ab150d04560b9835b03ba04547068e3503f707c40fd81c986ee1af46cf8d57039107ee5318a8d035629e20f8c1f114dd072609f81c883e32a640d58a84839314d4013411587ce397c08a81c9025623d447d81ab11ed072614a8115894a038c0f18e5f06b60f9c16e8eb3026e07247c08435022a07c452f8a6b14ba046c40941f186b601941bb875d0bd107261ad8a6314f22a342c28f22822b14941b98a89153a16145394093812604520aac5431b1502760468e791e1e0272049c173039207ec0ee8e3501263834259835b1da2038c0aa83730d7a1b0c6cf8d570c961c3409f85b30aea2bdc0338ee302320aaa0aacb09004e16fc1e78f7e8257078c1b5812b049a0e641c98e891dbe13ac27385251a89024e71a835b03ae3b440aa80e3066a1dcc18b8b15019602dc1c48095012631cc3da82a10f71055671a8e0d03ae055400d8b1505362d9a0aaced101c605541c481f112fe08520aac3e7086a3b440718e3303ae0d6c18d844b06e61af43628d9f0c9619840aa820f042b0a6c5b0420f9fb616bc1078dd91601083e26284e90a4a085410789d902f609dc67d8e0f07722c120aac35b06e61b0c3158b1303e20ac40d1815483e325fc58841c983f6077415a8173039107be37f84d48393072419a831707123b44071897f1c6a0c6422c835b01e60e4c0f88eed06e61af46cf8d6d07de099c4b383c703dd0ad60b981dd03f6072471a8ed101c60d6c07981f11dda0dcc35e8d9f1aae04fc7e48b9c83e3009c259802500ca0d6c7918f2f0d7a1b0c0f88d9f0c961c3406985750a6a0aaa0e4c173039238d419a831707123b446ac82b485830e4c14b42b581c61eac25441c99c6a3b440e480f3058206ac15a42c19f92306a0e4c1d7074a006c01082c0803713146d6836b06a6133c1ee81c9003605c4199854e858300941ad837310fe1aec681807902be02dc7e48c12856b3f245e3429b816e0ac20fdc1fb06b638d400c83730d7a355c6cf8033053604fc0b98b2c85370d6c71a801906e61af46ab8d9f00663bb409f81731c1a2e520fdc35b1c6a006401982b505363c8c35f863303f63f145a141fb80323c8c019835b0b0a151c0fd42b580320ad422b852303c60edc25242b5806635645a2429b80662d147e48cb683f72eac7e48af8829b0c6c18b84570679033e05b814d0cb2196c3258633203e033a0fcc5b702e906a62d0868d1a720c6a055c1a906da0cd41eb80aa835314741b78335045a11dc1eb83ab0752132428482e50bd606a470984ac8157147419a81f90155069e34a8afe8333356400c41159c6a077415a83cf022a066400c82c1034e307c4d981e300e6038c254839b0712305c091c31b070e048a0d3c025003200a415f8fcd183506660d5803301ce0f3c164819916da1dcc5578b69167202dc7bc81a30c6218d431c8d9f0cc6368438283f11b760e2414d829d03f60c6a0ccc02903322d8c4658dc706f1066601482bf16ce05cc065813d048a2dba09ec5bb05e604f208ac2b5079e077408a8eed033205cc16b8bea83333bb400c82bf1e9e1af46cf85351f9205cc5f3411583322c5c0198b47022a05cc5b48b39066a02dc18b81d503ae3b4404987b48333069c0b981991611069e01981a702e60ae459641a783ba0afc08a8173166a06666bf8534822b00cc073837b05721af435f86c51b3e192c31986c90cc23ebc81e80d31bb202dc6dd838b008e05340d381990232045417c869f0d8e191c1d3857307850ad60ee82b505a2009c6ac8b0300522c02168c54100660b4400c82c9004a0b4c2a38cbc85a700a40658a2501d628441c4839907263b6c7588cb085a31504168802505a60b542a38c1e85ab150401489ab14220e641c982bf1d62306c0d88c1485a715046ac82d185a600a41688b1485a7151c5b642d18052032c4a880eb14220e241cc83931d6225fc5b142c9968e00a45a242c1962a00a458b42b59c1a009c6ac82b905690afe19a831908a60c5c11683f3035a082a06ac1d70e3e3b4406a8d92857b075c265871f1da2035470c42b986f6095612a86bc856b05cc57b42ab8966)) (q (ReplayFast.packedGroup 6 0x3c10080db0fd607340ed80cb061602be5ad8b63033a02ba080c45908a60cd418b859106d609741eb820b06920ab419540db9f0a2db201cc00f040201bc01c8084819f14a4058c201033a3fa2057cd7b12fe0a7c0c5405986de0162052c0a5001d011e0ce8d9d043e011a052c2010c2d02761ae835914d5024e04e8505151901662f3851b0a1100d60838d5b12f610b41ea836f1ae614fc04980b0801f016401a800f154a00cc5508a6106ba0774052802901222aac554857d089e0dd435e86bb1aae198c68184dd09963e445268f27046a29dc5538e670372003400082a302fd029601a8059001e2a940528b9f1555029601a8059155a003c68e8aa481273c9c263836d020e25ec2168d5b13fa14fc1d4883280b300d40578093014a00a459381dd00662c740488b2506da008422784cb1b263e445268f27078e08d42138af51646033c1bc8b070d7a01646ab858b018d029604984ef006602944e189bf0981029604981dd012213bc7e481768127024c05280931a3a2ca2049c033012630e468e8b9f186d024e049873b0366036c5cf852918b601342c381a30bea276443340db9a3a04b2049c1dd06d604040498b9f036607744f4852918b6068c3bc80db010904061b583d5022a25c41ba40db8c7625ea057c035001e2c8405780db1f92312a06dc0331866077415f40af806a003c5908033186602bc626877301b631240078035004a09ac5e9835d18a2008416f81251d2e03c45c440db806a003c0578c4d07a600cc61989d503ba018e1b58063003502be01a800f164200cc619802503ba3f2462580af04ba312413580db17a502be0198c33066a0c64229831713aa07741604091845a0cd42c08317114a0fca01ac035001e024417e80ae81c300cc56440af80662b0a048c1dd001e00d417e80af14d200a4055836d123e05cc71a8ab5152638347a78a7f0d7603940dc81d704a6364c38f8adb02e20f7c04840af95c238d40b98ab5123e29a40578adf094a04042a380e315b60e6c53f40af83aa4214225844f06320cd456e4035801e00d405782fd01f502be71a8198806b00d40ee8e35005202ac1b681d703ee094c26580d51b261c7c0b880af0b5a02460b98f0f02a62d7c22e82490ada3d7a01ac00f006a0bf471780fb006632ac0198f230d7638d468180191daa3b440798ba6806b003c01a4043822e3aac76a403583ba00d417e80430122038464b8b58820305cc09540e18122038401080b706ba193c63f811719be267c5dd40e182e6008405b835d0c9e25541ae864f022e006c5df409182e638d4606899d161e151c252812b004e038c1cd8c0880871dcc6738b5b06b6008471a8c0d016e31fc32785ed19bd00d617e8043006a0cd418c844b01c204a484281cd00e63c8c35d8d0302e603cc0808b5701222cc2080cfeb09022eea070c3350632112c0b98e3517c6421c607404383ba0dac08080350086323201ace3501c204a40b980351e461af46ab84b30042075467e8f6f16b103860708b0e825335645ae4101866a0c64229836b07ae04f418b40cf8236039406740ef86b633b2070cfc9181502ce6b9863a81270dac19a83d7066a0dac31d831681230de436286610966421407082a5053a36ea044c335061101e62c08182806b2cc47e48c80801f024c01a800f00f229841ae802915560dd435e8d9f1d3629dc0d5853501122a2a03ccaa700522aac5308033154201e453b81ab02de2a2a03cc029155629841ae8aa706ee1af46cf8033154205bc1a0816c801f024c01a8aad14c201e453b800f155606ac54580b31e45003e0198aa1001e2a9c0ee83d3003501e60198aa1155a003c553835b075e073403c8aab025e2a2c1a0850680f300cc550836b11fe0242007c07915560f2453080651fb23c8c00786bd0d76355c6818e670c4501e61e9823514c20de435d8227081a29da01ac093006a01e2048c1dd00c501e611f83e70066024458e80251e9e1af435d8d9f1a0601e40898c6d046a3c3410c8129003224c461b409180662c7461a802504d6229c00c8b8501220ebc0ef8c3681c307bc1bd40a78aca0c6a04ec0eb01d2009a031ce9703be13146928dad1a2500d60498035005202745938063010a2c1c03782b90ced018e014809d164e029c57a8045046a03a411781cd00c5029e0148b271f7e05d412d409d814e0214070802901de0d74801809c81df2f640d58b8e81c31704053c1dd014e0afc07781dd01c2018c012835d06ea3cbc35e81e71aae0404044417793c227742604101835a07341b685bf09ba132c2258465015e11e40a940ef89de0d741ba86bb1a06040401281b1058d038601280291f9a316a053c1dd075e0afc0e6802901de029c244894f018e12c4070837a82eb08d42df81ea814f13bc053810193ae276c26040a78052029c077cc5b04061a5462a40358126045401a808500de07340778b0709e22c9c1e69003046903be0498035010a01bc0e684f10b8203bc08081b517b63bb45c841019ab22f62077c11501de076c04ec1c9046900d60498115006a24c4593809d15ea0dcc059c6bd1b3e14d4044409d964e2ca41d781cd025e413c84280170896294c29440358126045401a809d02020cd418c83170896114c1c480b306d60f5c0ee813d899e3c3a059c0b317221bec62b40b381661bec0bb8b8e82030454080812d93d6) (ReplayFast.packedGroup 6 0x298a05ecd1d011102c605e80b106da00ec04e800f040202241bb86bd0d86355c3318d5f1b26132c05983c7025a246c55a82bf01a504b6044800f06ee1b0c3158d5f0d7a355c1b6831d0076080408082671202241448182bf03a20b2c55c811909ae081426e84b5096e079c0f485bd018b13bc246845f08e2144c37585dd0dea0e746a440bd80760274007820114d204040598a62816300ec04e800f0402022426883770d861aec3868d03016202cc05e8adb15c205943c040bd80760224007810104ce08cc55e40b3808a0632058c089001e00ec04e83770d7a355c5388a69201a098204dc0b306d612e40598e9b013600ec044800f017a0114062835d06ee1af43618d570cc6357c31580b10202034e0d08adc816300ec0588ab8818b29a41088a5d0c1a298a05ec36b0166364c1e38e9b013600ec044800f0402021403781db017a0d741bb86bd0d86355c3318d5f018a2b740d08ab4818b0d741bb86c30c56357c35e8d57007602c410a40bd94be29a4108805704c102ce1b5803b011202cc06283d5020e356c1a980730b5e12c40e684d908521b0c79180bd06e90316059804501a600ec044800f06f6031435e844b0422367c6ab831b071204640e9843d15c22464094d055001104662278ab881a702cc02283350632112c062c03b0112003c1bd86bd1aae03140e99029210a2b82062c03b001e02242cf8abc8167003c10080850f920224268800f040202cc2438529010a09d2059c00f04020214036806f06d600ec04484d104ba076c05985290b3206a43d140b380960cd418c831708a604b2058c4870112003c10081d1089e067c057848d040a12c4131401586b612cc03380d30556046400a40af801e036c044403b8162031401d80af00662d0a01dc03b01633e14007403b8166003c057819d040206cc058808909a204a409d84cb02623c9c4ec823100760132094c0b3015e3e44007819d0162022459a81d111162c4c3f3813116d502ce0628129016602bc0078089033a07440108f7716b22cd458985bf03d62d8411780e9034d04a605980af001e06740108f77008a2c4a062c00f01120dec35f86330d7a198c0d281d10042031206dc1d119f902c606d808909a202bc00782010a5206cc0ce80b10e9a1d2c042810700e607340948f231fb2421435e86c3078e112c6ab8d5f0636402410485af1ab6101402684310ac217f44334129801e02bc0ce8201036602242688529025204bc02685f513b200ea097c0db015e003c04484d1040214a40588151010904a600780af033a3e4c5b440db815e003c04480db02e23c8c35e86bb1aae340c718825f1dc9036e0078201015e02242688529016202140ce81b301b602243a5874d06f63f6442f86bd02c2355c03987e3039a0fa480440db801e0804057808909a214a4058813d010902fe116854d012102be05f812f03ca02bc1ba8511001e0224010819d03a21af435f86630c660c840be40af817e04bc0f2800f0252036c057412f8e760cd418b80bf07e60cd405f8319089604bc0b68171027b011409e412f801e080414740bf817e1cec05f812f013711dc0078201057e0cd41148223046e090c29e809b009606bc42d80ff012e12bc0ab870b0b1d05be0e88482825f02fc19a8319025e0114225808902de123c0b8c00f1f0a2d720b7c13d02db003c2cf8088827b003c044837b0d7a367c6ab81bb1f0a2ce2097c0bf066a0c64229836b062e003c100808500960974096c20b0656124c3cc40bf825e02fc0448d1d025904be05f80af025a003c019812f0a962cfa097c35b001e036e02280da825b003c0198f85168d02fe83a80bf0253003c0198f85167d02fe05f800f01121344022805b01b7036c080c089001e0ddc35e80e19b3e355c0dd40db80660ada05fc033009610fc74d8515042e2512059cddb001d02be05f800e814b146c0264089811202bc05280e0815f003c04480af001e022405280331f3a2d12057c0331f0a0b22044c0a5015e02cc007859101122bbc0488ae9033e0dec3618d5f1f22032c10d8f950fce2a640988af0816702cc05280af15be01147df81f0816702942c880af14de003c0448aef01662b9456f83790d760afc574819f0d7a367c065821b044e35ec54284ed059902ce05280af01122bbc56f800f0b22080415f8ae90366067c74d8a8503e20114065821b01fe08840748af1085e1f7a044c0a5015e29bc007892d0b2208040f680db15ca0de406f89fb0d762a645428d03075e26bc0e681130166067c0448ae881b702bc0528a6f001e07b4277835d04020dac12e80db15d206cc294819f0ef20214022821b1aed036e05780a5001e29bc2c8833506320c5c229820b065a0dec01188f90d75006e262894f003502f61ae8a70816702f41bd40af81b602940078591040206740d980af1f2202cc7c28100822b04c41184101819606741008b67043634043f38b1500162dbc09885288167003c100836b07aa364c2948779010a10b4059897a815f036c0528101001e0dec35f86331ba20dec35f86330d7a198c5b380211a0231b458a80cb043603fc0578389008d040600780a501b608040d9819d1f2606745b380211a020dec58a86bd0d861afc02286631abe18cc065821b1b3a1f9c104800d16de05e407f842f05321f7a06dc73b066a0c5c18c80a5001e164408082bf0712)))) (q (q (q (ReplayFast.packedGroup 6 0x1c61f3803b00660d7401b80090052133468c8071114608f2038c0330431017e01d803306ba00dc004800f06763d3c0d586bd0d76367c6ab86631a0601c44518b950286109c02f4071806e04fc11a405b807600cc1ae800f006e095c02580090052016c18c844b0a0630cc6338a1d03a20ddc35e86c31aae198c6af84dd034216e46538cad0a2a146c00f405b80660d7401b800f06760dcc35e86c31aae198c6af805b044a30ca02dc03b06ba0dcc35d8d03001e0cec019800900521f2402a805b1b9e0e5c061810d013e3bec2b6823908ba05540f380711eb101ae133805f82ba3a9a02dd075001100ee0078257003200e6004800f06da35ac23c8f37066e00a40a3401d88762312004c03b003a003c74880370072002449a800f04ae00640198c6f1872016c65c403b80763e44004403b801e00246f0800f006e095c01c898d003200cc61c8c6f197a32e417781d3033e35ea01cc0330071007e0078257003d00e60078009007213442c880a2807300dc00e8009001e00e401d8c37010632da01dc03700120ce4288800880733784007401f809a17d40b1401d801e3b34004c01d0012034400e800901f6007c0048039003a00640198c671c5e00dc61982ef0076012617781ed039e3ea408b81df074a2e9a01dc03318ce00dc61981ed1952074c4674039801200740688aaf003a00240198ca9007230cc019800f03a2417c752844b1ece35c201cc06b001d0026004801d0076012400f84d100be00641ae803318de03ac01c8c3903560dcc5d786c50cc236ac08981211e1a32ca024c01f00760024268801d0092017e01982c88093007400c80330aa206ac5d7403b803e003c0048e91003a00ec55780490066006458e8b2d1686016e191837a809300641ad83730d86357c0d58aaf0066077c02d804900660e9410c405b933e2e52024c1ed1f4500ee00480399dd6003a004c01d0012006400fc257001d002601b801d0066002461c8b47197a0d740d588a3175e3efc6374009806600dc00e835b001230dc5a2837b01be161435d8cb1175a340c4aa89ae801300cc01b801d1e4612cc35e8d5700122c7400f80db1685007e324800e80133c8c35e8d571b3e04fc01d80091f7e08d40e8801e80133c8c1ad85850d7a00cc10c8969007211a4004403b8066003c7b3844b210a0734039803901f2109a01cc1d1043100de767800e803f0d6c1bb86bd1aae367c019813f210a113c635401d8072003c19b8319089601fc748803b00be00745e98b0f181e302c0f6819f155e2f8c0e7820501ba19c400682a6803b00e40078e9100be007401d801f19c2313c5ae8ce50242067c74b8aaf01c632140248f94803f00e4007833700fe012c01b80791d22017c040834f003a00ec00f805b01be2d640cf81df155e2cc417781cf110e20640c4826f0389016e0078e9119ba067c83e8d5f1f2a024200fc039001e0cdc18c845b08aa01fc025803700f23f2c748805f003e153c00e803b16423124090905d1a063d640f38e9703be05ec071828103722e2201cc07f003a017c01d803919ce31346068cdf01be2d6a01dc03b0112016a048caaf04cd016e03f805f003a00e40078337182a2f6460f805b06f6002c0c08b14807700ec044c00f066e3f2c00e809901020e241bb86bd1b3e3a5c0ef80e312fe0fd42d78aaf012a04241334081803a01fc21a403b803a01fc01c80ef00be003c19b83770d7a0c5c02d8d9f071201347d785f5086e02d401d834d0102038c03982b3026e311c409408192fe1ff407c8bc480770cdc18b8319006e35ac1968a1300750076007801d00ff003c19b803700fd00e601c80990112134402f83770d7a367c6ab805b009a02042fa8c4f18922c845e984370bbe048440982e711c10206268805b009a003c19b8317071202042b18c568103134400783370632016c22590470099017e007833701020c6402f83168113022400783370c4e0c62044c03901320804268800f066e0c6418b844b0712016c02685f5086e01845ae8ce1181e048409c80b480c3183c2db8371039a1af40398d9f13e5016e0078337062e0c6401b85290496124c0308d3b209500ee69d80608073003c00ec04b002b0cdc01b836b065a0ea46b5807906320c5c220856b099e153a007c01d007600cc01c8ac3002a243c4858089001e02445628e9306ee1af436186c51aae198c6af866100b62ac40e981a1158e026c0ca8acd0a220d1204dc201151e02147fc8ef714f5024601d803300722b0c83a801480b7003c10080b2807331b4019803b0112003c2688ab100b6040200ac03b00662b2c04480151a3a2b0a00ac03300762b2c74f890d01120ddc08086bd0d762ac432580451f7e2a3c53d80e70029007604d80b1003a02fc1b680910076027418e8089001e08041bb86bd0d861aec3628d570cc6357c31586611f22364c26583c707b600e40e680c5015e068454181251ff20b1408a8a96815f00ec044800f040224044828ab90596046405e80ae818b099c0d08ae2817b12d425b84dd000a08142ad81e703d2031200ec091016200ec04e800f01120ddc35e86c30d76355c3318d5f0e1a3e4405e801d157a068439d8aea803b340c00e40bd8d7a355c01d8089001e2484573826703a604a2048c0b10076022400788f314d60de435e86c31aae198c6af80bd14e202445368f910342) (ReplayFast.packedGroup 6 0x3bc1e78117031e1cf4041809d015e02840c4812b0a4a021a103c63d1b1d07f62df833b1ece1a1418b419781723b3c04440079262095c0cb854b0282005c0fe815703120f2400380d3042212cc1b4806503361acc1c4830d062e0cd405741979c6a050400b81fd027a01940be8257040e12cc1a58099008a05f425980c90416109c2df8335062e0c641c4844b032d07f649881fc841f40342df8bdc83fb083c0fe8211808a03220fec54b0282005c12b8189201a1bf434a80ef079e07f2107c04506d2050400b820f00ca38d40be84b302fa05dc06481dd0d2a036c07b811f0131083e0228141002e095c71a820b81920f9c27781b303e605f406b8529089e16fc1af8864840f38d403f40478042011a102c1d104e502d60a080b480a303cc159401580a20052005c2010015080e1a8846a83fb0da422441fb8b421742093d07b0a69001e0cf836900ca07442278abf000e049a09dc45b12c9047e19a8317063209742d5411d896600841b48065089e068c26d81271d75033e2a581388173005c03d80b880830084012819d008102e60a0813a80f73784047402f824203ea016c2ef03da0da425981d30886081c7d486710cde19cc090811f023a355c68186b70d92137403d84fd0aea13ec2dc85e3005e1cdc37686c708da14c429983a7005a02e41df40a3822e3da2047c2fd011e050405184ef003e00e40428b9f019d028e02f801f0096028c0cf898d006e00ec2278463091a1bcc37c8f911aae198c33c81a10191023e17e808f028220c2047c08f03f6031414441fb99063b3449a80c903f30da406e81ed033e073c27a880f022e037a06ec09901b602763908f82811f26342778529011e035c0c5809d08863e44064408f86d2003c23184f51f0605f435386ad0966113c2be8d570e1a023c26e84f90b06161c2d785dd018e0134215861c801f02640c28001833e0744007800101b9003e0cf81ed03a2003a05dc3db0175023e2458f1d1f05005e00b812900b638d40bc82570a96022200bc017011e0bf4142408f802e382c0838e971c6a023c01c850302a2373c0ac873b00c2126c08a803b14120132047c08f0a9638d40fac15102b21cec09e80db0b6a0262047ce3500fe054439d8157015e40fc38d40098012023a0f9c009051904ce004813283e300242c441ef8012368a0f5c0091221079600489128393002466b41c58012334a0e0c009146506ee0048916837300244b741b5801228e20d8c0091459032600480c8835f002460241ab801228f20d4c0091485069e0048a3e833300244ca4195801225220c5c00919a106260048ad4830b002464f41838012332a0c0c00919b105fe0048c0282fb0024621417b801231120bcc009187905de00489cc82eb00246614171801228aa0b6c009198105960048cc682c7002465f41618012333a0aec00917fd055e0048ad082ab0024666414780122b5a0a1c009198904fe0048cda827b002461f413980122f42097c009176904b60048c06825300245fe4119801223c208ac00915f504260048bb6820700245dc4101801225b207dc009176503e60048bb081df002453e40df80122e9206dc009170d035e0048c4081a7002456940d180123322065c009180103160048a34817b002465040b18012326a057c009158102760048c9c8137002464c4099801230c2048c009143102260048ace8107002456c408180122a4203fc009154501e6004891480e300245a9406b80122c32030c0091699017e0048b4e80b700245a5404b8012251a01dc009167900e60048a66806f00245a8403380122d5200fc009163d005e004801719822d2c5fe801f159e03fc71a8c3d12860bea00fc009002e095c5fe40178012005c5868c010f923c4c76b8009021a3fcc5e884f51d9a10fa00bc0091e26073471a8e0b020613bc0d9828d003e3a5c7c8852916a203241458151169a005c72c85df0909007e0048e0b1c6a007c00483691c1638d41468f13039a040c01982fb00420b7c0898dc9011e054461f403380120da455181ed040a369c338800d00023a5c33181b715a9003e06e8205001a003c338401f9882152c5694019801a0004007c663036d0026019800f003e002427780390591003e01c800f006e007c004802900b600cc01d801906763d9c18b844b08b2114c0e8804b03ca183c5a4851b0015012e00f800f04ae00cc4a2804b0692002200cc00f04ae0064019801f16860dec35e86c31aae357c3158033003e002427781d1089e067c06d8d7b040a123425a82eb00c100ee019801f167e003c6f08033003e2d0c1bd86bd0d861aec6ab86631abe007c007825700662514025800903a2068402f803b165901860c281f508e1017e79388a50962377c18d405b806e007c0198b1c803f00e402f801f001e095c00c8033001200a402d8ca903563efc5d6405f801200a400f80cb001e00dc12b80190066016c6548c3700660d741b981ab0d8a2eb43308f73022604847868cb080b7003c01b801f001200a401980d7186d007e01c8c6d003d00ee7c881db1f7e01cc071844c803f00ec019835d006e0024014805b00be0c6418b844b071201c400f83730d7a1aec6cf86631a0635b411a8061084e107c28d806a80e3003c01d805b00be0c6418b856b00660d7401b825700960024205807108a601e445181ab02862e5203cc9c50691)) (q (ReplayFast.packedGroup 6 0x4fc2dc80b50f26222445d806907f21fd40728e41020500ae0038c6d01920bbc000800b0356069c100802b0206045c072802302aa0f54215810d0f9a190c20181ff0b8e172c14183910a4d00ae0038c6d01920bbc1008ec10f423c4c3e481bf08561264042804f115d008e08b8168803b0eb405490768017001c100800b003a021463680c91f2e01bc0f881cd004600ac32c802f03120424001c0b7000500be6cf85bf0bb6226a015c593076203ba011c2ef02e2022407c802b016e045c15f814b02da197c0d28c64803b002c003802318da03240f88041005600740848185022e0f3c1d88363031d007606482ef03a608342df8043005e06b4009810103720074102812e808701741b781ad1b260f1c27986d90db610a46af86670cc20ec408081b9003a0684097402f826e10d402980fa805703e404d8117113a19046d08ff48047002c0038201008203cc0398c6d0192284474d82ef086a01441f28845004603ac3f987ff0dae16fc3e881210305008e04d8c8702c5004e29a86d30761002e0038201106241d46f08dcf072e140c00380bb005e04dc08687c91cea022c02a802b015a027c13683f70522004c21c81490bea002c30d880b07762032007c0b30191001e000804902f6010c0038049004604f2003c00720ea012409e8041001d012617e8006808741d400340138f621eb41da87ae800f001c0bc8007000205ec009813d0046010438c809880833cdc4c64023810a01fc20c806c802705f4000817b0026072c0bb81ad003a035c0be898d089e0264018836318da032474d80f5040e036a00ec33b1ece114c78783168027021403f806d016e038c08580f3019201dc06d40079d9e004c0ba8013031202dc01280010392000c0848541019203ac7568006803707ec477401380460104009804300920cf418b81ad011205cc00d80c9108a147c2df801c8087004c02080b700ca026c1b181731d3607c402180f880cb02dc009804100ca0cf40d6831702e6032474d81f1108a16fc04e40658082012628e801b82e60332009c0410036004c04480d302e6032474d80a101dd004e024816d004a05cc0648e9b03de03e401081d50346113c693811705be342c318833f00261eea024c065016e00940b980c91d36012403bc117083614d2024c12f089e349c07a86308083012403c816302ae01dc05b8355008101e6041808903d601e40908173019203ac6fb807d0da63b12041c0251fd618fc31980831a4e05b2041ca0500cb038c032407782c6055c05b80d5000603ea024c01b009201dc0448719015d01de5028feb01c618fc3548fd70136019603980eb03c20322024c0b102c6055c1b180b700831fa470680fa804700040a38143016e000401180030205008e2a080f70191006e0ee80aa800f3a6c0c140018002005c00d8023155e267c06481cf00820004003808103da0da474880cb033e020c407843f02be00540ae4023800e00040208081003605fc0cc899303da0f9c1b4806518da0324181900d0b7e1bf468186b72062117c011802703e20f3c4da86b9066e10fa011cc6d01e602345088e791a363c3c0118e1712a5006e000801b000e04e2016cdb30ca2025a007cc8701310006000800f03da2abc06482ef005a0da474880a300ee05b427a81cf00923ea400a81170242025203bcaaf019203ac17781ed00ee09a40168e91012613d404a8015133e037a04ac99f01f5024e4cf812e805b2abc020801b000e151c01680ef012601da016c0850f920222000c00f0082028c04a808902ea00040b6833b1ece0c5c2258389005a031a04ac0410036001c04a80b9018226340798073039a031c0f682ef052618440c240c186763d9c18b80c1017302e4063cc6d019102e60f680b881830e4c07980d9011a03cc6368e790192384c14981b481730bbc1498fb3021102560c480850526021e80180c880bb10d409b876f005f045c017400f801e021c00d804100fe05dc1448e9101ae2abc11a80eb133e036c1e781170396001c1b481f9031e017400a8fcb04a21cf40a78435026e031c174885700a6171404a81bd1029003e0078087803602e40bc400f803605f4259804100fe0da404380d7131a0374007844f01e600c44a1827a810f05dc0e5833b1ece0c5c22983891e1e021c06d80f31cfd010600d8007019e0104051c3e70171010605b8041016e00fc00d8007010a0da40bc87e91f2e036a041ce6f1f05006e04180c10146078c03980e3140a070c05b83691cca131414380e70fd205cc1d280fb025e006c68480de81cf02dc0b1816d004234247b4809b022e253c07c40c18146078c1d28173010600840038199040207741b48e650196068c68482df087e057c031815c8147020c0038369014605fc05b81730192039c07587e90182281408481131e1a060a073c0b902e9028e04180e702e6032405180f78b7e03ac0108e9d0c62367c07a8e4b07e9028e04180b70172008476880f3014603e2073c1c30106005c0b980c90b7e0f9c003819909660da403281d51c1a009c07383cf087e047406581d7023e10d40ae81370321039e06480f7004d030675580c0813b1fec72287c2810f039c08b907b1f5d020e0cb800706d23b3c0408173019203ac768808301e639940778189022e12cc093408381a6001c0408173019203ac0dd820103ba0f9c1b48ed101e6) (ReplayFast.packedGroup 6 0x1a5403083c9133e00dc25980b3019228441c4819a801f095c01c80ff003e01c408a8931006e003c1e78073039a03a4806820f0e020e243198cff008d00266b68d692019001e80682ef1f5900160b9818c80070bbc2df82048003000449880028003001400081c9001200140018001000e009400881431c6a1a540bd8103079e011406485bf01d236747d586308023009c004c007004a0014001800102aa002405e8fd70b6a1abc0818639028a36740bd400980120014000814302aa06ac0d38007004a000c71a817b008a0324070800b0c7a07143df866d066a044c08184210631002600280030002055400480bd0b6a00f4081400980020014001815506ce380c003803f0e76266408181f30081001e0008003000a095c0a340058052001400181b51416001c004836f035a364c1ee802d008a03240ba8e9b021203a40d684cb1c6a05f412b8189033a03fc03981cd141606d40c581b3006a08843ee85af03020cf421783eb1e1e0c4c7114009800600140228e3502fa095c0c4819d0042009407f800703060d9c0048f99021100260c180c902fa06240ce8073039a282c0da808d142239e47878845049e062c0d98d270c6e18bc6af86a51fae08240c282e908f20b8c1898952800f001450581b50006382c0c480ed1c06060c0be836702b204240928652800b000c002836f000e00fc01281ad0086032400482011d36054407f84cb1b260f7400885bf004603a40ce800b0092093c0158229046e14f40c385d90fc900ae0d682bf052e15fc2b881190122016401581a8809303140e08035840200fc0ce81b30fca14e469c8152804704040dc800b005a04ba008c01102e206c401640098086032400281ad000e00fc1b7800303ba00d434a80ff1c6a05dc0bc80db01d2364c1ee802d019205e42df81b303e6035c00487e4800f00141b78003000e080412b81bb03ca03b40d680890086032434a80ff01de01cc0748d9307ba008c016c24f052d008e04480c90b7e06cc0f980d3088e00262278d390fc1001e0018e35004500160018007004a00b400280ff00e607340048163027a067402280c9001603440188161002703841788d828013001401680070012010c064804d006210cc2eb801311be00fc024404d8012001c02180c9004a001400880e10c623672008c16d1a4e18c431b8d570cc6357c0d0400980060014016800702f2011406485bf001200c40ec84330bae02641d085b511ae036c7dd8a10801303240108367004a00fc0f980d71a4e0b7c31880091b3e0042024c19d10c6129c4624043808a000a002c02d000e009401f8003020e34c403981cd0a06373c1cb844b008604f40ce8d9d0c6201143318049000a02fc24f84a30456007483587c68087000c003803f005a373c22585031332041c03981cd1a62010c02280c90092126c026819d0b720bc47f840498192132c1cb8dcf0a0606cc0f9833d0a6e04c470c8dfb0e2227641018247009a0c9c0b3811080870d9c01f800303ea00240f98192808304940c940318bea0292016ce350005004e2dc85bf02c9001e001802d04ae055c0f28367057e02bc1d08013011200c40778125043a001c37340318006011413280110191004e001825703ca0afc009402d800600b40ab80d30062022402080ef089e183410840418112034c0788145004606cc0f9844f008a03242df816f040a023450882991cf221143f2403186ce000c701810700e6008c0e6899901de04940d981f3101e079c01885b5015d00c6265813104621d0c401402d84ae000a015c3cf06c60c34012800103a206746ce8da70c6218bc0f48d9f1aae0b3c352855d078212d425b8f65071a0e2c716402782a2000a011c25700fd004e00180af02ae05642da80ee800f191472140038002000c00381ae8017113c6ce80752051001e0038003132600a40bf812900160afc21f8031002604e4011808101660214064806d1b3a16fc07186311b3e0fc47cb86ce804700a40bf813903a2093c0cc899306763d9c18b844b08b20e241a4815d0576029409640138006002c4c982bf087e001c094802902fe14740eb8ecf1da202040718c6d019203342df81d5086a05742da82f511260e04013400b8006001c094802902fe032c00981390016020404280b3034a06cc064844f0eee16fc69c877a8017132c001802902fe032c0098139000e04a4020843f06c600c40e8819f089e369c0f38c6d019240a437e86a50e4e002c0ae40138006032c014817f04a605ac2278ecf0102068c68581d5018d002e7148464800f000400181af20ea1f240868007007e3bba003c02900061e84013800301020574020815a800700ac003800b0026000408181430006051a003c0071dd62abc015800b00260004081814303e20324011817b022e0f3c1d88015031e0d8c05e402b93ea001a011c00102060554064802302f5004e4cf8006801700a4003c00b000e080400081c9005600b40a18c6d019208340aa8013011a09e40798df2805b00ac0058007040200047c880c9060e1d440868f13005a040c09a802302aa0f542158be1080618246c8842506d6353a016c3db011a2834016402b8002002c0e4800718da032417781d30056050c075820d0b7e05546be80430027004c081404387c21c941408845097900ae000800b0392001c63680c903a60bbc100802b0a56))) (q (q (ReplayFast.packedGroup 5 0x1400f8019010a0bbc3b587650c2a1da2005c0170052009c06485bf000a007c020800f0042075413f8019006200d422784dd0e0233fc0db800d0015001600480170052009c002801903a201040ce80b300260322002c005002b38d401c40058012050400285f5002e00a41f385d7002a002400b80290bea0f9c2eb8141004e006404283071bc5006e01481d5004d005606482f301d6050400b8029004e16dc2fa83e7002a00f404680f30ffe1fdc21b83e104f21c9413882af012d005607580170052009c29a86d90d2e075c26581f7038e09dc0ea82a8800f005c003803a801f095c71a80470d2a00f41f380250052003c00f842f002a010c07f80b30ffe06b400d4043808e0f9c01285e7085e00a401385af0b7e032417f81db020a172416186210a3609b200ac0e90421003e02383e7004a17d471a84cb06de00cc01f839f002a009c00f85b707ce00d411889d90002003c4778043014d011e008800720ea00ea00dc845014e1762007c5f50b6e161c2c6801a800f001c0138011050e00440078023801220c2003c007003213bc17e8024800f13bc003801787ce0092003c017040200240a08085000e1f2400840078012008c1008141010a06740e88007010d010e46e88ef0b4217c2020c009004500560ef8f13002900060008132807f00040ca403d8002045201dc00100e100e6000806a806f000403040358002017a019c001009500ae000803a804f000401b401f800200ca00cc001003d0026000800900b6006406181148033000400c80091bc2016a00cc0011d9e095c035802700c2002402d801f00be023c0388029006e00644c6803a80330f4408d8745021e006436f40278002002402d825700d641d403d80708013031c00083e7001200a401b8ecf003e095c03580270006017a013c0011d9e095c03583e7001200a401b801f03a20cec0fe8213068e015a012c0010011008e0008038802b000401480088023000402d400f8282005a004c00902e601c400480c900b638d403580eb001e00dc06484b31c6a01ac0ea86890022383408a401180ce0f3c29a80a10da2017c4da83350075003e71a806b1dd600e405b8547022a04ec0f1804b032a003c1c98e8913fe017c68481a3007609f408d806300c1003e01c804b032a0c6c0a6845700be068c13e811b02460182004c01f00b601c4007806b002204544cf803718da032450883890011004602d800f00d6007c03883cf002200dc063900d1ad213ca008c05b001e01ac00f8aaf019213c4748805f039e067c03882ef041219bc33986750d4a1b346d08f171ff2018400a803b06c2118c120831e801f007c0388257001e) (ReplayFast.packedGroup 3 0x44005800f8046003600182fd0021002e001801101fa00a401380c9001610a46af86671c6a068400c400b8082008400180110c6e380c00c8de5026200aa002c029006e00c40028fdf00550016001801100823f5c35586e31c06266401c87450079000e002804500050016001810b0012400c3cb80728007000c00a800b01c6005c064801b0052009c0028037005e19640208dd901e600f2002c00d0007001400f8017005200cc01f8003006a146c01884cb049e0df40d6853b0059000e00c80170052009c064800f000600e2007c0ff00150036002801f048a005a005ced10192002c01c80eb0012005c01480270b7e)) (q (ReplayFast.packedGroup 1 0x401a80370e76373c281802b003a128c24d83a110b900060068005008200640d28487046200244ec800110cd002624380090365001600280350006) (ReplayFast.packedGroup 0 0x8003008d000600380030022003c71a8019008206740018011020e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27725 : (runProg 6 (evenMask 217) (s27725,get4 s27725 0) p27725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h36 h38 h44 h48 h56 h70 h71 h74 h82 h85 h98 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u101 (R u98 (R u70 Z1938 70) 98) 101)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5188 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1201,(R Z6504 u104 104),Z1201,Z1201⟩,⟨(R Z2376 u102 102),(R Z7464 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R u70 Z391 70),(R Z5447 u48 48),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u85 Z1493 85),Z6774,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2642,Z7719,Z2642,Z2642⟩,Z3574⟩,⟨⟨(R u74 Z709 74),Z5985,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1653,(R Z7065 u71 71),Z1653,Z1653⟩,Z2834,Z3813⟩,⟨⟨(R u18 Z909 18),Z6303,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u121 Z2096 121),Z7305,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4828 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5336 u56 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6584,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2429,Z7634,Z2429,Z2429⟩,Z3313⟩,⟨⟨(R u27 Z518 27),(R (R Z5610 u36 36) u48 48),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1518,Z6820,Z1518,Z1518⟩,⟨Z2688,(R Z7774 u104 104),Z2688,Z2688⟩,Z3619⟩,⟨⟨Z733,Z6009,Z733,Z733⟩,⟨(R Z1787 u36 36),(R Z7112 u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2896,Z3860⟩,⟨⟨(R u18 Z1003 18),Z6333,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u44 Z2175 44),Z7351,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3136 121),(R Z4892 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5363 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1383 91),(R Z6626 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2516 121),(R Z7663 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩,⟨⟨(R u74 Z603 74),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1550,(R Z6848 u104 104),Z1550,Z1550⟩,⟨(R u101 Z2732 101),(R Z7804 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3692⟩,⟨⟨Z777,(R Z6128 u71 71),Z777,Z777⟩,⟨(R u37 Z1880 37),(R Z7140 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2938 121),Z4263⟩,⟨⟨(R u85 Z1077 85),Z6458,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R u44 Z2246 44) u48 48),Z7386,(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,Z3180,(R (R Z5014 u36 36) u48 48)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5400 u48 48),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u27 Z1402 27),(R Z6736 u71 71),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2597,Z7685,Z2597,Z2597⟩,Z3475⟩,⟨⟨(R Z670 u69 69),(R (R Z5849 u48 48) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1592 91),Z6872,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2794,Z7835,Z2794,Z2794⟩,Z3753⟩,⟨⟨Z818,Z6246,Z818,Z818⟩,⟨(R u37 Z1970 37),(R Z7163 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2975 121),(R (R Z4744 u8 8) u48 48)⟩,⟨⟨(R u70 Z1135 70),Z6479,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u101 Z2317 101),(R Z7436 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3233,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5237 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6515,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2381 u102 102),Z7474,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3294⟩,⟨⟨(R Z429 u10 10),(R Z5460 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1502,Z6778,Z1502,Z1502⟩,⟨Z2651,Z7723,Z2651,Z2651⟩,Z3586⟩,⟨⟨Z713,Z5993,Z713,Z713⟩,⟨Z1657,(R Z7071 u71 71),Z1657,Z1657⟩,Z2853,Z3818⟩,⟨⟨(R u91 Z967 91),Z6308,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2117,Z7337,Z2117,Z2117⟩,Z3074,(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5346,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6600,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2433,Z7639,Z2433,Z2433⟩,Z3319⟩,⟨⟨(R u91 Z548 91),(R Z5673 u48 48),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1524,Z6825,Z1524,Z1524⟩,⟨Z2693,Z7784,Z2693,Z2693⟩,Z3645⟩,⟨⟨Z744,Z6016,Z744,Z744⟩,⟨Z1801,(R Z7116 u71 71),Z1801,Z1801⟩,(R Z2908 u104 104),Z3868⟩,⟨⟨Z1022,Z6338,Z1022,Z1022⟩,⟨Z2207,Z7365,Z2207,Z2207⟩,(R u121 Z3144 121),Z4910⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5369 u56 56),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1388 91),Z6660,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2537 u97 97),Z7673,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3441⟩,⟨⟨Z619,(R (R Z5785 u36 36) u56 56),Z619,Z619⟩,⟨(R u27 Z1559 27),Z6853,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2740 101),(R Z7808 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3727⟩,⟨⟨Z789,(R (R Z6140 u71 71) u104 104),Z789,Z789⟩,⟨(R u37 Z1886 37),(R Z7144 u71 71),(R u37 Z1886 37),(R u37 Z1886 37)⟩,(R u121 Z2942 121),Z4271⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z6462 u104 104),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z2278 37),Z7393,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3195,(R Z5039 u48 48)⟩⟩,⟨⟨⟨(R u70 Z287 70),(R Z5413 u56 56),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u91 Z1421 91),(R Z6742 u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2613,Z7700,Z2613,Z2613⟩,Z3496⟩,⟨⟨Z681,(R Z5853 u56 56),Z681,Z681⟩,⟨Z1606,Z6878,Z1606,Z1606⟩,⟨(R Z2803 u102 102),Z7843,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3763⟩,⟨⟨Z826,Z6257,Z826,Z826⟩,⟨(R u37 Z1974 37),(R Z7168 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2979 121),(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z1154,Z6484,Z1154,Z1154⟩,⟨Z2339,Z7441,Z2339,Z2339⟩,Z3246,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5273 u36 36) u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1238,Z6524,Z1238,Z1238⟩,⟨Z2401,Z7478,Z2401,Z2401⟩,Z3303⟩,⟨⟨(R u65 Z443 65),(R (R Z5490 u48 48) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1506,(R Z6785 u104 104),Z1506,Z1506⟩,⟨(R (R Z2673 u36 36) u56 56),Z7728,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3596⟩,⟨⟨(R u70 Z717 70),(R Z5997 u104 104),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7077 u71 71),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2857,Z3833⟩,⟨⟨(R u91 Z980 91),Z6316,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u74 Z2150 74),Z7341,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R Z3102 u108 108),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5351,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1355 u82 82),(R Z6612 u104 104),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2477,(R Z7652 u104 104),Z2477,Z2477⟩,Z3352⟩,⟨⟨(R u91 Z557 91),(R (R Z5713 u36 36) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1531,Z6830,Z1531,Z1531⟩,⟨Z2700,Z7788,Z2700,Z2700⟩,Z3661⟩,⟨⟨Z757,Z6022,Z757,Z757⟩,⟨(R Z1815 u97 97),(R Z7122 u71 71),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u57 Z2926 57),Z3879⟩,⟨⟨(R Z1037 u82 82),Z6343,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z2220 u108 108),(R Z7371 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3166,Z4934⟩⟩,⟨⟨⟨Z176,(R (R Z5375 u36 36) u48 48),Z176,Z176⟩,⟨(R u91 Z1393 91),Z6672,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u18 Z2559 18),Z7677,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3449⟩,⟨⟨Z642,(R Z5817 u48 48),Z642,Z642⟩,⟨(R u27 Z1571 27),(R Z6858 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2753,(R Z7812 u104 104),Z2753,Z2753⟩,Z3742⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z6160 u71 71),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u101 Z1901 101),(R (R Z7149 u71 71) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2947 57),Z4303⟩,⟨⟨(R u18 Z1108 18),Z6470,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z2291 37),(R Z7426 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3205,(R Z5066 u48 48)⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z5417,(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨(R u91 Z1426 91),(R Z6746 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2620,Z7704,Z2620,Z2620⟩,Z3546⟩,⟨⟨(R u70 Z699 70),(R Z5922 u104 104),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1621,Z6882,Z1621,Z1621⟩,⟨Z2817,Z7850,Z2817,Z2817⟩,Z3792⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6270,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),Z7295,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,Z2999,(R (R Z4780 u8 8) u56 56)⟩,⟨⟨Z1168,Z6489,Z1168,Z1168⟩,⟨(R (R Z2353 u38 38) u48 48),Z7455,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3262,Z5136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5320 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1251,(R Z6572 u104 104),Z1251,Z1251⟩,⟨Z2411,Z7482,Z2411,Z2411⟩,Z3308⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z5568 u48 48) u56 56),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1512,Z6790,Z1512,Z1512⟩,⟨Z2677,(R Z7770 u104 104),Z2677,Z2677⟩,Z3613⟩,⟨⟨Z727,Z6005,Z727,Z727⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R Z7081 u71 71),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,Z2889,Z3841⟩,⟨⟨Z999,Z6326,Z999,Z999⟩,⟨(R u98 (R u74 Z2163 74) 98),Z7347,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R u57 Z3112 57),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5359 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1379 91),(R Z6620 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7658,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3359⟩,⟨⟨(R u44 Z584 44),(R Z5737 u48 48),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1544,Z6835,Z1544,Z1544⟩,⟨(R u37 Z2712 37),Z7792,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3670⟩,⟨⟨Z773,(R Z6122 u71 71),Z773,Z773⟩,⟨Z1854,(R Z7126 u71 71),Z1854,Z1854⟩,(R u121 Z2932 121),Z3890⟩,⟨⟨(R u85 Z1069 85),Z6450,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 Z2233 44),(R Z7375 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3173,(R Z4981 u36 36)⟩⟩,⟨⟨⟨Z187,(R Z5386 u56 56),Z187,Z187⟩,⟨(R u27 Z1398 27),Z6702,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u98 Z2581 98),Z7681,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3470⟩,⟨⟨(R Z665 u69 69),(R (R Z5839 u48 48) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1585 91),(R Z6862 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7816 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3747⟩,⟨⟨Z810,Z6233,Z810,Z810⟩,⟨(R u37 Z1960 37),(R Z7159 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2952 57),(R (R Z4575 u36 36) u56 56)⟩,⟨⟨(R u85 Z1125 85),Z6474,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2310 101),Z7431,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3209,Z5076⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5432,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1469 u21 21),Z6768,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2632,(R Z7709 u104 104),Z2632,Z2632⟩,Z3551⟩,⟨⟨(R u70 Z705 70),Z5970,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1628,(R Z7059 u71 71),Z1628,Z1628⟩,(R Z2827 u56 56),Z3800⟩,⟨⟨(R u18 Z904 18),Z6284,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),Z7301,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4795 u8 8) u56 56)⟩,⟨⟨Z1183,Z6500,Z1183,Z1183⟩,⟨Z2367,Z7459,Z2367,Z2367⟩,Z3268,(R (R Z5150 u36 36) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5204 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1203,Z6510,Z1203,Z1203⟩,⟨(R Z2377 u102 102),(R Z7465 u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3291⟩,⟨⟨(R u70 Z393 70),Z5452,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1496,Z6775,Z1496,Z1496⟩,⟨Z2644,Z7720,Z2644,Z2644⟩,Z3575⟩,⟨⟨(R u74 Z710 74),Z5986,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1654,(R Z7066 u71 71),Z1654,Z1654⟩,Z2840,Z3814⟩,⟨⟨(R u27 Z945 27),Z6304,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2100 121),Z7332,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3052,(R Z4830 u8 8)⟩⟩,⟨⟨⟨Z88,Z5340,Z88,Z88⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6586,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2430,(R Z7635 u104 104),Z2430,Z2430⟩,Z3314⟩,⟨⟨(R u27 Z522 27),(R Z5636 u48 48),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1519,(R Z6821 u104 104),Z1519,Z1519⟩,⟨Z2689,(R Z7775 u104 104),Z2689,Z2689⟩,Z3620⟩,⟨⟨Z738,Z6010,Z738,Z738⟩,⟨(R Z1788 u36 36),(R Z7113 u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2898,Z3861⟩,⟨⟨(R u18 Z1005 18),Z6334,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u44 Z2179 44),Z7352,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z3137 121),(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5364,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1384 91),(R Z6628 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2519 121),(R Z7664 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3388⟩,⟨⟨(R u74 Z605 74),(R (R Z5771 u36 36) u48 48),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1552,Z6850,Z1552,Z1552⟩,⟨(R u101 Z2734 101),(R Z7805 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3694⟩,⟨⟨Z778,(R Z6134 u71 71),Z778,Z778⟩,⟨(R u37 Z1881 37),(R Z7141 u71 71),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2939 121),Z4265⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z6459,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z7388,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,Z3181,(R Z5019 u36 36)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5401 u48 48),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u27 Z1403 27),(R Z6737 u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2600,Z7686,Z2600,Z2600⟩,Z3489⟩,⟨⟨Z671,(R Z5850 u48 48),Z671,Z671⟩,⟨(R u91 Z1596 91),Z6874,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2797,Z7836,Z2797,Z2797⟩,Z3754⟩,⟨⟨Z819,Z6248,Z819,Z819⟩,⟨(R u37 Z1971 37),(R Z7164 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2976 121),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R u70 Z1137 70),Z6481,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u101 Z2320 101),Z7438,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3234,(R Z5084 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5259,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1232,Z6521,Z1232,Z1232⟩,⟨Z2382,Z7475,Z2382,Z2382⟩,Z3296⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5462,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1503,Z6781,Z1503,Z1503⟩,⟨(R (R Z2668 u36 36) u56 56),Z7724,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3589⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z5994,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1658,(R Z7073 u71 71),Z1658,Z1658⟩,Z2854,Z3823⟩,⟨⟨(R u91 Z970 91),Z6313,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z2118 44),Z7338,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3096,(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5348 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R Z6606 u104 104),Z1307,Z1307⟩,⟨Z2464,Z7640,Z2464,Z2464⟩,Z3326⟩,⟨⟨(R u91 Z550 91),(R Z5687 u48 48),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1525,Z6826,Z1525,Z1525⟩,⟨Z2694,Z7785,Z2694,Z2694⟩,Z3647⟩,⟨⟨Z747,Z6018,Z747,Z747⟩,⟨(R Z1812 u97 97),(R Z7117 u71 71),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2909 u104 104),Z3873⟩,⟨⟨Z1033,Z6340,Z1033,Z1033⟩,⟨Z2214,Z7366,Z2214,Z2214⟩,(R u121 Z3149 121),(R Z4914 u48 48)⟩⟩,⟨⟨⟨Z172,Z5370,Z172,Z172⟩,⟨(R u91 Z1389 91),Z6664,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2541,Z7674,Z2541,Z2541⟩,Z3443⟩,⟨⟨Z621,(R Z5789 u48 48),Z621,Z621⟩,⟨(R u27 Z1560 27),Z6854,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7809 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3729⟩,⟨⟨(R Z798 u8 8),(R Z6154 u71 71),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7146 u71 71) u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2943 121),(R Z4297 u56 56)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z6463 u104 104),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z2281 37),Z7395,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3196,(R Z5043 u56 56)⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),(R Z5414 u56 56),(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R u91 Z1423 91),(R Z6743 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2616,Z7701,Z2616,Z2616⟩,Z3539⟩,⟨⟨Z687,(R Z5857 u56 56),Z687,Z687⟩,⟨Z1614,Z6879,Z1614,Z1614⟩,⟨(R Z2804 u102 102),Z7844,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3786⟩,⟨⟨Z830,Z6260,Z830,Z830⟩,⟨(R u101 Z1995 101),(R Z7169 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2980 121),(R Z4766 u8 8)⟩,⟨⟨Z1156,Z6485,Z1156,Z1156⟩,⟨Z2348,Z7442,Z2348,Z2348⟩,Z3251,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5294 u48 48) u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1241,Z6525,Z1241,Z1241⟩,⟨(R Z2403 u48 48),Z7479,(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3304⟩,⟨⟨(R u74 Z498 74),(R Z5492 u48 48),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1507,Z6787,Z1507,Z1507⟩,⟨Z2674,Z7730,Z2674,Z2674⟩,Z3599⟩,⟨⟨Z724,(R Z5998 u104 104),Z724,Z724⟩,⟨(R u98 Z1752 98),(R Z7078 u71 71),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2858,Z3835⟩,⟨⟨Z989,(R Z6318 u104 104),Z989,Z989⟩,⟨(R u98 (R u74 Z2152 74) 98),Z7342,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R u57 Z3106 57),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5352,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1363 27),(R Z6614 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7654,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3353⟩,⟨⟨Z565,(R (R Z5734 u48 48) u56 56),Z565,Z565⟩,⟨Z1533,(R Z6831 u104 104),Z1533,Z1533⟩,⟨(R u37 Z2703 37),Z7789,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3663⟩,⟨⟨Z760,(R Z6105 u71 71),Z760,Z760⟩,⟨(R Z1817 u97 97),(R Z7123 u71 71),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u57 Z2927 57),Z3880⟩,⟨⟨(R Z1038 u82 82),Z6344,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z2221 u108 108),(R Z7372 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3167,(R Z4948 u56 56)⟩⟩,⟨⟨⟨Z184,(R (R Z5378 u36 36) u56 56),Z184,Z184⟩,⟨Z1394,Z6693,Z1394,Z1394⟩,⟨(R u98 Z2570 98),Z7678,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3454⟩,⟨⟨Z643,(R (R Z5819 u48 48) u56 56),Z643,Z643⟩,⟨(R u27 Z1572 27),(R Z6859 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2758,(R Z7813 u104 104),Z2758,Z2758⟩,Z3743⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z6161 u71 71),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R Z7150 u71 71) u104 104),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u57 Z2949 57),(R Z4353 u56 56)⟩,⟨⟨Z1110,Z6471,Z1110,Z1110⟩,⟨Z2299,Z7428,Z2299,Z2299⟩,Z3206,(R Z5069 u56 56)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),Z5426,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102)⟩,⟨(R u91 Z1428 91),(R Z6747 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2621,(R Z7706 u104 104),Z2621,Z2621⟩,Z3547⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z5958 u71 71),(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1622,(R Z7053 u71 71),Z1622,Z1622⟩,⟨Z2819,Z7851,Z2819,Z2819⟩,Z3794⟩,⟨⟨(R u18 Z884 18),Z6272,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z7296,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4788 u8 8)⟩,⟨⟨(R Z1170 u21 21),Z6490,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2354 u38 38),Z7456,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3263,(R Z5141 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6578,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2416,Z7483,Z2416,Z2416⟩,Z3310⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z5591 u48 48),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1513,Z6791,Z1513,Z1513⟩,⟨Z2685,(R Z7771 u104 104),Z2685,Z2685⟩,Z3614⟩,⟨⟨Z728,Z6006,Z728,Z728⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R Z7107 u71 71),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,Z2890,Z3854⟩,⟨⟨(R u18 Z1000 18),Z6327,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z2170,Z7348,Z2170,Z2170⟩,(R u57 Z3117 57),(R (R Z4879 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5360,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1380 91),(R Z6621 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7659,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3382⟩,⟨⟨(R u74 Z592 74),(R Z5748 u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1547,Z6836,Z1547,Z1547⟩,⟨(R u37 Z2714 37),Z7793,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3689⟩,⟨⟨(R Z774 u71 71),(R Z6124 u71 71),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u98 Z1860 98),(R Z7127 u71 71),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u121 Z2933 121),Z3891⟩,⟨⟨(R u85 Z1070 85),Z6451,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 Z2239 44),Z7383,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3174,Z4991⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5390 u48 48),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u27 Z1399 27),Z6704,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u98 Z2584 98),Z7682,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3471⟩,⟨⟨(R Z666 u69 69),(R (R Z5843 u48 48) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1586 91),Z6869,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2778 u38 38),(R Z7817 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3749⟩,⟨⟨Z812,Z6234,Z812,Z812⟩,⟨(R u37 Z1961 37),(R Z7160 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2953 57),(R (R Z4657 u48 48) u56 56)⟩,⟨⟨(R u85 (R u70 Z1129 70) 85),Z6475,(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u101 Z2311 101),Z7432,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3210,Z5077⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5436 u48 48),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1470,Z6770,Z1470,Z1470⟩,⟨Z2633,(R Z7710 u104 104),Z2633,Z2633⟩,Z3563⟩,⟨⟨(R u70 Z706 70),Z5972,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1629,(R (R Z7060 u71 71) u104 104),Z1629,Z1629⟩,(R Z2829 u56 56),Z3805⟩,⟨⟨(R u18 Z905 18),Z6285,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),Z7302,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4797 u8 8)⟩,⟨⟨(R u85 Z1187 85),(R Z6501 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2368,Z7460,Z2368,Z2368⟩,Z3271,(R Z5155 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5215 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6512,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2379 u102 102),(R Z7466 u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3292⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z5454 u36 36),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1500,Z6776,Z1500,Z1500⟩,⟨Z2645,Z7721,Z2645,Z2645⟩,Z3577⟩,⟨⟨(R u70 Z711 70),Z5987,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1655,(R Z7067 u71 71),Z1655,Z1655⟩,Z2847,Z3816⟩,⟨⟨(R u27 Z954 27),Z6305,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2106 121),Z7334,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u44 Z3066 44),(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5341,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6592,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2431,Z7637,Z2431,Z2431⟩,Z3316⟩,⟨⟨(R u27 Z531 27),(R Z5656 u48 48),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1520,Z6823,Z1520,Z1520⟩,⟨Z2690,Z7782,Z2690,Z2690⟩,Z3642⟩,⟨⟨Z739,Z6012,Z739,Z739⟩,⟨Z1791,(R Z7114 u71 71),Z1791,Z1791⟩,Z2900,Z3862⟩,⟨⟨Z1008,Z6335,Z1008,Z1008⟩,⟨Z2181,(R Z7362 u104 104),Z2181,Z2181⟩,(R u121 Z3138 121),(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5365,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1385 91),Z6654,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2523 121),(R Z7665 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3390⟩,⟨⟨(R Z616 u108 108),(R (R Z5772 u36 36) u48 48),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1554 27),Z6851,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7806 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3696⟩,⟨⟨Z780,(R Z6136 u71 71),Z780,Z780⟩,⟨(R u37 Z1883 37),(R Z7142 u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2940 121),Z4267⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z6460,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z7389,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,Z3186,(R Z5022 u48 48)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5404 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1404 27),(R Z6739 u71 71),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2604,(R Z7697 u104 104),Z2604,Z2604⟩,Z3491⟩,⟨⟨Z674,(R Z5851 u48 48),Z674,Z674⟩,⟨(R u91 Z1597 91),Z6875,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2800 u102 102),Z7838,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3756⟩,⟨⟨Z821,Z6250,Z821,Z821⟩,⟨(R u37 Z1972 37),(R Z7165 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2977 121),(R Z4757 u8 8)⟩,⟨⟨(R u70 Z1141 70),Z6482,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 Z2322 101),Z7439,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3239,Z5086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5265,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1235,Z6522,Z1235,Z1235⟩,⟨Z2395,Z7476,Z2395,Z2395⟩,Z3299⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5466 u36 36) u48 48),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1504,Z6782,Z1504,Z1504⟩,⟨(R (R Z2670 u36 36) u56 56),Z7725,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3591⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z5995,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7074 u71 71) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2855,Z3824⟩,⟨⟨(R u91 Z971 91),Z6314,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2129 44),Z7339,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R Z3099 u108 108),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5349,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1322 18),(R Z6608 u104 104),(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2465,Z7641,Z2465,Z2465⟩,Z3341⟩,⟨⟨(R u91 Z554 91),(R Z5691 u48 48),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1526,Z6827,Z1526,Z1526⟩,⟨Z2696,Z7786,Z2696,Z2696⟩,Z3649⟩,⟨⟨Z751,Z6020,Z751,Z751⟩,⟨(R Z1813 u97 97),(R Z7119 u71 71),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2910 u104 104),Z3874⟩,⟨⟨Z1034,Z6341,Z1034,Z1034⟩,⟨(R Z2217 u108 108),Z7367,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3150 121),Z4928⟩⟩,⟨⟨⟨Z173,Z5371,Z173,Z173⟩,⟨(R u91 Z1390 91),Z6665,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u18 Z2548 18),Z7675,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3445⟩,⟨⟨Z631,(R (R Z5798 u48 48) u56 56),Z631,Z631⟩,⟨(R u27 Z1566 27),Z6855,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7810 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3739⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z6156 u71 71),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u101 Z1895 101),(R (R Z7147 u71 71) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2944 121),(R Z4299 u56 56)⟩,⟨⟨Z1095,(R Z6464 u104 104),Z1095,Z1095⟩,⟨(R u37 Z2284 37),Z7423,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3198,Z5062⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),Z5415,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102)⟩,⟨(R u91 Z1424 91),(R Z6744 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2618,Z7702,Z2618,Z2618⟩,Z3543⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R Z5858 u56 56),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1618,Z6880,Z1618,Z1618⟩,⟨(R Z2805 u102 102),Z7846,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3787⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z6262 u104 104),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u101 Z1996 101),(R Z7170 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2981 121),(R (R Z4774 u8 8) u36 36)⟩,⟨⟨Z1158,Z6486,Z1158,Z1158⟩,⟨(R (R Z2350 u38 38) u48 48),Z7443,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3259,(R Z5131 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5296 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1247,Z6526,Z1247,Z1247⟩,⟨(R Z2404 u48 48),Z7480,(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3305⟩,⟨⟨(R u74 Z504 74),(R Z5495 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1510,Z6788,Z1510,Z1510⟩,⟨Z2675,Z7731,Z2675,Z2675⟩,Z3602⟩,⟨⟨Z725,(R Z5999 u104 104),Z725,Z725⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z7079 u71 71),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,Z2886,Z3837⟩,⟨⟨(R u18 Z992 18),(R Z6320 u104 104),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u98 Z2160 98),Z7344,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z3110 57),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5356 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1377 27),(R Z6616 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7655,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3355⟩,⟨⟨(R u44 Z572 44),(R Z5735 u48 48),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1537,Z6833,Z1537,Z1537⟩,⟨(R u37 Z2706 37),Z7790,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3665⟩,⟨⟨(R Z771 u71 71),(R Z6110 u71 71),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u98 Z1847 98),(R Z7124 u71 71),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u57 Z2929 57),Z3881⟩,⟨⟨Z1040,Z6346,Z1040,Z1040⟩,⟨(R u44 Z2226 44),(R Z7373 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3170,(R Z4956 u36 36)⟩⟩,⟨⟨⟨Z185,(R Z5380 u36 36),Z185,Z185⟩,⟨(R u27 Z1395 27),Z6694,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u98 Z2573 98),Z7679,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3463⟩,⟨⟨Z654,(R Z5820 u48 48),Z654,Z654⟩,⟨(R u91 Z1580 91),(R Z6860 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7814 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3745⟩,⟨⟨Z807,(R Z6162 u71 71),Z807,Z807⟩,⟨Z1958,(R (R Z7151 u71 71) u104 104),Z1958,Z1958⟩,(R u57 Z2950 57),(R Z4355 u56 56)⟩,⟨⟨(R u18 Z1113 18),Z6472,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z2304 101),Z7429,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3207,Z5070⟩⟩,⟨⟨⟨Z320,Z5430,Z320,Z320⟩,⟨(R u91 Z1429 91),Z6764,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2623,(R Z7707 u104 104),Z2623,Z2623⟩,Z3548⟩,⟨⟨(R u74 Z703 74),(R Z5960 u71 71),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1623,(R Z7056 u71 71),Z1623,Z1623⟩,⟨Z2821,Z7852,Z2821,Z2821⟩,Z3795⟩,⟨⟨(R u18 Z887 18),Z6280,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7298,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4792 u8 8) u48 48)⟩,⟨⟨(R Z1174 u21 21),Z6491,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z2355 u38 38) u48 48),Z7457,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3264,(R Z5144 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6580,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2420,Z7484,Z2420,Z2420⟩,Z3311⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z5598 u36 36),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1515,Z6792,Z1515,Z1515⟩,⟨Z2686,(R Z7772 u104 104),Z2686,Z2686⟩,Z3615⟩,⟨⟨Z729,Z6007,Z729,Z729⟩,⟨Z1765,(R Z7109 u71 71),Z1765,Z1765⟩,Z2892,Z3858⟩,⟨⟨(R u18 Z1001 18),Z6328,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u44 Z2171 44),Z7349,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u57 Z3118 57),(R (R (R Z4885 u8 8) u48 48) u56 56)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z5361,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1381 91),(R Z6622 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2490 57),(R Z7661 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3384⟩,⟨⟨(R u74 Z593 74),(R (R Z5761 u36 36) u48 48),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1548,Z6837,Z1548,Z1548⟩,⟨(R Z2722 u21 21),Z7794,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3690⟩,⟨⟨(R Z775 u71 71),(R Z6126 u71 71),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7137 u71 71) u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u121 Z2934 121),Z4127⟩,⟨⟨(R u85 Z1072 85),Z6452,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),Z7384,(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,Z3175,(R Z5005 u48 48)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5393 u56 56),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u27 Z1400 27),(R Z6732 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2589 u82 82),Z7683,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3472⟩,⟨⟨(R Z668 u69 69),(R (R Z5847 u48 48) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1590 91),Z6870,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7833,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3750⟩,⟨⟨Z816,Z6235,Z816,Z816⟩,⟨(R u37 Z1962 37),(R Z7161 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2955 57),(R (R Z4659 u48 48) u56 56)⟩,⟨⟨(R u85 Z1130 85),Z6477,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z2313 101),Z7433,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3211,(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5441,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1483,(R Z6771 u104 104),Z1483,Z1483⟩,⟨Z2639,(R Z7711 u104 104),Z2639,Z2639⟩,Z3564⟩,⟨⟨Z707,Z5982,Z707,Z707⟩,⟨Z1647,(R Z7063 u71 71),Z1647,Z1647⟩,(R Z2830 u56 56),Z3810⟩,⟨⟨(R u18 Z906 18),Z6301,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u57 Z2076 57),Z7303,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4815 u8 8)⟩,⟨⟨(R u85 Z1189 85),(R Z6502 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2371,(R Z7462 u104 104),Z2371,Z2371⟩,Z3277,(R (R Z5174 u48 48) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5218 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6513,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2380 u102 102),(R Z7467 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3293⟩,⟨⟨Z406,(R Z5457 u48 48),Z406,Z406⟩,⟨Z1501,Z6777,Z1501,Z1501⟩,⟨Z2647,Z7722,Z2647,Z2647⟩,Z3579⟩,⟨⟨(R u70 Z712 70),Z5988,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1656,(R Z7070 u71 71),Z1656,Z1656⟩,Z2852,Z3817⟩,⟨⟨(R u91 Z964 91),Z6306,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2112 u97 97),(R Z7335 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u44 Z3069 44),(R Z4835 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5345 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6598,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2432,Z7638,Z2432,Z2432⟩,Z3317⟩,⟨⟨(R u91 Z544 91),(R (R Z5665 u36 36) u48 48),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1522,Z6824,Z1522,Z1522⟩,⟨Z2692,Z7783,Z2692,Z2692⟩,Z3644⟩,⟨⟨Z742,Z6014,Z742,Z742⟩,⟨Z1799,(R Z7115 u71 71),Z1799,Z1799⟩,Z2903,Z3866⟩,⟨⟨Z1009,Z6337,Z1009,Z1009⟩,⟨Z2196,Z7364,Z2196,Z2196⟩,(R u121 Z3143 121),Z4904⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5366 u48 48),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),Z6656,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2529 121),(R Z7666 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3403⟩,⟨⟨Z618,(R (R Z5783 u36 36) u56 56),Z618,Z618⟩,⟨(R u27 Z1558 27),Z6852,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2738 101),(R Z7807 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3719⟩,⟨⟨Z783,(R (R Z6138 u71 71) u104 104),Z783,Z783⟩,⟨(R u37 Z1885 37),(R Z7143 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2941 121),Z4269⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z6461 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2276,Z7392,Z2276,Z2276⟩,Z3187,(R Z5029 u48 48)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5412 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1420,(R (R Z6740 u71 71) u104 104),Z1420,Z1420⟩,⟨Z2606,Z7699,Z2606,Z2606⟩,Z3495⟩,⟨⟨Z675,(R Z5852 u48 48),Z675,Z675⟩,⟨(R u91 Z1598 91),Z6876,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2802 u102 102),Z7840,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3757⟩,⟨⟨Z823,Z6252,Z823,Z823⟩,⟨(R u37 Z1973 37),(R Z7167 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2978 121),(R (R Z4761 u8 8) u48 48)⟩,⟨⟨Z1148,Z6483,Z1148,Z1148⟩,⟨Z2329,Z7440,Z2329,Z2329⟩,Z3245,(R Z5120 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5270 u36 36) u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1237,Z6523,Z1237,Z1237⟩,⟨Z2398,Z7477,Z2398,Z2398⟩,Z3301⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5468 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1505,Z6784,Z1505,Z1505⟩,⟨(R (R Z2672 u36 36) u56 56),Z7726,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3593⟩,⟨⟨(R u74 Z716 74),Z5996,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7076 u71 71),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2856,Z3830⟩,⟨⟨(R u91 Z977 91),Z6315,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z2148 98),Z7340,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R Z3101 u108 108),(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5350,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1330 u10 10),(R Z6610 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2471,Z7642,Z2471,Z2471⟩,Z3351⟩,⟨⟨(R u91 Z555 91),(R (R Z5710 u36 36) u48 48),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1527,Z6828,Z1527,Z1527⟩,⟨Z2698,Z7787,Z2698,Z2698⟩,Z3651⟩,⟨⟨Z754,Z6021,Z754,Z754⟩,⟨(R Z1814 u97 97),(R (R Z7120 u71 71) u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2911 u104 104),Z3875⟩,⟨⟨(R Z1036 u82 82),Z6342,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z2219 u108 108),Z7368,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3158,Z4929⟩⟩,⟨⟨⟨Z174,Z5372,Z174,Z174⟩,⟨(R u91 Z1392 91),Z6670,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u18 Z2554 18),Z7676,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3446⟩,⟨⟨Z640,(R Z5799 u48 48),Z640,Z640⟩,⟨(R u27 Z1570 27),(R Z6857 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7811 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3741⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z6158 u71 71),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u101 Z1896 101),(R (R Z7148 u71 71) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2945 121),Z4301⟩,⟨⟨(R u18 Z1106 18),Z6469,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 Z2285 37),Z7425,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3200,Z5064⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),Z5416,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102)⟩,⟨(R u91 Z1425 91),(R Z6745 u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2619,Z7703,Z2619,Z2619⟩,Z3545⟩,⟨⟨(R u74 Z698 74),(R Z5869 u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1620,Z6881,Z1620,Z1620⟩,⟨Z2806,Z7849,Z2806,Z2806⟩,Z3789⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z6264 u104 104),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u101 Z1998 101),(R Z7171 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2982 121),(R (R Z4777 u8 8) u48 48)⟩,⟨⟨Z1167,Z6487,Z1167,Z1167⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z7453 u104 104),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3260,(R Z5134 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5316,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1249,(R Z6570 u104 104),Z1249,Z1249⟩,⟨(R Z2406 u48 48),Z7481,(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3307⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z5504 u56 56),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1511,Z6789,Z1511,Z1511⟩,⟨Z2676,Z7732,Z2676,Z2676⟩,Z3603⟩,⟨⟨Z726,(R Z6000 u104 104),Z726,Z726⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R Z7080 u71 71),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,Z2887,Z3840⟩,⟨⟨Z995,Z6325,Z995,Z995⟩,⟨(R u98 (R u74 Z2161 74) 98),(R Z7345 u104 104),(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,(R u57 Z3111 57),(R (R (R Z4861 u8 8) u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5357,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1378 91),(R Z6618 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2485 u104 104),Z7657,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3357⟩,⟨⟨(R u44 Z583 44),(R Z5736 u48 48),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1540,Z6834,Z1540,Z1540⟩,⟨(R u37 Z2708 37),Z7791,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3668⟩,⟨⟨(R Z772 u71 71),(R Z6112 u71 71),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u98 Z1848 98),(R Z7125 u71 71),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2931 121),Z3883⟩,⟨⟨(R Z1041 u82 82),Z6449,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u44 Z2227 44),(R Z7374 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3172,Z4980⟩⟩,⟨⟨⟨Z186,(R Z5383 u48 48),Z186,Z186⟩,⟨(R u27 Z1397 27),Z6701,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u98 Z2579 98),Z7680,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3469⟩,⟨⟨Z663,(R Z5821 u48 48),Z663,Z663⟩,⟨(R u91 Z1584 91),(R Z6861 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7815 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3746⟩,⟨⟨Z808,(R Z6166 u71 71),Z808,Z808⟩,⟨(R u37 Z1959 37),(R Z7158 u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2951 57),(R (R Z4573 u36 36) u56 56)⟩,⟨⟨(R u85 (R u70 Z1124 70) 85),Z6473,(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u101 Z2307 101),Z7430,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3208,Z5075⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5431,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1447,Z6767,Z1447,Z1447⟩,⟨Z2626,(R Z7708 u104 104),Z2626,Z2626⟩,Z3550⟩,⟨⟨(R u74 Z704 74),Z5968,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1626,(R Z7057 u71 71),Z1626,Z1626⟩,Z2824,Z3799⟩,⟨⟨(R u18 Z896 18),Z6282,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R Z7299 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4793 u8 8)⟩,⟨⟨(R u85 Z1178 85),Z6498,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2361,Z7458,Z2361,Z2361⟩,Z3265,Z5146⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z5323 u56 56),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6582,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2427,Z7486,Z2427,Z2427⟩,Z3312⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z5601 u48 48),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1516,Z6818,Z1516,Z1516⟩,⟨Z2687,(R Z7773 u104 104),Z2687,Z2687⟩,Z3616⟩,⟨⟨Z732,Z6008,Z732,Z732⟩,⟨(R Z1786 u36 36),(R (R Z7110 u71 71) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2894,Z3859⟩,⟨⟨(R u18 Z1002 18),Z6330,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u44 Z2172 44),Z7350,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z3132 121),(R (R Z4886 u8 8) u48 48)⟩⟩,⟨⟨⟨Z141,Z5362,Z141,Z141⟩,⟨(R u91 Z1382 91),(R Z6624 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u57 Z2499 57),(R Z7662 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3385⟩,⟨⟨(R u74 Z602 74),(R (R Z5764 u36 36) u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1549,Z6838,Z1549,Z1549⟩,⟨(R u101 Z2729 101),(R Z7803 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3691⟩,⟨⟨(R Z776 u71 71),(R Z6127 u71 71),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u37 Z1879 37),(R Z7139 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2936 121),Z4261⟩,⟨⟨(R u85 Z1073 85),Z6457,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z7385,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,Z3178,Z5010⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z5399 u48 48) u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u27 Z1401 27),(R Z6733 u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2594,Z7684,Z2594,Z2594⟩,Z3473⟩,⟨⟨(R Z669 u69 69),(R (R Z5848 u48 48) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1591 91),Z6871,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2784,Z7834,Z2784,Z2784⟩,Z3752⟩,⟨⟨Z817,Z6236,Z817,Z817⟩,⟨(R u37 Z1969 37),(R Z7162 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2974 121),(R Z4738 u8 8)⟩,⟨⟨(R u85 (R u70 Z1131 70) 85),Z6478,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u101 Z2316 101),Z7435,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3219,(R Z5081 u48 48)⟩⟩,⟨⟨⟨(R u70 Z390 70),Z5443,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u85 Z1487 85),Z6773,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2641,Z7718,Z2641,Z2641⟩,Z3572⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z5984,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1648,(R Z7064 u71 71),Z1648,Z1648⟩,(R Z2831 u56 56),Z3811⟩,⟨⟨(R u18 Z908 18),Z6302,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u121 Z2093 121),Z7304,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4827 u8 8)⟩,⟨⟨(R Z1199 u71 71),(R Z6503 u104 104),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2374,(R Z7463 u104 104),Z2374,Z2374⟩,(R (R Z3288 u48 48) u56 56),(R Z5176 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27725 ok27725)
