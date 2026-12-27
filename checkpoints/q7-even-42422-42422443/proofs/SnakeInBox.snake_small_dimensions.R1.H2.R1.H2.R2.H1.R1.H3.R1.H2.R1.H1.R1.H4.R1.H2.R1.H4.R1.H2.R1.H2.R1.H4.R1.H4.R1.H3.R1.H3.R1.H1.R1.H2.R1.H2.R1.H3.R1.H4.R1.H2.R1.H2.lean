import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s34690 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 108863462883376) (lf 155653)) (node (lf 8560118009301034123428) (lf 131948911968300) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960662733) (lf 9298240000213807661152) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194661) (lf 6789122473134578204686) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646761) (lf 837765197128482862) (lf 122060286967896) (lf 1646761)) (node (lf 16174686377) (lf 8412553062806469427246) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 1022431474689376278) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 96766955749396) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 918836587625283642) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104750433446281258) (lf 9150666023434607001652) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825498701911) (lf 15235252284) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204243271870) (lf 104463671476246) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10551960982613844475918) (lf 1144037459580928096) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1613893) (lf 8412724206189379584058) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 87970325725196) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 96768029491236) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597575) (lf 3441021) (lf 7231979464182001549372) (lf 1597575)) (node (lf 33538393350157) (lf 1135019264605519916) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966988943) (lf 9372063008604333998182) (lf 14966988943) (lf 14966988943)) (node (lf 1135039063399366860) (lf 7010591488410552565774) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 81000834017446539126980612) (lf 1135002772669693998) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286613) (lf 8412724199592309817390) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270018969750) (lf 1022438072430329888) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800631) (lf 120956211920916) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 963882479503720524) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 1026932871938015286) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051105) (lf 1022438076188426328) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260681) (lf 8560036935707285307424) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 1117019159478976517) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504451858438) (lf 9372062984415078187066) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731273498697) (lf 8117360102938608271372) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162439) (lf 6789194543922755797030) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1613957) (lf 95660598984709) (lf 122058407919676) (lf 1613957)) (node (lf 91277957880799342247591950) (lf 1144039658134208556) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396644407632368042000) (lf 1022431474018287628) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718383) (lf 8117504219226196017166) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 1116991672695062580) (lf 5435957263) (lf 5435957263)) (node (lf 846777897163571348) (lf 9372080992216517935150) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16711885015) (lf 1022418281623388198) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466033208) (lf 6493992586751244533782) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1532051) (lf 1135019265344110668) (lf 1532051) (lf 1532051)) (node (lf 69823216705583) (lf 1117015860944044086) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 8117206980551277395980) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391773) (lf 8191201133424225517600) (lf 3391773) (lf 3391773))) (node (node (lf 56628003266595) (lf 1144050653720461432) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047028805) (lf 8855473095452583051340) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 8117423153333391573004) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227993) (lf 103365233573926) (lf 3227993) (lf 3227993)))) (node (node (node (lf 598041) (lf 126450682658821) (lf 127556100358206) (lf 598041)) (node (lf 8781505959783715651726) (lf 8412526041208705155118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151171) (lf 1022407285298987028) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919587536) (lf 6789122476433113088020) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027202705) (lf 131950321729590) (lf 14027202705) (lf 14027202705)) (node (lf 66524279119913) (lf 8855355988668131672116) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 11811971120) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 96767089967126) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1279072875734892556) (lf 1026943867054456837) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 12819243169) (lf 1144050653250650166) (lf 12819243169) (lf 12819243169)) (node (lf 1859747) (lf 6124994649384040972300) (lf 1859747) (lf 1859747)) (node (lf 3359023) (lf 114359947362336) (lf 3359023) (lf 3359023))) (node (node (lf 3288670245) (lf 98959670804524) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921925) (lf 9150666042126304673878) (lf 44535388921925) (lf 44535388921925)) (node (lf 893003) (lf 8117234003248553295886) (lf 893003) (lf 893003)) (node (lf 3539301) (lf 8560118009296671146032) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155659) (lf 3539315) (lf 122057602613296) (lf 155659)) (node (lf 3959808043) (lf 918836583665713196) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 9372081019704308629600) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 7969714093854136991758) (lf 8389501029) (lf 8389501029))) (node (node (lf 5033271307) (lf 1008901983103090734) (lf 127558247841886) (lf 5033271307)) (node (lf 3691421747) (lf 9297996778346138517550) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 1044959918186889238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 7010609506107596963860) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838659603) (lf 1026922976333217797) (lf 5838659603) (lf 5838659603)) (node (lf 12685107379) (lf 9372062981116543303732) (lf 12685107379) (lf 12685107379)) (node (lf 15101321431) (lf 15235317828) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 114359276273686) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 1035953267681312868) (lf 270353) (lf 270353)) (node (lf 13758931139) (lf 9298167921729048674362) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563297027211302) (lf 7231862344203410636812) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 8117396144929766834212) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335443) (lf 3359103) (lf 8560145037491505184828) (lf 1335443)) (node (lf 90673421184014633310388236) (lf 1117010363385823276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040845455) (lf 9372081028500401651824) (lf 16040845455) (lf 16040845455)) (node (lf 7584210991) (lf 8117414147233648443406) (lf 7584210991) (lf 7584210991))) (node (node (lf 112159850864772) (lf 837768495663366196) (lf 112159850864772) (lf 112159850864772)) (node (lf 93091568025198314593337364) (lf 9371954891426951331886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 1022408385884373028) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 6493974572352735019030) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155865) (lf 1026932871938015237) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 1135019264605519926) (lf 8389107765) (lf 8389107765)) (node (lf 53332555800657) (lf 1044959922884509788) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293453) (lf 7674638256163890004000) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 1135033558995271782) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 8486466156383682871372) (lf 14430036163) (lf 14430036163)) (node (lf 66527500755017) (lf 7010591487311040937996) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293511) (lf 96768163708966) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 3624239109) (lf 108864402407486) (lf 319495)) (node (lf 105015240155307) (lf 1144040757645852716) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948557) (lf 1044959917515800588) (lf 16174948557) (lf 16174948557)) (node (lf 62129454063665) (lf 122055320911886) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 1144013270325116980) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 1080962874132054068) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043081) (lf 1022425978204897318) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 90170020102166) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4093911061) (lf 1026938371710943318) (lf 4093911061) (lf 4093911061)) (node (lf 8523341879) (lf 1080989262411497526) (lf 8523341879) (lf 8523341879)) (node (lf 123709890896033) (lf 6124985642184786214924) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 8117423164328507850784) (lf 3522845) (lf 3522845))) (node (node (lf 127004935774371) (lf 1144052852877934716) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490512069) (lf 9298276018015710412876) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 107761535320076) (lf 132506789388457) (lf 132506789388457)) (node (lf 3318163) (lf 8560145025396877279270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253511) (lf 131950321729580) (lf 127556503011396) (lf 1253511)) (node (lf 26941189365777) (lf 918829986595913774) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564237461) (lf 1022431474555158548) (lf 14564237461) (lf 14564237461)) (node (lf 1085498367650955440) (lf 8117288049742616723476) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 136348368306230) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 9150548929844295155764) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 1022425979412856888) (lf 8389369933) (lf 8389369933)) (node (lf 16980476092) (lf 8191183113528157863958) (lf 16980476092) (lf 16980476092))) (node (node (lf 4228128791) (lf 1035951068523839584) (lf 4228128791) (lf 4228128791)) (node (lf 12416589985) (lf 8412634134196832010298) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280612) (lf 7010438364923710062604) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 120957017227296) (lf 3211569) (lf 3211569))) (node (node (lf 7046832169) (lf 1008905279020367916) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688525) (lf 9372062999808240975958) (lf 51132458688525) (lf 51132458688525)) (node (lf 909355) (lf 6051207674188580175886) (lf 909355) (lf 909355)) (node (lf 3457383) (lf 8191201142220318539824) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 8117423177522647384120) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 1080966172666970156) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027648652) (lf 9372026978707803340900) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389500973) (lf 6125057700878335901710) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 1035923580867362862) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 8412634127599762243630) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1022413883174158368) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 8117423157731438084116) (lf 7852564533) (lf 7852564533))) (node (node (lf 963853893275631750) (lf 1080966174076698682) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325099) (lf 1008908577555300406) (lf 12819325099) (lf 12819325099)) (node (lf 17114603743) (lf 1022439174492110918) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 120956346138646) (lf 3449251) (lf 3449251))) (node (node (lf 6509830161) (lf 1117018060839911524) (lf 6509830161) (lf 6509830161)) (node (lf 15369609413) (lf 8855473085556978401338) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 90169349013516) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440955) (lf 7231979450987862016036) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3473791) (lf 8117459208518689669180) (lf 1089541)) (node (lf 1433647) (lf 1080987063388209196) (lf 1433647) (lf 1433647)) (node (lf 130856783577230) (lf 1022399588180606988) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175194343) (lf 7969849201842958352398) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 1008905281503756340) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 8855473078959908634670) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449987498056) (lf 1022421580024102948) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17114783959) (lf 7231844335302459260950) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 1035940073407561804) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021045) (lf 1035945568885194806) (lf 139100906021045) (lf 139100906021045)) (node (lf 12986944728738600517712) (lf 15235530846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195157) (lf 6936804522011184791584) (lf 3195157) (lf 3195157))) (node (node (lf 125906229469349) (lf 1135039055815114757) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 9371909871923351961676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 7010609501709550452748) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 7305739406784581795878) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 112155286667269) (lf 114361960628286) (lf 1368199)) (node (lf 105015240155279) (lf 1135043453861691436) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948497) (lf 1022413881966198798) (lf 16174948497) (lf 16174948497)) (node (lf 13577312604388730732592) (lf 6124994653782087483412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805715087) (lf 112159112134710) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 7527109350565335220276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 1044959919260631078) (lf 15101272217) (lf 15101272217)) (node (lf 1121531562716496056) (lf 7305658333195195957270) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6241624097) (lf 1035945571099918422) (lf 6241624097) (lf 6241624097)) (node (lf 17114325167) (lf 1080990361923141686) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714698912) (lf 7010429357724455305228) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522847) (lf 7674728328156437577760) (lf 3522847) (lf 3522847))) (node (node (lf 1035920284480454790) (lf 918829986595848236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 9150593984532266614870) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 8191345237617185357836) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490145) (lf 118758396592166) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253509) (lf 138547391594540) (lf 122059079008326) (lf 1253509)) (node (lf 62125695672361) (lf 1035923578652377134) (lf 62125695672361) (lf 62125695672361)) (node (lf 14765719700) (lf 15234924564) (lf 14765719700) (lf 14765719700)) (node (lf 958515) (lf 6125057704176870785044) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 138547525812278) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280857) (lf 9371954894725486215220) (lf 136901614280857) (lf 136901614280857)) (node (lf 1810637) (lf 1044959920468590648) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 8191201127926667378710) (lf 2089087) (lf 2089087))) (node (node (lf 6375858209) (lf 1117015860944044037) (lf 6375858209) (lf 6375858209)) (node (lf 104466222547104) (lf 9298077849736501100602) (lf 104466222547104) (lf 104466222547104)) (node (lf 130307766132901) (lf 6125039685380314759180) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375413) (lf 6936723459416915230756) (lf 3375413) (lf 3375413))) (node (node (lf 12416524455) (lf 1135006070465789996) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 9150612004428334268512) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 7010438366023221690382) (lf 1958125) (lf 1958125)) (node (lf 3391851) (lf 7674701315354766327856) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 114361557975096) (lf 1597573)) (node (lf 12550758539) (lf 963882476215304236) (lf 12550758539) (lf 12550758539)) (node (lf 14966988999) (lf 9150666050922397696102) (lf 14966988999) (lf 14966988999)) (node (lf 16175177933) (lf 8117360104038119899150) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 1080959577141149742) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 8265105211006091182126) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1022424878290599968) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 8560172037099036901396) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 1135009369605242938) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 1135009369000722486) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587351) (lf 1022438075651555408) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 6493992592248802672672) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 1144039658604183652) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 9150666026733141884986) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 8191102043237306908684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 104464611000356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 565253) (lf 123154228576263) (lf 114361826410556) (lf 565253)) (node (lf 26941189316623) (lf 1035953265466703916) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 1022418279878557708) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 7305793436785970806798) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 1080962875541815348) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 9298239972726016966702) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048137830297584074776) (lf 1022438072698765348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66528305946681) (lf 8117288050842128351254) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416458905) (lf 1117004866700378188) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148527) (lf 1144031961552699446) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944727638820388896) (lf 5903597691702104670220) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211543) (lf 8560118000500578123808) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682161262724) (lf 1144046255673950320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286983) (lf 9150593979034708475980) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 7231979437793722482700) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424599) (lf 7010609516003201613862) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598023) (lf 123154228576300) (lf 8191345265104976052286) (lf 598023)) (node (lf 105015105872015) (lf 6862999539014284247086) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579089) (lf 1022438071222370318) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 8191029990041315360788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456909) (lf 125353251864630) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813353) (lf 9150422829054728552500) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930329) (lf 1022431476434206768) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007675) (lf 6936768487716607623190) (lf 1007675) (lf 1007675))) (node (node (lf 6241624077) (lf 1135024762768031830) (lf 6241624077) (lf 6241624077)) (node (lf 12819341489) (lf 1117024657037197366) (lf 12819341489) (lf 12819341489)) (node (lf 843875) (lf 8191020978444014092300) (lf 843875) (lf 843875)) (node (lf 3440941) (lf 7674737335355692335136) (lf 3440941) (lf 3440941))) (node (node (lf 2751782949) (lf 1080959575597105196) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 8855473100950141190230) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 5534689832924518449166) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391845) (lf 6936804530807277813808) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384593) (lf 139647037456428) (lf 120960238452816) (lf 1384593)) (node (lf 11216124826914660876304) (lf 1144009971319881774) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587159) (lf 1022418280549646358) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 6789149498030877360148) (lf 811059) (lf 811059))) (node (node (lf 10182836929063844724740) (lf 139647037456438) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 9371972909123995729972) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 1022431477239513148) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 7969849206241004863510) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375858191) (lf 1135030259721961477) (lf 6375858191) (lf 6375858191)) (node (lf 4765294659) (lf 8855401027962940342330) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 7010483400919983849484) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408183) (lf 6789194542823244169252) (lf 3408183) (lf 3408183))) (node (node (lf 15637749925) (lf 117653515976748) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114897932) (lf 9150621011627589025888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958059) (lf 8117243010447808053262) (lf 1958059) (lf 1958059)) (node (lf 3375473) (lf 7305793455477668479024) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 548869) (lf 3539313) (lf 114361021104176) (lf 548869)) (node (lf 1400875) (lf 136347495350316) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 9372026976508780085344) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 6936696425724523053070) (lf 8389533805) (lf 8389533805))) (node (node (lf 7379454317793767374980) (lf 918829990421299246) (lf 127557845188696) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 8486340039101441851438) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 1022435872735952918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 6936804515414115024916) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 1008908577555300357) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 9298239976024551850036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510338135) (lf 1044959920871243838) (lf 6510338135) (lf 6510338135)) (node (lf 140204243140798) (lf 107762206408726) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1288081174635397134) (lf 1144037459715145824) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 55530505183301) (lf 8486511182484352008250) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 6125057699778824273932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211577) (lf 6936804524210208047140) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204363) (lf 3473789) (lf 7674701321951836094524) (lf 1204363)) (node (lf 33538124849165) (lf 1008923970718318636) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730767) (lf 9372081023002843512934) (lf 16040730767) (lf 16040730767)) (node (lf 1957999) (lf 8191183109130111352846) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 1144009971790233646) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638464533) (lf 8855446057362144362542) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 1022439171941974048) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798679) (lf 122055723565076) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 1008918475643289676) (lf 3825410069) (lf 3825410069)) (node (lf 8389107771) (lf 1035940071326974006) (lf 8389107771) (lf 8389107771)) (node (lf 53332690018385) (lf 1022439175700070488) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 91270202834976) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 1117019159478976519) (lf 12013854883) (lf 12013854883)) (node (lf 14430052551) (lf 9372080998813587701818) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642343) (lf 8560081960708442816524) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 6936768496512700645414) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 95666437472300) (lf 127555966140476) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 1080990361923141676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716473473078722576) (lf 1022435872064864268) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958063) (lf 114358739402766) (lf 1958063) (lf 1958063))) (node (node (lf 2214731789) (lf 1135006071070359604) (lf 2214731789) (lf 2214731789)) (node (lf 828761849185206420) (lf 837768490630168628) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384921) (lf 1022420480646676518) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456473) (lf 6789140491931134230550) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1532043) (lf 1144026464464650316) (lf 1532043) (lf 1532043)) (node (lf 8523341883) (lf 1135030259721961526) (lf 8523341883) (lf 8523341883)) (node (lf 123710025113761) (lf 78074720927756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440925) (lf 103364830920736) (lf 3440925) (lf 3440925))) (node (node (lf 56628540203047) (lf 1144050653854679160) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 9371981929517390020684) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915945) (lf 8191210129628363997196) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277145) (lf 7231979452087373643814) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014184452) (lf 126452763508780) (lf 108864805060676) (lf 79791760605869320014184452)) (node (lf 8781505959783715618958) (lf 9150395804158429397038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151123) (lf 1022418280415428628) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587504) (lf 6936696429023057936404) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7674638256168252850316) (lf 131948911968263) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11511025036863824265240) (lf 9150503893848021368884) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057741) (lf 15235153968) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050138345532) (lf 6936804516513626652694) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1279072875734794252) (lf 1026943869269082208) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12685090993) (lf 1144052852273938486) (lf 12685090993) (lf 12685090993)) (node (lf 1876069) (lf 6493929530858903093260) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 8117540257918819696672) (lf 3440943) (lf 3440943))) (node (node (lf 3825541157) (lf 837768490630152236) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140427) (lf 9298239994716249522262) (lf 51132727140427) (lf 51132727140427)) (node (lf 892971) (lf 8191020979543525720078) (lf 892971) (lf 892971)) (node (lf 3359079) (lf 101166881374256) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 127555160834096) (lf 548875)) (node (lf 3154468875) (lf 1008908577555300396) (lf 3154468875) (lf 3154468875)) (node (lf 130306960629901) (lf 9298194966416557129828) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 8117288046444081840142) (lf 7315693645) (lf 7315693645))) (node (node (lf 5033287691) (lf 1026916381478387758) (lf 5033287691) (lf 5033287691)) (node (lf 3959857203) (lf 9371783754641110941742) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 15234940950) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131061) (lf 8117414150532183326740) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838921751) (lf 1026922978548154426) (lf 5838921751) (lf 5838921751)) (node (lf 12685107371) (lf 9372080995515052818484) (lf 12685107371) (lf 12685107371)) (node (lf 1843423) (lf 1022431477910601798) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 8191327228716233981974) (lf 3195139) (lf 3195139))) (node (node (lf 794657) (lf 1080989263820882020) (lf 794657) (lf 794657)) (node (lf 15369543875) (lf 9371954898024021098554) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288199) (lf 7969732107153134878732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326265) (lf 7010609514903689986084) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597587) (lf 3383707) (lf 104466221613116) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 1135024762163740716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130856783577286) (lf 9372081032898448162936) (lf 130856783577286) (lf 130856783577286)) (node (lf 8523735143) (lf 8191201123528620867598) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 918833288956182580) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 8855464071760653877294) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348761) (lf 1022413883442593828) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130791) (lf 6789122477532624715798) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 1026932874152804428) (lf 10268893333) (lf 10268893333)) (node (lf 8389107757) (lf 1144026463994478646) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800609) (lf 15235514460) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162383) (lf 8117360113933724549152) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 1144040757645852677) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503777987) (lf 8855401037858544992332) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 7231952416195958210572) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342663) (lf 6936804525309719674918) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 8925921324) (lf 7969930293024530235454) (lf 581639)) (node (lf 97318524510351) (lf 1117024657037197356) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 15234859020) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510992464) (lf 127552879132686) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436088337) (lf 1144013269854748679) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 1116991671687888948) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 1022431475763118118) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905708339416) (lf 6494001593950499291158) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6241394709) (lf 1026938371845161046) (lf 6241394709) (lf 6241394709)) (node (lf 8523341871) (lf 1117018059967332406) (lf 8523341871) (lf 8523341871)) (node (lf 123709622460577) (lf 6493920523659648335884) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359007) (lf 8191210140623480274976) (lf 3359007) (lf 3359007))) (node (node (lf 127005338443943) (lf 810743593928343596) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399367) (lf 9372062994310682837068) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 108861046964236) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375457) (lf 104464745218086) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384583) (lf 136348368306220) (lf 114362497499206) (lf 1384583)) (node (lf 62125695688749) (lf 963865983540707374) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832672917) (lf 1022435872601735188) (lf 14832672917) (lf 14832672917)) (node (lf 1085497268139327664) (lf 8191075026037589147668) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220755) (lf 136347495350279) (lf 1220755) (lf 1220755)) (node (lf 12416622745) (lf 8855446060660679245876) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 1022431476971077688) (lf 1843421) (lf 1843421)) (node (lf 16980345020) (lf 101165136543766) (lf 16980345020) (lf 16980345020))) (node (node (lf 6375612439) (lf 1035951068658057312) (lf 6375612439) (lf 6375612439)) (node (lf 855787295642878112) (lf 8486421110491804434490) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 107598382910851810972958756) (lf 8117243009348296425484) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244337) (lf 122056528871456) (lf 3244337) (lf 3244337))) (node (node (lf 7046897705) (lf 1026919677798285356) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 9372081014206750490710) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 6493929531958414721038) (lf 811051) (lf 811051)) (node (lf 3539303) (lf 8560136023695180660784) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 8191210153817619808312) (lf 1138821)) (node (lf 12550791339) (lf 1116994970222805036) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472298815628) (lf 9298276031209849946212) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7315497005) (lf 90169483231246) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171595) (lf 1080959575597105157) (lf 1171595) (lf 1171595)) (node (lf 12148170915) (lf 8486421103894734667822) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1022418281220735008) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8191210134026410508308) (lf 2023543) (lf 2023543))) (node (node (lf 117657945956486) (lf 1080966174210916410) (lf 117657945956486) (lf 117657945956486)) (node (lf 12550824107) (lf 1026922976333217846) (lf 12550824107) (lf 12550824107)) (node (lf 1827031) (lf 1044959921408114758) (lf 1827031) (lf 1827031)) (node (lf 3482023) (lf 122055857782806) (lf 3482023) (lf 3482023))) (node (node (lf 15100813465) (lf 1117018059967332359) (lf 15100813465) (lf 15100813465)) (node (lf 8412634141899923931268) (lf 9150620990736868098106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 6936723446222775697420) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 7674701308757696561188) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106501) (lf 3506559) (lf 108864268189756) (lf 106501)) (node (lf 26941189349415) (lf 1117015860944044076) (lf 26941189349415) (lf 26941189349415)) (node (lf 130856783495310) (lf 1022405085738827788) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114734831) (lf 8117423154432903200782) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745239183) (lf 1008905281637974068) (lf 11745239183) (lf 11745239183)) (node (lf 103915996995749) (lf 9298194936729743179822) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691792317210438467608) (lf 1022424878559035428) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 7305631311597431685142) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 1035940073541779532) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 1080981565829988406) (lf 16980091061) (lf 16980091061)) (node (lf 106389051217826615441096736) (lf 15570108515) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227925) (lf 7969822190140798730272) (lf 3227925) (lf 3227925))) (node (node (lf 810740302977712260) (lf 1135039056419192944) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1646665) (lf 8412724216084984234060) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 8117414146134136815628) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260753) (lf 7674674288259443916838) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 112159112134700) (lf 8117540274411494113342) (lf 1630343)) (node (lf 131404458762415) (lf 1144050653250650156) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178579145) (lf 1022420479036063758) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 6789077440436839301140) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456911) (lf 117656670355510) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 8264979113515059462196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 15235072038) (lf 16711885001) (lf 16711885001)) (node (lf 136904768684216) (lf 8191102048734865047574) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 4093812749) (lf 1080981567239487574) (lf 4093812749) (lf 4093812749)) (node (lf 140200551866543) (lf 1117019159478976566) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013431976446263456) (lf 7231790286609372577804) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195173) (lf 7969876233336327274528) (lf 3195173) (lf 3195173))) (node (node (lf 1035923583082487942) (lf 963865983540641836) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270277) (lf 9298167937122211463254) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063176) (lf 120955675049996) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3514795) (lf 120957419880486) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 138547525812268) (lf 127556637229126) (lf 1384581)) (node (lf 62125695672337) (lf 1080959575597170734) (lf 62125695672337) (lf 62125695672337)) (node (lf 14497120404) (lf 1022405086409916438) (lf 14497120404) (lf 14497120404)) (node (lf 974947) (lf 6789140490831622602772) (lf 974947) (lf 974947))) (node (node (lf 1466515) (lf 139646432886789) (lf 1466515) (lf 1466515)) (node (lf 16711622825) (lf 8486529193584326639668) (lf 16711622825) (lf 16711622825)) (node (lf 2072797) (lf 15235219512) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529118) (lf 103364159832086) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228046863) (lf 1117015861816655968) (lf 4228046863) (lf 4228046863)) (node (lf 104465954111648) (lf 9371864826031473524794) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108474179749) (lf 6493974566855176880140) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424565) (lf 7010510435711887654948) (lf 3424565) (lf 3424565))) (node (node (lf 15637749927) (lf 1144013269854748716) (lf 15637749927) (lf 15637749927)) (node (lf 100344237589254090412032012) (lf 9298185957018279116896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941731) (lf 7305586271203111387150) (lf 1941731) (lf 1941731)) (node (lf 3457387) (lf 8117423173124600873008) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 120958627840056) (lf 1138823)) (node (lf 24741897609229) (lf 1008918473160097836) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730823) (lf 9298240003512342544486) (lf 16040730823) (lf 16040730823)) (node (lf 16980484325) (lf 8560081961807954444302) (lf 16980484325) (lf 16980484325))) (node (node (lf 5167521805) (lf 1116988374025961518) (lf 5167521805) (lf 5167521805)) (node (lf 837768498751226002) (lf 8855401021365870575662) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108007568621101254) (lf 1022425977802244128) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8121147447) (lf 107762072190996) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 1144016568860000314) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 1144016568389681206) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 1044959922079203408) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 6789140497428692369440) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1144039658738401380) (lf 11208532131) (lf 11208532131)) (node (lf 12027664485213765386246) (lf 9298239979323086733370) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 6789194529629104635916) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 107763145932836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 126452897726469) (lf 8117540273311982485564) (lf 1155205)) (node (lf 34637904994319) (lf 1080989262411497516) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 1022420478901846028) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958119) (lf 8560172033800502018062) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 1116991671687872517) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 9372026949020989390894) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449987383320) (lf 1044959919126413348) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 66527500640313) (lf 8191075027137100775446) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 1117004866834595916) (lf 14563942553) (lf 14563942553)) (node (lf 4228341815) (lf 1026943867054456886) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212121) (lf 6124958620587021942796) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 101165807632416) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682362613892) (lf 1144046255204073479) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047028807) (lf 9298167931624653324364) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 7305766414088694906892) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473751) (lf 7231970444888118886438) (lf 3473751) (lf 3473751)))) (node (node (node (lf 204817) (lf 123154362794028) (lf 8560280146579838173246) (lf 204817)) (node (lf 7010555477762724118670) (lf 7527082325669036064814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 15234875406) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 82473304375316) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940557) (lf 126450682740741) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 9297996781644673400884) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187843141784) (lf 1022435874480783408) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072701) (lf 7010555464011580047382) (lf 2072701) (lf 2072701))) (node (node (lf 1279055281669701644) (lf 1135024762902249558) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 12819341473) (lf 1135039055815114806) (lf 12819341473) (lf 12819341473)) (node (lf 1876195) (lf 81373255860236) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 8117459193125526880288) (lf 3457325) (lf 3457325))) (node (node (lf 3288670247) (lf 1116988373152940076) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 9150621006130030886998) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579047833768) (lf 5903624714399380570126) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424613) (lf 7010591507102250238000) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646737) (lf 810743599364210734) (lf 122059750096976) (lf 1646737)) (node (lf 11879702697) (lf 7527109347266800336942) (lf 11879702697) (lf 11879702697)) (node (lf 52232775721031) (lf 1022420479572934678) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 7010510426915794632724) (lf 679987) (lf 679987))) (node (node (lf 10268876947) (lf 918836583665713157) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 8855473082258443518004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218701) (lf 1022435875286089788) (lf 139103322218701) (lf 139103322218701)) (node (lf 115457101795695841518534718) (lf 8117423158830949711894) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1288063580436086798) (lf 1135030260326170720) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 5570601027) (lf 9150548933142830039098) (lf 5570601027) (lf 5570601027)) (node (lf 8707908163813707907236) (lf 7674566187574735667212) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 7010555471708161441828) (lf 3424567) (lf 3424567))) (node (node (lf 12416589993) (lf 123151745204268) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 9298194964217533874272) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859755) (lf 8191029986742780477454) (lf 1859755) (lf 1859755)) (node (lf 3408241) (lf 8560172052492199690288) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 118759067680816) (lf 155655)) (node (lf 3154485291) (lf 138546787041324) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 9298276029010826690656) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 7010483402019495477262) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 963865986695086126) (lf 122060555403356) (lf 1138699)) (node (lf 1080961229026295952) (lf 8855274920576303972398) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 1022438071759241238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510632114) (lf 8117396136133673811988) (lf 16510632114) (lf 16510632114))) (node (node (lf 3691192343) (lf 1008908580038639674) (lf 3691192343) (lf 3691192343)) (node (lf 105016045559979) (lf 9372026952319524274228) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523620447) (lf 15235268670) (lf 8523620447) (lf 8523620447)) (node (lf 140203706269886) (lf 108861718052886) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1318945) (lf 1035953265466703877) (lf 1318945) (lf 1318945)) (node (lf 11953832472922519257092) (lf 8855446063959214129210) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 6789140486433576091660) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227961) (lf 7010591500505180471332) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335435) (lf 3506557) (lf 8117423179721670639676) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 1026938369496236076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040845511) (lf 9298276037806919712880) (lf 16040845511) (lf 16040845511)) (node (lf 7584211047) (lf 101164599672846) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 1144009971924451374) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661720085) (lf 9150593962542034059310) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 1044959918857977888) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 127553281785876) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 1008918473160097799) (lf 3825475609) (lf 3825475609)) (node (lf 4094074925) (lf 1080976068271767606) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018337) (lf 1044959922616074328) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326217) (lf 6789194540624220913696) (lf 3326217) (lf 3326217))) (node (node (lf 8338730055520019054755) (lf 1135033558256893957) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794375) (lf 8265105227498765598796) (lf 15503794375) (lf 15503794375)) (node (lf 62129454243913) (lf 96766418878476) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227975) (lf 7010555472807673069606) (lf 3227975) (lf 3227975)))) (node (node (node (lf 122887) (lf 98959536521221) (lf 8117450202418946539582) (lf 122887)) (node (lf 91277957943850287122137102) (lf 1117019159478976556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901350691461164236816) (lf 1022438071088152588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 118756785979406) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 1135006071204577332) (lf 3288473613) (lf 3288473613)) (node (lf 846776247694688404) (lf 1008905279020384308) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709622509769) (lf 1022421580158320678) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456441) (lf 6936714444521079078934) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12483444874) (lf 1008923973201428566) (lf 12483444874) (lf 12483444874)) (node (lf 4228309039) (lf 1144037459110920246) (lf 4228309039) (lf 4228309039)) (node (lf 123709890961617) (lf 5903624713299868942348) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473693) (lf 7674701306558673305632) (lf 3473693) (lf 3473693))) (node (node (lf 88859811120682653817520134) (lf 1144052852273938437) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 9150666036628746534988) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803301) (lf 104463000387596) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293529) (lf 8117423167627042734118) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1106053) (lf 126452897726508) (lf 114362363281476) (lf 1106053)) (node (lf 8781505959233624260750) (lf 9371756733043346669614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 1022420479438716948) (lf 14832836805) (lf 14832836805)) (node (lf 8892402629997261095088) (lf 7010483405318030360596) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1204243) (lf 131950455947318) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750265880) (lf 8265105214304626065460) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321741) (lf 1022420481854636088) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 7010591492808599076886) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020239884300) (lf 1026943869403299936) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 12685090977) (lf 7896125300132025040954) (lf 12685090977) (lf 12685090977)) (node (lf 57731139018789) (lf 6789077436038792790028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 118757993938976) (lf 3457327) (lf 3457327))) (node (node (lf 7046766629) (lf 918833285130780716) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688581) (lf 9372026971011221946454) (lf 51132458688581) (lf 51132458688581)) (node (lf 909411) (lf 81373390077966) (lf 909411) (lf 909411)) (node (lf 3408231) (lf 7010609521500759752752) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 7010609525898806263864) (lf 286739)) (node (lf 3959775267) (lf 1026922976333217836) (lf 3959775267) (lf 3959775267)) (node (lf 1062970472298815684) (lf 9371981942711529554020) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7315693613) (lf 8191075022739054264334) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597722763) (lf 1035923578652311557) (lf 9597722763) (lf 9597722763)) (node (lf 3557187603) (lf 7896125293534955274286) (lf 3557187603) (lf 3557187603)) (node (lf 135804653084887) (lf 1022407286104293408) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566565) (lf 8191201126827155750932) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546404981246148614) (lf 1035930177802911802) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 918836583665713206) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114603743) (lf 1022435875957178438) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 118757322850326) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 1080989263955099748) (lf 6509830161) (lf 6509830161)) (node (lf 13758963909) (lf 8486529196882861523002) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288167) (lf 8117306059743079727116) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359035) (lf 8191201135623248773156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3408255) (lf 8191237177614407335996) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 1144031961552699436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122059750949006) (lf 1022395190134030348) (lf 122059750949006) (lf 122059750949006)) (node (lf 7449927727) (lf 103363622961166) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154255887) (lf 963869285229969460) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447603) (lf 9298185929530488422446) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882073) (lf 1022418281489170468) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 6936696430122569564182) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780631) (lf 1026932874287022156) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 1008923970718318646) (lf 12685107381) (lf 12685107381)) (node (lf 53332555735073) (lf 1044959923018727518) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211535) (lf 8560081971703559094304) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414891845003001860) (lf 1144040758115811430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 9150548943038434689100) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 8117396131735627300876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457357) (lf 7010591501604692099110) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 102258474057733) (lf 8117504245614475083838) (lf 1171591)) (node (lf 105015240155303) (lf 1135039055815114796) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948553) (lf 1022405085873045518) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992432) (lf 5903633724897170210836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 1144013270459334708) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 1135006070465806388) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 1022435873809694758) (lf 15101272265) (lf 15101272265)) (node (lf 136905708339384) (lf 6789149499130388987926) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 4093911053) (lf 1035945568885194757) (lf 4093911053) (lf 4093911053)) (node (lf 12819325103) (lf 1135032458745249846) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976714764496) (lf 6789068428839538032652) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408159) (lf 104464342564896) (lf 3408159) (lf 3408159))) (node (node (lf 783718705347707014) (lf 95661135872044) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 9372081008709192351820) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899561) (lf 114358605185036) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408225) (lf 108862791794726) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646727) (lf 136347495268359) (lf 118760544075846) (lf 1646727)) (node (lf 62125695688745) (lf 1008901980485500974) (lf 62125695688745) (lf 62125695688745)) (node (lf 14765719748) (lf 1022438071625023508) (lf 14765719748) (lf 14765719748)) (node (lf 974965) (lf 8560009907512451268628) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 138546787041285) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 9150593965840568942644) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 1022435875017654328) (lf 15101305037) (lf 15101305037)) (node (lf 139104060407996) (lf 7010609507207108591638) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 4228128783) (lf 1080987064797626464) (lf 4228128783) (lf 4228128783)) (node (lf 104466222612656) (lf 8855355991966666555450) (lf 104466222612656) (lf 104466222612656)) (node (lf 107598678076771388835266596) (lf 8191029985643268849676) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 127554087092256) (lf 3260721) (lf 3260721))) (node (node (lf 11342766245) (lf 1080962874132037676) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 8486529217773582450784) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 6789077437138304417806) (lf 614443) (lf 614443)) (node (lf 3260777) (lf 103365904662576) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 104465953177656) (lf 1204357)) (node (lf 11745452171) (lf 1135009369000722476) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097415308) (lf 9372063007504822370404) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177957) (lf 91268994875406) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 1080959577006932014) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 9298077843139431333934) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1022420480244023328) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 104463537258516) (lf 8523817079) (lf 8523817079))) (node (node (lf 117657878806662) (lf 1116994971095728186) (lf 117657878806662) (lf 117657878806662)) (node (lf 855787295844221098) (lf 1035930175722176566) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17114587351) (lf 15235334214) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 127553416003606) (lf 3514795) (lf 3514795))) (node (node (lf 15100813457) (lf 1135032459349426276) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 9298194943326812946490) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 7010510422517748121612) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 7969849213937586257956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 172037) (lf 3539327) (lf 8117504244514963456060) (lf 172037)) (node (lf 34637904994347) (lf 1135030259721961516) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 1022407284762116108) (lf 1712209) (lf 1712209)) (node (lf 1974511) (lf 8191210130727875624974) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 1026919680013271092) (lf 11745222795) (lf 11745222795)) (node (lf 103915996995733) (lf 9371981913024715604014) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691900407449987498008) (lf 1022425978070679588) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1144050661371723990) (lf 7674566193072293806102) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12416393365) (lf 1080976069681348684) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198964) (lf 1117010363385823286) (lf 138551150198964) (lf 138551150198964)) (node (lf 12986944728738600517664) (lf 15571116136) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277077) (lf 8117396142730743578656) (lf 3277077) (lf 3277077))) (node (node (lf 1026913085091496068) (lf 1135039056553410672) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4899528773) (lf 8486511192379956658252) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 8191201122429109239820) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342673) (lf 8560118003799113007142) (lf 3342673) (lf 3342673)))) (node (node (node (lf 204807) (lf 117656670355500) (lf 8191327250706466537534) (lf 204807)) (node (lf 131403519221903) (lf 1144052852273938476) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 1022431474152505358) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 7010438369321756573716) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940559) (lf 123154228576310) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730988573316399126) (lf 8486340042399976734772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711884953) (lf 1022418282294476848) (lf 16711884953) (lf 16711884953)) (node (lf 1024123) (lf 8560036930209727168534) (lf 1024123) (lf 1024123))) (node (node (lf 6241296397) (lf 1080981567373705302) (lf 6241296397) (lf 6241296397)) (node (lf 139650796044462) (lf 1135033558256894006) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013430876934635680) (lf 7674512144379207122956) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309863) (lf 8560172043696106668064) (lf 3309863) (lf 3309863))) (node (node (lf 1035923583015338118) (lf 1008901980485435436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012101) (lf 9371954913417183887446) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063144) (lf 122055186694156) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539297) (lf 122056931524646) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1646725) (lf 139646432804869) (lf 118761215164496) (lf 1646725)) (node (lf 11215841098488869093392) (lf 1116988373153005614) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14765555860) (lf 1022407285433204758) (lf 14765555860) (lf 14765555860)) (node (lf 974931) (lf 8560027921910960783380) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 139646903238710) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 8855464075059188760628) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 1022421581634715708) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 7231979443291280621590) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375530511) (lf 1117015860944044039) (lf 6375530511) (lf 6375530511)) (node (lf 103366442483872) (lf 8265105217603160948794) (lf 103366442483872) (lf 103366442483872)) (node (lf 130307497435301) (lf 6789122472035066576908) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473717) (lf 8560036937906308562980) (lf 3473717) (lf 3473717))) (node (node (lf 11879653541) (lf 102258474139692) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 9371972933313251541088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 7674521152677973508110) (lf 1941675) (lf 1941675)) (node (lf 3539307) (lf 8191210149419573297200) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 122058139484216) (lf 1204359)) (node (lf 33538393350181) (lf 1026932871938015276) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027382927) (lf 9372026979807314968678) (lf 14027382927) (lf 14027382927)) (node (lf 15906676941) (lf 96766553096206) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217707533) (lf 1135002771930857477) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 9298122879135705120814) (lf 1482805) (lf 1482805)) (node (lf 999917878962077846) (lf 1022431475360464928) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8523800679) (lf 114359142055956) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 1144016568994218042) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860085) (lf 963882476215304246) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051161) (lf 13959454800) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 6789149504627947126816) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1080990361923141637) (lf 11476967587) (lf 11476967587)) (node (lf 12027736542807803314182) (lf 9372026955618059157562) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243941) (lf 7010555458514021908492) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 114360215797796) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1220741) (lf 131950321729543) (lf 118759872987196) (lf 1220741)) (node (lf 34637770711055) (lf 1117018059967332396) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 1022421578413490188) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 8560181040999756775438) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 1116991672560844852) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 9298276001523035996206) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272279) (lf 15235055652) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466164312) (lf 87970996813846) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139161) (lf 1135019264605519877) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 1035951066443415606) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212065) (lf 6493893502061884063756) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326231) (lf 7010609512704666730528) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 1135043454465704056) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 9371954907919625748556) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 7674701295563557027852) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178841) (lf 8117414160427787976742) (lf 3178841) (lf 3178841)))) (node (node (node (lf 335889) (lf 125351036813317) (lf 120959030493246) (lf 335889)) (node (lf 8781505959783715651750) (lf 7896017207143898185774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 1022399588717477908) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 6125039689778361270292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879587985) (lf 126452763508790) (lf 11879587985) (lf 11879587985)) (node (lf 66524279136297) (lf 9371783757939645825076) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827037) (lf 1022438073504071728) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347548) (lf 8117360108436166410262) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072873855746060) (lf 1144031962022789206) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 12819308721) (lf 1144046255204073526) (lf 12819308721) (lf 12819308721)) (node (lf 1892579) (lf 5903633720499123699724) (lf 1892579) (lf 1892579)) (node (lf 3506477) (lf 8560181050895361425440) (lf 3506477) (lf 3506477))) (node (node (lf 3825541159) (lf 1135002771930857516) (lf 3825541159) (lf 3825541159)) (node (lf 5167996995) (lf 9298194958719975735382) (lf 5167996995) (lf 5167996995)) (node (lf 9150666052578913616040) (lf 6124985643284297842702) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457381) (lf 7231952435987167510576) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384601) (lf 95666437537838) (lf 127557308317776) (lf 1384601)) (node (lf 11879702673) (lf 7896044228741662457902) (lf 11879702673) (lf 11879702673)) (node (lf 52232775720983) (lf 1022421579084578838) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 7231871355800711905300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147925139) (lf 918836587491065914) (lf 12147925139) (lf 12147925139)) (node (lf 11585104751533025091634) (lf 9150620987438333214772) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16980353229) (lf 1022438074309378108) (lf 16980353229) (lf 16980353229)) (node (lf 140204310257855) (lf 8191210135125922136086) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1288081174635479062) (lf 1135030259721961479) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 13356277955) (lf 9298122885732774887482) (lf 13356277955) (lf 13356277955)) (node (lf 1044961022799544484) (lf 8117288045344570212364) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473719) (lf 8117360116132747804708) (lf 3473719) (lf 3473719))) (node (node (lf 15637815465) (lf 125351036895276) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 9371981940512506298464) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857723248810) (lf 82472901722126) (lf 130857723248810) (lf 130857723248810)) (node (lf 3441009) (lf 107763951239216) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548871) (lf 3424627) (lf 120958090969136) (lf 548871)) (node (lf 3959791659) (lf 139646432886828) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 9372063005305799114848) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 7674566188674247294990) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 1008901982968873006) (lf 127558113624156) (lf 1006739467)) (node (lf 1466419) (lf 9150422825756193669166) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 1022439171270885398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389599349) (lf 101165002326036) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 1008908580172857402) (lf 5838675991) (lf 5838675991)) (node (lf 12819341499) (lf 9298276004821570879540) (lf 12819341499) (lf 12819341499)) (node (lf 8523604055) (lf 1022425980218163268) (lf 8523604055) (lf 8523604055)) (node (lf 1148553160883421374) (lf 8117504223624242528278) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 270361) (lf 1035953267547095140) (lf 270361) (lf 270361)) (node (lf 11953940561512800755716) (lf 9150593969139103825978) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798886) (lf 6936714439023520940044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 7231952429390097743908) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3539325) (lf 8191210156016643063868) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 1080981565829988396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966907023) (lf 9372063014101892137072) (lf 14966907023) (lf 14966907023)) (node (lf 8523751535) (lf 7010609502809062080526) (lf 8523751535) (lf 8523751535))) (node (node (lf 112159649513604) (lf 98964972421172) (lf 112159649513604) (lf 112159649513604)) (node (lf 93091568025198314593337380) (lf 9298167915131978907694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 15235022880) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986667575) (lf 6051252714582900473878) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 1008918475777507404) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810925) (lf 1117004865827602486) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332689952801) (lf 15235481688) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 7010555469509138186272) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 1135033558861054054) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 8412679180088710447180) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 6936804511016068513804) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260743) (lf 8560081975002093977638) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 98964972404780) (lf 8191246185913173721150) (lf 188423)) (node (lf 91277957943849737030778894) (lf 1135033558256893996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206733) (lf 1022439170599796748) (lf 15101206733) (lf 15101206733)) (node (lf 62129856716849) (lf 120955809267726) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 1144013269854748677) (lf 5435957261) (lf 5435957261)) (node (lf 846777897163456660) (lf 1026919677798301748) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 136904298930391) (lf 1022424878693253158) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 7010501420816051503126) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214764557) (lf 1008923973335646294) (lf 2214764557) (lf 2214764557)) (node (lf 69823216672815) (lf 1035953265466703926) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961569) (lf 6051198665889813790732) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490077) (lf 7969849211738563002400) (lf 3490077) (lf 3490077))) (node (node (lf 96218610196643) (lf 1144052852743716988) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047159881) (lf 9372026965513663807564) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 7969876222341210996748) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342681) (lf 8191210143922015158310) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1187975) (lf 131948911886341) (lf 120959433146436) (lf 1187975)) (node (lf 1450033) (lf 837765192095285294) (lf 1450033) (lf 1450033)) (node (lf 14832836757) (lf 1022425976996937748) (lf 14832836757) (lf 14832836757)) (node (lf 1085498367919390896) (lf 7674566191972782178324) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 136347495350277) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 8855401024664405458996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389402717) (lf 1022421581366280248) (lf 8389402717) (lf 8389402717)) (node (lf 16980476124) (lf 7969822184643240591382) (lf 16980476124) (lf 16980476124))) (node (node (lf 2214780943) (lf 1035951066443415557) (lf 2214780943) (lf 2214780943)) (node (lf 12685025441) (lf 8265060181606887161914) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076773038304280644) (lf 6936651388628737638412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178801) (lf 8191345248612301635616) (lf 3178801) (lf 3178801))) (node (node (lf 3825606697) (lf 963869282075574316) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 9298276023513268551766) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 5903633721598635327502) (lf 909387) (lf 909387)) (node (lf 3424615) (lf 8117414165925346115632) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 103366441533496) (lf 548883)) (node (lf 3959775243) (lf 1035930175722176556) (lf 3959775243) (lf 3959775243)) (node (lf 990906280989720716) (lf 9298240002412830916708) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8389501005) (lf 87970459942926) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155211) (lf 1035923580733145134) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 8265060175009817395246) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 1022408385615937568) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 103364025614356) (lf 8389566517) (lf 8389566517))) (node (node (lf 83573018345606) (lf 1080966172666970117) (lf 83573018345606) (lf 83573018345606)) (node (lf 12819325107) (lf 963872580610506806) (lf 12819325107) (lf 12819325107)) (node (lf 15101321431) (lf 1022438074980466758) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 8560280124589605617686) (lf 3416479) (lf 3416479))) (node (node (lf 6509830169) (lf 1117018059967332357) (lf 6509830169) (lf 6509830169)) (node (lf 15369576645) (lf 9371972912422530613306) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 8191093036038052151308) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 103365099356196) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 107764756545596) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 1026943867054456876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130855843971214) (lf 1022398488668962828) (lf 130855843971214) (lf 130855843971214)) (node (lf 8523735087) (lf 7674701296663068655630) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154239499) (lf 1008905279020367877) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740197) (lf 9371972905825460846638) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 1022420480512458788) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114783975) (lf 7010483406417541988374) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 1035940071326973957) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 1026938369496236086) (lf 16980091067) (lf 16980091067)) (node (lf 53332287299617) (lf 14898978910) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 96767761055776) (lf 3244303) (lf 3244303))) (node (node (lf 125906229436579) (lf 1144040758250029158) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909063) (lf 9298122895628379537484) (lf 15503909063) (lf 15503909063)) (node (lf 66527500738633) (lf 101164465455116) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490125) (lf 7231952430489609371686) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 102263507337260) (lf 8191291221909447508030) (lf 1237127)) (node (lf 97318524477583) (lf 1144046255204073516) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079633) (lf 1022407284896333838) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 6051207677487115059220) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 102263507337270) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 1144013269854765108) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 1022438072832983078) (lf 16711950553) (lf 16711950553)) (node (lf 136905708208312) (lf 7010510428015306260502) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 6241394701) (lf 1035945570965700694) (lf 6241394701) (lf 6241394701)) (node (lf 17114325179) (lf 1144039658134208566) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764448) (lf 6936642381429482881036) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490079) (lf 7305793446681575456800) (lf 3490079) (lf 3490079))) (node (node (lf 8486285992611741450374) (lf 837765192095219756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 8855446079352376918102) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 118756651761676) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473761) (lf 114360350015526) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1187973) (lf 138546786959365) (lf 120959567364166) (lf 1187973)) (node (lf 62125695688721) (lf 1026916379263418414) (lf 62125695688721) (lf 62125695688721)) (node (lf 120960776175764) (lf 1044959918052671508) (lf 120960776175764) (lf 120960776175764)) (node (lf 958547) (lf 87970862596116) (lf 958547) (lf 958547))) (node (node (lf 1237139) (lf 138547391594550) (lf 1237139) (lf 1237139)) (node (lf 136901614280873) (lf 9298167918430513791028) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980386013) (lf 1022438074040942648) (lf 16980386013) (lf 16980386013)) (node (lf 139104060407996) (lf 8117414151631694954518) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 6375612431) (lf 1080987064931844192) (lf 6375612431) (lf 6375612431)) (node (lf 104466222612640) (lf 9150503897146556252218) (lf 104466222612640) (lf 104466222612640)) (node (lf 130307766132933) (lf 82472767504396) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309873) (lf 6789149506826970382372) (lf 3309873) (lf 3309873))) (node (node (lf 11879653543) (lf 1116991671687872556) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 8855464099248444571744) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133264657432618) (lf 6936651389728249266190) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359083) (lf 7305766433879904206896) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 108863999754296) (lf 1335429)) (node (lf 12550758563) (lf 1144016568389681196) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 9372081021903331885156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980517101) (lf 7010555459613533536270) (lf 16980517101) (lf 16980517101))) (node (node (lf 1400971) (lf 1080959575597105159) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 9371864819434403758126) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 1022421579755667488) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147495) (lf 7305793440084505690132) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 1135009369000722437) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1080966172666970166) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 1022435876628267088) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567))) (node (node (lf 123156108083344) (lf 1135032459483644004) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630687899719) (lf 9371981919621785370682) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 7231871351402665394188) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 8117423166527531106340) (lf 3522875) (lf 3522875)))) (node (node (node (lf 303109) (lf 95666437472263) (lf 8191291220809935880252) (lf 303109)) (node (lf 34637904994343) (lf 1144037459110920236) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395977) (lf 1022408384273760268) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 104463134605326) (lf 16175194287) (lf 16175194287))) (node (node (lf 783705509597364358) (lf 1035926879268028468) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 99517816152213) (lf 9150666020136072118318) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900403601495359512) (lf 1022431475628900388) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2039929) (lf 7969714098252183502870) (lf 2039929) (lf 2039929))) (node (node (lf 14563877013) (lf 1080976069815566412) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 1135024762163740726) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 5460875833932270125068) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162391) (lf 8191183119025716002848) (lf 3162391) (lf 3162391))) (node (node (lf 8412526037914533249156) (lf 1144046255204073477) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 8855446073854818779212) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404901) (lf 103363488743436) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408215) (lf 101166210285606) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335879) (lf 123151745122309) (lf 118760007204926) (lf 335879)) (node (lf 105015105904783) (lf 810743594062610478) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556881) (lf 1022435872199081998) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 8117243013746342936596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715085) (lf 123154362794038) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 8855274923874838855732) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 1022420481317765168) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 91269531746326) (lf 1040507) (lf 1040507))) (node (node (lf 6241624085) (lf 1117010364392734806) (lf 6241624085) (lf 6241624085)) (node (lf 12819341497) (lf 1144040757645852726) (lf 12819341497) (lf 12819341497)) (node (lf 827491) (lf 8117234002149041668108) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 107762877497376) (lf 3375405) (lf 3375405))) (node (node (lf 1384489) (lf 1026916379263352876) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 9150611998930776129622) (lf 14564335817) (lf 14564335817)) (node (lf 8855486620552901755048) (lf 127552744914956) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375461) (lf 127554489745446) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253521) (lf 139646903238700) (lf 8560280156475442823248) (lf 1253521)) (node (lf 11216124826914795094032) (lf 1135002771930923054) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 1022408384944848918) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 90169885884436) (lf 974899) (lf 974899))) (node (node (lf 3556974613) (lf 139646432886791) (lf 3556974613) (lf 3556974613)) (node (lf 1116994424494424216) (lf 9150611980239078457396) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101305037) (lf 1022425979681292348) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 7674701301061115166742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375858199) (lf 1117015861950873696) (lf 6375858199) (lf 6375858199)) (node (lf 1597507) (lf 8486466146488078221370) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040516) (lf 6936696424625011425292) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522869) (lf 91270471270436) (lf 3522869) (lf 3522869))) (node (node (lf 12416524453) (lf 112155286749228) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 8855473106447699329120) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958115) (lf 7969669057857863204878) (lf 1958115) (lf 1958115)) (node (lf 3285391) (lf 104465416306736) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 127555697705016) (lf 1335431)) (node (lf 26941055082509) (lf 1080976068271767596) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845521) (lf 9298276032309361573990) (lf 16040845521) (lf 16040845521)) (node (lf 16980484301) (lf 6936804512115580141582) (lf 16980484301) (lf 16980484301))) (node (node (lf 5167751181) (lf 1135002772535476270) (lf 5167751181) (lf 5167751181)) (node (lf 33538930286629) (lf 9371909855430677545006) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568621101206) (lf 1022435873407041568) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8523800663) (lf 8191345242015231868948) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 963882479369502796) (lf 5972893719) (lf 5972893719)) (node (lf 4094124077) (lf 1008918473160097846) (lf 4094124077) (lf 4094124077)) (node (lf 53332690051153) (lf 15235416144) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 8117315077937450762272) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1080990363332509798) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 9298276008120105762874) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 7674638245168773726220) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342661) (lf 120957285662756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1351813) (lf 136348368306183) (lf 120958896275516) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 1135032458745249836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192777) (lf 1022425976460066828) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089199) (lf 108861181181966) (lf 2089199) (lf 2089199))) (node (node (lf 3288473615) (lf 1116991671687872519) (lf 3288473615) (lf 3288473615)) (node (lf 846777897163571364) (lf 9372062977818008420398) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384969) (lf 1022413883576811558) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466164280) (lf 6125057705276382412822) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969822190145161576596) (lf 1135019265209892940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 1080987063388209206) (lf 4228341807) (lf 4228341807)) (node (lf 123710025179345) (lf 7010402336126691033100) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375389) (lf 8117414157129253093408) (lf 3375389) (lf 3375389))) (node (node (lf 56628003282983) (lf 1135043454599921784) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286981) (lf 9371972922318135263308) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 7969849200743446724620) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211609) (lf 8191201136722760400934) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598033) (lf 125353251864620) (lf 122058542137406) (lf 598033)) (node (lf 8781442908838841073806) (lf 8264952088618760306734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609772716176) (lf 1022405086275698708) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 6493974571253223391252) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027071633) (lf 131948911968261) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136281) (lf 7896125296833490157620) (lf 66524279136281) (lf 66524279136281)) (node (lf 1818844) (lf 1044959919931719728) (lf 1818844) (lf 1818844)) (node (lf 14020088513050675347516) (lf 8560081966206000955414) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1279072875734892564) (lf 1144031962157006934) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 12819308705) (lf 1135043453861691446) (lf 12819308705) (lf 12819308705)) (node (lf 1859779) (lf 6051207673089068548108) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 108862389141536) (lf 3522861) (lf 3522861))) (node (node (lf 7046766631) (lf 1144009971319816236) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 9371981935014948159574) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 7010429358823966933006) (lf 909421) (lf 909421)) (node (lf 3506533) (lf 8117396151526836600880) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646745) (lf 837765192095219717) (lf 120960775323736) (lf 1646745)) (node (lf 16174686383) (lf 8264979110216524578862) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 1022425977131155478) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 8117360107336654782484) (lf 2023651) (lf 2023651))) (node (node (lf 12147957909) (lf 918836583665713159) (lf 12147957909) (lf 12147957909)) (node (lf 11585104751533025091626) (lf 9371981916323250487348) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1826911) (lf 1044959920737026108) (lf 1826911) (lf 1826911)) (node (lf 140204243271902) (lf 8560145016600784257046) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1288081174635479054) (lf 1135030260460388448) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 124258103099587) (lf 9371909862027747311674) (lf 124258103099587) (lf 124258103099587)) (node (lf 1062975421309026468) (lf 8191075021639542636556) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522871) (lf 8560081973902582349860) (lf 3522871) (lf 3522871))) (node (node (lf 15637881001) (lf 126450682740780) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 9150666047623862812768) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 6493974567954688507918) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 8560181059691454447664) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p34690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a437a436b95960d2418a8acb0d42068c34082870aba1b5c0e381bd11821bd441788330e221c543bd874f05aa0b44081914f05ae164c1b581f3030a073413080ab021605fc57484ff0945455634686dea2a7453c2c951518bfe17f28a7c3af02162ba2849c64d103a207c3fd4241a2660902244d0910ff109063898afd066e453441787110f721dec0de8241072a0ebc57485071596042c16a867b09111c4e34e9093066e453441787110fce1c4a8a6c62722971b5c37a4713a1261a742ac8627037a16241ca824193de181c19b86270dae1bd441488310e321c4c3fc8765048244d61a68a62a1271a742c086270dae071c0de88c1117a452c341909303460a6489a81ef1596084c1308349016a00bc8a68711105e1bd28a6c5590fce161c2c4859d072a2bdc1c5837ea2971a740de9119062a0c5c0de869d2232156431386d7038e0cbc58389ef0c06451c371881b104a1c6438a87e310521d1c2c386f50de616740b88af702c2156c04f8ae3229318742fe514789ce45168688aeca233189c36b8203042627bc531826b0696446437a51439e9a450674a81471b8944d60d181d48483071c0de89ef040a09ac3278241086a02ac21741c7838e18fc584912d86922b2a891c33d1595071e2f885f7224607cc0f681c7160e44d4304912ca27f447c41451358be217dc89181f303da071c58391350c7e2c2489986d50c461bd489dc8290e32206c36f9137865627ba89ac68d225b15e457b41c98c7e2c220e3c1c7118218ec32181d4838f071c31a8b00838f068c89181c714c62b2c89a81c915fa1a940f681f3225a2bdc2ab8623037a44dc89d85870ec71d8c89ec8130fcd44d619b8339226944ee31181bd13de44e6102826b047d44d689a8ad8a26f166c2ce912d15ed44d62fc832f0629425e84b85ee8f771fa440087baa2671a8456551318df6446688c823ea247448c31d8afca25f0a3c17d512b84120a3c18151278262043a891d1230d4a2b2a891c5812246066c2fb85f12256449c57b912f0bb60f542bf5127a24e2c1c8958b010c06156431181bd0b3a1a342c387e30e321f5c3fc881b0ad2180c36a86230dbe193410e89eea25f448c0cd912d8bee17c42bc512b8b02230431b81d2a25313bc26f51278be2449627986e68de71b5c37951239182445a890c4f90dcd447e415881aa23b1b5c37d91190489446e4008764a2331d944008830a22f073431e81d0a22b0b9403191138f0e44463fb8720a21f00fc0f6819b036d44360768684a2170a4418a4215842a17f2884c6810935441e2468684a20b441479281eb1e5944160f381e91e71440e01e813501053d662c783cf21e13d460cd81b49e9f3d3c1db83b51ea13d3e7ac83bd1e9d3d7630e86190bad3d568818f5d076a3d52881c3bb07823d3a880d101076210641be840ca2030f241e5840ca1ff18ec2fe50f180a243c287ec05103e2020a87dc0eb020143e60a290f7862217f287ac0eb026a0402879c07b00f2019c878c1d1005a0ec224bc4970d0943be02983cf010543b67b686491ec143ae01d90e6a1d315743578684a1cf03ac15d8100a1cb0c1c0a240a38076028a3a9c8190ea5438602890e0a1c707b4028819b03a1093612690dea1c3074400b8082a1bf01440f781d28f43205c3d050dd8d52435a86dc303030643663c7881f0e99435e32083510e01435617982f50105434e36b86a106921bea868c4eb219f142c26f50cd8dae0d0c85190b90df5432e415878ca1932f0429850b58c2642d2863c6d7068218bc10486f921720bfa857c5570d22183485750c585220b12854c55b0aed42960d38267044d428e36b8343063e081c17f508f85da0b02845c3d30d951c5e60e908b211e306c37584e10316428c60c8c1d2116423c60d8505218a429438b86e8978342443e54717a1522e4436b861f1782290c04f832515f60bb414882c101ea2d440ae86a10e921bdc38b8834a18b062c60e908b211e306c374899f0c3e2f045218f43013e36dc06b80a8a187042c0be50bf8a26137a847c5050dae4294847881b0e3220a485f508f8dae139c8478a42a183156c1c8857ea1431a3c30883270dbd422e60e90a5183a1b5c8458b9121821c6440d832f1836139c18b90a10dc543064148c1d0a0a1b5c85fc6f70d422d4285ec6d7217d42ce36b90b30e32206c85e878f0e1e20b485fc6f70df219b42ef86dea17b0bf433890a6a177141436b84e721661c6440d86e10cda19c437b82fd217320b485bc81f0f1d42ce36b878d10520bf433b86f6a1171b5c845878d0f1e1c6438787cb0e9a20b485950b5813e08b2859c5050dae1bdc349869f17b2062c0be81030a26127c26f84a509c214d2856c28b05f542ae30d86e8a14742ac5c890a31836267c856861f1782290c0a180a709ca027c2798dd2a15b42b48518c1b216313cc37750af835215b2856d0a3065e306a845c317211542ae8548c1d0a0a1a5436b83430dee20b4387878f2117422c17e50a9863e290a851c4e72145429e17f85e30dbd428e60e86950a0a1b5c851881b0e3220a437b90a586922d42851c687183a1b5c36e90a18c22290a84fc2db0d8142760c58534a1371b5c31782050dea17bc84cc82d212f207c3f85095851e0c02849c29703a142464158828a11f184419586e2a11b027c0b0508b851e2d422eac4f309bd174e2e980810ba9) (ReplayFast.packedGroup 6 0x179c86988eea3e70fd404f8870a3e325ec28084c112b147be31b827f0cc547b62ad85c50aed47ae17682c2a3d3130424d51e790021f728f2c4cf08e5478e3158584a3c3202c38f8062a37b110c8dad1b500c506ae03191bd0355477e3ed881310411cde40b87368e63206439851dd863a282a8edc9f3063a285a26cc4d923b3117404151d785160a3c56651d590261dea403c813100e19f23e0c80b0f811cae40b872aa3a71a743158431085e13fc1ca86fb22a216128e8cae30f25473e19c8b628f771a8c24187bb0b091c9e40c8726a39b030488a51cb859a44528e4c13b01ba020a8e3c33d068229da8e2c321063a211a8e1c1fb05da06ca8e0c0df010546fe4b18965010546f63a9871c8ef342dc3bc51bb8976444603191110f8546d68da871ea3730f0c093852f097611148dbc7c1236b202c3d851b386c6198a4cdc9991336020a8d8c0d5010546b609e8082a357131c24f51a985060a0404151a7840e0c8417f51a58c6e09828cbc4e7031614da8b8c37d08d9451e35786390e01451636c833d22e91be635386f8a26f081c10681aaa133465c38049ef90261ee237ac6f5038e2b6237ac9ef0dea179c89b8ae9228a13fc28b8b090d3e4332389c4ff0ba91bd637a8b0713de081c30d8af70aae185c58086d90bfe451427f85171612189c2f790990e25451637a85d5160d44de37a8b07226b144c2ea5133827a07ec0708082a2471e6c3cb46f58dea27ba571c8010fd11c3e27084de8deb1b642ff8321226a20ac40d86f516121c3c89984e115c6138c576850d09bd1bd689191351056206c10383210db217fc36f866d0ce21a3417d8af70f2e18543cd8b01106a189c37a513586421e3489a512f8db20cf48975135840e2b2c896c6d9212922ee414878d100b1b5c37a867705f51c66865881a8e1f1b642ff86e3064227ba33ad14f0bf9072640f87cc838f22ec0e385171611071e0e38b07226e07240e38b070e1e19d42ff86d70dc6206c38c8829225a2012460c69d0c561bca402c6d722e11c3e0e39147160d1be608582d48ceb469c33a8317038e2c1c37c8a6304261b5c0e488c1117a2bb427381430282453c2fe86230c7a2bf434e915b13dd19d645d84dd038e2c1c33a8ae309d244d43874675838e2c1c37c8a630cea2bb4273834d0e1f2b2c1a4905c8ceb071c58386f914c6084c36b88bb039244d418a8683159617f431b863d16022bf433a82870d4246542ac882d0e1e201433e868d15ee44ee1c8840d0a7e11b233ac1c7160e180c36b81c90cde19d489d9194a26b1be489a4241852e11b41c4802e838f1be45318213117622f41a6832f15961c4458081c7228a17c430f826504ba2b8c4f780d3013e02a41a484dd048237028a2c32f0dd11c4630b86e88df31b5c0e4862f06961be440e87110dae469458391a715da139c8a251a78a1622ea8d2c32f0e2322ec26e87110e1e469c120c8bb0a16451c5768b0709ca0902388c34b0c5e1b5c0e4882d234a1c4437d51a7828622ec26e88bd103a46a43758b07234e1a3457b861d15c6029c4f7809f065636ca8d4c141028622ec26e834b235646a48d651af9d2205247a451ad8dda2c1a8d5c34b117613748d291ab061e22f446081410286453c37886850c761ad28d5cae911822b2c8b7810b1df546a645e88c1229e43e44f7832b2049469e36b85ff0db9469628988baa347112421746f98e1e20b437c51a187aa020a8cfd11100c51e1640587848f8b1f143c4c7c90f1146761a98704a3371c643ab51998c3219828cbc6810629465631386f2a32718dc33351918fe617ba8c7c6330dfd22ee45d918d89d6137a8c5c63704b9462604f8dd4a30f1ac437f51858e1e20728c1c71910361b7a8c0c2130bf945fe1c8840ca2cf459c3dc517d894a11c28bcc6d70df145de03d807f032d45ce31a8660a2e345d456548bb8baa22ea120c24115c522ee5768b0709ce45dc58386d515da072445f88bb22f245cc7b5914506ce0d9440e9009203a1c3c3e69170a2f307248bc905ea2f718cc38251798daa072445f88bb069e2c2456591751ed620a41b0835f0e32402480e87cb22e145de0c58aeca2e70cdc8b951758d421bda38ac7150fa145ce8b98a63068a2b2a8b9c213062a1a04565834916121904383517183ce14dc29a80cd078604a4889c06322260b9a8b7c0ef022945b631390d2a28b0c5c8a2515b8c22456c379514593de184437141c98392451458484ff069e1c120e4d145039145ae31786d70d420d1c37a51698c6a17f28b3c813105d45162829144a2cb1b5c36e9163a27e458636b869d0c561bd28afc5590b1145762ae863b075e1acc2cc515ba27e1b8a8acc1f303da15e28abc55d0ac2073a3f7c7190fde17ba8aac09f1b85454e3d787d30eb9454689e882ea29f157c2b0802ea267187c30e8b0722aa2bda88cc8010f591c4e89986f286d713ec120c61f0dd9071e120871315fa15740e3836b0426085c8a791190d261a7c2c983af15d144660de9118a29f23040f981cc8e231a7c574436b8aba189c36b81c7037a45441b5914f062a0a1c3408acb0d420d2437a8829105e1c6438887f90ef6193416a859b22a5453e0e3855d22a21b5c18b832f160e451c371881b0e3220a489686270dae44cc37a436b838e15748a886270dae099c1b58317065e2c1c8a386e31596206c35083490e32)) (q (ReplayFast.packedGroup 6 0x1e34415881b1b2d3afe29987631c22105c73e81a9002e1844347806500e6073419b86d5040a3afc856878d105618d490f4ebf8352483401f91ff121939f619b87718ec61dc273cc4e1129d39760e185869ca3243448284e722c9393e3548517231d38468e288a9064e213a6f4c62f11771b5445d4c4f824644524a7c03d00824852447d19b0f19105e3b184168ee31a3c36a804123da210c427885f215a18248c14417914e0cdc36a804123da1a3c46788d910fa42b4304878d1056206c37284e909c2105c90747638ec60a443ee476380ca01cc00b81cd241a00fc01d804123da1dc4911888f0ec6253c193887b119222dc1a381c31ee6088c6ca494f807a00fc4218877108e218c1a381c31ee60a9473d476380ca01cc00b81cd007600fc020894f189e1a846f4887b116a22dc3178205068e155c0e18fc31ee636542b2821f0b0e1d8c11f4de980ca01cc00b81cd007a00ec01f8de91116261c1a381c31ee63ee46ca8e7b043e0a8c7d283631f5937a630881a905121a3c0328073002e073401f877b1bd20a9c1648f769bd31b5401e80410eee1e6c4138d978dca357e2708474989f00fc45188c9133226b40d481c3068a3dca4a7c6d5007a00ec01f884310ee211c42f88630c5e0d1c350868f0c12070c7b98d951cf639f40aa86e4911f2364453887d109618240d48205064e223c113887d00ca01cc00b81cd007e1dec11b8f76911f1b543af879b104e428220bc41711a11dee01f8f988ee30194039801700e20734906803f00761b5402091ed00de00540098337069e02dc0879227189e1a843b8877b064e21ec45b862f040a070c4478ebf1c22360c0ba82212261223e102862f043a088c8988d6102ea34ea3bdc01300de019405b803d007e210c423886303863ddc14f82a51cf23774728835f02ce39723b8c04123da01cc00b8065039a48341a79227066e1b543b8888b116a217c4c382050512070c850862f0d42208c410881b1002204c41587650ef620a4123922905a91dc602091ed00e6005c0328071007e0734906834f244e1a8400a810f002601bc05b83370daa1824346922f0ee221ec45b862f03864894447880110461b7a447c2050aae00ec02087650fd208fc2c3821f0aca365a3b8c6a1002601bc03280b7066e00fc14481a9244a357c447862f0ee21ab44a7810b1d8a37a41ac82391d811dc634686090daa1dc441588290df613fc2838505129e46ac4b44d5f85121a8419b803d007600fc31581c324621ab4442810b1d8a357c727835b028e3a9a918c68d0c121b543b8882b10521bec27f850724611dc62ab87d70ee215a4153859b05ae1b32918c505110a46ac443522f8d1a1824350801300de019405b8337241a1b5401f8843108e218c31781c3244a1b7c73ec2890aae208c410880110261fa43bd85890b0e0b441ca859b0aca0a8c73e522d8d1a48ae30490f78daa1b7a627c34f244e00540388065021e004c03780b70daa2364453887d10962374304868d0c5e0c9c10281a90d3a18d419b803f243e43dc4158c75189e20a4914c1750df5489e00a807100ca043c009806f016e01cc00b81cd007e228c464899911ea21dc4d683270352070c912520d8aba4832912cf711d7e38441ad81671e2d488e3548e96a443042c409877b05a5487e2ab87d70eae15a4113921d8b36099c331521b9f063b141668f708eeb1dd490cc8010eb5485e7c78e8f0546403a90ac4cf08dd105e01d804108aa105a909c6350cc5484601e803f2189483e27388d48dc31b5437050ad841242b2906c5bb0d561f3a8f5d1eb037a099c11f520783523e3a8fbc635089e199a8f5c5bb223f18c4331502983523e0245dc6df223e22ea810d0290aca40828c1d1830f191f7601e803f23d514ce29985bb134e166c02091ed132a01c4037803d007e1f748fb863710e209fc86e8667138e483c906862b0d3a1b5c30685570d2215a43eb882b0f1a1f8c9038587037a0974101821312320a2c18c8300a41f01c4037803d007e06a4906c8c305da0b0c34086cf2417152c0cb520985361a12902c6d904120ce417d51d7906a45823eec5330b76269c2cd804123da26542ab91f70c6e21c4306827f21ba271c34e862b240a230c34881a90ad21f5c3ee882b10021e343f187750b0e06f4903837106e6097418b82d704260a9c8eb8918a40f0d344778919040e0c648975205807a0054009803f05da0b1c1968144a4070a9c900c7dd10021dd28fbd1f700e6019429985bb002e073c44f89a7007e23bc8ffc1c31eed47f611391fb8fb6204c3ac51f78a6616ec4d3889f0c5a166c02091ed132a155c01e803f23f6230c17682c7058623bc18b832d050e1a940e188711232161c10286d9067247da8fdc04123da26540d48870a3f3161c8fbd1d105f547d62fc8666a3e7446c3c9476190561d828f8c1a9195d3ebe0ec8cd09d3318d422786609d2f18cc3804e7d807a010473e8e970b063a627b7c82b0f1a0bea4acc1a91ee11f4601f80411ede3ed42b28fae8f9f18c42ca45338a66271c35486330d9a198c1ae87008a6718d43308435089e25ec29986930d561ab44d389590c561404379882910561f2c3d6c03d008211cc23a84a509c214c2299c04123da265431a8661086a113c22486cb23e2129449f860b12f600f423a84e1031614cc3e787d110021f4c3d6883323e6) (q (ReplayFast.packedGroup 6 0x3c24593c11d22292c8e0898b3511d6239c05c907d203e3c549128e4b023a136c067911508722c9c535c4f708251b7e36f8edf245d1b7e70d8edf203e0b3478a464783a6191c03b86df241e04ec0988f2f1dc2059c90f8e1c8dbf01dc90e8e1b14d645bc36f4a6b8b4619245388d1f0472390c04ac0b7012a17f236fc0770c0629ac252813b026e3db475286df14e208e490f8e4a8dbf1a1c36a86970d7a203c40f881d02921b7a535ca6b04d608e491289f894d7420c78a8a6b244a12a40b38a6d032643b2323c1d3243a020c323920f2016338c2d185ad168e15dc2328391200e13a45914647a43a386c32385a314e209ac4ff464782261a1c30186d50c8e29c459882390d32489425284db032a1af41ba880f062e207c40e86de8c8f044c34386030daa1a5c32382391c9603440678f6d1bae34cc25286bd101e207c40e814d0dbd34ce7b68f1520fa4894841852f02d62cb484484dd0aa9191e34b907d0c8e044c78a8d330d0e29ac91384a509b61af440a880d100220ac3f488290b0a120484491950a2229e2913ca6b1e2a48948418167095243b40ca8a6ca43b2af476f81130262483c32490190d7641d276fcedf1e5b3ea47f182cd1dc13b7e70d864920320b347844abd9fae407c166916f1e292ace0e985db243a2acc8b7922a95672acc55e8b5f183e070c7d48e1b9fae19247e74ab380ee2acc907813b026248c45aa85a31dbe3cb40b38e1b243f024c05b4ab3a44e2acc8b7921ea447070c2d18fd6a43b074c2ed81132456488c90e923116aa168c8055231a45e168c5ee810b1dc148be7d38fe1059a3b7a915cc1b15722d6c9148be2a447044c9118abd17ce2d7c60f92298386042c76b52238226488c913ca7704d62812912cf152106392c23e847f2112109c8395223a43e2ace559826b148d487e2d18fd703862a740858f14a43b2af45f38b5f183e3b2e08581c31d9548560e18ed4a41f402c80286bb1fc547fe2fd8684a3f33d0c81c852f2079475e3158586a3570134028825ea337171436551838c1a06a411351638c5a1a7437d513189aa1b3a84acfd504723922845ce3704723f2a7e1d08b0aed3ee635684c10d9d3e96317862b15653dde356849e9d23370474881471e913dbe1e683d306fd3afe098812f0d9d3a7e31a84309ba337440a5814f1ab1374674f81471ba138466bc8e6502aa3d2248dc4d7121b155426e85528ec718d422486668a67134c36544178c6a1144333406580ea01cc01f803d00de01c4299806523de16ec20b8763062e38443f8c2ed058d1d8e03a807300de01c4032827f0c6e199c8f785bb082e4374299804123da1fc417687dd050e1a043678763121a242c46c89871332081c19e912f0f2e1e6c8eb490d8c22437436a868d121a081c48d8ebf06860bea75fc68d1ca31b548c1491b8daa23d448d86e51b2f206c415878d2259246e01e80411abd2436308807500e601bc038841721ba09fc48d890d24160dca486c03d00820cdc8f28e508ec701048f68863109e217c43b884b0d1a1d8a3f8c07500e601bc038806523de16ec20b90dd0a6601048f687f10c22243448588b511b2261c4cc82070d1e0cf47b7490d80de01cc03891ef0b7601d4870827f0c6e199c20b859b21ba3afc12e8203121a3ddc7d288a7067a365a7d2c68d0c221b540d4828b243e20ac3c683009eef1a3430886d511ea23240d4921f10561e3484a4ebf8d1a18448f785bb0b3609fc31b866721ba1b5419b8ebf121b113c34685570c2222a4486891b120a06a42828569118242443eb4d978c221b543468d971d7f081c75f88c9116e3dbe31588ba9d7f081c0d4828b1ede487a6cbc03f1d7e22a23f8c07500e601bc038806523de16ec20b90dd0a66211c431884f10ee1a3c4258763867a458c02091ed2456217a20bc27f0c6e084c1a690e104b90196299804123da00f40328017007e01cc3b1841705da1f7416382870d02073418b86cd241a166c6cb8337244639f43f88f7710fa0cf44514f7786820ce447a4e7d9096210c19c884e9b2f1b5401e80410ee218443f8820705f61e343c9882b1002206c3f48e7d1b2e222a73ece7d11b2261c72ec5591cb939f636a803d0082365e3468d969cbb18b43528e5c8fe3184436a803b0082242c44088cf121a155c3468205038618b435285870fc61f94415881f0fae206c3f88fb90acd1dc6431884b1086213c2ac862d0d4a070c10491f8882f14cc3b1804123da384420b92230ee221ec45a88a9119218243bdc68d041237a23b8c417244614cc3b18e11008247b434787710c221dec445890b133208146f4c3411bd11dee29987631c22105c3b89223035239f47bb888111460cf43bd4f779eee3e9273ec5330ec6384420b877110fa488c73e8fa49f731b942f784e107ca105447e4fa5807e3afe0d48f988ee3488c75f88430ec61dc47bbc339068e246a75fcebf10f93b0629c81c98392207275fd2230ec61dc473ec8cf068223d220bc5330ec6384436a804123da019400b8073066e105c0e6920d1cfa21ec45a88a9116e155c104828f1d820bea73ec06500e6005c29987631c22105c0e6920d066e1b5402091ed1cfa3afc445890b130e081485685591d83070c352862d0f2620043b287e90c6a08fc90e85869d7f14cc3b18e11082e39f430882890d1e0cdc36a803d00823afc440820705f6) (ReplayFast.packedGroup 6 0x6fc3ad8fe31dc2402408384291487387440ec0ad22291d6e46f88e30d6e29cc5ae834b0ab2458441888010fd21a8c8eb81bf0c5a16141cb88eb0a0e238411c823315362d242e6808301721c7e59184291c4a290c6fe46df8daa0dd41b9831706aa0cb45008ac90c221a3c37284e10887133c2aa42018bee2d4459986a314e618b42ac88e311be044c5ac86870c7e2d741a59161105220c44158801101a1fa410085850d7a1afc8eb812908fe12a40df826d9e122074770420196a229cc5ae834b22c220cc3e9874f105e204c3dc88291056206c599850716b22384089820104da074c0418fb71f961aec55e84db1fa109b65ac8b510b3e2d242cd9159036108065ac8b510b3e2d242d585a90b362ccc35188e1037a160c22182390362020c36f86bb090e041c3ad871e83631b5410081b1156502265a88b330d4629cc316855916b6238c46f8113011209b435b88e716ba0d2c8b0883110021fa48eb8585037e0e5c5938fe320063b846718107222a02e406080951c392c9e08988df11c62ccc35b8a7316ba0d2c2ac86a322c220c440087e923ae06fc3168585072e23ac36a88e104662a6c5a4855b0b9a020c05c8b271e02290c80a4b278ab20d548e985fd01a20c141ba4b239e26290c80e4ae7817229cc5ae834b11c6237c59f8abd1e02414408385a6957b1b541aa819506ea0cb4559ca0121422b2254dd161106220043f9882910561f5c2ac86d50c121a342b391650bde0e0427083e5081a2c92475d07d203e402c54d8f1491cf1aa43f3c5170dfd1c861a5850722c509b60448b5116661a8c539862d0ab22d6c36a88e102262d64136868700f2239c2e981f30ab623ac39085871dae1f8c3f380951056204c70a880d105e05cc35e916109522d742bb8b3e91d72d442ac81131dc2025470e817311d615dc8e98b5c91d72d6459984db167e12a4802472196b22d4459986a314e618b42ac8113046e08e439088eb16ba141c8b18829106220ac400880d0fd21af423f858491d72d645998577012a136c59f84a91c89239e351862d0ab234d48058f15012a392c11c8fd70b0e07543f1802d10560ec4406907308fe1af22bbc5110dfe10c433f809481132d6c044857711d63ea467188e691d71adc59988e311be044c0f488eb00f202e40e98fcf1f6e3b5c1e28a4291d707a435b859b16a22ccc3518a730c5a156436a88e311be044c475826916ba0d2c2839163106220043f48589072a0eec55581d5004a02dc2174aab9f9e3b5c54dc0cd1487041c88a48eb9f6e33cc473c1d5034217f2384c7090021207606685a68aef02242cd8b3316a2238447188df02262d64136859f0b562d242ad881d0aee239a40ecb510b3e2d242ad881d0d7645647e8481d8ab645647db45778ab6136c28d857722b220741c58fcf1dae04741d880cd0b4e3f32473d159088520762ad857722b20e2c7d98ecd0762033408385a71f6102262cd8b3316a22d6c47188df0226077c2c180890d6e1e341348b5d0a0e40247f190031dc2400408e83c5084e473470e478d8b361b4c5a88583166629cc36a8239046e09a45ae850722c620cc3e9874f099e2cfc323c6470eb706140bf464783163d7c70784271ed509a635486cc81132d4453981c10b06077c0de859b0c5a15645ad86d51666238447188df02262d6413684430b3e16a403c8201047208cc11b8b49034e06c45648a01064e184413487210c8e428408e81091046206c031880110561c6c3ad87f30f1a20a440b822d0bde42b48b0870901122c5c5ae8011069e0ddc1d890488e4337f464580948e3f1c8406480cd1ec1191e712901704df02dc01383b084db176c559826d03a6044c041826f0e3e191c805471f98322d6455b8ecb17c1191e08981d30bb63cb4221cb510b3e2d242ad8fa90b06191c800426f8226074c1378c1916b22adc9148be084df16940f480b90226074c13788df11c62d445998a730b521e3c76b8fcf1f6e041c35d80631fa21c7c26d880b0a361ec4221478f96a216a459981e90172160c11c82370dbe1aec40e8721024a041c75e472191c6237c031871f0e42202c3fb876b0f0e1e3a40ec0d11c8a136c2a084308f1f1b5413c82e306e64284193881b10561e3441490ad22c22c5c1a78b5c8dbf3bac712901701a23cec213816b203909be2d2811303a6176c36f878f156209bc2cf858319162aac3238f048f1f01240f480b9038608e44ce8bd902163bac7848dfd05be1aec1e280cf00c63c346b7871f09b6290c405851b013e1ec422246df9dae3edc16d86bb1fa2136c7db82cb1f96042c573819506ea0cb4791835502d614347ea464787620df42bb45a58226074c2ed85a518322d6455b8be1021648522d2c1130daa074c2ed86870b4a2d445998a730d2e3f5c11c82371c96489483080d1094a1af4407881f06ea0c1c40e878f062e429c58b45a7876e46f22d2c1d30bb62af2137c10b153509b60e98647164601dc08b86df14ea2d4c47388eb04da402c2d285a703a63ea4801858320020ec4013802b016e045470e80c1164d09b670d826f04da08e469986490b4a445480c4d33a0fa407c7259115016e0edc01383b120e51b7e8b786de9647191c0e98113010602e436f8a7516a6239c4758b23201616942d38b279fc62c9c7704b2382261b7c47588e716a602e470d826d04722c8c32485a52032)))) (q (q (ReplayFast.packedGroup 6 0x7f404180b90bee46145398b5d06961adc599811311be238c36186850e3e2804057826f14862b24780829106a934ce5398b5d06962d444008831223618b42168ab384ce02ac559824281132ccc044850315cf434459f408991ca022457387e716b22d44699861b0ba62d242cf851721113b2e7e8858320d93b2680e86bb2101386e1be83b09a67239489280888fcf1aa489285f10fcd2f6631f87e6964f0f848924b238b3e1af21f0cb5923ce2d4431685590bfe186c30f85d316922c9450086890b3e08142b387c907ca0f84279907695cf29cc5ae834b1666141c4728089224a187c59285d50a162cfc27986eb062e431c58b830709ca4172555c1252229290e08381090e131c2438548eb865e0d52473c32f162e433450047719cfa1dc2415c6d723a5090614c82408b4f012c2d348298daa456a40fc6d921b5025602680948f7715643dd44d988b6136240ec62f223920662ad8fc2902f032c8dc4813807e470a408c0532201202e19190ba8e431b5c39048098ab2475a400c6d722c51ffe36c90ac8fef15648f147f5806e44da3f9c6d9234d1fb631491388fd30ce489547e38dae45d23edc13521cd1f6604790e485ff1b6417f45678aae159a2c2c5590b0906b601b81ac870b00e41c240a180660282086c047021903e601a80f88163011405841c5809207121c3c039070d0e76025839c873f012c1cf439b80960e6a1d0c04b07411bde36b86f68b0f15642c34741903e1d023e9c81f0fb11f3e41587e28e9720ac3a547b38fee1fb23b6c7f70ed91e9e3fb87b28f4b1fdc3d3473390161cca3cdc80b0f491dfe3cd877e8eef1e6c3bb475f8f361d7a3a8c79b0ea11d263cd87488f5f1f4c3d7474f8fa61d3a3a3c7d30e8d1f2640091908f8f20043ff47b5902620423b9c8130ee51e7e40987da8f331e643cf47ab8f321f1a3cec7990f691dbe3cc87aa8eab1f243b747258f921d52008c81900211c8e40c879c8e13205c384467d901219f22f7c7f50bdd018e39280628e3b1c8c031471b8e3a018a385c71b00c5004638580108f2f1e5c3cd88350df50bee36c82fa86071b6418142fd8db20bf2180c6d906011b7636a86dc8dcb1b5437246e38daa1b8a37dc6d70df515a62ab85688ad7155c2b5456d8aae15b23dcc55f1edd1e3e02791268f1b15743e7476588923a7a3b1c6190ec51d6e28b84de8e1b19048ce46df80a2445a323c0d901451696027916e8b3307b47a84597807a43d22cac1f31eb1164e01e90fa8b1304d487541cd80a207320e7c051039d074602881d083ab01440ea43b180a60ec20e9c05103a506d601f81b4814f00ec05341a58ac206921bfc55f06fd040601e81008aff15742cc4111809e044208ac04f0229044e0278112816f013405b40a580760292054c03b0151043e027810e8af3156c2bc457d8ab615f22bdc55d0b2d12b62ae8594872715742c941b3807e06ca0ddc03f037506de01f81b6837300fc0dc42e580820e4a137c6d5214109b62ad857a84d3156c2bf420b8c2a47b2100c05122ad02265ad80890be20804105859b04d2145c5ac8a73022610c421583b1004e00b405b81d501a209b43c78ee1201205ac797426d9faa3c8c0b58ed684170804136820b16b217c4599824709b62cfc28184a90a2e4202105c0790416176c805426d8be2239a123c511086209bc215420b80f21692100c5ff0be22d4459986a30ab21b5453988e102262d741a58721105220ac40d82010b36082c0de824716b21a1c2cf86dd169218740d88b251402020c84d878f07c6400a123cb510b06077c2cd8b3314e61b545ae8721105e204c3dc85070d46238c46f86b70da612943c684871fc6400c8049001020e0f142138a42841720c440087e90eca17c4351862d0ab216241ca842f0156091a100cb5114e61b545ae8721106220043f4882910562034351862d0ab2238c46f858523ae06fc1008b590d0e1af4256847f095209b2100c6d516a215645398b5d069617c4351862d0e4220c440087e923a602ac8eb81c1037e16141cc876511c6237c35b82011fc63b8412181070212082c008870d0f120b92100c8df11c62d443518a730c5a1b545ae8721106220043f485590b0a0e5c1a591d7037e1adc47585f123a61fcc414882b10361f5c2ff82330bde080403c8ae7019e3d742eb8b250ae2138c50086e3048b088410e8d9084031b544708083016e17340468b490d1a159c36e838109c20f942078b2481132d4459986a314e618b42ac8b5b02260224100863f16ba0d2c2839161106220cc40087d30fd21d3c3ad859b0da609142c484cf0c8e402421290008c8f2cfc53982390c8d09160898b511666080431f875b14e62d741a59161106220043b286b70c5a238c46f83bb0b061b7c7f18ee1048a07ac083881c8dbf044c5a88b33040218fc3ad858307761adc47188df03d21b7c03c81d315563eda36fc11316a22ccc100863f0eb607a42c1839514e62d741a59161106220043b285f70c5a23840418b23015602fc2168b510b060eec2cd86d314e62d741a59161105220ac40d86b71666238c46f86df164e3b5c77590e322b244547648b490246159472d84691e052c9e0838167222a065c79d46df8a821b7a591cb5d14e60d2c123c24715670814500475b94e62d741a59161106220043f485070d6e1a8c316855911c6237c2c291d7072e) (ReplayFast.packedGroup 6 0x2d7459288c1105a1d0427986eb1402139455ec3171567062c8464a9b8226190c59f855916a243745ae88c1105a46145218b2509c6183c47286e30d1e0c5c5648a9b14020c8458b834d22152a6e1098f2d1401290e59f855916a22304416918509e2290c2ff861d16921a34539c4e70db9290e2ac8b51118220cc38a882d216e2ccc40884e70ab234ac788906f0bfa11fc109853514022c5c0b487f291d7239c37448e589c620ae30786dc8fcf166c2cf8b4904f3187413c47bb8d62435a044c08915ce156627f85050a062d7435c8b328113434404443e18c3644821eecb5916a22d242e9859f211102261ee8089086a29cc5a88b3f0ab2169c35c8b5d0696200482f883306aa1c548cb8b5b07c20cbc22f87098c3e1ba235cc63f230d169e59f8b591666136c25490808ab3108428985588aef187c27e86e687c3037c07083e08ab32cfc5ac81131666136c2548e451e1a059c7b2855381be065a288c48b09b50f76868808914e62d441ee842516ba0d2c82f83550a222d6c19786e90c3e117c06f80e106e914462128a7316ba0d2c40088330e2a2cfc21a919687bb02242888b5b0fce13cc89286eb0c3e117c06f80e107b914460448b3f086a29cc5a8851716ba0d2c40083e390661c548cb43e186ea0f764758372873313b426f40af8a221bfa044c089015e042635885150211090e70781691bf908ce0fe85d6837f1a1425180f30f1d02be5ae80af0a0a2b9a0c0c0ef021d02be5398b5d06961b5c0448b51100220c4057818121be1c7c0df8b2716b506fe5ac8a7316ba0d2c400882d230a20bc3da883115c61a1c0df83990b3e2d2412185ff0465090e5398b5d069642a42848243167d0e665398b5d06962004418911b0c5a1c247648fd50926160c83841bf96ba1a74539834b0c5a237c80f907d0b0e161483086bd037e0d840948f6d019614bc2d34181815e2d645398b5d06962d44400882d230a20c436b81810bfe0f845ad8687046743dc0d8c32b140106060c0912516b506060578b59011229cc5ae834b16a220044188ae30d0e06041198b4903622cfc0e08b2504f30e4485441b196a202bc5ac8a7316ba0d2c400883115c602240c0823303622d22123c71d0eaa09e20d8ca7316ba0d2c5a88801105a461447288e10af21424871905f03622af404142338d3a18b42cf8a9b0b0e08cc805418196b21a1c1a58b51100220cc3a7882f0f6a20c4571869d0c5a166c2e985db0b0e161435e81f9072a12940c08b3f04d2090e1c88b250383183c271916483030d2c284849d2012154c0818239030a0602057cfb9011102b628484de81171824372408996a229cc31681130112091c0578b5b01161f9c5ac871f015a186c5a486890b3e3c0a056c089048e02bc5ad808b0fce1c7c5ac90df1666044c5a88a730c5a3b2c7eb901f1e0606fc33786b90aee1eea045c089048e02bc5ad90df16a229cc5ae86d7069620044188b2714e62d741a58801105e27bc418911b04ce2ccc35181130c5a156446f88e3073244940e081bf0be217fc30d861f16922c94500820521362acc121808b07ba02b4217882b072a166c2d086d31486129424342479666239427f85070a062d7459f863f0862034c12340af811202bc38f8b590d0e044c5a88a730c5a0f8c7818ecb0be2280428b870506b20d3c8208f2d86422c5a765cb5116b2167c5a4871f21be3cb4765871f16b22ccc2888b3f09b612a48368e1b21513b2e5ac83950b063edc35d851109b63b2a796d0df16a23f542c190a91c3641c2781cb591666422478a8f0308fe420c28884da9e072d4459986a30b0a2b8c2888815167e3b7e25486bc8aef2ccc0898f15020e41f42bb847f0a36136c8414d3384120c0a2bbcb3f11ca237c2d3863f017215da1f1c68721be2d4459986a3022629cc316855916ba0d2c4008831105e0e6488d8ae30f6a20742cf8583169234cc70d90a90c3a17fc5008b2522ca426c1f183e520c934ce5398b5d069641247828ab306c238fc0b38f5e903b1a8c2c286bd08fe3c5238fc1fd0bb51c265398b5d0696417c7898ab306c239240b38f6a815f2ccc05784ff0a0e2d74212c6a9021102be1cb80af0bfe022486f8b5116661a8c0898a7316ba0d2c4008831105e20b488d8ae313de4614212859b0da612941cc8583090619bc36e84cf09ce2cfa212ca7316ba0d2c2f886a30c5a16141ca8ab3085d02be05783978d522f62084c63f0dfd02be35b808921be099c5a88b330d46044c539862d16ba0d2c4008831105e446c4f781090b361b4c25283970732160c0e081bf0906121c23081070e12386c2cd8b5d06962004418911b166618b446f88e30d9a19fc21285fd2152080c5a482430b4202bc0568a428e1329cc5ae834b11be238c835901720920f141b08ab31ebe445405e8e3e87330d2c1338fcb103a3b5c1b081671e450e5e5398b5d0696237c471901d20be41ec78981eb06c20f140838ab31ed6445405e8e48821329cc5ae834b16a220044188ae301122ccc351862d0ab2239447085870b0a07040df8395072e0e6469981090e12020c0fe8d35012a20aa384cb5d0ab2034c41541099666044c53988df11c610a438f8f1520fa392c0838109018202bc384471f905a1adc599811314e6239446f88e311c207f404180b91dbe142c59f871f015e290c7758f0d0956445276fc8e111ca)) (q (ReplayFast.packedGroup 6 0x287a8ffc29123fe442a926c3090d09492e0e186f8a4931dac3c282e6a48f1b7489f86f6a48b131c91951918e061c143409190a4871acc34245598c761562913c68f0c22489a920c60f176d48fe3548702a47b0234017513b8c8244ea91dc6110db948e61a7832d0e0a17e488552378ae6175a558c62f156148d6355922ea43b0d3490e52338d5a48ba351c68f0d4548c6354922f85da1b3a915c12b021d287e3088a1ea453454472e5227864e1b92912c3291609487e19d8b9ca43b084c80046e186521a3c3705215840e0c84896520f8f6a1b028f6c28f0df1478e1be8472a3af070c7e551d38d0e23928e6c28f05f9470e0988112a37307c40e951a780f201f40cb519d8be217d484c51918bf20c528bfd17f06520c94526517f96060cac4f651758272065c03c82f68ceb050c0a083110ce945be03d82e4a2cf0e242365163821e456e03b845ea2b30a441605157825a043a89dc3510e0d44e632185fca26f2f0429a512b88ea04ec1e984da90170d0c405424189e2050c1204f5d85221a12796c1c90a692cce41691850db911e6304868d0db903b604880a2811302240768abd16ba2ccc0768f2d01da11e427583991eba4212599c507037e2cca893c8250e8e05822acc3af085511e60768f2d011203b459f8559037e2ccc55e8b5d09be138423c8b590d2a34be3439117159312a484e41bf8d6606fa23cc0ed167e156426f84e1011234bc55e8b5d0dae157435581bf16661a7c34284f1050e2b2459291170b4a23940c585351e26208423c8806a00b445c29a5001865a442a58bc5b904f106fe2ae83af037e126a55ec6af0c721bfa3eac34d200903b628584ff167e144c28b8b3316ba1a7c0768b5909522c5c5ad857709e62c943758a010b4a139455e8f110e7e1d2484887d520021bda58bc513166612a434384e7224d03b628b8b5d0a262ccc34f84ff01121574355868501da2d6c27986eb14020c5c1848b170686081c17f90b90ded03b659f84e701121574355868515922cfc89384a50d961b3c2cd85b901da2d22564c0890d561a3c3468ac9169216e417686cca24f145c5ae851316661a7c27f9117213944768b38484a22f1f343e5918521221b742ef86f2a203187489d50fb89e611b287ac4a50d7943ae26786caa0ef44fc87b40ed8d1a182483b82ed05ea208c8f38567070211cc0768100833f067c0d950e78c4217f2872c4f111c609e41c883db09b604dc23a4ecba1ee1c6417e44fb89f63b2a86dc2e508d9431e08784a0a09307cc0e64fd1a21a0ac40804089a1a20222351c3290dc9022659f85590d46022403f807b032e3f425a8c3850f32018a473c61b0dcd1a8e5a8851316661a8c8248b5b09fe145c5ae862b11cd412628584ff16a22cfc8638b590d2e1a1c2898b330952145c5ae88c1105e20b43da91850d7a2394824480d8f9e2032863cb3f09fe02245a884d30a2e2d74460882d230a431c59288e50d1e1a345648b490b960bb436950c7871a13c423650bb9eca3d7c23f8ebc9033172c40c50ad84260992853c2d7057d426e04980b691d746144074089a1a2022235cc0ef0b4f04bc0874089a136022459f8559214e2d644758b5d0d722ccc2d384a9027a4202853cb3f0ab2426c0448b51084a2d74460882d230a41dc796509b8a16426a850c1ff0bad426e27f808916a22cfc28b8b5d0c561a74460882d230a23ac83b8b5b11cf13cc47386ea91d72d44460882d230a20bc3da869d0c560b5c5ac908d169223ac34388e520921afa846c6890b3e1afa83bc2ed159209bc500421184c2098c10881d0a0d704d4080500584260c527d8d10d0201022686880889d933db47b286bb1e751d5638e875504ed1f9e76490888b5313dc2aa408981122cfc2ac85a916661f9c7d88b590952420409d8fd183163daa7d8c55900fa2d442128b5d118220b48c284d50da6175c5938fd116b520760f581dd10111f9e5a885a916661a8c59f8559011201dc03e900516b2176c254851716ba18ac4608831105e20b457187b5230a1f9c5ad8b270b4a20723f3cb3f0d0e3ec435e87e708bd41263f38b24a00b2cfc044807d0a2e2d748028b5b09e61b9c30d85d7202f135436950058ab22d44460882d230a3f42800c1690a693f4603e84d522621b4c34085d711c62c94271860f11ca1b8c3478317159203fc16048e389e2237e1c8846c8b532cfc2ac8089022e01f45a888df11c611dc7b78b590bb6144c80e90891d9207ac2d4813b026e04c47b58ea31e2606340738fc3821a1cdc3854fb18d2e1a1c4728b2509e21f9c84386bd0a5241f2475cb5b0c3623aa7b7c6ad09961b3a044d0d101113d762748b249eb3111c30e84f722fd20765ac8b511692174c344859f10393d4630e917e9d97187c3734a4381de05121eec6a90dfd09ee26786d2836309f413d8082811302245a88b3f0ab2290c0d88b590b4e0f747658b5d118220b48c28b2716b61a1c4728f03164906c65218b3f0ab22d442128b5d118206c4796c5d516b506c64169185167e3c0c59284e30c1e06c43714f0389e2137a765c641230d2b9e1a88a9b8c821c12521cb3f0112190c289811316662a6c5ac84db09522b9c28b8b5d14862d6c593c61b2249290e59f855916a2230441691850d0e290c4728b2495cf2d645a88b490ba6167c8414a9b8a262cfc2ac808916a22a6c5ad85170aee) (q (ReplayFast.packedGroup 6 0xf34040807f00f60e9a995c11100564b1c2c883b0874f012470a804b1c7e316c1d381d10052068c41fd33302210e9e72280491c2a012c71f804f18b6163c2c8932b1c964b1c35d8111107e0e9c041533389321a12998c04b075e38fa878c07f00fa43c2997c1f103a14cb6074812b02214cae2c785910d95390e0258e3f0a5e149472184191c914ca6095812f1bca0a8c7125327833606ca992cd93059e359a991c297042e0c52824c57f20920e4a990c26903f242a298fc4f1263d3b167c58f71059e3b1298fc019052209041c48475263b04dc2c949d38d12274a971c6a925c54c6e06f80e106e13e366da8f8d043e3fa298cc61908b24c5e06b8412a62b034484d53138cba195c2fe520fa41e20ba988c34f22f54c3e33483690da54c3686a80830ba21b4a985c6a122954c262248558a60f1acc8ff53058c6216ec3305303865e1c42980c59f13b5490e2ae9242a5ff11cc2038470a5fb18cc97152fb86621ba297cd0770de519ae8d486698cd617c433452f78c2e4492475c6dd11d61af297ac10b1d754bce0978112a5e30d3c977c63f0e094bb641187c70c954bae03b810ea5d30d3c91f52e7875e1acc24d52e58b5a1af287fc55d21fd4b8e1a787008ed3448c41a914a8e4f1c9c3b452e1a29617a417d47fd8d7e1ed43fe51218c2e448296fc633230d4b663d787dea5af0f541725287894a1b3a880c3330dd5430e3138605214f10ec3254fd3840e0bea5e0c61f24a527561c8820a9397189c34a85ad0fd6452a1f1c3e3139648b419589d4951f434453f49d5a1a22752530c3492185276e418882f23ce1ed42b486bf034e429a4e5c9cb25ae276a52fc681057d276e4e583e30c061b8c87b84e109d21a1c34789db151e297c26f8a8109fe0d0c8594a5f8ab60e4413c861d11c609a423a84df056e44049658aa4890b121441849cb87c6180c4e583170dc643dc27084e90d1e0cb44ed49cb87c6272c27084e914be2984547d0d1151d29861c8861d0286105420680db0145297e8688aa094b71d3c0be49db94be298452d91010731272e1f186030dc61b74370832b0d0e276c4e54a918ae611ca4edc29113b627544eb84cf05da0afc369857309d611b21f1c60307c6139c37186dd06561a1c4ed4a5da50e20ba4e9c5ad0acd120e3e9880e87c7120c472866d0c06138c371868f0d1a10ec31389d10656273c4e98a570a0a0f8c92e49d38656275c148832b0ab61a1435689d30a020f8c37948038ebe200a4e8c4e706461b8a242c7c70c99120e30192db0906180c273832b0dba1a344e888e313ad120e24184c1094a180c3138a5d15222f0453992db0cde19b43468323094a29f45408501162e09e43798a830b3620c44178ae313de202424282cf14cd29ce3018a72978329ec19e8a6895271a3c18e90f69523180c27188e50dc619b496c8627178129762418337098212943018a91152629741488fd309c62394371868d062e442c19585f50bf6275c17692cb058211a48544fd39fa64b6e27386e29fa70cac4e84a5d8c4e297452d869f0a022f069728bc10de52a4e25286030c4e139c36e866d09e24b5437988330e2a4272548c6030d1e29ca241c4e7094a130497192d50c4e45e4419871525ca20bc4f792db0a36180c37186dd0a620c5c337866d0d1a1a3c21a8483152211a4549861d08192a4e19589d695230c5c23a839125c22982241c4a5151a120c52d82911522156c26984d525be4a749658469152615f4843858321c63f4a972c43b09c614c2971d2db09821294301862709c2119c37186dd062e19b4346868f229620cc38a832b09e24b7c21d85310a02274a970c291211d4b7e5488a5b0ab60a4434292dd8d8e0b0296dc60309ce4b5c37152d98a020c8c53e52d786460cac4e752d589fe137a969c39108e94b4627090be8fd7122432547178e2e2fda3bfc7eb0efe0b52967c5d100ca020a966c45f01aa10ca905c0df24154b2e3618684a59304bc3638111258f03c434240cf811a033c05152c5828a487405b529182624a42961c0e701f14b0609781f105ed4afe2b783fd05c94af62c5849107614aee1ec845f0ca7196432985fca5370f5430c929aa57318542ec473d8ede1cf295bc6390e0d4ad62979080a56701f426d52b181c2117a957c07709b54ab6201845ea55717c420952a989023c32953c13b09b52f6e2ce8bdaa54b192484452a38d92176a950c0ef0f1d424e3019092a53f0eec8f0529d89b61aac342529b8ade0b9294cc0f30d094a5e15b8100a52b07b40e652938ae61772948c49302211cb6393872c900b021c0584679a122432c40246738ce619e4947d14b251b42e417d528b83ea06da849d0930db9468602091a0801f467c031873b0ede0434007839aa5130f0c29780cb23794a1e3da86bea50b19dc17d52838786346a940cd0d199a160c69251518d3a45848a887f69c370f2470d527f8f6a20ba93ed17924f72f0429b5279865649de30886e2a4eb44fc371527381ae02a2938c12d022549be06780a8a4d7467c935526d8d2a1bda935c7c3096d49a630786e2a4cf0a2416952658d2a491a931c63b0d660ebc1c9526187b6177292fc1a90d2215a292ec3490fc5496e1a586f6a4af0d2c92b5259863a1ffa92bc62f22f146761a7832f233a1ba292ac0dd032d494e19986e8a4a306a4153524f8c12184451d4a1f8c1e) (ReplayFast.packedGroup 6 0x4232258c13109611cee0fc873aa7a707e49e952bf87b24afa9c0c13b27014fa607e8472a52707e4949532787aa4c9a9c7c1f3271d274e30089d2a57b0f6c95e4805817620129f3c1f50369207634e881c943f180c50f524f8c06493a9f2c50b2251202634e88088fef1a743fb47e98db21fa23edc03d0fb500160228004a56f1abc95b4599807e16623b4c33d0ed244ba9f1c207067a0bea711c16702d6388a599cb3326154f1614a93c4a7c341dc98553df8d52463a9eed0cb05f542661a79098a7b7145496f53d98bbe178c94751ad83f646b225ac63d0af512c624a811080c312c403084b4a723036c054473b87aa4e4202bc6432135003e02b84b28003003c3d280010e7604329ebd0a90369002e00580b0a7ab190c21753d38ae606da1c2c1290d7612ea003c00707094f4606c93a2a79f034c84d53cd8bf210ca9e5c0db080602a29e4c0970bf94f1e06f845ea72f036c9cb53c5852600ba94ac02d0369066e0cd9294a78718d49e0c6190bf94efe0a0802ea38304b48e04779851e0b543bc82faa77b1ac474b52af8c321d94125c24b01a60252131c07b255d096e13185f904b54eee30d86ee8ea31d4453053b985220cb484747518ea220d486953b78b761b4a9d6c50727594ed68a7837d0d0a0a5c01753b39046479c2b653b1825a06029d7c51509bd4eb692e8a610e9e20ca9d5c27f23494ea634082c0a74f009c0158144a74b035c9d1c08f01454e8634392f8a73f467c3e184b8a1831874860539d80720ef48cf539b879a020a9ccc63d0bf94cd699a8716a72f0ffc0525395879a04ec2458541253a0ec239ec10d0e7a0e7a9c9c29d01f14e462b985d8a71f163c0e8538d879e0ec29c5c40701494e2606b80a28a331ac428c9366a70f07fc04153858b8a1854331538383f243ba9c0c3d70a96136a94fc04b253d4dfe00a801d01054df6009801b01050abe1578684a6f71ab435583b0a6f3012c1bc8b50a6ef07fc2ec53758572165a9b9c0910bf94dc624791c28f8b12ec3e282e6a64f15cc17241ed83da4c9a9b7c07d02254db627c86eaa6d700ec06b8082a6d30ed41bc839b070a1c8c3d153678c7e1c1a125c24b04aa17f29b2c21f01414d8e01683ab039d08be03e807f0b1e176a112c2250bc608ba949c3d525254d8629e81968e4b0124171c71d0f120b8a0e2c72503894d7e0ff81f70af14d7626084728f4b1e948cf800307354d6e01c83bf233d4d6623f8c88a39715a43e9c7d30fc934b669285251a593316049914e987b340c61e8ce7198a31f40f58033018604948e55357a69a32b467282a518c54d5605e8c549f5f192464e4cbb8ab6157457bcaf315ee168c57a4cb399663ebc65d535399ca053461c5351a33e1aec3c382e6a517156c2b0928aa69f033405f8c5497b7156c2ae8be117b62f5a99ed33d15f94d369a68c65053e31829a6c2a1054632ba659c1e503be32a20d5c039006e32ca0ccc19903554d2e06180cb1881337e66f8c3b028e319266fc14919bd4d2600d806701490aee15d8c86a68f346c2978d2499bf05346174cbf997e337c0ed8cd0997f07a40ef8cbea2230f34888534598d614bc63453438cbe428262ecc6708fe31729a0c64919b9272e30089caa67f1d1c3ca533d8b3a2c0299dcaf50b3e2bea99cc59300d216d202ac12b00a9321e2ad8561190d4cde99a8bed0b5a2fda99ac59f0b462fba64cc56519314cce025804718fd4cc60118100a65719fc2508419093d4ca669a92c99a4e1aec67952c187b61762956d2ad0a5e14b469052ad9a3214ac68b52918ab615840fc81b6a22315742af848b0761443e6938d1f0a5e329a878c3fb1c870f441724799859a31ca2dac03d0b690e1e0318799070d38fe1e880db07fe117a709c3ff08d9379641690b705f931b66f28c45028e31b26f2c14b029e30ba691cd23194231140a3931d18d9348e6918c3302964c746174d23829e055498e8c5e9a23036c9564c8783ee06da45fcc93191a0a8c62f483f9a22348c23f8c868f6734a40a5814f18de31242dac0eb011e453a2c8c55b0aba01fc03e85d68933189c34a914a800b011c0028dfc874f444425940598be217d413040578f4a1f0a002cc5b0096012471f8e15074e163c2c880050d961b3424992c8800b316c0248e15009638fc1d38591258e00149488e44800b12642b18005009238549608e2518b6012c71f83a70b224b1c2c78e4b0b02016402b86bb0b6a1ecc3e1883f1c86044224cc005009238549608e2518b6012c71f83a70b224b1c2c78e4b221e384c24c8e450d7622fc99482a30202379224cc0491c2a316c0258e3f074e16449639290874f012470a804b1c7e316c1d381d10052068c99990f102210e9e0248e1521c6384c0258e3f010201f41d38e4509260ec40158110874f012470a81f11c4a07cc725807d000a129435d86d3117e0a8c6f2805581d20402002c04b1c7e316c0028499258e043c0248e1518b6012c71f80052666068c03e933103a100160248e15009638fc00283a7025e04c48788e251c8a163c35d8e4a800b0a740028055074e03fc7218de50f7e1cc407c43a7874e012470a804b1c7e316c9954e4380aa016409681311c1e391472184ba907f012c71f805500b211dc24984b71c890e9e1d3804b1c7e0f341e48472874f01fc0258e3f18b603a41d38e25056220fa1d3c04b1c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x272c4e98807019a0b7c16e843f06f62d4284fc4a9213d53a60c5843b09ca14daa73c9d325ca0e04252846ca9cb53940ac81511af153967a4814d1b814b9634492e4a9c71a2434d820729520c7c04f87690f261e442f3911924321ed41fb90b50aca1af2a70c2a929bf13cc37554dd87a611d2a6dc28f06061fa410389dca39b03fc041517d870211d24f6c31f063627b2154c31705520cf42829145105a42dc8e64bbb895214c24bec50522890aa615483170d3617ac8688317146a223e9f19123106a451427f82070ed21e543a387932432446431385e712fa25e4147833d27b24a3ca538f0309c22eec447809f216a058c0b083f507ee078409080c9077a1d524f2c63704bd17ae34d868729890aa6154868b27ca2792154c3170d360cf414785eb0f6a1dcc9f284f313ca0b6c15486c101ea45f24f2c33309e60cf434d8577224a239c30b94a7040e27b44f489eb13ca536621d89caa33318d48cc54d78c2e47ba447c207111e52a2a62c28f067a4f6487b94c5298d535603c807705ed223e447822aa9a70d541b654d188aa19a22bdc6310af5533e13f8354a99b0c6c4f854cb9cca054474454c98d66127a3fbc5a30fed499e16d9266a98f4f649fb54c5903617a4865912ea98708141358228a9830a3c18154bf8c6a4aba078c0f1022952f6a5c82faa9770c8490a94b98e321b92a3ec63128f94f8631393e0a96f1dcc15354b58c32010401d944ca967180c36e54b183f6440aa57c07705090ea61d4837ea95b04e40cb54ab808200ec20a545f868e517aa3fd47f093152a618f93e2a94f0cf414784df09fe526437b54a5840e1da2a51c1c30f224754168402980520512a50c513037d46662249198a93f1fa48e88e5ca8f3206c1919478a93b0c9c9fb547d8c2a51f2599c6271665526e28b8ae6a5f70cc488585f525f5526685c83028b0f070c2c354978b461612a4ac6952329524e13f8762a92315742e98d34a3f71804135925f23f6460aa47c1a924be480690082aaa91b0d2c8a5519384fe464aa45d33f02c54a3e1a0862f04124a3aa44d3c9028937961a18de52295521e135864ca90b09ac24247a78f4e1102a41c6070c0a286a376c6170dd9520686587d6a8ff20b485b8fd2a8fb16dc331547b8c2a42a254cc507153151e684890cb25c120262cf8808a8ef167c92f4de98642081c3088de897db16b45f654758c224fd2a39c33f27e951c60f78284a8df156c2cc82bea8db027c6d2546ba72250a433354698d621a126cbc2071b2d0ace1598684a8cf00fc01e82c4a6cf145c9b35465875e1acc31d90489c2f3c9c76d81671c2d518e2db9262a8c3070c8af45e58dae1792a2fc62f229519f6224944928a117ae3c885ea8bcb179433e8807224617ae41792e08bcb17ac2f2545d9c5a05bc7a151818c6e4602050c08701760282957d2af0ec519063209180a8734f24a1c4e459eca39140b38f0ca8b73da475081471ba5461e28a9186a8b34104716945782ea3bcaa2ac30b0bf9514e2db8664a8a318642248412a89f38cc77d81671e9151362248410a897010401f826894d7115430c8a6aa14b185433290a50af12f0e2cf8bc28eef1ddc4135449819e10ba053d373014d511e04f8db3060e3702a22c61d0821510e32184308e531e2439454419482167452443938d560e4aa1fc6810da150f602880530afd161e31285a30d2e161a24dc6b1093550ee30e826ca41300ac0169208a8734a640a254378c8610aa76ec07f00fa1772256c6390d5e12b23c6c6b30f1938667958e1902ce3b72115c09f0c2608aa745ce8b1b66051c79f4ead9c063ab40ba8f409e6f054c0aa8f3e9dd3388c7788def82de37ba711c16b02ce38aa6f6cded1e6e3aac0ba8e009bdb388c774816f1bd950d6a1881532867393473581751bb550c66bf8d3902ea3572406c1c3101950be6128c0f981e167c60d4c1f8b5a307aa16c4090bf91cb63968804a8574dcc052542981b202a2a13c6290c99509635584ac9d2338a479f81671ddd1e76031879d088138467488e110296053c6a843ad80a60eb4017542381b64e8aa10c59d18451f3e3e787f8a83f190c12e541d8b463032884c08f08251e3e884878f0945506e99085db2151203634b86250b46161c40686bea83309a499081b2a82f023c05354158fde1fe2a09c209051e1df60e182d1047e446c3be421da3ce1f1c2b4821d0c9950462cd864ca81f084c885540da5e6044c09582c0a817182434685689b2f365c87b5409a16e0c0aa03c6350a1610c2a02c5ad14bb297424c44858c4e180424c85ad09091c063548700a807167c72e53dd903617a49ee51eba3d64832a00d0f7227e49723fec7fd0c994ffe2d693fea39718042ce91cb27e54ffe1a393ef24fe12629fec327040a09ac13793fba3064fe63af8826a7ef41dc8a551d988b647629faca930e3249629f9c59d1cb94fc6145831b05f93f4e14583191fa54fbe16d869b0d7d1f1609487c4a59f173c967529d8aba4a72000c04700012cce3018b32a7c3180c9f05395a2224e529bcc3b526f11e9602587a4a513049c9444ab389ca2aca3b4c6a10ed14e8634a93a08ea3141c3a84a618a0e2982339c0e9245517962f28672a7c70a3c9f1530b8c4e4c2a1c2c3c70709470602791c0a6cb03149b2520b8266482a9f6c11f25854a8e0ff92a2a7d7141492e508d8d2e) (ReplayFast.packedGroup 6 0x1ed440482c9211951de317948ca8df18d4215545186821212a24cb9b00222d6aa03c01116514b960758144a50b0c7c502527f8d2a525493f92e4a4af141492b512d840e44b28cdc33f05fd3f9e276840c9f7b0c84a624e299fce38a411c8fbca2f345e437b85e92509458e2ec8668a04340847c5467786464fdc33b8ecaa1930cf45a04f2d8c4e45e240fc10b103d118e2ce846298270eac8244b978d4253125cac63727812e4e32d85fc8b0b2b8c2c24b918c3246025c6c0d1016d2e0e2d1859d18252dde26786ce96d701fc03e85d70da52c56848925a941f171433448198c661aa440c49d5a92a10ec86448118c7e10aa3e5c09314851d2e31385070d3e1bca29cc42b09370f341d843a3a1a22e0c0c5919b172a139c3e58b9110222dac21d89d5103620943a587150a6e14e427f85030a0a12945bb8b9709361ac428c863f0746127c19b810301de05ec0559163086127568688b8323362e543e58b910c06139c371832b141d20468688b8323362e543e58b9109ce062c2788f03280e13fc4168833230a1c5423c8535171a129447147cba3362e5440884f116d6183c8688b8309ce062c31a89d516ee144c7968b970a0a1f2c29a8537094a10d42188093028a03bc24f86930d5a2e4c58a86870692491a796c9d527b62dda4eac81109e22dac8688b8323362e54273818b0a0627545cb851727be2e4c8e984a91e5927568688b830a06466c5ca881109e22dac273818b0f961a7c29a84a9172643445c1919b172a062c273881109e22dac3e58535094a183c4ea8b8d0d1a283c58a832b28012046a378b6b1e06186485f9451089218d44089448a8df51bc3ad8b96a8df43445c1919b172a139c0c585050f9614d429b84a5086a11c423690bf0c6a386c217945f81d6514e04981448f9743445c1919b172a141427387cd230a20ac33687caa3374bdc8cd544d8d5a1b42a03d0d1170642fc26f8b770a2e2a0c5cb519b972213cc8688b83031615dc5b584e508763da483c9177278d44ce20f85fc903318542e293852336206433091330d994e1e1ec938695ab39240b38f129507140434f919493ab2c542e289d50c2a1b4c5b591ef05da183c5418ad5068e1a3c92347cb8f96445c84886870d1a1bcc5c98b8d0c4618bc9c2827f15054fbe2749084a76b1ab4260919aa7330f64850533f8982127a383c6a90e0d06660ec8198a58f044c08786ad258d4c7e0998592a6034c049d14d759aea055473053099e06156c7ac910711c54c0603b8100a5cf489c19381a9296e2082951c2132271477ea0591df08f1497e3069476a40b156ca4852038d0651ba79bc1471e6d439622794068043008498f4f599eb243928e8c61528a5451630c944ca14f183492f4fa587b64a8a7b3c61724a5276e34489da9c63014c9da4725806e1c926e8c0790bb92bd6306925f0352480a241c60d0b3e497c241908c955b167c6084a9da97212ba54acdd11ece39ac0aa8d7e948f0b748e8858694570a3ca5182dc93bb1434894497d8c2252ea447c31914a9201e0858f008feb1abc5ec478d83ea0dd238dc50d15cd1b662d1859f15e9186e30d944a8c1713d49d7426d8b6e09b22f5c4af267e2aca2f3c509217e4b9c2a285588ad3062c7a644af851e0cec17e44638c4a192a230c61b24a50dee7a381671c610c0e09882dfa58e043a16ec28f24090b5610482fa8553477c36e420f86fa0b92106c635085d00462f5888f29c20cf434d8011041a12648a5914528be53b47d284ff0a02277455c8aad153a179c9848a94841b0cf42f594e1002220b485b94da8023223c4be85eb29c25264103886f0bc6080c00883df06061a24147869b067a20bc8ea82d5105a42dc44782a906f652a417e8637299a4f042ae86832602291a008c6d9051e20bc18185570d361a24403833d23aa0b544198715105a1d0485b87b51062479c2f5888f29c25364a5494990bc6083c106820710de288430584e500221afc35e85690ace0b7c16e84a5095e1fd41c084730ea603d438d819101360572008c86f0d121a6c2cd859f0b6216bc523926314561404254846308c214c43608011087a0b7c38d460b8d121a6c16d93ef05a21b04846859b037a12a4523878d14550c0e181860b29c220b485b85eb0d3620c43e394a90c4e429c27894a70bc6081c3258a3f086a3d42853d4e10bd620b485b94a90c4e223c41887c72932178c10390a686070c0c305d4ef29310c0e41690b70bd6538419e828f2952168c30583030406081c9cc8a3e8c1753842f5882d216e52a42d1859b10661c544479499040e288452384e50876498c3058a2aa9330a3c19e9498a95352a452650a7a14e28829ccc55b0c3a4e6452354ef8bd653841018207147e156c30a91388e4f1c9c13a54d98bd6223ca70833d29b224f41bd54ed8bd6223ca70833d0d3612648a5914528be2ae47d285010b6e498c54e54538c62514a87ac2790722166c87a846c85ab012402382d4a39b11b4238838d239953ae2388475099a0b92447c88f0bd70c8c2f554e3870215b2447d4e1111e434451a540585ca11d2447d4e10d36434418f888e97771a2414782db03523f4c18c94b70f21272e34593ee8c1714045dd45e78c16139410394a9063e027ca7187690f26448c2f39119106a0fd4291914486f70cf424c883123ce20bc34d828f0db2155c3448485280a)) (q (ReplayFast.packedGroup 6 0x2e1c3f48a4b178a2d6455b921d160253b461283290e312e1e5258bc505fe2e643b784e729da30925accc2716b218bc3a8851317c1292e17f8b990ede2e1c3f48a4b069e0d346138ab716b218bc86988330e9e062c2898a6117c1292e5258c07013e3012603c3df282d30163f48dd4970f292c1ef82ff17321dbc5c38c050fd2505c272809f0316301c612832b1b6a1bb41968b00980f0bfc5cc87e9065e46746da8c27064a0d2c580940f156d30165c3851718092e1e1ef94171496027c3b784e5170e13746e04b8794960f7c3f4941722a91fa617f8b990ede14142818c2729722f8217fc7e909e642fc17f47e98fd2309c3b7880b18490bfe17f882d216e1fa461390a314950bfe3f48c270ede2f842808c0705fd207e147881e953743640be47e98fd22adc28b8a9b0fd20d4455b47e982121fa43c891d517c22f643578b591832070c5c347e98fd22d6238ccc2705fe44fc38c4d9586664db25f8c32f26d91dbe5f880608017018c8f0876f0e5e002c1ce477f8efe457a337c62d0cdd361e19082070682359e31788ba980f0cf45ac4bf189d62fc2602cbff184d2fc628585d5184a2ee46138bf11e064fbc5e24bff86922d625fcc32321652fc628390bf17c12ee6286918c8e331c643714b87867647b2576c1471b6128ce9388372906b18fc21947198c22292a17fc7e316b101860308b8729760bfa2f2c061170e432417fc719180a01845c38d87180e179438483171e0613fca70882d216e359c17f45e58bca2ffc38c8c05106a3d9c576483580c22e1c519831f040e1c6460285e517fe185c5dc8d87180e3f4c3c99123243220d485a9161034e06a45fc8bf10b6e15e22f2ca331b0e301c3138061170e081c18f85e49b0f1c646028bd18a2e1752552c3cb076125de34f85070df51c660308b870646177c519861117a22a94a51833f22461c644138bf10dc6138427493af12ed2f46a4d85de96831a7437d45e190361b8a1fcc20923350fce1fc85e107e51fb62ae855b0bb117963b48b408bbf177c3088a328bbf01845c38323180e01845c390c917a22ffc6038061170e361c2f4862b0bbe2fe45a0828f0d4244bc2f291230d1a209c41a8bf1217a518c3f64d87980e01845c388bb00c22e1c6b3c207146522ee45d8d670ce24a326b3d14b0cda22ea5e8cc071682189c0308b87067a1a848a5882d216e28cc58ac32127c525de7ac8bb892eb180c87b49738d424b824b8c67106011fb62838bd08cdf0ce416e81c323e608fa114c1ff05ed04be0fc81b480c325c40d38061062225cc4bb81410286453c519834f069a301c5a08aa50d4208140978229013e2ee49e18bff0c0e09ac1138f030eae13fc58a42298cde0504030830712e20d340cd812f04521d862898f028cdf050c0a08061060e25c41a6819b025e08a45528b41062225cc4bb914f14662f442d2810b1ace4f449e18ed904d62ffa114caa51682505c6c990770386369c5fc82cd1ace52842d2412f946601841a68aa5040a0d3c6038b410d4225c40d394db06560c940978c0515da2ee47b38613013e2ffc13582290eae42443b0866f0fda141c0e18bd129422fe24b8c061061e0c1c0a08a3312e22ee4a0b809f069a2d044ba832515da365415f4975968241dc6d38d872456359c4ba810b059a469c5e88d932486074a6c3cda71b0e0b1c6a782a315d941de2d3835f12e9365603081410b4e28cc5dc809f282e0c1c1af89750656537c60249759aee359c085816b17a2144c6da497180c20c3c183897312ee05040a1914f29b628cc38493091e0630145f8868509fe1844195868d0dfa41dc60346eda24e489a097c32b064a30145e08aec80c32d04a638c070282536c519897512e21bb423b94f9180a53dca23861106562ee4a0b8d9529ea13a404f832d021e4a845768117025a04bc6df868f299a35e46d4806127c2208c0c482d90f864464944935b07f153e619787091b2b4c8c3768b4129b628cc5dc9417013e36c41928aed243a4c1c5528bf903aa3652a23d4db1466301419594f71772505c274809f288e36c426e832d1b862bb40b59127299953de5198c050656531c60394db205628cc195897312ee05040a1914f29b60c2c1968aed0d1e4f849e18bfea9eb536c5198bb9282e027c6b446ed9682531c60394db17a21694283810b1dfa137477d86ed17fe189c3a8818502a2053c0a58eed1ad2395419693d10b2e0dca376d4db1df628cc31a94f51dda1bb41958c04a9eb25cc4bb81410286453c197830b180a4f042748bb8a98f14645a08a33233a301419594db17a2169408594c71dd953ce10f8ec6a9e33bcc0b38e2c9dc7387c0b38ee29b2b070c6ca5447a9b628cc5dc9417288d53be1c58474a0ef41dca704cb1835232c2a76c32f0e1153863f18b40a9b7536c5a0834529362a92a6dcc0706922d02a6cc38b283142663199098a99b13a430786a2a98f18fc28b83070e0953161a493f69ca3023c017466fa43a496c55245df8cf619bc2f485df1ca20bea9eed3d9298e4f7487b54bb86762d02704ce0902e63adaa5cc34f0a3152de7128eeb02ce3ceaa54c32309ce52f238cc3210fe61c6491654a786463b2a76fc6991dbd412631890488123186433384110122191aa51c205063e466a7f3c4ed1fce105422b93a2a9330cb41aa5491869229a2a46c50116f94236411882115c6) (q (ReplayFast.packedGroup 6 0x198c55693ef15760bcc176895f036e2c145ce831d23da32ba57acbbf196a191492082ed16b24e644af85f30dd24ecc57a4b59a4820bb49cd855b0be62efc3748af50bf61a0c2ae928906ba0c54a10831d16b22e3aa10cbbf1a014ece8ed8d00a5134a249d9832719ad2efe0d58d35196a2efc1ab8363035646cc9cc941d99a653f468253ef95ea30a29d9c26b25114e662ad855d156a2aec2ce8aae880706ac33f86cb08064e62610cc2116c2070c55f4bbf8bee17ec1b1835704b9257e2fb85fb0d061f541a6836304b9100e34181ab236617ec2f985f70cc60d7418a866101c20a0438891ef0cfe1b2c9d984730806257c2298d3517862efc04f81d91875257e65a910300a6257a9d9c1ab0be617dc330855b0abe0f448cc82e4a7332ab469a53438b3a33fa8fbd1f719352ab6920855b0aba0bfc5568c1ca5074a0c1e383c51a2d4a0e9418d24a1e3156c2af90f09997346c2c18ccaa3ef323c2c18ca49a0f182434693b308f132d62ae8561265d31de6838565196926be47c89af0386229257ac55b0aba508248dcd351a12159465e44fb89f602a20d5c1ab0ab6157463b90a107b22bd48fb8365123547de0d582ed2522156c2ae8c7721420f6457a85f30dd247dc9a18d00a3db30448f68b04a687156c9f751f78bf61a0c18a835f123546f62ad8b0b283a2e8a63bc1ab0be631dc9a191f705ea0a0ca7a91bca3ef17dc8d8c04d199b014c2174c7795ea17cc8fb495f8aba013c47c89af114a4cac0e1895f199a31dc23f8cc895eb2bd419b855b27322fd48d881ab0b360bb41a68af11716247451b4af58bee46c42fd855d0ac207fc0e8825d27322d142ad8bf50356166c16b86830be60bb41b18af10dd20c5451b82890d2230248ed8af4a687156c2ae9342a7334e648d8534387b24d0a9ccc1ab0d9215742b081ff03a217dc2fd855b0be60bd49cc835d06ae0d7c8d5825f0dd2443c06a83d9259e42829ccc55d0ac207fc0e885f70bf6156c12e94db04fe4e62a7ec23719c546f637492cea36306ac1769291236206ac17692910aba15840ff81d10ab653f46698cbd038646f455754fd8ab62d3c0d582ed25222b3c65e81a9140d46c62ad855d181a2bfc8d88a48a9b706ac17692910d9217ec341855b0be6443c1b286e9062a34049f7d3ef197946f65328cfb8352277a0d5c55d0ab6174c0ff912f0bb201fca7a82f71ece0f6c1d9864529b615840e885f70bf61a0c2f98667025e0da41ae910f062a06ac67cc1d914aa0c8c50b41d9863e0cac5d141ab8356325467d8cf9195e330c09380cb009207648de54fb831613bc51b54818ebe08b248ed0a729023f4a466c8cd0eea24729bed37d014553e61ed9446a9ef07fc897544783fa1fb25e1c55b0aba511c5204bbf8ab615745e18bbea9eb17dc2f983630ccd46ce2fb85f323654fbe8ed93ef1615476e8ed94ed864e0c8456e54db8ab615740ff94daa9c317dc2f98666a9b70f542ec54c79866324410f8c8ca98b0f6c3f654bb80f601e43f64e1399aa52ec65644038bee17cca3584031c2552ee10f8c389957078c0f38caaa97315742b0828104fe073aa51c5f70be6198aa4dc3ff05c9331e2ae855f09260ec25e5cca90aca331a5e1cbc31795518e19391f0a88f294c2cf8a48a883129423949c3935e167c4e1543d89ee0b9264ccc9919195086a108c16a83b4fbc52a8319195d4fbe60b81a914a94e6e2ad855d15f2167457f42a98552159a9a0d3411a514e0e65e8ce3043e312a9adc1f304014b862ad855d251b01ec03c85d6a483157492052898ab61574a205241a48216b42ce8c20a483156c2ae941d182947ee3248ce2a3e7156c2b093e69f5f32947d78c90a3db06a452751b1835232f23bac28b0d22081c0d491830eea0a9a8d1c59f2409466e2ae855b0ba619fc1ba915f8d9e0f6c1194cc581de33128aac3db0bad452e10291faa25f0f643f651278c32103420a8459274543665848af90b3e2bfa864c5f50bf2198a851d0a31cde053c6ad50a38296428a85ec3d72361428e0aa8d80a0ef3da483f852f20f1400e8018f9d043e3732613c5f1086130966258c71028e329a60cc3251185301e19589c6980b3d0c0a78db697ff14b4295907497ef13043654be18c1e1a1c2d192ed10552f162e785d101052e6631a8053009a468a591c69716452d662ce83a28c7318e4357943c96030f341eb842a8eef16ec1c94753865225d2155c3290dc21ddc1554713807e4e0a0d6c12305ce1e0c398875301f200340d641bf960206fc5ac871318512d6686884ff0baa141460041bf96b22c045e290d1037d2bae0278053094506fe5cc84ff0a0a3c0c85f84e112de050c4b68141229e2f845758329176e183c5ff81bf17ed2ffe575868f011218ac34e94c497c30a447ae92430d5a022438b82ff06921a1c8b28f0324812f165808b59173243442838505179d2e665e28b9917c92f165e290d109fe528460e8c03031602245f08b05065a487455d81c31f823d0c8d381d297c33c0c5e38c03299a20943a38ab3149d1e3e340878e978b0cac5274b998a0643446014b5996022e748688b58970f39741d14b598a0a2e12580cb0121a22e14281810916f12c061a784ff25dd2ade23d847f1e2529d615892428fd3014c9cd476f8bea52aa38cc349069629d217fc76f0316292c5e28f030a2e309c5ff82ff1732) (ReplayFast.packedGroup 6 0xc5c2ad8b4f0d1215745ab859f11e623dc0d58ce319e632f46698ca71a4e0324092878516c61824916882323ce159c1df87250352091a3c2c55b0f0a2d3a3ccc3170aba02b45ab86970ab62d3c344859f094a32f435e880f230a48b45b187858666281c0d48ace8e6702b4399877591ea23e40d5867f0d06156c2b087750d9a1b3c2d081fd0b9e0a0c04181b5026e0afc9ab8ace8eeb17cc3748b630ab606ac34185611a0203941408a07036a0c9c15f8ace81cb15745ab855b169e468c5b040ad81ca02b4399c3591a09168633f855b0aba457c36641d98aba15840f781d0836f1e6464940ad8bf617dc05685a1015a07640568733069a17ec2fb80ad235606dc07281ab0d060cd427d82c28e6704c40d5867f0bee156c2f98561025e1b3433192048b43097c20181311a69076609881d889f700f42b0855f012603ac01742d5860e514a0ecc5f70bf609742018d02826306ac33f85f30b3647bc3668aac815b0b540db8ac10ab62abc304868d01ca0c5c4ef80ad1552139c0988a65065a2a2c1478207297904c616a89df036e2b042ad8aaf0d1a02b455484e72476208c8f385f70be6429c2cd8663273102b627d855d0ac2075416a81ab0cfe156c0568a6503b232b465482db059a2afc3678c750262131c08940ad89f60b544ef81b71582156c55786090d1a039418b81ab0d060cb41618a8b051e081ca5e84e1015a0d543398a9f021631f227dc2d513be06dc560855b155e182434680e5062e17cc2b081a703720cb4545828f040e52f417d94a909d21e4c5548a9723ce538c7f341b781ca0ccc0db41d999f62aba0dbc1b7035633ca0dbcd050be61b9c072832f01ca06dc14482db062e0d641ad85610ab606e40d5867f0bee17ec1aa81d90b36100c12f80cf09f6294c367846729f622fa27dc55b298e13ec5c786910c1a06a4a478147186913ee2ad891d031613bc5fa44038aba1584126c1f303a107660d5867f0ab617cc36691ef174230545298aad123906de07284e1062e0b542fb85fb0aba158456e89f314ca0a3c103835906b60bec3ca8747036e0264067816104be062c0e88af100f213ea0dbc9f30ac2156c0dc94c7031613bc57840e585aa1dd40ec8cf50806039434181ab19ca06dc16d867f0aba15843ea81d5157e1b3c66192a1149106de0d581b70d061f5453241b78d06229467240e583561a0c1268c7b01ca19cc16040e5836e093463d8a651386335c07280c927623252072c1ab19ca06dc532824d18f6270c66b81e71616156c57c86090d1a2b74072876b1b2e09d2072c1ab19ca29944e18cd703ce19cc63281231196231c2ad87850e6616848f082e719fe0ecc35b87ed01f201f4072810e9387156c57c81ab06c209fc8cd9343160916864638af90b424782126c1b703563394341855b0aba158402382cd023a330c0e881d504b2093487181d703e6314c66b82bf19fe02fc4638af9273616843aa41b7835615742b0829d036e330c0e890e300fa164c9ab41b78356339414e855b0ac20b3463d80ef021e01f409581b7269907660ec82d50d06100c4e187d5111d270e560832914c9223e8ed8ba3111e2c2a0ecc2d50be60764191831f0dd229520ecc5610ab606ac34182bf036a01f403c8081025e47cc0ec89df06562b046ca87091ece2aa40cb845f1576062c7d741d98d0617cc3ea8a170dd207623ccc799191d1dd62ae840318460b5455a81ab0d061dd467289c3114b0b049018673114929261668c7a93871574524855b181a15840dc91f115fd1dd62ae86830faa0c8c1d144038be61ba216ac55d0ac208c40ea8cd308060b540e18775060e157411881ab0be61ba41ba8c23262a270c66b823918a5270e2ae8af488070b5411881ab0cfe17cc2ae8403135e070c3ba835906c21ba46118a4f059a270c61086cf254231ec57ac32b1491293e6728c9302924d4c2da8c62938715740d582cd05b62bfc8ac86730b6a31ec639814d1861100e2ae856110f10b5616a855d0ac208c40ea840319a5257e2da88cd80ce4e8a452cc7b059a330a3bac55d0ab630342fd856120022bfc52481b919610b562f9855d114a070c16a8d0506b21ba4680832318450b5611882f90356534c2ae88a50ab6070c6068775051e17cc18b82d52246209c524891d15fe494c9168c22914b15742b0823110f3075466947758aba158411881d519a619fc0d5859b0d9a2ab42f985f70cc62f0c8f9866104621a0c2ad855d135e070c6108c0d135a4b245dd83d721b246a407f82c288070e8c0e18a8a835706ac69a8cb5035617dc2ad85f30aba2bd43ba84030cc62ab460e8b5d05da070c64391ed1951100e3ba8af5177e0b5c2fd86830aba099c1ae8315114a100c60e8b5d173a1a9431683392825100e0fd8403027a0bdc3418bbf0bf60d7418a82670be61ba40d582d70bee156c330828300ca0f5c8d4899b139221e4a7688cc914b07ec5df8403027a06ac2fb86830ab617cc2ae82ed28ce2ab4330828307ae46a44e1899a8eeb2bd45df8403027a06ac2fb86830be6257c0fd877505da519c556866123de0a0c1eb88a501051dd63418bbf0bf60d7418a81fb04ce17cc3748403027a0b5c2ad928b237a0bdc5ac8c11173a2c1418e8775149d2d662f98bbf0dd2100c0d585f70cc247bc141806507ae229486a495f95ea17cc5df86e9196a06ac2fb855b0ac2)))) (q (q (ReplayFast.packedGroup 6 0x3074684808721e24a0c3938b5d08d631aa5aec001018600cc684855b0abe1aec0308b6108d646ec0258c6688070004684808721e2100c9a28727828e0002201cd0908d6021e000818b08e2000463280330186053c0a68d2119fa049c27d937518b233bc02280871a520f1c35d81eb2375021e000814f1a1230541e8847109f63164043814d19fa4dd467780c30ab6157c17283df0466100c5ae8cdd199e32ac65c8239043e1c9c9b24c6598ca312a4c7c9a104ca263a622c3b9074d30566328001182a34840a78c42982b000463d80cb1a12156c2af85f318ca104c17283c907aa0ecc03f8aff255a049c63e84b30f86321c622814f02a230fc61d804b0b260af460a4c45988a343c019814d009633f48cf937503d633ba643c0011a12156c2af85f308260b941ea806d00821eca63ec0011a12156c2af85f318ca104c17283c900fe31f2641cc35057630e263ecc7d18ff343c0a78c3e98fb11dc23f81131862053c6424c7b9a12156c2af85f318ca104c17283c907aa0ecc57f8001255a345c6208d1b1a16049c01980c3009631f463d83a698fb07ac0f28ceb057632da63dc47708fe4cb46404c6598ca11c263acd19029631a2632cd09149217dc27d8ccd0b69318623f84b298a70f0c22091b70965205e2ad855d0fda175c35b8645102d305660a8c491886311461a81270a5607941d34c21809601246644c1d824e04946764c15806e00cc61a4c1181964d525e1c035006e31825c7cd2526b2344a21fccc1087e339a57dc55d19762e3c13285ad15f52efe18f8ac294a7101c93740018002294c6534bbb83fe440a5aec2bd2521294e6848bbb177e2d745294bbf9a122eec52985f71a1214f42ad855f09ee0b941e4842a94a7156c2af8bc322ee294c5df82e49787316c0678bc297b747ec69a4bc38be6156c2af841309f653aa5ddcd09177643c423884fb18b52efe2f980df262d2eee5dd854b12392eee232846915fe17dc2f9855d08262e842a084bd1c3610aa5d0c0d70e1d2e3e2ae933d197521e643c806096c30f24a1e4b5d8ab6157c8bb84f105c91dee30683210ef52d662a188a494a7294c0cb4b058bee10ba119c55b0aba197c1194aff8ab6157c17283d308e12be632285d695eb4ca417f8add9a6a47ec68f4aad8bee17cc3304a538082156c2af807f00fa01a403b813b05ca47341c6847102664dfc0804a4f8d9e17dc2ad85f30aba174ca2386669493156c2af83d12935000600084df015634242fb90f108610aa63468609055120fe41f8a4908f611f463f4a499a1a120464147598ab6157c047840722de4e2a225c04f01de1d62000c0011a12156c2af844b07a243c4172847107fe270c50bcc5f1942055461949c38a7e247606f870f8276065a225c0011a12329c2ad855f08960b94387872f89ba11c2387c5f308ca150409d84130b23035c0cb444b80f601fc1e9936108e100060558d09008217dc2ad85f30abe03ac235870f0002112c8a7910905ca0f24217444b815617dc66640018ab6157c1e882e507fe11ac23484470896112448e8419138623e433f8c9f1866328464d8033010e02ec0ac8c9526ea324c000812b0b2231cc65286d108fe1aec5ed4001a6ea324c09483b9008a15742b0859302260af46398c8d08fe078c8f080010e5e0b340588c8f046207524e1c0eb0cfe48ac250491d994623e609981968e1f34242358d2b09fe1c3a47bc3cd198d23ce02780530941232e026923c918f04dc45fc3d709b52296099855290f3156c2ae9336901f17cc37344fb809a13ea3ccc55d0abe2a923c2ca23013e2e923bac0d1032d1d662b0855f00763942100c1ef049e0802399c55b0ac204ba128c25121351c9604686468b431a443478a3e835717dc2f994b903564d6c33141ab835617cc8f791930acf07cc89741ab8cfe32d40d542658b3e167417f41ab88061b32098c04d00a20992072c68d239502b60d58cf301ca02b4164855d0ac221e40568337035604c469a85f70bf6156c2ae840304ba09fc2d085d2887f0b3c63c40e58ab62d3c0728a070c1a1c9421f82670be61ba49298317065e1e145678b1b214e081c8fe40e5887e1dd42b38acf065a2c6c05680e5067e29e22b3c0e514f210fc5b18a07040a1dd418b82670aba2d5c2ad8b4f035619fc0d491830eb21e7ca05925f0b36159a072c43f04fe10fc0d585a101c91c962ae8b570ab62d3c0d5867f0b36167c2b3c6cd16c110fe05683370aba158421f81d5283a29e221fc1ab015a0cdc33f85f70bf617cc12e84030d9a198c07240ad8ab602b45a781ab0cfe1ccc2b386cd0b361c9421f8333065e281c567891d163510fe05687330ace2d8c21f867f03561b3447c85f32262105c967443f8ab602b439985670e4a0c5c33f81ab0d9a1b3c1ed86b70aba23cc47b8b5d0bae075c3cc880f087e2ddc5a2443f99c633cc6538d1f0192049421f9114901f15745ab86250ab62d3c304859b086a4bb49164799815a1ccc2b3872506b63412392c67f03561b3436783db11f2156c5a786830be61574374837516c604ec3cc87250bad1e662fb85f30cce037c96745678e66156c0568b4f035617dc34185f30ace1ba45b180e50cc6199c897872583f20afc5039463159d159e2ae80ad16ae156c5a78b610b3e4814682835b015a2d8439985f70be61914a518667080644bc0eb81f90f32) (ReplayFast.packedGroup 6 0x186c48c443f91b2186c47744078c12184442f440391de230c16d89bc84cb06a4128c09f1b0908ce2ab87ef0eae460a107c85510ee140442c420181a651c20e2c3c9041d06de03c807d2662028a02fc5171e05003e275854e801b0994006800f0a86152426f400f84ca02e4387800d04ca00041c088a508e50036006800f017200041c085f3081a02a2007c00f04ca02e4000838108e6017609d8547032d003e132800d00ba17cc00083810172003c01180a5081a04cc27b8196801f04cc341855b0ac2003c080805f27ce0d9c15f405d84ca003402e800f06d2017e9a78c510182336202ec00d0172008c051400f807615842af88ca801b312c0078407001a03140018c91017223e402dc001070211ca006cc4b0176000c05c81b7001a07641b48c73189a323c1678251192d00360db8c4b0176000c006820106d23132006c1b708060234203932b0f32000c02d805f00ba00041198369193e323c8fb8c9b06f211fc1cf873d0f5200340e24233836e000c1b48c72836f100c2038003036e076433f808d0da24cac3cc91f32652156c2ae8b4b16a62cd41198b8e836f07640db843f19160b34669443f83b20d8421f44038806312a203c00f01721c3c132c003194d003e62580c50176031c0018001070217cc2ae800f04ca100c2a587990a8a14fc6398c4d1922326c6508ca3011a080424083f123ee10545d44403818e347a132cd1f0cfe152c29f8c4d083a128a007c67f001e143c24f400f9896031405d800300020e04132840308961c94007840718e51c96000855d193e315c66d85430a920234100883f1a424a041f88ba8889700041c085f3082a1524653400f8a36031405d800300b6017c000844b189a324464d808d04020de423f91f7001e0e7a225c0010702101e2a4846c8807099462580c7000617dc64e83850a7a10aa1c2c001070211b2132cc4b0176031c00083810f32315427d84728007030c05e8265269630b40018c31084205ac623400381860994001934b011a312405e8c2d040230dc20e8c3f0b060e140268cc4870b00042ad855d007e261c2b28c3484cb099400187251821099605e8c5b2796108426f423380020e0463b8583179502361ec8232810f0de41cd40038192338a000c0011a12000c234846518da342400184651a5634245248087000214b468f408780023424001846508d2021c5248c6c810f0e14201838504ca17cc684800308ca11a457f8413000202340908035010e0f7c63a814b08960f1466e9341190a07a422280472369100e0468d0900061194000814b1a510e162f98d09000611942348aff08260e1497093a2870b021ca704265810e000406580c919b10236684800308d231c2043cd0900061194234800127a231b2001c0011a12156c2af808721e2000c1ea82e508d60f7c203826503fa0e1440b808c84cb342400183d5010e43c42ad855d04ca538485042659a12021c878800307aa19fc52740638ab6158465f93e71965000e00181d700c6156c2b081b504c90e76069825084cb32d465940039a12021c23580031a12021c60a80030002051c635408d98d6051c62140038002000c2978d09010e43c42ad855f011a0994172807b028e02a462042659a12021c87880010a5e101c393408d8002000c684808721e211ac9a2400380c6342404390f12506100c0468001024e0b5c2ad855f00060f7c172846b04ca1d641ce83a708ee1e6c9798c5c8f37023409382d7073a0e9c03f8477028e30fc23f811318611d6604387591a11099668490f100023044937934a8007021c68490f12506018c132840300050e7601a80370066320c617408d996a3082001c001024e3424878855b0f4a02344c784410f621f0425d8d150f364a7c001839d0b3e258427b8928931f11dc68490f11a1611fc9798c80811b34248788001017230449a5808d27151e9609384b30f7a1e843d280cb019230446858cd90742080466547a589661f0c62987a51a15100e684808721e200042ad855d0abe0f2470d82e508ee11ac1ef8407131e4d2c201498f810e34242ad855f07920b94203846b21e2000429793450e4f1c9c6204403824e314c1c2cc41028e31a2132c001024e342404390f10ab615742af8d1b268e032c13283c91c360b9423b83df18a509960008d09010e09945ae8c4884cb344c02580011a12021c8788d1b01964d1c093928308d631bc01a826480c7342404390f1250600042ad855f183a2d8420180631a4a346c6249347019611ac2038c6f05ca00d41e48d13009609961d3844b171d018e684808716c2100c0008c1d21e24a0c2ad855f08d6018c6768ceb1872318c29780cb080e00d417283c919d2012c1d3847f089631e2031cd09010e43c4235838516c2100c33f86d1000230749418265010e342460a80871a1243c400086bb00c614bc3ac8c4080c7021c68490f10002018c03080cb182213dc9378c40870b19fc36885f70ab617cc2ae8035178631ac8f986bb0cca263a132cd09010e2d84201867f0da243c42fb855b0be6157402283850d76264c4d1866104c90e166218a5318ad018e0438d0900c61eac1c28c158eb2310a5b0c55b0ac2075c5b081eb03ca06d46564b6183ae15742b08cf103ba07446684403810e100c0008d0916bb051c2358c6e8807021c0008d090806051c2358c628807100c000867f0da2)) (q (ReplayFast.packedGroup 6 0x186c42f47f98d423ef23e0c03f0082187413447278c4e193235ec6170dcd083e01e803f0f81027635e809d0f4a083a368c4f9129d027604e8041007a4d74393803f11b210fc469857d2182082c2cd88d111c21d6431386d110621f1c10d864b087623523eec1bd24191ec60208995041626ca107c0710082027401e935d0d7a1c9c037803f00e601d410789950afa082c134859b0b7226cc2f885f50bfe438431388710f6224641a6825d04ce1fe23d8c62709070c7ca52420f8d7a120c3d8885f0e4e0274020803d26ba1bc401f90c110a6086c42a820f10b220cc21d87150f591ec604e804110be082c43444838d7a1ec4241882d0082027401e935d23ca2152241c09d0e4e010485b9185162a09bc465820b09051ec635e87b106561f723fcc64d0ff2424410d88548fbb1c9c3138611013a01c4037803f008201cc03a94a5090615f486085b904d2166c87085f10bea248c325864d04ce09741a688fd115210ec3ee82ed120a1a045bb49238082027401e935d0ff61fe48c290910dc639e442a47b18e4e0c9c347834927c11af63d886bc8f531aac2dd86ca8d7b1af401e804108ea1ea427084790f4a23ba3d4c7a909ee138423c87a512f51ea63938505124620cc38a803d00821ea2491c041013a00f49ae8854919724444d9921d04de22e2456c68d11c91ec63d8809c8d7b086c35e809d008200f49ae881b2122215639388550a0e14144a24855a4ba1c9a35ec09d008200f49ae88250e2a206c848872711a61b4447086bd0c56237435585bb21d6235428087a988ea11cc27084a521391af634f86f30a021af2368ca830d7b086c46a45e590d248344314483916a487448544398c3e13d4a55428d807600fc0208f871b56087c7ee426584c21b7c12d421b89d613da04ed0d10f520274491843904361c9c468801111fa487445587a5127e139c14482db0d124b9c429409d8f4a086c21c84830b3e166c04e82650e4e487446e801107450996038803d008201d493186d0813b120c2cd821b0872167c35e8071007600fc020807504ca027442388b724c6136c456809f0952371c2b28d8a813b10e435e821b09061c9c34a91d310421dcc2cf859b0d120274931886311ba06a419382db05120a9a04ec07300e20bdc8e988210f6a1a2400a807509b6044404e884b213e215204ec5b10b5e00ec01f81a9013a1aec04f8d8a813b06a48e988210f6a138c344803d007600c401f92e71b0a39cc3608ec305120a3404e81190952011c7e14265843601c401d803f00e6230c43882f708060992241c071007a010403a87a51196138424184732942136a241c21b08721c9c34a86bd0bca258c4a4848322c1258e3938a5311de004490e8918890725244b191d310e2100c24188c292c7208c84691e71096429c4534949934e218c45b88398352477a35ec21b08721a243938695007a01043d2897b1196138441588210f6a268c10d843900e200f402080750da2166c2cf926312d1179641787b50d12292221cc7a912721c9c2f2821b0f4a26f4271847910364244282925d11d1086e52787a90e4e1b5c037803b007e010403a84390bca264449c826912c217fc525845f043621aa21cca4f0f521c9c037803b006200fc03a8695129220e44b189230c3625844bd84f712da117c34384e110b2189c849923b04ce09c413988211036400c3da909108721af435f94950252141c1d349498e4e1a5452787a900de00ec01f804100ea252430d826912c213dc2ff845f09c2264c49f8853126a1a1c91d86272126208440d82670f6a424480186bd0a4652524c9c6d7007600fc020899314a626cc10dc627087637347ce90651a3a192c1f3821b2829294e34a803d00821a1c8e988210f6a268a4c9c87110d2474c313898f88764bb24a4ca4f0f5201cc03a892b131e264c2ec89490f4a26524a4c7270d2a01c400a868723a620843da86bd1dbe12944a486b3075e431a4c7c92b00de01cc03a85dd131e262a527c7a90e4e01c4037803f008201cc03a859b0afa24ac4b189911326262c22f843b11b20044485921d116a0bdc16d90189327010401f857d12c626443d4892b1326535c4ca4993a3a6206c84887270a0a1c9c92e88d89253168c4c348178b3616b42cf895324c61c5a3d4c07500e200f402084f1102d1dbe27f8f028e4f1c9c3d4876f1252250c52789c10aee00fc86089990d1226e44e089c7132613dc27094b310421ed45244a4f8e4e1ea44e0869b11e9292601e80411347510435e499380e201bc01f804100e601d42cd85ad0afa266a4c7c45f087641f23b7c7270c6e02b4494876f1285258601f80410c2a09a23b7c4f10ede4f02494c7270f4a271c01e8041125213ac23a495d807600fc274809f1b191e9601e80410f4924a6393898110ee1ea44e086db23a620943a38c071565232e038803d008201d440bc46f217e136a3e0c3330fe11ea63d487b189d6253a3d4c727130201c4020803d00de11d40cb818b09ba1c9c020803d26ba25744c0801500e2044425188f48e4b01c401e804100ea1c923d2c4f308e91e6e2cd857c8eb317fc30486032896262a39ec6030dc51c9e393803d00822b9c29dc4f70a7611ca393d0dd00e200f4020807521ae1c9635886d189b611ca287c03d007e398478d82a51e6113de01e804108e9128e28192f48903088c423444b9216) (q (ReplayFast.packedGroup 6 0x25ec17688ef12320b1c10483170ed108fe0188871006208cc4d982350c5e1b5c04e806f0076010403982050c0e06a414289951ffa3694670823f0f821fec49f83e7212d0f960188233136608d4317803d007600fc02089bd0d2a0fd47408da507ca21c4102822307d2230c34582a303521ff43cd899487d30fa411a43f580de08cc04e807305090f9601882331366181c438423f807e0104a25857d0bfe5042119c03107ca10f411983f5118608fc0d48961132908fe21e803107ca00f401d803f1cee364404f8155127e13c47cf4233846608fc1f2443d84660f9411a8031007a00ec7b3823f080e087c6db8d5b065e10f40d482a3089636bc1a083571b8910f611a862f120a22a2203c03b007e364401e8e7702aa3e7c26e85d4847f00ec01f8244846708cc18b871104660c5c018803d007e08fc46182c7218a23bc1768919002226f211fc03104660f9414e8c18846708d41f282050c8a00c42038233047e1ec44ca826d087a269a27bc28b251d10f601889bd0d2a230c31788ef08060d1c144877c847f00c41198407118608d41f2803f035208fc7c0835906963e6211fc03f1f1d08ce38882350c5e0f9410284070c3600c41978233116a112c1a08fd305161e4c947911b0d2a1a7411f89910fba261a119c6d7046a18bc1f28205080e0cbc01d803f0082183421c84f7045606a41198d9107ce3e6a115c235040a18bc454843d045513de11a82050c5e22ac47e9183087b0d0433c8756880f3d9c1fac23507ca08141f4c62f006225ec477876912310a36344803f051a3de42b286be87cb00c41f2871110e10f96018887107ca185c18b82350c5e211c197884f0682082414587ff251e1e4c34a869d223621ac8f5886287cb0c5c11a862f06620e0e42782090ed2212a11ac09d00621e9444f4199807e0104a1d4191813a24c442140f7868224d2018c09d01ee00c440d90910322220c8b588d0832313c427b403181ee13dc27090d10062180c313807100de00fc0398075296611e4371868f062e064441887c7033243048df88b5242227444854199813a00fc0208883125615f42cd948710a50646020803d01ee00c427b84e108f252cc343819126ba19b48ca84ff1e060664541891e832300fc49c90c1132103de27b84e121a200c4301864500de00ec01f807507be117c0c8843b01ee3e746e682351046474c371822310d508d6037807521a200c432283df08be00ec0c8843b01ee3734020906507ce00fc7ce8d1d0c4e0e0c30186d7013a1f1c3e4864b0c9e166c2b2857d1322222c11a849881ef0644018862707062a0c04e803d00824d7407b43838876180c04e803f008220c441687c7230a192c32788ad0b3615f4445826b10bd064627b84e121a200c430186f1007a01040c885df26ba066441691850dc60cac42c4199a1a2251434f80310a0e46520c8d0d1013a221c27b84e100621a1ca59881b212245ac46a40f7910a45ac469403181ee00c445c868f0ede43444b688e51036424404e889522d62382018c21b01ee00c417f86870d2a027444a862f0ede1bc401f804112da2394529881b0b3642442be86f31316140440b4031853a027407b8895107a1dbc307803d007600c400b803f008201cc9ae81cd11c2254c8b5882d1066461438a821b08ea11cc4b684e1094a140429a86e30f5a05240a68191031e0cac21b8d4703323522112c3270c1e155c0d48225215e0e0c913882324321fe43e4438387ca0fc4a4085ee844b0c9c30787d70fc21e7c3f7875f104208b41f4922681ef2584203876f013a22ec43d8843111609bc0d4882323ce42bc8538383013a210c43d826f1046486488c8327106e183c01e803b006200fc04f84e9216a25746a382250bda13ac07b81e907ea221c21e87549177101c45d885f108e0ca4916881b212224c68b5884a9177101c45d89a304de206c848916b11b122ee195876f013e48b440d909122d6208c90c876f040a183c11681a9114d1fe61f3822c880f02744b0897b080e1fe442144078ede25844bd860f0c5e101c42f890b040a0c8445d440792c225ec203832b0d1a37a4916881b212245ac467477b8d3e140497c476f8ede24c4a5a88528eef18c43bb4407813a25ec3bd83171292101c4218e7d126b08246b3477b807a00fc163877b109524c63b788688ef70bb44a7476f813a00fc3b7877b112a24d4860898b0d1a37a44bd891091770d0445d477b92c202744bd877b0ff3222c440887d0d1a1fe23bdc961296a24ac3bd88fc8edf184404e89930d421dbc44a88b9068e18bc347949c8edf01cc04e8017039a1b6c01e803b007e01043b7920d0416019430c8883115624ac4988347064e06a40e18d831ee639c47b8835b028e3c5a3b7c09d007e01045248a4f0ede09bc14482db064e208440d87730f6a424415389cb22d606a42cd857d1115293e01d8041228a24e24c9c99311c21dbc137881b21220274a5a89391106292e34a94768edf184404e887b117a22ac317876f06564e82524c6870d1e22f24d1c9611169264e47086db00ca1864468426d8c2a09b23f8c03d007e0c5c3f891c492f700f401f832d218909b601f804104d925a604e801712a651944cf49638082082c9068986929f00f401f886b00222524862884e92930cb44274923a27e52ca482d4a5114d232e86590910a0a0d0c8bc485590e2) (ReplayFast.packedGroup 6 0x2dc0e688e105ee0a2416d869b03220d3c488831d24b228ac3c8922112d1064671082391f5900fe01e809d112a0d14470401980ca00f404e81cf003200fc44a834f11c2244418e82330fea267a01fc397039e180c00c833700ca1a3c04e803f03220d3c43e888105120c7476541918c060cdc34793f50c52027400b8073069e073446782db0d3620343fe83a30b3612b201fc337013a226c9fa834f1229006601f804126ce1aa403a803d00e61abc2ed857d003214641d881cf0eb20194347863f0a2e1d6c270842b0dba10d441188210f8e1ed411282ff11c2262c0c889ca844b027432786510c5208ac44d421b82da05cc75441cf839e1e941cb8402839f1e9401e89b30a2e1e9404e889f0c5218fc3828337069e23bc48c81cf157a269a0e7c6a528250196032803117b22322032c03d1172027443d80311192005c03980750d5e1aa40e788b7117a176c91188a6807b00f43d280650c3217c4020820b047e086c018809d00e201bc00b807300ea0734906833525c6228c4e388771336250c11289ac807b08fc038807304da0bdc01e804104a24c4497e853b0e4909464b0803100e201bc01d803f00e601d44e088f510ee266ca5a82db035209444a1426d84361e9419a423f908e01cc0388031119208fc17b87a51186292445e88a7013a005c0e6887b04360c5c00a8611040a09b4454834f228e4ef445b81110386268c03980750ac6167c2ec8ed50fa20b2c7e4426d8f4a230c04e887b007a010414783391abe52f211fc0311192229c31987a51186010410593df25c6019445a88a90c321a34455826d108d086e3d280310082086c10580650be2186411f88c91186211c45a88ab27be4b8c34688a7115209b6286897d09c622c211fc7a500ca17c4018823f04da271c43892e306322462136c0310fe20c9c42792e310ed08fe3d280650c320104105809d002e01cc0e6920d047e23bc43e884b11b2234446e82258daa08143168224847f01cc04e8017039a4834020820b007e1e9411f889f10e226544d381c312b108fe1448073013a005c0e6920d0f4a01942f88041041600fc32280310daa08fc43b88430bca217c97181c30ee23dc42b28fba847f01cc04e8017039a1e9403285f10082082c018807100de00ec01f8075047e266c4b1888b25c6070c4858d931ee2087c119423f807e481a10dc03f0f4a02740388015002e01cc10d88bd10d626f419381cd05ee23a44b089910352043c90d421b80e201cc10d82f7114e211c3d288c3065601cc04e8017039a01c400a900f1f820b340878ef2843700fc3d2809d00e2005400b807304da073417b896104361c9497e823f021e242c48c884f119e0c9c0d4921a84db00c443b87a50062271c193809d114601c40378017007e01cc03a81cd11ea0bdc16d8f831f5606a40e1899b04da26b211fc09d002e3a5c19b8071002a043c03981cd0f4a08fc477887d28ea212a11fc013013a01bc05b87a505b608fc4388843063a3b8c7d58e1f0a1e08e41b08fd8847f00f401d803f0632486c6d38e83043e3f641b081471e6108d67f68da504463e02119c2090cdd08ae0c88928841f1a4492841918b5a167c4cf4031806208fc11982350c5e0f9c4358191041e0cbc1c1420f80de00ec02080750dd236dc817861f10a60fb481c86d108bd06461f4823f07ce08d4119820f051a21a4300822b053e18bc01e803b00820c5c15286e91ab63a6c30f856510a606441f687ea87d3101c11f43e7846a08cc107822b053e08fc14681a9080d0a7e45c826b108d08ae119823f041e01bc04e8073050a00ec01f829f108e3e046d282231fda0cbc115843911550a7e0378233013a01cc142823f007a00fc14f8f811d020a8c1528fe31fda0d5c1978e7d1fed0a7e11a8233047e083c146806f013a01cc142803f20510a36037809d00e60a1430d803d007600fc4c5885f116a09ac7c08e811b4a112c1518fed1fc60d940a38f2e8063083c11f861b046608d404e807100de00ec01f80730d6e00c417b828507ce0cbc146898b10be22d413582db1fb23de41118d9a851b08cc11a8689051a0a7c13593ff108d0a7e03980710d6e0bdc01d803f117221a40d482db1f0608846c2428d80de08cc04e8073050a08d48b5882f0f6a01c435b82f7068e1a5424288b910d20b6c146403187d208fc01882350c5e083c34a8073046601d430d86b70bba0cbc1fa806f013a0a1421e829f087d112e01e803b04460a946a5429f807600fc34486010b5a3dfc3fe8da31fd60a7c240443d846623821fac23311c208d4135884a87d301cc1198075047e186c35b85dd0d2a083c11a8031007a00fc1fa83e904d6215442788470d1216b41a084f714ba0a7c1508e7487eb1a541198235122222e418d84f687d3083c1198235006202740378073050a0fa442a9451109d0fa6039823300ea08fc30d86b70bba08d401883e9089622d41a0947e87d300fc2d684851efe0d040d488a8841f08fc11982350c5e00c401e803f066625ec16382d7041e1a541f388e1087e212c34486010b5a09ac3fe43e7846608d401883470022244442794850895083e11f897b041e08d4317886b11d2120c48a423f87ce08fc119809d00de00fc03982851f010f9e018823313660f9411a423f806208cc4d98235047e0f961358870847f0f9411a862f006200f401f823f1186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ac1d188cb0fad1ca601b80390d1a15b2392cd0713090e0e3908383125e180c019803909d21b8c411911907e610ec314d0d112cd0e0e31483a30c06218401980370642081c11687572432432c41183828c53218439488230c520cac4ba46298c0600e4000868d130a18749518861111a18a440187248e5300e400087c70e521a344c2861d0c524a8c4464729a432479c3018039000200dc2b689850c3a4a8c44688610e4b00cc01b94c28c5318a430182790b36521c430472186562182009c01321791c160098cc48ddb004c5e246e980261fa236dc013103119ae009866a8daf004c8e643ad80260eb236ac01323b11b4600991c08d83004c9e2467d80264efa33cc0131c6119d6009930c8cdf004c3d94241802609020d8c01303611946009867489b3004c26c464d802646a22f7c01321f900be009802e8107004c04145e586b60d7c2f7908f058e1a0414985e50d9917be1af836106b603ac7dc85ef028a48741879315057e066c906864d0cd2171431a842f025e00b49c6464f80660884123464d8266482c36980130b8a037c5e2801f025d17be1af836106b617ba30dc11d090117be04980250bde185430d8a5f245e482c36685bb004e3ee49c6843e8c37186c09786d28bdf00942f7861b0bca1b4a30dc4692416082c09786688bdf025c15f868322d117ae39482e68bcb171409745df9b6e087c7c745bfa2fa0002045c68d011516f60e991b903e61b4a2a6c4c70a99090e121817302da3af22b1c11f08fe314a2abc3290dd914ee19d881e812317e4048443d81d610f229bc34524950e0e3088382847f04ec11f45198a124632287c6350cf90f9604b83e489ef04b40cb44af8d1e1d4a043c3b5010d08061278200895b145c41a449fa79243e2242c31f0bd5120601c9378888f004c1ed81fd239110f60998593243a0512203c4071e9a3dac0bc8e0e880f101c82f816d1c91101e0b8816f1c6d0bee8c290b705162a4c2f182fa86630c8c257421d809a014c21684ff087e111c85f842f27aa18d431d821d12de22644aa871706962004417882d23aa42dc8c28331136a42c418b83f9065e244a198c34b09ce0cc4338924b01110cc636d843d11ca3d4449b421d888e42fc029804d085a10bc31d862327aa13fc034806700d601b424f8407128e22244b58721106220b48c2833112fe180ca5990f7090246fc2ce821d10b512062748f51124d0cc64a3872110622b8c34f848112ca0cc49dd88b3062e13dc197890689034fcc46b4407890a0134029843f088e10b424f84ad09fe2304416918514e620cc38a801d003605142408407128112b62238053009a42fc217863b12a22a0c41887c727aa224431184ad090a24ca256c43b0c0a193c1358864893f111c029804d085a10bc31d84ff0cda127c4b5919510661c5424284071265127e3388447217e014c02693d5093e251c4448721069620bc8ea924b11ad127e3368447217e014c026842d09fe46544198715093e12142038920893f19b4029804d085a13fc223919510661c542178623087e01a40338485032e127c25684078876139420344ad8ce219b44a086ef062e37941978900893f014c027818b09ce3d6c75c847f0a691216029804d087e233420944839e22391c0b38f6889030cbc377444b898211c2223c983088e272427389832362190c0c5863b00d2019c0288197135e3c7a223c04d00a61b9c21fc5f1085d10f64da8479131910e60b681731d69101e026804f1e0e39040b3853686630cc448390cd10b5100e274882a86630cc49dd43f5824e049436043e98036028a1f3c16d02d237ea1f2c013042e4efa1c1c207064225c487b4339a332112431a855f0aba00049c68381085e033c8a242a7802646643b181fd089218d43b2842b255e034c1e790ef0cfe1fb42658ebf093d0a7e07792eb21350a3621485fc84df16fc88f426d80264352128c013270d08fe8bb84da846736bc6eb822b8d76373a113c6010c062d32112c03301761c2a107c0ef0fb1073e35691e883330a44921419180f601e42ed409d826643440cb407589d2139460440738d5a2fda038c607040a09ac113406f85120b6c10740659d1e051c6db4041817e03146a0403f80261a0457583a9005d00f6109825c8077004c04191ad03fa1b32018c6150b8a15e200cd04d1b820fb482240178b7a198200ac03907da0ef45a84013802e0054009897b0289005e018803d002e26e4032803b0032260443b87a50062271c301809d114618a413793fd104626643e3864f0c9a10ec2cd8199128500ee018809d114609ac43b40198f4a00c400b89c7013a228c032807100de00ec020807300ea00644a18447081e104443b84e10c3a0c9c102922727f6266a00cc03d002e00c404e806f007601cc142946d10ed005e04e8019002e0e5c44d4019802e00fc00c80650f4a09ac0c88397137906461cb86030c7e0644a39891483234b8c4354017807e006400b87a5013a0f9444f4017839e019400c809d00e2005400b834f0a32210c0888885064e09bc410877300ca1a2c35b809d00e200ec03982f710fa0a2416d810b054e087c6b24017807e004c04e806f016e073c00c826b069e1adc032809d00e2005c03981cd05ee212c16d83450321073e00a8013028900fe01f803d072e0bfc3d289b3013a225400c806500e201bc009801700e6) (ReplayFast.packedGroup 6 0x8c14d47e1a1723cb20f9c05103e6020a3efc20729811f760a9814d1cd51f66749902702a6370a3d2d35d038a073a3aec75d1af23cf40a98e648ebb1e940a4875c8faf4ad483d47d19b6a3a340a38f408f5f0d0c3d747c98446159421247c18d5a4cfa3d9cf8d048a40223d8cb3d067a2ff23d7cb4506762e2a3d6c5270a4a41d2098c5f50be204c23bec3490696295a3b7c039006e00cc6c44675867e0d2c58d461795160d2453342d18d420b422f3d4a107451686281810b1535152e015802d05350bee12b85fc854f0a9c19c94be8413082451782fb17e22832212c77d04130824520818b084a27f49d6854a884b19d419b85e70b4220cc3a7818b02fe02ac2128a3f0e2a465c21a8f03143a10ec74f8a3a8bcf08242828a408b4319d419b820914821f8c4fe442585f6283433a8425060e1dba212c2fb141a0cbc33a83370412290438490b1143a185c51d8505031619ac18ec43b24f50bee1048a4105f628bc2128209148219d419b82fb145e0c7451d866b105a42dc27991010f5d10964058a3e863b4bdc51f820914820bec4058a2e85f70824520842513d60bec51f85a1063a2e5c4fe42fba2420bea212c2fb0cea0cdc1048a411ece28fc2f38a3d248a289434f85070dee20b485b84248bcf08243d68a4085f7082452082fb144a141c33a83370bce2fe451f45e79476179c41690b70cea0cdc9f88d9513d51ebe9f889ea85f7082452082fb147a1eb600889fc85f70bec9f28a3e85f728ec2f3882d0cea0cdc17d924513d5179e1048a410c4e19d419b89770bce2892335c5051e59179e2f3866a8f4b2bb4744476f89ca1dba3cdc293036919d64fe8675141a0a3c1048a410d421e6c27087a5147e4bdc3758a3b062e189c6f247a58f36139c3be479b93fa19d4506828f0412290419e86a120ba13cc51f879b09e228723cdc4eb145e0824520860f28f2274233ac6750efb434451746758eb228fc27389fd041229041a4850520ba137482f466ba2c228e22a5c5131449135e0ca81930cea1bb426b854b0cd519d60ca81930cea1bb422d930e8ee3117422d826d0da6197c1b94425866227f2104c51713fa08242128a3c84132b9c4eb8abd1472070c352877d26224b7c8bd8a0d144a0cdc10487708efb1adc57389d7157a28e40e18a3b0ba6168c2c38fd715c646e40ea8599102a068c4e589eb24720afc5068317148d1dc608585d50ef20c8c51f476f8e1228723b4cd6302ce34f23afc62d28c11d76732814d1aa11d6619794de8eaf01fc8ad475383f207fc1614745887e199a3a0c92315051cfea6e84708e5318ac3138ab08e4b00cc062919e8e43047c1dc8c6085f70c7417d46138ab61a12302c32d23fd17b6340930904f21b0c47145e386da07d415f456b84260d3413043f78d5616e436643838c562d021b5c32f06d50aae1ec845e8407163487141659c3610ba0b1c26b284d05761bf802e82b7056c868815d062e0594196820312f223b40b189c5040b18fc9714163806600d49f5882d0e82058a101c037006a080c30888450d1e212414482aa8407080c0198035115e215c102922684071b8c41287470ea505960ad816502ba0c5c101891710de0e0c4e2862b294a23b21c1d0dd0e422272101c203109a0e0c43a90dd0e4221021c1c3830c561da442443f38c0649d45414383806600d42f186e3040b1ca441242038072000401b83830406081c102887f1a0e242430e9138870718440198037070505960ad815d062e00cc01b8165127a214447d86110ad505960198037007218140b2860f1a0e1b8c411911924320fcc1fb84350bda08b442e85c50c2a45ca0b2c033006e00d44bc891710de081c309822d0eba1d1c0b246058e7e00cc01b8979122e26c443782070c0a1c948a9822c8e7f00cc01b80390c1e1b8c411911924320fdc2f6822d10ae1c94433456b840e0e0e2b586e282bb0c5c0198037006a0ccc197857709e61af437388e70bfe0e0c0ae8207045a1d74394c74702c5057647d8903121e24240ae92d90e4b00cc01c87248e23133c348c6a90d9d18a617791028c1735bc6e7847f1b9515b604781448ad74fe4116415d8c020572287c5070216447428390d289eb0c8c1fc4383806e00d4422885d109a1a4414592010ad9057601b80390b3a15aa0adc62907062694019803502ba13944978709062e13d40c5815a89eb1cfc8488383134a0574272892f1e0613fc270860b13561af43ac899c82bb057430589ab07062694388892f09ea42fc4a685010d3e187c39f9091232a2674224840d1c36143a0aec033006a062c0ae47118c1626ac1c189a50e521d144188753062e1c444ce8a830eae25323acd16d11b51d5e1c1913513491ca61c189a5006600e488c83f308761ca23a9c033006a0592305c60b072e26820b2c18b02c9182e1c189a50c162c9c4c2460b870626943058729a5ee2672305c383134a27744b3803300721a244e985ad0fbe479c3d788151dbe253485f860b09c224bc392c43b07e515b601b80390d2215b2390c033006a522c1fc4383870624bc3078721007200cc01b90d112ce138c3928823223248641fb85ed045a2182392c383125e138c30787210dc50e0e3948383133a112401b803909e23d4439247298706267431a803900024f0422486190e4220ec270840d07220e24868898512ce1d6c1f286090e52)) (q (ReplayFast.packedGroup 6 0x38e230dcf3b1e5e3af47af8f5703ce186a4bfd07b254a40224bdc683117925e651b826b155125d6483890b02aa244a4b9cea302aa3752444c8891e32078c7924727814601e40da4489a29a122439345398abe15742fb853892e317c42fa825c83ab066c0ea8293057d25be187835482cb1fa40b2496da7a2048a202c40512d34dcc0514967806a313a4b1c79b037505969558165081d247e06a909a8bbf177c48f496187b6506c2e9495585da0dd249cc16f02d637f249bc937127239ba49bc14b126d221e02f88869173428ca2d4887872e191444389550eb5221e28b8abd072e2b9c44386450aa222e24aec33506e922e613188b8910f18fc9c0888701a202dc01385388aa313ac2a848699d7a3dac0ba8e0e841321a4104495985f60252487c3d7121d01960328f4292ab0f5c2a2890e927b24f447a495380560b924a7cd6f028e396a43dc86310f525364a694351d5925364a6814d0292217469b494d9c4637bc3e84949829a05246ad494587820eec8314943a9e23d0a49fc61d0825217e42f8f6c927b244c0a3890a8bbf177c80f493982a23a3a49bc1571e8524d614b802e92634f441b9492f811e0c240a2492b9ec237340a38e9c92533cec75e82cd1e45248e4638469081d218e0648862923f407c805907d20e641a478a811d019a1202324cf151dc2192478449198c92418248bc2cf059a4052164cf011dae0b24775491585da0afa01dc0d90075244e6d28dd70c923732488c06d00d2136a485c90b1d01243e3ab84da92173a943248e9c92130ae43664907a0f2401c3249086920b0f5c22f49038c8a15742ad915515b924061fb90e291fb170c04148f5a1da3cba477c1a510811046477846508221a12477c5bf0d0923b67ae88ae917318fc44380b7004e2c0424d88b891d33ae40b98e0a91b723a40a888da91d335cc0ac8f2a8fd7438c3f582c2915322a4474814f0296352a455c8ab1bc123a66d081471cfd23862f9840c91bb17cc20a479b8f360b02420c84102b91e6e3cd82c691b705346d048d98d820b0246bcc3d192d2196023886491ab012c0238eb291a700b40e848d1827a0bda467ce6702a635ea466c149029a3552465c31b06522c62464c0812565230e451884b0c063b0437148bd8d0a0ad445748bb9ad6051c72b48b98c7e4b3440848b7a2222c12454cf2b1152397a45ac125222509a62ad846904d222ce09b910d252e1a12091c8b5024622cc6a281591cd122d645a814d029205446ab48b59d16052c0a78d4e9167055c79b8d7c824735dc79b8e628243048409148b18316212a457c1371f6122ae0a3814b1a8122a60aa8d72914f29a421d8a6c8db3191436c85ad15e5227e30192ed113d228e5c18c1f1815227e3478974913b00d401c80331aa522460f887ea91032204448489b82d2059c717486580962192091c1231c9a0474730489987020004873489587622042440c0c91101224644080cd018a35ea288c035006e00cc6a343cd879a1442446ce4d1cca05cc6ed488b8abe482221ccdf508723bda443c63f086121f602388868acb15947334121824221f2444c1e103ce3c6a402c8051ff60ed47ff480587820eec7fc45659cbe19247364387806e15941e08386844b08943958804910f012c0248ed090b73cbc70e81671dc11f5e1218e371e9a059c78047ad8f5a1f5a42ac1eb10a9212e42d80608247048c09081191d55212642588488ed31da46b94885867629e2441c1f503f60b1a440c8810186032c6cf48819ae6031c794487b90f637fc05d8d7290ff381c21c8f4490fb049408d8e5290b7168c5f6485390b6214c6ec487b818602f469e487787b6136a43ac7ef0df50eb614982950d820eb41bf48718ade188213ad24904e921be1ff932690d73c3c0b4905a90d316b42ce8a4490cf087c2124865808a37ca431c0bf018a34e2430c0e70219217e78a81671c9521760b781671cb1216e0b3816d1ca921660b3816d1dfd20de2b085f30d064f5c161472381aa20da003c03905ce1e0c3c38723000e467a42bcf09059a3f3a42ac3c726a1214e0b48dde90a308dc11d8ddc8bc70ba42f144118be61042427c84f1fbe07847c4484f83c6079c7be484d909a213c0f481db1f69213e4268fa103be3f82426c1dd03d6079c7d3484b83be07ac78e48499e42077479c41ef83de0732287c69f0a1d211e1a594908fff1ffc5704845908a211c6e983eb1b91211e1f683ef20cd21168328dcd07e241e22efc1e303ce3e0211ac235048b09142ef484385da2dda420c389005d20f60858ece907707548eb483787a2117a41ac4f11ea11dc67b481591b0113663b8845b08ba1364136828106e5094609c80df04a120ae8659091051e0cf44b9481f8c22361a40cd22922d5004e0268012902f0f449584815833a06ca406c1eb006a048c94f48038ae64a5499348018ae616623ffc08905b60bfa3fec07d295d1fee34f850721990a6e012829a8fd7068c0e8454b8aee537c199832f09e6152c47393a70ff21fec36987eb08d91fee26a84d30b2650123fcc5970d8e11c23fac9fb0216288a3f8cf13059640722a5d1250be613cc473857729be0ccc19786850a961fc43f5853305c91fc6236847509aa3ec23f7c6a10d3a1a7c59847eba9be15dc59392d7065e4e9a25dc3c3097506b60f182a30359034e06880d306e51fa631d842e8537) (q (ReplayFast.packedGroup 6 0x1f463ee87d0926f24dc4f6903e8fbb1f746bf81491ab1293e34f8b2c947b085c14b81a492d33c0c0544225808a08922e4c5c91fc9212e030884b2669246648c8ff68817102c4b4486789d22eda23dce1b08e908be23e847b1d6507ce1e7822f03e51f0e0fb81b28f5b219c3d687c290cf1eb47b245c9a0423e2c4338db08b8f17242e38082947306749f340578856015c2164a31a0a214a482e49e9946238224decfe91c5608e47df49ad84fe4f3a46dc6c50d091f0e7b585231ec11ebe82f81691e251e9e42e8de28e430e1403840cb9c6a3bf40b38f4a80e3137c038875901951bbe41787b51062479ca7340cb8dde01c62d289ad0f5e01c42138a3d019e108446d903b1e7e3bbc81a8db320620f0c065847f0e42288c3e1809f0f4d236e21380cf11ee48749e788db13d20cac51187f5137a05346b549e9946a2f4c5a18221021635aa47bca3906520cac4f448e991d20cac1918a0a91d328d418f8b888f5f169403884828de71b84474944e80e301c43b88c048813053c7a143278d0e5002120cb67177a004458f41a78f5e2e2c1a48b1081cb0ff4899407189fe090447b8f5d0d2648741488141282e023c4d6846d22ce238c20483e5005e4f0ca1690ff0c46075419381a5034e293c072924f0de64be4418868d24322fbc55080710849293e0a8832b144628dc9d689fa949301d45de4327864e302247bc08f08e203f40a24241848223da51cca35064a2bba120c141274601e4a0b808f11c6090423681bb0faa0e2420483e5005e43fc51c48f7935a4e8c03b8113019e0c644a140e598062fd45548b4501ca2ff2193cc0117f623dc2ce8bf28633292418c832723b929265778ad3064227a218cca3506322e22202c0e10809291608f8a44948f036c2024a4582523aaa520c12502363b9a202c405272128fe83f8f1108fe41ba4d6c9af284626b43b8c771029a05446e949ed926e3da40a48ea08c3f187c20949b593da28441928ad68ddf4eec38486ef08e226d42364a3d819e024c9728122941b19d4506456582ae05442b24a3b80f63742379c7ef0de5283690f80888ceb0d240444249868a19d20d8c249036114be506852f0a5214ac7a24a3983a60692518c16902da37da442c8850c2d21560948854945f047475b4a2b8fde1bda512c213069a4eaa50ec3d107960dfa129c61104a52836297904b0a5a3d1a4fec34306922c624f1c32b13c527ae5b89407179127760168e4293af097c1aa452fa0a641342978f48938f471c4e349cb8d0e49924e3c34b151127162fa825e938340940a78f3c937b3ae47ad847f1ec526e694682aa936b03ac0e293a7028a390c049843e936713945d749ad935a40fa4d7c9af20ed0ace17882b28c531bb436544598c5241aa229c45908a6020a4d8c0eb291126be5ff8f650a523d824d6d03d0a563d0a247c48f171126ae70681731d75269e43c9204934b2b048e78ba2849718d4224824b0ec5268e0679391086126767518dd5028e3daa45dc8bb1d7122ae4558e0a93032fd45c080111675123e2478c0892c32ef404f8a3692731acc824490598062e140088b3e84930d0c124485190a239ec11c8dde91ef2d0c5fd8819154d230e29a9162916300041f883eb1881207e28283431fa642e493647e193020f041da8e3c8e0b41c484485831fa91b86370816902ce38ca370cefb02da37e2345cdfd04723b5a29ac3db07ae19a225fc00107820ed468942db8d2a1a2c9f582db241d123e0088b42875b30045188b85103e2a8a1a3c2c30e661b32125c24b085d0cfe273853503921b82159c2ef0105094e304842480530094014424986962a120d8cb9d067e2aea0cfc2cb1d0d034e0cf836306ce0d6425f84c301a6144c20340d3809a034c0d8909a8477092412985fc84130cec1a38616833f067c159864504762b741eb90bf1a22156c2ae85610a960ccc0dc8d3527060822159d0bf033e19fc11d8bdb0ab615742708317094a0acc69a83ad118624e465343ad991605ac26e8d30856717dc24788f70e0a10ca11dc645217e067c23285f30aba13044b0419f89820acc0cf86450e1e52840c84237a11608dc11d8e14873f05dc0bc8dfc85bf0eb492142b3a17e067c1ed84c108ce1914261846509e60acc7d281910bb625841b981f300d617c42fa8307230e4e9c19a87530fc2024c12f896e856742fc26e86b30566024c16f886886071e841cf42b3a53249340a2419f8606130c2a990bf09820c0c3228435062e12943b0890501aa067c279926309c222c42898f6d1c9605bc844419f88ca0f5c854857d033e17c415985131339067e482807907ae42a42be85f1033e441c342899d89224b32181c99d092a0c0a4ced0bf0c92267426e897e933b268c38780d106b626724d1c16b11e924e61b286cc90d324e443449a1865a164a4cfc673117126760ba81771c6d24e649c8ad49337417478881731c8d22c645888c293333ba475641d5a37207520b1c60702c51dd60968774930f0464961492f81e624ba45bc8b7130d218608c8860932b04cc2c8480383f2200a382c04d0e0919de1a18676802b031c00a49938c4a2f824c8c30706e5086e70b821b1bd605a46ff498da9e635a217ec34305f9262e1a583430c2d246648c90508fc3020c360875285fb1f8417e49878bee10c24c2cd5d02aa39324c1cd3902aa376a4c0ce3b0776) (ReplayFast.packedGroup 6 0xb2c5a9424385963c42115c11d024a3af2038c72700aa0cb4a2f82b509ba1a1403886fd0ce60c5c1218a5282cb19cc3eb40718a261c9c02a832d28be0eb415a86850ce613745ae82b900e2248c0b280e508d905962078165135e386c2c5822a875b144c393867300aa0cb4a2f82bd056a0ae40388333062e25ec1d683590fad0eb633993a709ba2d7427f887b06e6127c21f89af00c208ac241846d149221c42fe91390c460eb4a4193a1171228d43fd8bd2887f21ec2348137079a211443b843f0c36177c85490ff0316212a24fc0050ce603ac02a829d083e1fa420c849f08da4afc11580a71366062c85d40a79ba6406c83f80a7210d08ae0308ec9296e120c42f814f045525ee02a832d0e4e1374a2f807122d218544bd9313041a07141e6846c92f70154196872700e245a415a945f0d0a4e9c4bd820d148219a24bdd3a7126213743f4846c8e4f1c9c59880cf00aa0cb42b680ef25321bf43eb47279662015419683170e4e0d5c26e8a53034e4e8ca118983135d1c9e5988055065a023c0149417125e0b0c98487269263185430c929b1c8619a2477c1eb03ba078c7ba4847850617e42fa864d0b8e19841e8947a8fd3441c46340a780662152038c055065a01c45ae80a681db162c3f440a780e203b42fc85f5014e291c26e892f081a2e5c238476d8bf217d44d8461f8f0e1db413b407189ba015419685f90bea4f240a280eb1171015602a80710c3e508c2fb85f327a215742ad93a300f201ec2ec8665282e1c242ad855d1a02481457d83290b85187e02a861f060e4f449d293a329aa0dca3ffc68112f501c602a93a500e117269e8837080e3015430f8071069e2edc498407180aa033c03889310d721f5a038c61f060e2f142c9931d09ba01a428980708b1b037414244b599be30cc64a815318bd015602a84dd08124c7c2df442998da285a208c7ed0cc51026691838480ab137402a8b4100aa09763b8840880ab137402a40758d76421a02ac07500aa0d9498f861f06122d4412e828da63e11c212ed177263e1c3c4e192a7091a2e5c0698411108a1ffa03ac4dd00aa45dc98f861f00ea4bf435892a708e101d602a8367234e45dc30f830706120c2c03a8421262a10a45b0866904ba163434240758c3e289402a832f0c6a4c7c30f830706120c2c9e08471263e4dc438789c3172e266c451884500ea211c54b407586960d1403a8b2a84ab1004a2a40558c3e05040a184dd148a0c1c184830b065e2cc402a85930b2e4c7403e806900ee0dcc14287d7051a109c12782550a2e144c25a85c911dd12d6926846d0d6a21c425a4a459662165c02a861f060e0dcc13f93cf0fad260e289826282db22ac708816d02e6261437948ab915629144c149179f96245c7804a57890233da30fc61f14ae164c98e931f16ba4e9c26e807f17060e942044b838aee2e0a30fc61f14ae517c1b3835900aa1f5a52bc61f27a2295a5e4d03f207a14a481c4a5789ba187c52b836713e1295e52b8bc589ba24da5e1c4dd0245295e30f833514ae2cc25cbc3810002441c131461f972e187c5dbd4d527452e5e30f85970c3e45d45984b8f922605644834b618cd24ae4333461f971e4e9430f49c796c224640d384e7134b271c4d24b6185fe28344828a319462415a30fc4dd16c227c45c78b61172e13749d39177066a239c30f9404972f13745c78b61138611c24f5c9eb17992e3e5c784dd16c222e25c7c4dd0a262d849d1826308e12d865b0931f263a164c9d384dd00fe0dd419a8b8391ce436a520c58b271928be1aa8372824f049c5208a2f1e6507860f381e11f052d8698f857712b92d76075856c96af034c44349b581ba23e22e4c815229206ea0d8c1b1136a172211cc2391c0923f634d88fc96a70b3c7db4b51a0363a1c0aa8dae96834c7c4f8c9f1168205640ab8d5a968336dc0aa8e8e967f4f2c4a4c065129236040a98e6e9667478c24e423d9d023cbc0a59006846f08dc7fb8fa9047a3872598c4dd11712c9e2fa91f4870f18d4613866683cb07941c34b15a35e4092457c48d115d2c163988986948b053c0a58d36942b01543e049e387da314a47ec69716ad132e248868483e707cc2c7819089730f0c1de8f52874b0e9450a89e2824f049c5224441878611048db84b88993132c26480828b83170447e4b018d1e2cca467c31b064a27d2466c8cd119d12e61e184b888174cec17f40d981b2102a57fc1331f6126ce27389b295e7139c2728b28863b140418e8a8293c70c8c4f14aef8876027c83a93911b9d2a863178828874b28541d28ada942b0c9418d8329142927ce550832b065227ca576cd9b1e4a053c7ef4ae195c23a1479a81471b592b866ba814b029e353256bc3071c21058e2d181628ecb18d4067876513452b5630c841295634c946d84aa196160c9452a42618c7a098254dd31d1171294e529905c93e3374c81f81531d41228e6e2905d02aa3a522e1c8a3285d0e9618d831f13e10e4e31d83a50b820e4a0e5c1cb0b8650921fbc2ed07ed09be041864d04dd210e5d6801116391f3e355884282c7161c3e7816290230e5421a881095271a043674a73a07a3bcc23e904094d318dc13f938494bb48b487b86110849295e2bb9428879b04dc1e64a539e9a40ac0a5814f1d2a37149ba893084eb079c13a44099b6e102481f49ed8d8e0dca3eecb992691)))) (q (q (ReplayFast.packedGroup 6 0x53c61d8071188d08360ec805b0076000415d83f102a230ec092c07109bd000e01d80ad00b616fc0ec8003217e231a001c0ad036207640018ca5015a0ae40fc855b007615741ed9377000206c464e83eb29f2076402d8683041a531c50d84090a3e0afc0388ca28007016c33782b903f2075c2ad803b0aba0f6c9bb85d30c8a53e410680030a5a053c62040039162000c0008039124a286c0a78e13188204941de91b504210aee01d80610ab615745d9859f17690ae601d94c4854b00ec2ad855d127624cc2cf892c84230fac222420d80b600041c088e1282d076602d90ce8363016c69540ad80b60e12046c03b0c46014c028804f0cfe156c2ae8aeb122220fc4ab8947129625442cf8d2d23ed016e056805b09d626d4106808d0362016c26e84eb00760a949e5821103b10a962fb85f3057108360568367015a0d8c04681b109ba13ac01d81d9a6520d1c030408d815a137401d85f7011a511c1e7842a815b13cc05641b188ce016a056c05b09d602b409985530362016c26e846703b208320d8c05b015a13ac17788f8815b02b402d84dd09d600ec2fb85f30cc6329c2338d311a6a349c2928878815b156c056803b054902b601d855d0ab6174c30d80ad065a00ec2fb855d0ab6174c2f986670ace137433f86ff0bf6016c27d89d6815b00ec2ae855b0ba6016c2fb85f30cce44bc03e859280b70ce402d82bb015a47cc1b381b080b70aec056855b0ac24f9c9e58367067217dc2f9866100b50ce615d80ad09d600ec8bb9446841b17cc2fb86650076156c2ae8add05fe34c469a8d01181e0c8c0df40ad89ba13ac106803b0cfe17dc2f986ff0cc602b46988d350a0a21e2106c2bb09d600ec10691a7225d0aee19c82ba868f34c465385251a4d0ae633082b885df00eca5d42bb89d6137415d93cb18490aee2fb85f30cce0ae601d89a71a62347c2938ca680b734d401d800107021a0c2ad855d12360b1402d8af6856704f400942a58aba174c2ef837484230aec0d8420d807617dc2ad85f30aba199c2e941d9a6ea00ec2fb855b0be6157433385d315e907562a084de836300042ad8d011a6a312c3e48cbc82230f5c2a292b080b7340463882a5197900ee214805b007604ec2a9803b085207544da85f30bee199c0d882ed0222016c33f86830ab615742c486cc8363075401d8429132a06c20eac05b007604ec21492550d0610a402d803b02222e8400083810be615840d882c1058a1b2417793d6836304442fb85f30cce00ec02d842900020e0433f85fb0d06156c2ae85610372469c387915512060344366835f04220c5438081b08223044401d805b08522472088c03b06ce17dc2f986670076016c214867f0ab615748d3836522aa1b3201dc05b03aa00ec106846704b900ee02d81d5026e1304106873301fa04440ea805b041a1ccc15c81d90aba157c21484c109364ccc00680010076119c1a383b5057a0a741c085f3082a1adc33f855b121202344dc8645056622244278cab029e30e21a3cc7f19350ace00080390e3a1e241738cd51c26091a106c95f03ab075425a803b279616fa0eac5bf0a96137401d85f70aba157c02d84c109360f5c33f86830866013406a820d066a0acc1a3403b80b619fc01d86cd03aa14e417687328a73075433f803b0d9a0bb499c41d580b613040ea853900b507560ea805b019e22da01dc05b0076130429c403b80b600ec27d88b68e67119c6914589857e07e48aa403b83aa016c2df84d509e2016c1ed867f0bee17cc9a4803b0cce4b84054449783f20afa02dc67f0d9e016c21fc2ed0b2d10a626784eb070908362b0855f028619f20eac4dd085106ae077856c834b145c0d593d1035610fc39980eb09ba023c02a820d0522441c2369397043a066424b8071243a075439f8589282e0e2442083e503491cfe0388374841b1ccc26e80cf00e21f74a11820d0e411cce26e8071126d1c9e0388370887f06ac047807100aa13740a293a716ba007414a88d908e21cfc09e843e8e33376c0a98d3888230cac89f9276879b01844b2859f12d508361e6820c8357137412e807183561c644ca80710356015438c82bd0822156c2ae85d300020e041b3891b2706109238cc0710ab6157420885d3035601548d3800107020d9441b441180e206ac2fb85f306ce45dc8d384108bbf17dc2f985df0cc5188e036806b0fd90ce66538c71028e4f4462541d983b2324c08e8c7283b3046c0928c78835701c40d58ca7240a062c43c41ab8a2601c419c805503b206aa19cd4f529ee46ca0ecd32d00020e0434185f30ac20b0c399936f27ad06ae038867f03563a5c0568055065a17dc34185f30c460d8c8f9827f06720b0ca3581d90cc253e488781a71a0907660ec808d0f32108446384bf10ca4ca438c88d68c4701c40d5861b8bee17cc33183730bbf53dc33341ab8a2e01c42fb85f300aa0d642fd81ab0cce108412f94988827137445140718a26145c03843ad9b8a3e6410f8ff6814f44ac238407180e2015419684dd047e029ca2f8470814f0154038823f09ba029c15a8470814f01541968071047e4e9c8bb84dd274a0d941b3835b06660a74342861b057a2d6447c80b908da177c1d68005014e104c02c89c68827104c2bc82e48bbf4e9c49885de8c3708fc39745df8eda45a224fc655172510fe88384da875b03b40c842c98592) (ReplayFast.packedGroup 6 0x16a60498998855b1304156454d8bee167a258c5d500e2537a21ec32d05222452096c12d0ce6043c14a82c082530f0c094871c847b08f479793b11dc210f4804817502ee38747fb80cf0962369474081530a9910f611e8f2f09ba401c2d48e1d019e024c98a8da5087a055474045a989ba401c11e8f2f27623b8486881731fee0d6c7f6815702b23a044ca8da48b4f0ad41da454f857a0db22a6c35b1fd912c60ba8e1d016b4c5405a843c87ff12c41da423d830a08f4770885b02d640240678da5029e0ffa276c02d27a508f611e900902de387407785a701260614268c61b028908f60c2867309ba08f21ffc4dd200d02a606d83ff0151131e278927288ab06540c9808287d30c1c74841fb898e1ab41f488f30da607ec334845b08ba09b20fdc4c707d21b4c0fd86ad11e60bd427586d509a10fa628484eb098e173c2e8854d0a9e1b447bb413589da115409a86c30b52135c53580d707d104d62678a6b09da2ddc09a92fe89db534422a84ed099e134636983690aa91336260944c893338541668dfc88c3042c338444989a2133432640e18a2e0d741ac83610c7e1a6c218843301c20f2c33743019f721aa444386ce81b30364a1442ab88661c8c215424b868a20f2048c449097e186498282a7049602442898e1a82c7221c91840f1a1a22e940b189b3175e0aac56f8329143219dc411881b15c64244865830116ca03c45d893eb163903c60b18baf15be0ca41a78205175a015498892b717562ea42d186970c4a03c4408889e864b1aa49b343018516081c18042ab94322e940b189b3175e0aac1968b6510162ec4192816308c22eba155cba502c626cc5d782ab16ca202c5d88b1d12fa1186343868d175a2e9c36d9230864b25f458e42aba43a2a340b18baf06562e944d984b50d260c945d882ab15410c9690e8a8d069e2c7499183450f910aae2828ba482c728641558bab0a962eb45d281631762181c192833308c22e9c3d385ad0d2a4bec148833713b61262192c16317620aac5d586270a962eb45d2869515be01541928505219a41041978b648557152c5d68ba502c62ec47b38adf26062d9440f8a1882c7058c97b8baa82c746745b2854b175a286418f8b1d174a1914443816300aa01c42308ba70b5a410c51d8edd0556065c8fc416395ce2af4546816317511f265468b1d228e20ec5d447a78f4e2d9236dc9210db6221c5d547a7963a210c350833d051e152c5d78323136617869ec882b0bc11e6646087168edb1ab41da473f8daa193433344438a2a1752134c8e304d24b4a177c4eb0885077e17781de8aef0da43eb44f98c2243da1f0c4f90dd615dc1f084d117e20ccc27c93a70b2653aa399c82f24b90ff61fe83cc8e3f1a1c4754719886210b431d849a8e0307c4a0f469b86de0e741ba44f5a19613d2342d05f1e9a05ac78046838492221211dc23b0ccd19fe2de91d68cef28649138ade8ce31a6c933466fa5de042455e8ae7069e426c9d383b10959199638f8ec88cc3426c43446538d72186a156c6ad0d9e0ab41da4641923e21a2311c35d06c60c5230dc99106e9095619683708003000412a45fd8002194a24fc001093d17ee000876c834b00040d245f780025152265c0010995036600080d88be7000447645df800222ba2e1c00115fd16fe00088da81cb000407245b580022e52202c0010809092e000824a8b3f0004a44423b800208ea2c4c0011179160e000942a8acf00044ac4563800222ca2b0c00128710856000821485f7000417d455f80024a8a2aec0011721156e00094688a8b00049634539800245a2293c0012301148600093c88a3f000432044fb800244e226cc001278112fe00093c2896b00047ae448180023ec2222c00125310abe00082ae88530004989440980024aea1f8c00125950256000809487d7000488343cd800217f21dac0010d090e161918a9c87030ba417586d4868f189c3158c1a867317d42fc8660860706fc46042ef86460cac50942bb871606d2046c08d0eb90ae619186770cda19c46f242a585da1b4c91782ed0d02200c1614211865a4562106c3492615077e5cf831f14a107663e9925e839716943eb41b181fe04fa0c7cb2500222db209ac001026a3f4446d41259aba3ad41f68eb082371e9ca1940f18c4a525a056c0932589023604687d0814b1bc44c5408d82e205e438c8e02807f050c14b803e80c70004926405b89ae1362021c0f1281900ee34a88fc801b18f40e5400b808a002a001c0c10ac500060568003000204ec0ec8552800700340018aac801b016c40780030362076401d855b0aba34d443c84e70b85000e0ec80ad00020bbc3874001807600041c0855b0aba1584001806b00a2014c311800d23ee32944c481b51931003600180510076188c000805b03b20e144888477008602942ae855b079a046c03183df009e0034046805302a2063c0388a568237139415240a58006013c006803b0c46014c02880011912344c08d80a507be018c24040a5800600ec0ec805b070a244423b8043011a13fc033801b014a0842021c03b0c46014c25f804f001a0144021805b000200e46428ccf1a1e34a408d81df06f2160c181870a8007016c0008381000623742da805b0b7d000e02d81d9036216fc01d85b5000630cc0ac81251929000e02d81d90362000c2df85b5041a1484108c03b02a2)) (q (ReplayFast.packedGroup 6 0xec480093a6820f35a46ce8da91b7a011c08e81e705ce1e1c3c5939d0f5636e425d84691b7d028633984dd09fe23e406880df136a265498f8185020e3b6c77b8df102fa3bec3a6815907de42dc77682bd065a263450589fb05ba0282083c67303c21ab426e86ab11f2037c98f82ed136a0adc15a8129020a041c59642b5856a3fcc7ed815903c63f9415e8f7a856b0ad40f381db1f0a438c7d642b7a09a3fc40ac82b520460af47c94129808e00cc33981e109ba23e405c89b5263e45dc0948ff302b20fbc7f2879d065a0edc9d3937b1fdd04a602386ad05da0ad409490111f0a056415e900c825300cc176829d0d6e0b9c3c38789273a04a42a78f9108d23e5215ac21f0fe9078647c80df263e0bb414e854b136a04cc4ca80eb0d6e12d426e8145076a021415a82b711d236c48118eed1fca078480690251f1604741f785eb26c912062ca84270f810ad634082b509011a96085939e8cd719ac1a48345155119ae536834b1689008601083b48c2f1aac1da4539a76a48cc50a87a481431cb405044fd828600ba221c61d0abd036620f80d8867f35bc6a181671b010cce14c83b484174104028cea302a63752018c4430416014453e803121a229fc254833f15123d9c1998a8509fa2a2c93f8a81277613844ea870914f513f601890d114fe082c221833f15123d9c542805114fa12a44438bc1139e2bbc53d4443a1a229fc028850314f90cfe19f90d114fe139c0188051159229f219fd0d114fe139c01886870f9a461491d89ce8417014453e803121a229fc2548a590a06062c105833f1511082e86880310d6e17520cec4e7200901460288a89033a110c545419d80a22a2497b819d00a24f94544419d950a179c53f8031033a20c42829494833b014454480310b4629fc23b91e715c61f1c3fb90c326d229ec4e984fd0e122a0406988de80a301443b08a7a80a3434453f803100a22a14271843b1326179a028ca8f00a24f6c545405180621a543438051105e20b43da918523a629ec27890f50d490146a5083a30a0a2302018d0d1150e152c5448397151629fc0188a850c2e19ac416918507c500c65438a7f0c6a152c544839715161414533925d105a46140188a81115a024453d40318c2a00c410585c5071e4e1429c819d00a2204c80b4617872e185a352ca8109ce11e2036c14300d9194645581791529175602a85d48c6318ec60945678db2071a137c0d50acd005e00b863104de01e432840178c62116c00b469782a24eb233ecb2704a243221f9c4e707e519de35586cc8c5b0a0c13640218286008400dc01b0c5919be00d866e89e7006c27944498036112222ac01b08a90e0600d83808ca3006c39f464d8036211a128c01b04a1170600d85c08993006c264426f803609ba2e3c01b0b8d18e600d94b088b3006c22c42df80360b7a314c01b0c51183600d872088a7006c229460b803623620aec01b02b9135e00d884080b7006c02d44478036135a1f2c01b07c9101600d8446850b006c5dd426d80361bb210ec01b0dad04c600d86d48107006c360406d803619f2035c01b26d501a600d91a080cf006c328405180361932027c01b220500be00d802e809b006c041401f803609b200ecb3f126d006e373804d026201a4033860d032e182c00f801d003601ac051828500a21a5c0278101096a1aa4393405180ce006c051804d0dce01a430681970c16007437e8307096a04045e1404d8c1a087403686e70c16007c0338051009a01ac20f84050c7242b4142406d80d2019c035806d26fa19da10ec21d0d2f137430546778dce01a4033860d032e182c00e863909ba013c12a81008c731834033860b0dce01a40cb84dd060e0972027c01d0036013c0a2416d89ba120a027c04d009e048c183816c8c1b142c305d0d10d4915ee4b99084803f1a5c00f451f82b2182a00fc01f009a013c434401f8cee007a125c6b50969007e00f824b09ce13a45cc892684971374026804f0905014e0b58e04803f1b9c981804d0dce28944508051009e007c31c92fd069e147c47886b10496256a00fc9c9009a1b9c51288a106961c744df86950c5e21cc0298051003e1bd42bd86db127241242cd899712b61a0430689771062479c85388c5065a276a37ac87300ce006c051806900a2013402786f48e3b21cc033801b014601343738a2500d2014c028804f0eee1bd628f8b991282027c69d8d6102ce05d46b88d990a16065a373c01d00360512300c5010de22a0c3cc44638c02118a1a9d081156e41c2098c35302611b6e02980510b6e15ea28fc8a11352070c47841318262147a368c52913d11a960348067009a013c0cb88688d2f01a403381970cef013487242298b7e08a2338c6a50ebd184e35686128c5b03cc49a81448557386c15544f58c5a13d2337c6c1076913d635281c30efd136631984d889e70a34390432193c20c8456641c789e6071c58386f50dcd13ce0e384f3160d071e86884f514c601840e38ad900aa2b9c4058b0889eb19bc17f860300c2071c56c89d109ea206a337c66f161201840e3880b15b119be319918715962ba4338866f14c519c602a8ae68cdf071c56c833b051e34cc3c891d517b214dc3578afc8c0f2a6c2aa443990fe226c21c43af81a20374228863500f201ec5b083af0e8917de321856a814b029434145ad81a223e216dc2db05fd) (q (ReplayFast.packedGroup 6 0xe3c1c680c314be12d493980758da6000c0ef823302b2406c03a907e81870d8451c93e7200200a2060c36706d20b1c4418963071e115205dc367274a4c7c27589f081730d9c00e40a981520c8c18f8a4c815328441958b9a813b1a9c3bc4065884609ba01ac0830585007600e800301863d0a001c01d04f2000c01a8e2d018202ec05f90391b6e3fb403280d9015211ba032c1e3006b033c00e8db7018a3fb4063903904363bcc210904106c2027200ec01d04f200d481e90390a460944820403580ca086c13c903d1de602e4819847f00063a3c15a894301be516400e851b01ce04640238035036e40bc04387a30f421cc43de80f903fa12da01ac03524d61adc08f40b980ca086c05c42b580ca09e481e821b077240cc05cc41928b1019600e8279207a0adc8208523207201941dc82b480cb09e481e801d056e410429190390a3a40fc2928f43043629cc28d841d084640cc24e806507420e6c043858106ee40bc1fd82ab1c86185405c406584f2086c15b8a73207a3bcc0018e8f01ce046401a80470f461e8439887bd01f212dc032900f05c21c2a0dbc3d1036d0ade00e82790842094626e8bc883c3006c3ea41b783ae078409c804c803b09e481e821b1de60074539847f2066109c00e8279043629cc1c8800302531374086d3a513e1007610d8ef3003a0194716894302e60ada032c00300ca033c08680d113e214f4a56410d84360aec779401d803a09e481e821b1de6000c7478119006a011c1d3900f04f240f410d8ef300063a3c08c84b30f7a1efc39b873110c20b649f6401d84f240f410d8ef300063a3c073811907860efc1e383b9036e40e4817904320660074128900f0252043439c8731059a485c4c342cda64e21bc1fd89f08253086c77982cd02523f0215dd04106be027215bc35f205509e615b81db0436000c2a0854728b2033c4f841db83b609e20f1c21b28b1076e15b813b0006164426e89f080cb000c0678064823f00d48cf80550e6a4e4a05cc21b1de6108498a842320820bec04ec1772055005678180f080070adc001903901be0272001c2b700064e946db4003802a03ac15b82bb263e02b471680c111f2150481e83c304363bcc08f851b03c640fc099804700660fbc001903301720f2423640b9809a075c3ce4015856e0aec0f1903f263e0a7400a821b1de601ec05c80dd01a2035c11e8e2d1b6e00cc1f781db08d21504817823f077a1adc176900f023a079c00341db886a086c7798047207a2f2408f83c3000640cc8b883b103b61e7215dc2b7208203ac98f821b1de605d471680d10159078e233821b03c6137453941e3856e4344235902f132a36dc1f6801509e203c200ac2b70266086c7798477057640bc00a903d023e11b42638db706f240e406381e30a36278a0f1c2b702660aec00a846d06f240e42638db704363bcc81e811f205e11dc0cb80d11c5a078c26e904086f315242a941e38176148c4f14015857640bc1e0848b20660de41f5848d097a086c77985df0ac60ac47c7900f023a078c15b821b1de6011c5ac8995207200546db43c1897a09e615b83c104f238b21e0d0410436515a15dc46b217d0ade15d82b683b707a40ed90430b1e3f0215bc25d09ba0ada1c8c21b12850aee10d80cf12850ade10d8ef31e8605ac82041eb819e2522061c0c303d636da10dd3b104364104a2e86b90d350ad620e903284f30344387421ba762086a0f0d00f03c607847c7421b8ce62f120fec6b7053a01520f5c0bd019e38b20f0d00f03ba07ac7e08801208506ee2b8812e836f0ee41df903306fa40ba0d0c2e90f1a0afa0c4c4f10c3a0e449908279082a103489380db01460f649be80250bb61354a0c80ff08dd05f624a83b482cf19143ab4157805a0aea094c37d08364afc9c781a1079902860fe8068808b3a4c72a81751bbd00e68138eed02ea389a01bd4cb0296055c79e401981423d3433980a1003200dc0b38039020e04a43568605263a128421384dd008904a62a5803702ce00e40c38189020e1adc26e80450842033c6de94e51b8236c4196931d1b7e109c6dd847f088213a45e9404581d61b8469f81511c4e0cb4980403981d62d740a280931a7d00de0c38189020e35a406784dd16ba023c37081511dda4f44497937504363b940f38045007200dc77a8ec7065a4e5ca0b81b7106a06ea022cdf1008a1adc0948ef9263a11a41f8829d1dea21641e088b4825337c4022808f23760f0c1df8439272e3bd2083c107025205ac0b78d69019e37c2094c0cb019e370a083cf4b1d5e35e40ba80cf1c09006605086730d6e041c00c812908ce3d340198189030e05340b59027019641549ba901303c205f40f381dd1fea3f1c0f2c24f279d07861e183b9209e1074823417d808e1a945554129803219cc05081070252053c0b59058825302847a640198ce60284083804709ba3d340948099006606240c3814f0de61084a2f904d061205f498e846907e20af4822801910d607947cb417da6ea404482983c320a6061c0c486b708da46ec0ee81eb03c63f1443588011f2d04a604c94e51381041e757814f1df613740a78efb08ce053477680eb1dfa05bc6f88093028a041c84d86430e0e3ddc78187850a0e2582083c0771341028633986b722ee4c7c4ca88f9136a0a7417680b901be034408380a10f8210c421685f90c76) (ReplayFast.packedGroup 6 0xb3c7d140f7a63e0bcc0ff91a700f20d941af8003274a0b2c16882cd22fe0b648c8936101ee25d216cd315263e4ec44f989f126c200e4104c34904110b3689493610dd50b2e1af80030596084c38082cc859700a4001835f05b252b48d380d129aa0b2c12d81d10dbe1aac2b042d9a63e0074168c3a509de27c2166c00306be0bdc2a582cd283e084c05042cd85ee152c13080a085970d7c00182f712e2016413080d1009a00a41c981d08593073436f856a84c3000c1af9323039a0744109826101a20e4c02642bb873249ca15bc7e712fe0bfa141c28909e90a062b3840a827f426c48f807b1129046ea19885d1bb205ac08d4135a64600a2033c02b0006019c15b84490349019e140800300560adc0d281350aaa04c432e865700ce000c4b68363027e03bc2a64067800600ac15b81a5026a155422d82830c720a0409886570cba019a15bc13509bd09fe070917a826b000c015813504fe0a0c15b86730cc10ade001827f005604d49e893cf03f60d644a441fb8006101a09ac4eb0349016e0158372809f111c02d84cf09c204d42aa845d08b607ec30a935f009e11c20fdc47108b2254c236405b899e138435e81fb04f611c42e8932d056e0aec0988659026606c402d852712b9016e26784e108e209ec2e882bb026204cc2fe82b70e22016c1ba830506a90aee22382ee856f1384267847104f6197c17780dd026609b215ac37b1df10a6e06680c51b9909a62f6861d04d109e634a86ef292909be29693ac84a31ac497e424fa4620e9211cc33d051e1a842f04189962e06220dbc29b003503061ef854b0dd60cbc25883e12202239c87d93a7018103de2a1805481830b9403f83d30b2611c2050c3350141025631a809480e70bb4015807306ea179406c407384620bb4196802b00e619a4369802b1c9e0d541b9805b123901ce196831705da00ac727854b0462166c2e285bb06aa0dcc2238073018206dc891882701ee527c6068c2304722ff207bcb63168a08e45a74073865a08c401582ed1c9e0d541b98447018218bc18b832d0b3617142dd8231055a00ac1768e4f06aa0dcc223854b068203dc1278073166e1fec502424f9686527c5fd40f784a603da039c5bb0fde18bc2cd824f1cba01cc5ee82dd0a021e5a127c62f0fca44f485b882f05ba523443a423989ce022a0dbc3f9018306dc0608e4f04620d5405282391c9e2c6c1188355014a00ac12785bb0eee1064334424f846219fc1d14239a0be393c5c5802b09fe140c1288b7e818306dc7278231014a00ac31780c104722c4412790d312ee13fc5ba82518ec614e2127c02b106220b4571918500e619a436982ed05e60bd45698453299a2d9a11cc62f0462393c052802b03161414273925724fa20c4416843515c64614507866908f201cc58940c18c5e06dc727823106aa0294015854b17122c640c58505018220c44178ae323aa01cc33486d305ae0bb417a8adb0aa60a247a58f2705a2108411c41b79c9e08c41aa80a50a961304127862f036e2e2458c8b7d03161d420dbc54b1c9e08c405283550982093c8e184a5036e13a4273809116cd06de1288b1116ea141c0db42518316141489b9256849f470c5c58b1b17462dfc2738503036f042c77d84dd1df9045621a85bb0cd103ee31a93848183141486940b980560cb44aa40738b3616ec5c3402b812200aa025c66b003100ae1418281017200ac0db4049809601247e6402b80fe03ec039800305060a0405c80c108e61b4c09f85c505ca00ac08a40fb85060a0405c80c10da6196c316865500cf03ec2cf854d00ce03620dbc0c1036d01d609c807484870d742bb4037806e2c52119cad70245086e3448b2283df00b431840d986da000c1b740c389323892060c4d309aa013205cc283003e173c060833905ea0d741b180b926460c5434080f30c521ee427e40b985da0d8c05c40c18506113400f407385063ee400f85cf00e502e62a580a080eb04ec5b54003818201d41b3836906c2000c8c880c303de0152001c0dd00ea23e4060836706d20d8400182c127a21a044f884dd0e05000e0608367000602e45e888cb01b107be1b481ef0266084206cc321158503061b380030172030406c81e284130d2c10440d986d2037403a88f906ce4564060800301720d8447b93a513e61414022834b04121f5406c805500a1082653b83290ef903063ac836906ce037403a88f90182000c05c81fd919e2efc4f041ef86ce0da41b09323243a400414885e3057e163432693e68183220c06041e383c60c8c94241e393ea0cac58c41df920216620dbc62d0da5067e3f8905e823f4174121901a817302e4099807524a9039e1648916818342ac3cd40b986ce0d8405c8003274a011205cd3b106c20da41b380b90182039c08f40c38d52030c348411f96a63baa073c1ef21be4c8c8a382090d05030605c80c081b32a4c34080c3880a1b32060c36927623bac1678fb7049e05cc71240b9817203049d882cb274a054c6b740c1818201d406e84f681830d8474a8e5b06d2067a05dd01520ae1aec830407580ea02ea050c3a5003901166e281531d2900e601c804502a6370c69f81751ad101d627580a100ea11b2050c0dd00ba075203ac0dd032602841b3936d06d20d84060846b08d2030c22a85e305224e9403a40c381ba064c0508369018211a4235836726da))))) (q (q (q (ReplayFast.packedGroup 6 0x280450285030c7e145c1ee8a030d0e139c56481c929650a1614280c113f2281418d89f709c6474c41287150a062b2218dc517054d06760608a0509ce281c4fc818b033a1a343438425140606244fb831d01f628020cec0c1140a281c27389f90316140434f91170e8228045648a03033a129418d809113ed0c6e0608a050806206c84888c10f5227fa134c4f104d10c4606083111812140c5f54311818214142838bd281c30474070430597be2a7c0e18b3881834f9406042fd87da03c217dd0a701010bc634092dc85d72bc42838ae485c3187c173412b97b2145c357812a858b1e5408585030316296a145c6ab03dd0a167278a0281f7019c07d427f867a4f8c85c87e284eb10e429786d10de508ee31b823a84a3024c268424ba89230a2113c0e70111086610c82218f5e3daa10cc17702e23af2007d3b12542003a0d8c0eb05850686275840882af04f4364887681d303a41ff415586920d0c586413fa82e0552098cae70257042431f93a7027e04562188aa509590386062822104e903062a584b0817328dc03089fb0022282a04ac643042902060608b4901024bdc5a64081812a2c4c8688b3b0102202c5a74081810204c204ac12b21a22cec0408b2f01822d2405c8b2109c649a440d9091012a09445a7409581022cbc28288c1012902e60408761165d02060708b4d017202045a784e70a021a7c08a8d2f169504560708b4d017202045a7811510162c4a08ac0e1169a0454095c32b084904560608b49017203845a68081169e019c27385010d3e00741968425158e20a4347862b222e2d1c08a9196810303845a680c11692393c5a586870342166c0ab843502561f348c28080834303845a68253017212a434c84e70e3d04ae05c80c11692393c5a584a9025603845a684e70a61055e0608b490cd2145c13f412b8a0602e2070c54b01822d247b380b90a361752060c0e1167603045a781a115ce29bc0d88b2f110e140c0959081069e12a45898157169506c60608109169d055e2a5923102ad06860608517169d055e5a6822728e62b1a095c0e1167603045a78645228e2d1c0958b4b0ba6168c84184a902630424597412b81820c945a740e181822d3c28692ef01822d3c2868ae714de038411e826b08490306098812b158e0304589828b06360bf428293e5167504c609580c11626189c5a68227057104ae3138157169a089c15c8b13052204ac3438b4b0eda43440988b3b105a139c8c292790849055e2a58b4b1b2a2cec282949510661c545e094e9164103060608b3b158e055c5a6854b0ba9055e28286270c061a3c19492f90ef61a7404a8b2e81832b1c0ab882d230a03042578b4c81830dac59084ef0181055e3a58519165d04ae095881b21224874537813102ae2cec9228a4b1695055e90e925714dd04c659790d115062cea095d4b309ce02e68688b3a812b52845a34081884a0cac52e4017802e020409582eb036102060098017121a020414880670cd201b404a80b90332183426e801305220ed42c5946e8173004c00b80b90522019c33485d907aa0f3c23684730ce60ed435a84dd0939025600980670cd2185420b85c68103004c0338b27069e442a036c08100f201b43a940178522004c0338669002e04dc23380b909be0fac868887680db01341428496802f019c29a80b90522004c33482c1058a1d4c09e804d002e098c265924311861cec0d7837f00d9005e0098067164e426425e82910cd20b0409e80b909d60a443a982c5049611d400b81572535010e06a85270129004e90e82190262004c148804303420b041c082e10c1a247c177c4dd10d10b86001835f0cfa442a0d0c451089e11340d080ff0099068614881a085bb0bac174804c8343469c0d0421985220d3c84c80d90bc64c6c175804d143a0f92098c13104320b7406f845d01aa06040d2886885bb086414882dd0342113c2a942dd84320604009804d07a20f2c24e84dd08d90b66062827684330bac06c831105d6084409984290c3504ae35c812b22b105f6210841d093904c609882f122b204cc05c413185da04c4009826d0da504c606f80b880270a4410c908f07ae0a4410c82c1027a0b140fb804d01be004c09884db07d605f44344153823605240a9943084330a4409b82d908ce0b7409888c707d6137a10bc219042e057216ec2912416068216cd20b01710b46109941e859f09b433441398eda1aa430640f7827203da166c4b5274e19ba165c4ed264d0986001823c848b14a46e742098be2271207bd3a5263e0d94104800301ee19a41228261263e1cba130c6c90a820152122c0f7059a000c1af917b0cd207fc33e91a5263e0d9417b93b10489087e052803884130de44f840f786be0d9498f82cd043e152c16593b101ee48fc10442458a9608220aac90b1226054c00e40f7843e4c7c0018155048a03dc16742458a86154a07bc21f02aa4c7c07b850d0006154c26e89750d9211c207bc36506be4c8c3e1821f01ee0984165854b059a4c7c001801d047a0914022823713e60d244e64209803a00e410489f2859f4e9c26e8975036e08a20aad3b106ca03dc165854b059a4c7c1af800322fe0b3c99182610f8613740aa42cf805213740e687c302a90b361b280cf05964c5210fc2f701ef0d9407b801c82ab02245588ec5059a087c4ec885102aa38a2166cfe51db2) (ReplayFast.packedGroup 6 0x4ec92a804506be076c0548031021209240664031a60e46e401840cd8276495411e866920a2418448c92a1019a0f140f480891e02011c92a823d020a16443278dc4815308f43348109015241448308919254203341e281e90112224c44b8f01020a1d52054c0a522160a441f584cb262a4f32035c06b06ca04ec92a835f015201e4068825b01424c8c16440a980d61eec1b2804502764954334835f094a02a40fb81f105e645744b882d1003a15e40fe83d306320d24830891905b60a02054c4c911a101ae1af8365027649543dd80450cd2007490e81e30152102c1a489188017002c19183fa808b07fc1ed813b00d61b240ab840506be0a4c7d2836505ee066400e91470d660abc53a8235008a08dc0ce429383fe103436483af02ad037606f80dc850b3bc481b902d1b6a042c17e404f809e067209cc6810d8e04e213ec881084221ea139c2ed01ed037606e80d1070d09c6176832d01b109be13e80b30bed04c628b81308473139c19182388433086434241bb8cd206ec333403786c600da11bc3490815086ea5087ea836f4e9c9c694368307263c472415586b208f208bc50524f9005600a811709fe1c345f4850502a9045e00a811700562fa208bc3c30306018427386f1022e10445144183802a2ee45f483c314520cac30881b70a16060a0dbc213078612fc2af82ff0c3a0a143468bd68307190c51480f11346462200acb7b036e0184514818317d2145c59a8485002906de5bd81830e362fa20c1c3c3101605568688060822f2fa49f58b3481f70a54149808306fa135a05ed4230465013e04f834080630dc498a82368057145c978400b961a0cf419c8b7300562da4346800b21a22d9c313860900620e8ca5080f107f21dea018c33d06722dcc350802b16d21a3400590d116ce189c32285810b3a00c407886010e8220c43e3826f08c500c623b90bf09c211e4154882326d21612005c04f16de00c4118800b21a22d9a005c33916e60d2419e802b16d2182434686a111f64fac282882f1066272c4f787b50e9e138485f80f109523b7c0858a61043616bc2d88183090e02f41fa800a80630ce45b98349067a013c5b7802b16d2182434686a100620d54317916b27ee20c4417831715c61ed4a0183a301b20b5c35f859b24c603c49798806809f2db419c8b73009e4fac92e8b6709fe113c2238550809f00ac5b4833d105a461423c804f09ce2d9a015c41516de00ac07d8b6c80574344015841516de045c07886ad0c26222c0db411796ce0ce45b98627067a180c0158ad10d1e0ca43bd402b882a2dbc1fb8a09082a2dbc015859b0b8a17342e5833916e60cf45b68a090c221a8408b826702aa122208bc33916e60e8c19e8b6d103200c417686110c5623ec47f823d04e609c41068349106245443e383950c9610d41db93d50166013408b8f6f0f3a105c078402b882a2dbc20d8b6d0c2a18d40158662883710545b782ed083603c420b827b16cd106e20a8b6f05da133220bc51b06722dcc19e86450c0220b48c284e724f1105620a8b6d067a2824308833916e6055419c8b730c4e0cf434386a107f24fda20ac33d1412184419c8b730d0e1a8420a85b7074618ac1a4832b27ed105630a8e9916ce0cf4504861106722dcc34386a10692141492392d101e20cf4504832b0c6a0cf4504861106722dcc34386a109f24fdc411881b0bd2486484890a50dee113c2808b6687f30cf41958a0886730ce41cb8b6f07f203c425485030a36145c586810b0b4a062c785823f09450fe61fc839716dd0fe69ed8b6d275e138428a86b1067a1a1ca59882315c62c3489d80310b0e179a19ccbb916cd0b8e25384ab05c503a620a807b026603a40ca84da81d3119c20a80d701be11a420780dd01d217cc42285890ac6007411a8a0906460ce2074c4150d861a0407484cf08ce11a406e80df0d52035c0c28669081e211407883f9120e3c44085808887f30fe458f93ad17790fe627383f9275a0db220ac8f903ab151c0ea405382ea014a070d01d1baa0384789440d87b604f4026424b86ce0a3c1bb40c18182092a127c0c1049d028606080a08817030467c41e38182078a201c0c128910d1e060834687ff03044fe43fb818227aa1fcc0c115e50fbe06089f287db03044d243e98182123a1f0c0c111d102a606080a887bb030447b43d78182226218cc0c106310f4e060888e879f03048bf43cb8182305a1e4c0c116a90f1e0608b36878703045f343c1818230021dfc0c116050ef60608b428763030460443a7818229da1d2c0c116c50e860608b88873703045e9439981822d7a1c8c0c118550e3e0608aa6871b0304560438181822faa1bdc0c117450de60608be286ef03045ad436f81822ae21b6c0c117990dae0608c2886d3030452a436781822e6a1b0c0c118350cd6060833486bb0304566434f81822c2a1a0c0c116510cf60608b7086730304510432f818228d2190c0c114990c7e0608620863b293c97c431b888a051426e85a8850b43dc40d90910e96083459a41c987d21bca0cec19d21a227ea0cec19d021207220cec0c1140a281c0ce880b13e90676503850501822814142882d1066461438a819d13ee139c8cb8479086a20d4212419d818206744fc8a0523a62394501868f0d5a12d44f04285833a27e450388c1294227fa0cec4770339072606089f9050a)) (q (ReplayFast.packedGroup 6 0x1ab4289878f028619e401f411783460dd2066c0ab0dba459440d834321220c0a060c1891eb102ae0ef80ab01821414084836a8157030428981db06de03341b580c129420d1c85f84e1011243441a490d3078220cc0c5874f02fe02aca218435022d076e06080cd06d652841b0869d24b620cc3a7883115c60d2c1a390bf09c20224868867107820e540c5817f015610b421a927c819b0424060c37706f203341b590d10782140c01590d107820d9c0ed80c105fd03361bc81e103c603341bc85070d4e48741b3824b03ca062c1e087cf068e433419041e5869229843a8874d0bd250220f1c34906f2141c0f18361070620cc3a790d10782062c53041e386f2078406686ab06f20efc14483490a0e042c353863d03ca15fc1ca81e305a60b5c0f789ef250e121a0f7c5070e65078e28381e283cb0efc14483490a0e06f437c81e3a3aa1cca066c34906f2141c17f81e3077e11848ea882f0199078e0f182ff243a100a0f1c37903c30dbc31787510316077e86883c08183022417c83790952030408586a703be121c1ca8321040e14ec05584ac83bf0cec3db90b70fbe0c820edc32506a204aa08ac63f0229068e06380d8826b08441aa411b933237b4150811a824b0a4415f40c786b2000c0638949126e50a426e8f02818f000c1ac839d27a200743b8867305dd013606c804906e5007e06c859701ee17245e1400d801a0e4c355801f2262013204dd2f31465021ea5680d880ef1004032402f89be0c5c04980eb028a00bc48f841d08d60dfc0f0402f816a19cc10c84df012602d423384eb01d605140438317013602dc03b859308d61eb434d80c70fb629d41d491b9147a00ba063c7f506560e6c08583bc81370c5c04980eb028a0c3c3ea4087816a19cc0678d6f019e19cc07581db029a056475c846709d63adc04385970fb63a9c781846b0446026c75a81250a46286a04dc0d50159021e0a68673019e056475c84671d6e13ac04980eb006605140ed8127018e035448f841d08d605f410984fb11aa3acc1178eb108020ee407880870812026c3d081350e15031e0a681591d72119c0938eb709d6076c75a80c70a463c0c2358eb1024a278c28381a31779076e6b6814d1d7504d6067831703b6079409a884911de05346b241dba20a05346b181e71ac904d60498145073a4f3c0fa8135281e06ca0e5c50507dd068e04980eb005605120b9d3a9059904ee1a4834513bd035e9e7837081533bc481381691e8101ae33486d3056d01661b98a931f7200b2024c04900d601641b18359000602a419680d70fae4f4426e899e81af033c0f2842109ba267c54d80e7135e2d12054c05900e20d6400180a909c24f44851899f28be1f5a054c00306b20164035804901520d8c02d8317014a062c1d88c030c061b8c40d90cb06622d12054c37b1716139c0c580a589ba3da2024c049066a0294024800306b20d8c06b805b00d60c5c156813b01520d241ff81a707e62c3a054cf4d031602a209dcb850cea15a206bc07100b10336796926d05fd0126033805900e20cb402c836306b2000c35b84ff019a062c79d8f4d06923ee40e58427084208040678f5f00923d847918d81076e031c0ee803312ce4454737811d265a3af2066c31701520d241de89fb158a022434786110c4e3ee418e40a99e9a00649e89140814b0d0c1ac80031e9a062c05480a5065d02a6001835900b213fc18b83431e9a029413f818b077902961a1805909fe0c5c859406b80b201ac86e807080d70d6403593bd000626b40e5406b80b201c41ac914700b20d8c3488b5726e2437c113405980b20d6400185a5043100ee1f48687074600ec5fe87b127b9016602c83590006086202cc06b00b23c0c001806700ff060495087570f5901ae1b18fb880b30d8c1ac8f0300b219cc030800324de019c4ce914303024a840b894a100fe199202cc35903f500d601681d5027613040cb83af03aa00b409d819701a2154c01a8059092610b202cc03503aa00c4016835b234e04ec0cb80d101a6154ca2194a103a6089a01ac1d5005a1304038402d83aa00b428b806b0276065c0688553000600d402c835527aa082404a93a700364e5202cc13b03aa065c0688035005a145c03580d701d2000c12d84dd014a228a01ac1d5005a145c035823f0276065c06891a722ee154c0748003006202a406c8035039a074c0d1929c806b01649ea8643066a077c10a90f3075600d2054c0d106aa4f5487985950ced01ae0ea823f005a470c09d819704de035c035803101d2154c0548635028613740b991a703a6000c4ba80cc82e70fc494694ef0035033604480e706b627c2054c1d5005a08fc09d819704de034403580e90aa610bc26e847a80d71aac0f78333076a0a5c27e402d83aa08fc09d8197234e154c03580d1085a0e546138e9f04de470c01880e904224ba417c80d70e323c0c01684df05164d8c1be84e1019a02a40df8089079e0a141ad819e815307540018031015225fa066d419251902a6066815701522aa20abc5051531033618880cd0a0a141c1a58ae516022cb2066c0a917aa2ff45a28af10cd6042c14140a98a0603c459c83050876215c7d9406b83aa04ec0cb80d10aa64e9c38c4045a0be39240b98f12806300c42a38541032a0d9407b82dd098a03a415d89f0806324740188273047d00c607b806b06ca) (q (ReplayFast.packedGroup 6 0xaa626e8471089600b2017c0cf005e2522153c18d00c905ae4ce816b129d01de1ec80d500ee04ea0b8ce11152a0a9c0bb81710f96261445d42a78ca238420bcc05302e205e46f342a18d86162214dc0f701b10a66313860327ee4f8434f8b0e843b0e5455b92a906a5070e0d291a703861c3c10e42978866247c21541e985f60672021c04303d10a4e40a81ed04d900464f28010807f191401f406d8c8a01b203fc64500fd037606e8010837706ec008428ba4260042144c67d0021004e0098010850f1364008405b80b6004200bc01700210a0e16780108087010c00840758c8a01d2140ce4f002101ce039801084ff1914155427b94d20042048c091002108ee11d801084db462c008406380c60042033c0670021096ea37801084a724c4008424b8bfa0042124c49f0021091e56a801084732d840084237a99e0042088c645022106960d28010846b0e1c008422f8eca0042113d17b002107ce32281f28447289400842218b6a004210ac645278d0836322890e840b19141eb42018c8a205a0ffd493002107f632287fc83f7111c00841f58aba00420c8c645032107c62f2801083df09b400841e9a3a200420f2d1930021078e293801083c351f400841df854e00420edd3b70021073e74b8010838f191494941c3a63200420e0c6451c7d06fe32292cc83731d8c00841a3a31e00420cfc6450bb5063e2e28010831b196400841898c6e00420c1c635002105fe319801082af1864008414d8c2a004209dc64508bd04e632285dc820f191418f41058cd20042081c6870d1e071a066c13b033900fe008803f21a20334282838e819b0f8c40d90910a0a0834536403f81ae00ac008803f21a213fca508f03019900fe01f80d78056035c868815681af2a7c28190d1155103361c68abf15522ad454b86030d0e18942d18182815712d402a40a98be61b3a044c35f005a1b3a029c17700a5018e03389548023040c04480cd01ae16948688011179e042c78184ff09e202a403182ff0156300c7888697064d040e015801101524344055806305fe1a1c0448b85051e0ceca53401181ae13c43ad81030112033406b85a500c609a478184f121a20bfc0088a0d0952042c0828f111e1a0d5406388c924c200b4118823d1e2a3af40f4818d0a5a09dc784876b084222fc4638419027a396c782880d296d040e06b8f0309fe040a06bd0d101ae03340c480ab0152018c17f8687020e1b7441287151036432c0448331037e2b245bc4107a1a2035c0c480a90156018c17f868701120e145c240d785f206fc06b81038056018c05580a905fe1a1c27386dd104a1c5440d9091019a02249f58ac917c9035e86880d70056300a06bd0d105f206fc054806305fe022405583490312272a054c0ab143e02ac13482528023018c17f80cd01122de40088be480c74344081818f019a018c054830701ae1fe4026802d0519035e08180a9060e03342d284dd02060be40df808904420d940cf40a980c61aac3408103019a08140c787d5015200b48bb931f262a11cc2798e1b09e213749e3842c815302a4063810300c61a043ea82050d561c5c0a080cd031e0be40df80d709ba041c363906b0b7e46e42398e1b0e09041e30d810281af04e430d40a98206018c34087d5011203342d28205031e0be40df81070152137409c804c815302a406b80cb069205fa083c0630d02040c0c79323062a0f942fa94d903721f5410282f9037e03340448003005a4c7c9d284f309ba1ecc09d87d880c7040c0a18205031e0be40df80cd011200841da806306260c3c00d8107000600b48bb91a70b8649cc23986cb09e60e2c16584dd07ae175c3d987d90c7a04ea083c103076a0c3c0318089019a1694102818f05f206fc0d184dd015205fc1a48107029a3d2a0d1c103076a0c3c0318021019a1694102818f09e617cc0c48123019e1bca036c3d500da48da0c7c10305224ee4176832d01fe063c27584cf04f6045c236806d032a01a20c7c103096a1aac01582f9037e033404480ab031e2f945e783491456139c416918524f2289a0c7c103096a00ac35587170112487421e819b019a4ee499682f9037e02ac085818f18062aec27381c31e221374769418f8112040c25a86ab243a1a4c17c81bf01560d2439486fb105a46140c78aa309ce49e44ec418f820612d4355921d0e521a4c17c81bf01120d2437d882f23aa20c4571810b00561c5c21e819b019a4ee499682ed053a1adc0e18e5d0ce214dc7698ecd077619ec26e881d0a1e3c443e2852b2759040e1cb90d10205041608585a51e01040e04480ab020606fc5ce8b8524ba20b48c284e724f22842081c089141a0334055810317ca300c16283308207283406680ab02062f3c2838bf88207022411c80aa819b0224289810921a202ac78194a10e2e0334506810305fe1a1c482818f173a0a3c082418f81561a1c0e0818e820b02ac5e38b9d0c1e529a081c109019a283486894a10e2e3c0c35683b509821f040e786cb0a8a0a1c08187cb072a166c3ab84f52886454455d40cda17e1384a508f0302124344066803f8d5a00fc1da40cd81560bfc34382f9037e050438b80cd136e26ec6018bc703163dac001915722ee469c9e39273047a3c4c2ed907b053637540829089086e027c2d58246819b02ac50f80cc831302ac273886682ff4894055403f8532) (ReplayFast.packedGroup 6 0x3a01ec055008900ce00690d102560362006d0d1006600f40068043806a02ba01ed0d100664ec400080df01a20aac022819101da02aa006d0d10066021c8688033274a4ec4000832d06160d9498f91a722ee01540229315283e07b400794c9001900ce0008255009a0dc47a694d526ea4e8c8a0400f875a3c0474a905f1f32405482b82a308fa279a006c511033e08f41d68e951b8a3e6480a905701764184062886d05462152000c02b0002003c02190d10cd60334308832d02ee139c35188250e8e062c18b800d0aae057c04c80f516620004006833700660a7c10c4033866e101a006c00d06ca003e000802b003a010c19580cc801b00cc00784ff0006434400083370056036418b832d006a0154369826102ee19ac02180cd0b3609ac25784e7103620e4848803d0692230400685b914e100f63698aaf14f216e47dc85bd0136039a019c00f21a2000419b802b00660364196803500aa1b4c0c781770cd6010c066859b09ce20e40408349068a2aba019c33700060a2480080f6801f000419b9315024d00360ce81e901021e7c8a5882107c629e2000c001243a0cdc00684eb00064f4400780330c0d003e001800e801b0004001921d066e012402693d10b2e2522000d21d011a4c7c01e808d006a487407b90d1234e0cdc10993b1062e0354000800d04da078c0ed88d304a5003601e8317011a00d490e80f721a24ec406a80010da609bc0cb80fb001a01d207dc2130ade13ea000d21d01ee45dc8d3818504260cdc02a941f0c86000407d8443042a05fa07dc139040a0ff403540018c86487402a8001020600ac0f181ff029a094c2ff8101038a137c599818d09c21b94412874702c203ec00a80f10f0a1f9c04f81be820308e4082858f04b5035601e808d006a11ca046c08d007a434490e810100aa0cdc13785f70842035490e8055009a23d418485be81ab016c17a8282811b040404685130b4902362fb8169019e4874157894e807b0cdc01e404f811e024c02791a704c900f690e829b06e1007e90e8054801f003c10c4001a1a200ac000808d066e035402682f502e2487400f80490c8609bc2fb803d0bde033c2108393050622441148597127905c606a8101866e43440b2804c81ab03540158001011a0cdc90e80f701b200d436993b10f8243448bb80030c8617dc01e84df0902060c0d0943681ab00ac90e8001011a4c7c154406b80d60412046c39106920e62037c04903fa050c0a08647009e2f0c1388100809f014c339808c80030004015804381aa013a000c33700de00040938406800300ac02186b700de434490e8213066e033c0b880f7000645dc2d6877501a21c3c06c8643283e05fc09d817d00020c442bd417fa86e07cc0354171a1a20cdc06b81658d720862037d21d0d6e05e2021c02b00860594109921d06d208841b6834f07de43441d88ab30e861dcc27d814d079601bc1d24165808600ac027c38d068a0e92021c33706960d241d380670d6e084c90e822304da088406781ed009e0d740ce8165008602040d4817102f3434402a4171a1a2363c28283bc808705340214165833a48741ae821300ce09b40de83c902ca02040a681e282cb0764404412b80ce0a241af94ad20025352093d3b10089044e35684b481ff241c08240338a8613ac0199423117103f618393a70142006c1ab82c2806703fc07e830708320284210853f0a8613ac339937516ba0af40aa8113067e218c133812710ca146c019814f1112391485d8c451ebd044e2a1848281fb150c275801d0ee203f49c840ff8842150c275942302ca22e207ec4eb08ae4e8c12e40fb843a0d4c782847d20d9038e0898482808b01141cf8e3702ea3c0206ac34b06920e9a065c2b303920ad406a40af80620362029c0530195009e01380a786a200ac0954027804e137411340279772009c358802b0d5205fc057814d0bda167c0758471014e098c0d2858302e102be01593a702f205fc057847101fa038c0ab859e81c7009c057846d17721aa41729177034a137a057c0270d622ee4354802d034a089a013c1cf004e05340bf8561076a053418683cc804f05e401380af01f6068c28a84dd01d211b2057c1df076a0a5425a828101fe068c0bf80af28a615b42fd81a50d9a07bc124824b01c50a0601380fa83bf009c1da82b101f711d426e81a2804f0ed407d84b5004e4e9c96b4027876a03ec0bf80af0dfe0b3401382e522ee14cc0d241b783ce0b8207dc0fb012e0a1a06bc04d018e186a059c4ff25aa0c443698a9324e2000c8bb8183036e02cc06b85030a0e19ac51b8b4512f20cac0858ed906b63b6a0dbc4ff25aa060c8bb86d301424e9c91a938d036e4c540ef842c836f1b4c27f92d5030645dc0509235036e077e278821481af08f405980d704d6288c0dfc505145902ce27f87d5069a190c2fb803d0b2a06840598056834300040df41838da603740ef818303b623e423982a51c36028412d8297042606820b1c28102c605e601580a080a705e402942b5894a03d42708470856727a415a40d590a62232029c0531be205bc75740cb81aa032a157c597263e186a0bbc77d159e0d1453240d587ce26aa064c0c501923602056c35f015a02841a68640815b0ba443480d5056602b416e83d127d1004e183801280d719240358177055508d611a84310c76067a155c9190209)))) (q (q (ReplayFast.packedGroup 6 0x86075937504a205b4434400781d600649ba84c1026e119c0748007009209440714007a63a00641968049057a0a7426984c101d21ffc8e1813708d22d5c07593750d6e2d74a2993a7005217ec0a283b505424a7443d89ed26f615f41aa8643012a097c08381d107be075c42f833f296e25140a7822b000e3d5a00cc021022e10fc00c402184e6008400780a10602008c7dc802d01121b4c1018a5e804700642d68003001e00841aa82090bf613ea00cc019001e028413982c10d02008c7dc808880470064010c27301b1006600e801909e2048c2388475011e0e240e080210142006c1f283f1062a031c2b280fe80430bc433740198042007401180390076137400c84c123860dc40568116803300e426e93cb0fa2007423980190056093a00cc01d0032423c17682c7100650fa01dd429119a080408884728073048c9c88020804710d4010c01d022e0bb40508001061e031c2df88f50292242a009c0232762008401c80230ce6004c03087cb0356267412080b9013e36040b78d42804700e401f805100764e9c03080a1053a21a4a29926f01260e7407980eb088a05ac6c0823d117225247378ebd01fa0464023898706ae1cd479d81e70e4a010c0118065054e10741298f54804722e40368f61264e008c25c4043876616cc7b6875300ee071c0cf858b1e9d00ee1ad803a807f00e401f804300a301c401d4043800645dc05093a7008a010c06880b528a64fa4a5680f305ca0b0c2ba8573051604ec035403f8432008603884dd0041004e01c851702124e9c0098abd022900ee1f0801c8073017c01c8b8b00c2028478184f104d213fc4c08279038500e603083e9064600740388f02804b028407781810f96167c03e821b0411007e26e84f1086a007c2339417004a00e404080a080734a840698035086a21a404982cd0922096a012c8c904c6012401a806900da015c19693a7257a1c6404982cc803f137400f843508ce0094018800300ba003c06880a1025a05cc160806f007d009626e8467254207ac434402389ba13c400f843508ce00e403a80232386098c46489690fa2015c374813d00a20bac34d811a804700e426180230142050c0a0810f07ba2664027869b29aa02da011c03908ce119401d819905be1acc0118024807700e423392a100a21194270803b0286050425a8291218a12440fb821702ba06bc31192c1027e005a01dc3e1007501d618b807501030c1c0064075886a007c27884dd09c200ee03081a704820fa430786870dca206c84890cb010200ec03a8b8b24da15642838b74810301d48b08b8a80eb01841f487f3017100ee01d8b3d051e0e8a01cc0350062119c939805d001e0344050812d034e0b0401c806fa88625ba036c93d020901a605088d101ad01460b9808f01262532027c34d000100fe0148097011e024c027821e807b055c0f24025a8a615b495081530635008612e8b5d126d007e02f84350c7e145c21880138a2e18fc013802b0142514c079855b21d2221c13f93e8801f00041af835b0026003c09293a5263e082c868800106b600741af800f024a00ac00cc1cb07b9003e8688001069a066c009800f06be031c00c867302862e3445291a722ee23e411e80dd003e08d44bf401f807e09ac345819d02ea030a00cc00106b60d341af802b026a004c00e93a507ba072c0284013801e4e949d88001061e0d6c1af80c70026007400c8211024a2d64099801f234e45dc26e8b8f038e067c921802d08d9007e0ea819509d614245c78713038e103c42280f10a3e28fa00cd31f00aa13ac0864013801e00041ad835f002604940bc40138002003c063801900aa004c0828055274a137412384b5100611b4246823e80330004063819303aa06542758543020a07e4034846c801f00041ad835f061e003c0c981d5032a07ec36985c109d60a3421e806d08d9003e000830f0eda003c21e931f00020d6c1af802b005a02cc00c93a504150066000800f087a4c7c1ad84dd02864e244f8400fa34e003c000835f069a00ac00c813503650066000834d001e469c0e6931527620c3c35b835b06be031c015931f114a2654099829d03e2044c01680b3246a1b4c036812f08da511426e8019003e425411e401f81c208f200cd037137a0a14453400f80020c3c1af800f263e469c8bb81f1022610f41da802d035e1aac57c86d2801f00041a6830f001e28f48d3861703a5003e012938900020d6c1af802b061e469c4b18613005a02cc00e812900a10006868800d001e4ec413993a5008609c400182af000200ac2098f770166417a007c00f06e2003c329830b062e007c868800d001e0954000803d00a6137400c82330196505c4f680208033014c26e8593263a006413a816701ca11b201ec00f04aa0abc06780012285007e006800f04aa000402d86b90b2e0dc41858309003e00dc13d826d03ea0ed44f686ab0d8a11cc99789dd020900de48f80338b7e041200fc31700a6137405e80cb0d920412007c00d21a2019c007921d279e01ba007d0d10002003c02686b90b2e00dc26e8052801f4344024800d00024f3c3ea868127a21d742cb80a8801b434400680030092036435c82430432007c9e7400d801a0dc4006861b21a201c40b2800d80864e949d8800d21a20004019832d06160d9498f91a722ee015401e9315283e0624149810102fa) (ReplayFast.packedGroup 5 0xc1c00b90d1000a015406b8067055e013ca6a86b92136001a002c005000600041838017061e0cdc86880d700ce0abc35c800709ba08cca118032800f4344001899907ba072c11787d0800b000c000830f21a20e7406b804f006d000e8688005014e000a002c0030056451c0984003800a001c8bb91a70006003c050800900e20d941ad803527624e9c022809301a219bc006806b00ae162c0cf400d800a0024038800722ee3c0c10a4009800e003c050917700124ec49d3800d003201141aa835f002a085420088a5012a182a00ad3b10029006600780a1012603442d6801b295a0b0200ac04528860d52006c4df0013001c26e80090aa604cc0864009800a001c00784dd003a004c00191a722ee42fc953800901fe41e409c843b00164e9449f400982b211c44ca82451b99001e00484dd000d0026004800d060e007406b86b9005e21a2006c005001a00260028013000e062c7b58503003e4f2c00c8009004221a410c817d00ee02b476480148043001400380130316007c00c807f1486100404a4009800e119c004401f8f5a007c7b04019923e190420385a502120d52004c005000e007c4a4892b01a63c0c1064007800e0974003800500e2267c45c8869043203ac16a4007800a033c0038071080e083c4344007819e001400e8937282e19cc9d193d12846120c03d80791ea2054409c88f4800b001400c83170d6e0124003833706b60d5c18380a1053a0ab40b185a506aa04841188021005a180c01d8bd5146e2e2c5a286a7242a081c147810b0f261e443ca9123013a48648ea874f104e0b4c0ee82e70f021e0c39587310012396c0a58147011606b411640099c9a05ec75480f9017e0024058403b86aa062c27380a51ed621a4281825912522ce2016c3b107020da41bd83a5031616848964021800a0064003835b06ae0c1c05082ad0b4a048414e833700920c5c35b8627004200b40c58ebd1e7639bc11e81e705ce2c143c1402d87360e843fd832e8043189c30182b9053219b4346914d105a461496d873d1702428c0609416800f000405082ed00520064024800500b20dcc1618035234e06d454886d2800b0064002830700010016003801926ea012400284e1004200b401cc0a1246a1b4c0759453274e00a42fd84df271a09349ea841f04bd00b60028007014248c400c802d06aa012a016c4e100924dd427383ed145e0d6c4528a30804302841568018800b028400c82ad265a006402480210b5a006418b80f5014201249969375000e00840c2815f0e92209c39e835b274a48d40ad823d057a0a74002802d109e047c83f901b00820f1c17183bc805b4cb4011c4dd0089)) (q (ReplayFast.packedGroup 4 0x745ac824721a2002c00984e5108a266c129823b06a900369d384dd01420514075860b006211c2003c00300ce0534003835b006a07849d880090006009c05093a7008a19bc98a86b502fa0792004c0930089001e9d88003029a009c00380930a4206241aa8044800f4e9c86893b10142051400c80eb02e60d7c0224005804e000400280eb0ce6514c43480030002001c11b800501d6514c2fd8355002202845ae81890b3e05342cc887b046205140428673274e00a486881a509ba0bb403182ad04a6169c01c876f0d560a8424d81d110ca075c004876904ee1d9c39580b10fc234e40c38754801321ec0048e1915da20140a78dff1d520474112400990ca000c16c87670e5602c43f08755030e379c08e8e00800f000400280eb28a619cc05090d10006014c00481a4800b000405090d1000600140d2800700130bb402d4007a1a2000c00281a50d6e000426e80a1053a08dc176807300c60ab42d281210122505c13e88a9036e2b82002c0010006001c1aa8005011e028c06d803d282d00164a4800510d20014000800706ae04840018355031208c411b93a70052024c12b825901fa0f340dd8253054e107444e884d10fa05540b580c91eaa1d52003c219000b1ae400290d1009900162d286b90002000c1aa823703120092000c0030002) (q (ReplayFast.packedGroup 2 0x2294218400d80124e9c00590d10032049a004c00d21a20022006c011006a0d6c1b28003274e4ec436981fb031e4b5c0068093004611b2008c00300ce06e2004c00b000e4ec41b2835b001200360508029274e469c0a28083036a06c2005c00b21a201c2005c00d011e024c9d384dd2762000c033802713e2) (ReplayFast.packedGroup 1 0xc002802b000100160078003800600140508009000e000c17681f101b1001e0048003004e4e9c050800b21a2001c8d38019001a0d7c1aa879b0312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34690 : (runProg 6 (evenMask 217) (s34690,get4 s34690 0) p34690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h77 h78 h79 h86 h91 h96 h103 h106 h109 h122 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s34690 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R (R Z7672 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z1018,(R (R Z5098 u86 86) u91 91),Z1018,Z1018⟩,⟨Z1964,Z5848,Z1964,Z1964⟩,⟨(R u53 Z2754 53),Z6935,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4198,(R (R Z7847 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),Z5229,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,Z6210,Z2207,Z2207⟩,⟨(R u121 Z2938 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4376,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1472 u13 13),Z5412,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2407,(R (R Z6566 u64 64) u128 128),Z2407,Z2407⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7264 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z730 15),Z4670,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z5566,Z1712,Z1712⟩,⟨Z2613,(R (R Z6792 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3581,(R (R Z7511 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,Z7733,(R u65 Z27 65)⟩,⟨Z1090,(R Z5136 u86 86),Z1090,Z1090⟩,⟨(R u103 Z2012 103),Z5867,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2805 u86 86),Z6983,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z251,Z4248,Z251,Z251⟩,⟨Z1300,Z5292,Z1300,Z1300⟩,⟨(R Z2239 u105 105),Z6334,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u57 Z3012 57),(R (R Z7169 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4480,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,(R Z5448 u91 91),Z1509,Z1509⟩,⟨Z2458,Z6674,Z2458,Z2458⟩,⟨Z3355,Z7421,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),Z4697,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u39 39),Z5585,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2669,Z6825,Z2669,Z2669⟩,⟨Z3642,Z7567,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4121 u86 86),(R (R Z7767 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1152,(R Z5182 u86 86),Z1152,Z1152⟩,⟨(R Z2052 u39 39),Z6006,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2847 117),Z7023,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4304,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1337 u122 122),Z5312,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u106 Z2271 106),Z6406,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3075 u64 64),Z7203,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4508,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1568,(R Z5491 u91 91),Z1568,Z1568⟩,⟨Z2487,Z6727,Z2487,Z2487⟩,⟨Z3452,Z7450,Z3452,Z3452⟩⟩,⟨⟨Z930,Z4726,Z930,Z930⟩,⟨(R u4 Z1834 4),Z5698,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,Z6852,Z2700,Z2700⟩,⟨Z3727,(R (R Z7596 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4169 u86 86),(R (R Z7796 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1179,Z5202,Z1179,Z1179⟩,⟨(R u57 Z2097 57),Z6114,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2906 u128 128),Z7071,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4354 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1409,Z5359,Z1409,Z1409⟩,⟨Z2348,(R (R Z6489 u64 64) u128 128),Z2348,Z2348⟩,⟨(R Z3181 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),Z4649,(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨(R u96 Z1640 96),(R Z5507 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6751,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3536,(R (R Z7478 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5073 u86 86) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1925,Z5811,Z1925,Z1925⟩,⟨(R u53 Z2724 53),Z6897,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3783,Z7641,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R (R Z7686 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R Z5103 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,Z5852,Z1969,Z1969⟩,⟨(R u53 Z2758 53),Z6941,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z182 1),Z4228,(R (R Z7852 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u57 Z1239 57),Z5233,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2215,Z6226,Z2215,Z2215⟩,⟨(R u57 Z2948 57),Z7128,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4397,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u77 Z1479 77),Z5416,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u109 Z2428 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3317,(R (R Z7282 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4676,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u106 Z1743 106),Z5570,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2639,Z6798,Z2639,Z2639⟩,⟨Z3586,Z7518,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7739,(R u65 Z31 65)⟩,⟨Z1099,(R Z5162 u86 86),Z1099,Z1099⟩,⟨(R u103 Z2023 103),Z5871,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2810 53),Z6997,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4258,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1311,Z5297,Z1311,Z1311⟩,⟨Z2248,Z6350,Z2248,Z2248⟩,⟨(R u121 Z3026 121),Z7190,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4489,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u14 Z1519 14),(R Z5452 u91 91),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2465,Z6694,Z2465,Z2465⟩,⟨Z3378,Z7428,Z3378,Z3378⟩⟩,⟨⟨Z882,Z4704,Z882,Z882⟩,⟨(R u103 Z1802 103),Z5675,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2674,Z6830,Z2674,Z2674⟩,⟨Z3649,(R (R Z7577 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4129 u86 86) u91 91),(R (R Z7781 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1157,(R Z5186 u86 86),Z1157,Z1157⟩,⟨(R u103 Z2059 103),Z6022,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2878,(R (R Z7035 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z351 4),Z4310,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,(R Z5323 u91 91),Z1346,Z1346⟩,⟨Z2276,Z6422,Z2276,Z2276⟩,⟨Z3098,(R (R Z7214 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z664 14),Z4598,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u15 Z1572 15),(R Z5495 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2495,Z6735,Z2495,Z2495⟩,⟨Z3458,Z7457,Z3458,Z3458⟩⟩,⟨⟨Z947,Z4732,Z947,Z947⟩,⟨(R u68 Z1848 68),Z5705,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2705,(R (R Z6862 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3756,Z7603,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4174 u86 86),(R (R Z7817 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1185,(R Z5210 u91 91),Z1185,Z1185⟩,⟨(R u106 Z2177 106),Z6146,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2910 u128 128),Z7078,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4358 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1431 96),Z5387,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u14 Z2368 14),Z6506,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7245,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4654,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1649 96),Z5526,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2582,Z6755,Z2582,Z2582⟩,⟨Z3546,(R (R Z7485 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u4 Z989 4),(R Z5081 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1933,Z5815,Z1933,Z1933⟩,⟨(R u53 Z2729 53),Z6903,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3789,Z7649,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,Z7701,(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z5111 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1973 u101 101),Z5859,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R u53 Z2762 53),Z6946,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4236,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),Z5252,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z6302,Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z7141,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4406,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u77 Z1487 77),(R Z5424 u91 91),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u103 Z2435 103),Z6642,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3333,(R (R Z7289 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z773 14),Z4682,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u106 Z1755 106),Z5577,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2659,(R (R Z6805 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3593,Z7531,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z7750,Z35⟩,⟨Z1129,(R Z5174 u86 86),Z1129,Z1129⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5962,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u117 Z2833 117),Z7004,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4286,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1317,Z5303,Z1317,Z1317⟩,⟨(R Z2263 u42 42),Z6366,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z3037 121),Z7194,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4494,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1533,(R Z5476 u91 91),Z1533,Z1533⟩,⟨(R Z2475 u64 64),(R (R Z6706 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3413,Z7434,Z3413,Z3413⟩⟩,⟨⟨Z905,Z4713,Z905,Z905⟩,⟨Z1815,Z5679,Z1815,Z1815⟩,⟨Z2681,Z6839,Z2681,Z2681⟩,⟨Z3691,Z7581,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4141 u86 86),(R (R Z7786 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1163,(R Z5190 u86 86),Z1163,Z1163⟩,⟨(R u103 Z2066 103),Z6054,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2885 u64 64),Z7040,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4322 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,Z5328,Z1363,Z1363⟩,⟨(R u106 Z2281 106),Z6442,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3102 u122 122),Z7220,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u14 Z668 14),Z4604,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 Z1588 96),(R Z5499 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2504 u128 128),Z6739,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3467,Z7462,Z3467,Z3467⟩⟩,⟨⟨(R Z967 u91 91),(R Z5061 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1857 68),Z5799,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2710,Z6878,Z2710,Z2710⟩,⟨Z3762,(R (R Z7626 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4182 u86 86),(R (R Z7831 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1195,(R Z5217 u91 91),Z1195,Z1195⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R Z6166 u64 64) u128 128),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R u57 Z2918 57),Z7082,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4364 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1436,Z5402,Z1436,Z1436⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6526,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3211,Z7254,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z715 15),Z4661,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5530,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2599,Z6780,Z2599,Z2599⟩,⟨Z3563,Z7491,Z3563,Z3563⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5086 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,Z5840,Z1942,Z1942⟩,⟨(R u117 Z2737 117),Z6908,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3803,Z7654,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R (R Z7722 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),(R Z5129 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2008 103),Z5863,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2782 117),Z6978,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z228,Z4240,Z228,Z228⟩,⟨(R u121 Z1280 121),Z5278,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6318,Z2235,Z2235⟩,⟨(R u57 Z3002 57),Z7150,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4414,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,(R Z5429 u91 91),Z1505,Z1505⟩,⟨(R u103 Z2444 103),Z6658,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3341,Z7399,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z4690,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z5581,Z1779,Z1779⟩,⟨Z2665,Z6815,Z2665,Z2665⟩,⟨Z3613,(R (R Z7538 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3947,(R (R Z7758 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R Z5178 u86 86),Z1135,Z1135⟩,⟨Z2042,Z5986,Z2042,Z2042⟩,⟨(R u117 Z2843 117),Z7009,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,Z4298,Z334,Z334⟩,⟨Z1326,Z5308,Z1326,Z1326⟩,⟨Z2267,Z6386,Z2267,Z2267⟩,⟨Z3068,Z7198,Z3068,Z3068⟩⟩,⟨⟨(R u68 Z589 68),Z4502,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1564,(R Z5480 u91 91),Z1564,Z1564⟩,⟨(R Z2480 u64 64),Z6716,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3424,Z7442,Z3424,Z3424⟩⟩,⟨⟨(R Z915 u86 86),Z4718,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1827 4),Z5690,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,Z6848,Z2694,Z2694⟩,⟨Z3719,Z7588,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4162 u86 86),Z7791,(R u4 Z147 4)⟩,⟨Z1172,Z5194,Z1172,Z1172⟩,⟨Z2072,Z6086,Z2072,Z2072⟩,⟨Z2897,Z7050,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z372 68),(R Z4346 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1396,Z5337,Z1396,Z1396⟩,⟨Z2287,Z6470,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7228,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z672 14),Z4614,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u96 Z1634 96),(R Z5503 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6745,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3530,Z7468,Z3530,Z3530⟩⟩,⟨⟨(R u4 Z973 4),(R Z5069 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z5807,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2716,Z6884,Z2716,Z2716⟩,⟨Z3776,Z7633,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4188 u86 86),(R (R Z7839 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R Z1208 u32 32),(R Z5221 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2193,Z6190,Z2193,Z2193⟩,⟨(R u57 Z2927 57),Z7096,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4368 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1447,Z5407,Z1447,Z1447⟩,⟨(R u106 Z2386 106),Z6546,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3235 u64 64),Z7260,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4665,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u1 Z1663 1),Z5555,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),Z6784,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3574,Z7501,Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5093 u86 86) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1950,Z5844,Z1950,Z1950⟩,⟨(R u117 Z2745 117),Z6913,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3826,Z7660,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3832,(R (R Z7677 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5099 u86 86) u91 91),Z1023,Z1023⟩,⟨Z1965,Z5849,Z1965,Z1965⟩,⟨(R u53 Z2755 53),Z6936,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4206,(R (R Z7848 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),Z5230,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨(R u121 Z2943 121),Z7118,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,Z4393,Z493,Z493⟩,⟨(R Z1473 u13 13),Z5413,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u15 Z2408 15),Z6594,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7271 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),Z4672,(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨Z1724,Z5567,Z1724,Z1724⟩,⟨Z2623,Z6793,Z2623,Z2623⟩,⟨Z3582,Z7512,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,Z7735,(R u65 Z28 65)⟩,⟨Z1093,(R Z5158 u86 86),Z1093,Z1093⟩,⟨(R u103 Z2013 103),Z5868,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2806,Z6989,Z2806,Z2806⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4250,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1302,Z5294,Z1302,Z1302⟩,⟨(R Z2241 u105 105),Z6338,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u57 Z3013 57),(R (R Z7171 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4486,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u14 Z1510 14),(R Z5449 u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2459,Z6678,Z2459,Z2459⟩,⟨Z3357,(R (R Z7422 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),Z4699,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1796 103),Z5586,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2671,Z6827,Z2671,Z2671⟩,⟨Z3644,Z7568,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z4122 u86 86),(R (R Z7768 u64 64) u128 128),Z88⟩,⟨Z1153,(R Z5183 u86 86),Z1153,Z1153⟩,⟨(R Z2055 u39 39),Z6010,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7026 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4306,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1338 u122 122),(R Z5313 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u106 Z2272 106),Z6410,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3086,Z7204,Z3086,Z3086⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4510,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u15 Z1569 15),(R Z5492 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2489,(R (R Z6730 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3454,(R (R Z7452 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z935,Z4728,Z935,Z935⟩,⟨(R u4 Z1836 4),Z5701,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2701,Z6853,Z2701,Z2701⟩,⟨Z3729,Z7597,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4170 u86 86),(R (R Z7802 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1180,Z5205,Z1180,Z1180⟩,⟨(R u57 Z2099 57),Z6126,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2907 u128 128),Z7072,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z384,(R Z4355 u91 91),Z384,Z384⟩,⟨(R Z1415 u32 32),Z5360,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2362,(R (R Z6490 u64 64) u128 128),Z2362,Z2362⟩,⟨(R Z3182 u64 64),Z7238,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),Z4650,(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨(R u96 Z1643 96),(R Z5508 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2560,Z6752,Z2560,Z2560⟩,⟨Z3539,Z7479,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z984 4),(R Z5074 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1926,Z5812,Z1926,Z1926⟩,⟨(R u53 Z2725 53),Z6898,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3784,(R (R Z7642 u64 64) u128 128),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R (R Z7687 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u53 Z1039 53),(R Z5108 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1970,Z5855,Z1970,Z1970⟩,⟨(R u53 Z2759 53),Z6942,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z188 1),Z4230,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u57 Z1242 57),Z5234,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,(R (R Z6230 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z2950 57),Z7133,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4398,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u77 Z1481 77),Z5417,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u109 (R u103 Z2429 103) 109),Z6630,(R u109 (R u103 Z2429 103) 109),(R u109 (R u103 Z2429 103) 109)⟩,⟨Z3319,Z7284,Z3319,Z3319⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4678,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u106 Z1746 106),Z5571,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2647,Z6801,Z2647,Z2647⟩,⟨Z3587,Z7522,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R (R Z7740 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1100,(R Z5163 u86 86),Z1100,Z1100⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5872,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u53 Z2817 53),Z6998,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z4266,Z281,Z281⟩,⟨Z1313,Z5299,Z1313,Z1313⟩,⟨Z2249,Z6354,Z2249,Z2249⟩,⟨(R u121 Z3027 121),Z7191,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4490,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1520 14),(R Z5453 u91 91),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2467,(R (R Z6698 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3382,Z7430,Z3382,Z3382⟩⟩,⟨⟨Z885,Z4705,Z885,Z885⟩,⟨(R u103 Z1803 103),Z5676,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2675,Z6831,Z2675,Z2675⟩,⟨Z3651,Z7578,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4130 u86 86) u91 91),Z7782,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R Z5187 u86 86),Z1158,Z1158⟩,⟨(R u103 Z2060 103),(R (R Z6026 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2880 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4311,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,(R Z5324 u91 91),Z1347,Z1347⟩,⟨Z2278,Z6426,Z2278,Z2278⟩,⟨(R (R Z3099 u122 122) u128 128),Z7215,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z665 14),Z4600,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u15 Z1573 15),(R Z5496 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2498,Z6736,Z2498,Z2498⟩,⟨Z3460,Z7458,Z3460,Z3460⟩⟩,⟨⟨Z950,(R Z5057 u86 86),Z950,Z950⟩,⟨(R u68 Z1851 68),Z5706,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2706,(R (R Z6868 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3758,(R (R Z7604 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4178 u86 86),(R (R Z7822 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1186,(R Z5213 u91 91),Z1186,Z1186⟩,⟨(R u106 Z2180 106),Z6150,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2911 u128 128),Z7079,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4359 u91 91),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u96 Z1432 96),Z5399,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6510,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z7247 u64 64) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4656,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1653 96),Z5527,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2583,Z6760,Z2583,Z2583⟩,⟨Z3547,(R (R Z7487 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z990 4),(R Z5082 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,Z5816,Z1935,Z1935⟩,⟨(R u53 Z2732 53),Z6905,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3792,Z7650,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7702,(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z5112 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u101 101),Z5860,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R u53 Z2763 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4237,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u121 Z1270 121),Z5253,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6306,Z2224,Z2224⟩,⟨Z2999,Z7142,Z2999,Z2999⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4408,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u77 Z1490 77),(R Z5425 u91 91),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u109 (R u103 Z2438 103) 109),Z6646,(R u109 (R u103 Z2438 103) 109),(R u109 (R u103 Z2438 103) 109)⟩,⟨Z3335,(R (R Z7291 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u96 Z803 96),Z4683,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1761,Z5578,Z1761,Z1761⟩,⟨Z2660,Z6808,Z2660,Z2660⟩,⟨Z3594,Z7533,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3885,(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1130,(R Z5175 u86 86),Z1130,Z1130⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5970,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u117 Z2834 117),Z7005,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4288,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1319,Z5305,Z1319,Z1319⟩,⟨(R Z2264 u42 42),Z6370,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3039 121),Z7195,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4496,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1539 96),(R Z5477 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2476,(R (R Z6709 u64 64) u128 128),Z2476,Z2476⟩,⟨Z3415,Z7439,Z3415,Z3415⟩⟩,⟨⟨(R Z911 u86 86),Z4714,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1818,Z5687,Z1818,Z1818⟩,⟨Z2683,Z6844,Z2683,Z2683⟩,⟨Z3692,Z7582,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4142 u86 86),Z7787,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1164,(R Z5191 u86 86),Z1164,Z1164⟩,⟨Z2068,Z6062,Z2068,Z2068⟩,⟨Z2891,Z7042,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z366 68),(R Z4334 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,Z5333,Z1364,Z1364⟩,⟨(R u106 Z2282 106),(R (R Z6446 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7224,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4606,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1594,(R Z5500 u91 91),Z1594,Z1594⟩,⟨(R Z2505 u128 128),Z6740,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3489,Z7463,Z3489,Z3489⟩⟩,⟨⟨(R Z968 u91 91),(R Z5064 u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1859 68),Z5800,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2713,(R (R Z6880 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3763,(R (R Z7629 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4184 u86 86),(R (R Z7832 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1198,(R Z5218 u91 91),Z1198,Z1198⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6174,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R u57 Z2920 57),Z7084,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4365 u91 91),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u96 Z1438 96),Z5403,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R (R Z6530 u64 64) u128 128),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨(R Z3232 u64 64),(R (R Z7256 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4662,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5531,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2602,Z6781,Z2602,Z2602⟩,⟨Z3566,Z7492,Z3566,Z3566⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5087 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1946,Z5841,Z1946,Z1946⟩,⟨(R u117 Z2738 117),Z6910,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3806,Z7656,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R (R Z7729 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1082,(R Z5131 u86 86),Z1082,Z1082⟩,⟨(R u103 Z2009 103),Z5864,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2784 117),Z6980,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z243 14),Z4242,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R Z1282 u91 91),Z5281,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u105 105),Z6322,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u57 Z3003 57),(R (R Z7151 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4418,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u14 Z1506 14),(R Z5430 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,⟨Z3351,Z7400,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z4692,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u39 39),Z5582,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2666,Z6818,Z2666,Z2666⟩,⟨Z3620,(R (R Z7545 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3954,Z7759,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,(R Z5179 u86 86),Z1137,Z1137⟩,⟨Z2044,Z5990,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7014,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4301,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,Z5309,Z1328,Z1328⟩,⟨(R Z2268 u42 42),Z6394,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3072,Z7199,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),Z4504,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1565 15),(R Z5488 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2481,Z6718,Z2481,Z2481⟩,⟨Z3427,(R (R Z7443 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R Z916 u86 86),Z4719,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1828 4),Z5691,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2697,Z6849,Z2697,Z2697⟩,⟨Z3721,Z7589,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4164 u86 86),Z7792,(R u4 Z152 4)⟩,⟨Z1176,Z5196,Z1176,Z1176⟩,⟨Z2073,(R (R Z6098 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2898,(R (R Z7052 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z373 68),(R Z4349 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1398,Z5338,Z1398,Z1398⟩,⟨Z2293,Z6474,Z2293,Z2293⟩,⟨Z3158,Z7229,Z3158,Z3158⟩⟩,⟨⟨(R u14 (R Z673 u13 13) 14),Z4616,(R u14 (R Z673 u13 13) 14),(R u14 (R Z673 u13 13) 14)⟩,⟨(R u96 Z1635 96),(R Z5504 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6747 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,Z7470,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z976 4),(R Z5070 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z5808,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2717,Z6886,Z2717,Z2717⟩,⟨Z3778,Z7634,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4190,(R (R Z7841 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u96 Z1213 96),Z5223,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2194,Z6194,Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z7098,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4373,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1469,Z5408,Z1469,Z1469⟩,⟨Z2388,Z6550,Z2388,Z2388⟩,⟨Z3237,Z7261,Z3237,Z3237⟩⟩,⟨⟨(R u15 (R Z726 u13 13) 15),Z4666,(R u15 (R Z726 u13 13) 15),(R u15 (R Z726 u13 13) 15)⟩,⟨(R u1 Z1668 1),Z5556,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2609,Z6787,Z2609,Z2609⟩,⟨Z3575,Z7503,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5095 u86 86) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z5845,Z1961,Z1961⟩,⟨(R u117 Z2748 117),Z6914,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3827,Z7665,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R (R Z7681 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R (R Z5100 u86 86) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,Z5850,Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z6937,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z175,Z4218,(R (R Z7850 u64 64) u128 128),Z175⟩,⟨(R Z1231 u86 86),Z5231,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2212,Z6218,Z2212,Z2212⟩,⟨(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z7124,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u15 Z499 15),Z4394,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1475,Z5414,Z1475,Z1475⟩,⟨(R u15 Z2411 15),(R (R Z6598 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7277 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z758,Z4673,Z758,Z758⟩,⟨(R Z1734 u42 42),Z5568,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z6795,Z2634,Z2634⟩,⟨Z3583,Z7513,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z7737,(R u65 Z29 65)⟩,⟨Z1097,(R Z5159 u86 86),Z1097,Z1097⟩,⟨(R u103 Z2020 103),Z5869,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2807 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4252,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1305,Z5295,Z1305,Z1305⟩,⟨Z2242,Z6342,Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4487,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u14 Z1517 14),(R Z5450 u91 91),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2461,Z6682,Z2461,Z2461⟩,⟨Z3359,Z7423,Z3359,Z3359⟩⟩,⟨⟨Z859,Z4701,Z859,Z859⟩,⟨(R u103 Z1797 103),Z5673,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2672,(R (R Z6828 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3645,Z7569,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4125 u86 86),Z7772,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1154,(R Z5184 u86 86),Z1154,Z1154⟩,⟨Z2056,Z6014,Z2056,Z2056⟩,⟨Z2859,(R (R Z7030 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),Z4308,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1339 u122 122),(R Z5320 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2273,Z6414,Z2273,Z2273⟩,⟨Z3087,Z7205,Z3087,Z3087⟩⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u79 79),Z4594,(R (R (R u77 Z646 77) u78 78) u79 79),(R (R (R u77 Z646 77) u78 78) u79 79)⟩,⟨(R u15 Z1570 15),(R Z5493 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2491,Z6733,Z2491,Z2491⟩,⟨Z3455,Z7455,Z3455,Z3455⟩⟩,⟨⟨Z941,Z4729,Z941,Z941⟩,⟨(R u4 Z1837 4),Z5702,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2703,(R (R Z6855 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3730,Z7601,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4172 u86 86),(R (R Z7807 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1181,Z5207,Z1181,Z1181⟩,⟨(R u106 Z2173 106),Z6130,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2908,Z7073,Z2908,Z2908⟩⟩,⟨⟨Z387,(R Z4356 u91 91),Z387,Z387⟩,⟨(R Z1419 u32 32),Z5383,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u14 Z2363 14),Z6494,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3183,Z7239,Z3183,Z3183⟩⟩,⟨⟨(R u14 Z678 14),Z4652,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u96 Z1644 96),Z5523,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2576,Z6753,Z2576,Z2576⟩,⟨Z3540,(R (R Z7482 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z986 4),(R Z5076 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1929,Z5813,Z1929,Z1929⟩,⟨(R u53 Z2726 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3786,Z7643,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7688,(R u1 Z15 1)⟩,⟨(R u53 Z1041 53),(R Z5109 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1971 u101 101),Z5856,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u53 Z2760 53),Z6943,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4233,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1245 57),Z5249,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2221,Z6294,Z2221,Z2221⟩,⟨(R u57 Z2951 57),Z7134,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z517,Z4402,Z517,Z517⟩,⟨Z1484,(R Z5419 u91 91),Z1484,Z1484⟩,⟨(R u109 Z2430 109),Z6634,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3325,(R (R Z7286 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),Z4680,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z1749 106),Z5572,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2648,Z6802,Z2648,Z2648⟩,⟨Z3589,Z7528,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,Z7745,(R u65 Z33 65)⟩,⟨Z1101,(R Z5164 u86 86),Z1101,Z1101⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5954,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u53 Z2819 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4278,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1315,Z5301,Z1315,Z1315⟩,⟨Z2252,Z6358,Z2252,Z2252⟩,⟨(R u121 Z3028 121),Z7192,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4492,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1527 96),(R Z5474 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2469,Z6702,Z2469,Z2469⟩,⟨Z3384,Z7432,Z3384,Z3384⟩⟩,⟨⟨Z888,Z4706,Z888,Z888⟩,⟨Z1805,Z5677,Z1805,Z1805⟩,⟨Z2677,Z6835,Z2677,Z2677⟩,⟨Z3675,Z7579,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4133 u86 86),Z7783,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,(R Z5188 u86 86),Z1160,Z1160⟩,⟨(R u103 Z2062 103),Z6042,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2881 u64 64),Z7038,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4312,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,(R Z5325 u91 91),Z1349,Z1349⟩,⟨(R u106 Z2279 106),Z6430,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3100 u122 122) u128 128),Z7216,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z666 14),Z4601,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1581 96),(R Z5497 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2501 u128 128),Z6737,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3462,(R (R Z7460 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5058 u86 86) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),Z5707,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2707,(R (R Z6873 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3759,(R (R Z7617 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4179 u86 86),(R (R Z7826 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1189,(R Z5215 u91 91),Z1189,Z1189⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z6154,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R u57 Z2914 57),Z7080,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4361 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1433 96),Z5400,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2376 109),Z6514,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7248,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4658,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5528,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2585,Z6761,Z2585,Z2585⟩,⟨Z3548,(R (R Z7488 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z999 68),(R Z5084 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z5838,Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6906,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3797,(R (R Z7651 u64 64) u128 128),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R (R Z7704 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R Z5113 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1975 u101 101),Z5861,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u117 Z2780 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4238,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),Z5256,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6310,Z2225,Z2225⟩,⟨(R u57 Z3000 57),(R (R Z7144 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4410,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1495 u125 125),(R Z5426 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2439 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3337,(R (R Z7292 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u96 Z804 96),Z4686,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨Z2661,Z6809,Z2661,Z2661⟩,⟨Z3595,Z7534,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3886,Z7755,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1131,(R Z5176 u86 86),Z1131,Z1131⟩,⟨Z2030,Z5974,Z2030,Z2030⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7006,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4290,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1320,Z5306,Z1320,Z1320⟩,⟨(R Z2265 u42 42),Z6374,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3050 u91 91),Z7196,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z586 68),Z4498,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5478 u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R Z2477 u64 64),(R (R Z6710 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3417,Z7440,Z3417,Z3417⟩⟩,⟨⟨(R Z913 u86 86),Z4716,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1822 4),Z5688,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z6845,Z2690,Z2690⟩,⟨Z3696,Z7586,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4154 u86 86),Z7788,(R u4 Z145 4)⟩,⟨Z1165,(R Z5192 u86 86),Z1165,Z1165⟩,⟨Z2070,Z6078,Z2070,Z2070⟩,⟨Z2892,Z7044,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z367 68),(R Z4342 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1367,Z5335,Z1367,Z1367⟩,⟨(R u106 Z2284 106),Z6450,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7225,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4608,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5501 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2506 u128 128),Z6742,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3505,Z7466,Z3505,Z3505⟩⟩,⟨⟨(R Z969 u91 91),(R Z5066 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1860 68),Z5801,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2714,(R (R Z6882 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3764,(R (R Z7631 u64 64) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4185 u86 86),(R (R Z7836 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1203 u32 32),(R Z5219 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6178,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R u57 Z2921 57),Z7093,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z440,(R Z4366 u91 91),Z440,Z440⟩,⟨(R u96 Z1439 96),Z5404,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u109 Z2382 109),Z6534,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3233 u64 64),Z7257,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4663,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5552,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2605,Z6782,Z2605,Z2605⟩,⟨Z3568,Z7499,Z3568,Z3568⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5088 u86 86) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,Z5842,Z1948,Z1948⟩,⟨(R u117 Z2741 117),Z6911,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3809,Z7657,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R (R Z7731 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1087,(R Z5132 u86 86),Z1087,Z1087⟩,⟨(R u103 Z2010 103),Z5865,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2785 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z244,Z4245,Z244,Z244⟩,⟨Z1288,Z5283,Z1288,Z1288⟩,⟨(R Z2237 u105 105),Z6326,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u57 Z3010 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4420,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1507,(R Z5445 u91 91),Z1507,Z1507⟩,⟨Z2455,(R (R Z6669 u64 64) u128 128),Z2455,Z2455⟩,⟨Z3352,Z7412,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z4693,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u39 39),Z5583,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,Z6820,Z2667,Z2667⟩,⟨Z3633,(R (R Z7556 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3959,(R (R Z7762 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,(R Z5180 u86 86),Z1146,Z1146⟩,⟨Z2045,Z5994,Z2045,Z2045⟩,⟨(R u117 Z2845 117),Z7020,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4302,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,Z5310,Z1331,Z1331⟩,⟨(R u106 Z2269 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3073 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4505,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,(R Z5489 u91 91),Z1566,Z1566⟩,⟨Z2484,Z6719,Z2484,Z2484⟩,⟨Z3430,Z7444,Z3430,Z3430⟩⟩,⟨⟨Z917,Z4722,Z917,Z917⟩,⟨(R u4 Z1831 4),Z5692,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2698,Z6850,Z2698,Z2698⟩,⟨Z3725,Z7593,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4165 u86 86),(R (R Z7793 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1177,Z5199,Z1177,Z1177⟩,⟨Z2076,Z6102,Z2076,Z2076⟩,⟨Z2901,Z7069,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z377 68),(R Z4350 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1403,Z5339,Z1403,Z1403⟩,⟨(R u109 (R u77 Z2325 77) 109),Z6478,(R u109 (R u77 Z2325 77) 109),(R u109 (R u77 Z2325 77) 109)⟩,⟨(R Z3179 u64 64),Z7234,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u14 (R Z674 u13 13) 14),Z4618,(R u14 (R Z674 u13 13) 14),(R u14 (R Z674 u13 13) 14)⟩,⟨(R u96 Z1637 96),(R Z5505 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6749,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3533,Z7472,Z3533,Z3533⟩⟩,⟨⟨(R u4 Z978 4),(R Z5071 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1877 53),Z5809,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2718,Z6888,Z2718,Z2718⟩,⟨Z3780,Z7635,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4194 u91 91),(R (R Z7842 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u96 Z1216 96),Z5226,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2196,Z6198,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z7099,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4374,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1470 u13 13),Z5409,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u106 Z2391 106),Z6554,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3256,Z7262,Z3256,Z3256⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),Z4667,(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R u65 Z1689 65),Z5557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u122 122),Z6789,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3577,Z7508,Z3577,Z3577⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5096 u86 86) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,Z5846,Z1962,Z1962⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R Z6916 u64 64) u128 128),(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,⟨Z3828,(R (R Z7666 u64 64) u128 128),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R (R Z7684 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),(R (R Z5101 u86 86) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,Z5851,Z1968,Z1968⟩,⟨(R u53 Z2757 53),Z6940,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4226,(R (R Z7851 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1235,Z5232,Z1235,Z1235⟩,⟨Z2214,Z6222,Z2214,Z2214⟩,⟨(R u57 Z2947 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4396,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u77 Z1476 77),Z5415,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u15 Z2420 15),Z6602,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3263 u125 125),Z7279,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4674,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R Z1738 u42 42),Z5569,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2635,Z6796,Z2635,Z2635⟩,⟨Z3585,Z7514,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7738,(R u65 Z30 65)⟩,⟨Z1098,(R Z5161 u86 86),Z1098,Z1098⟩,⟨(R u103 Z2021 103),Z5870,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2808 53),Z6992,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4254 u91 91),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1310,Z5296,Z1310,Z1310⟩,⟨Z2247,(R (R Z6346 u64 64) u128 128),Z2247,Z2247⟩,⟨(R u57 Z3015 57),Z7188,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4488,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1518,(R Z5451 u91 91),Z1518,Z1518⟩,⟨Z2463,(R (R Z6686 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3373,Z7425,Z3373,Z3373⟩⟩,⟨⟨Z864,Z4702,Z864,Z864⟩,⟨Z1799,Z5674,Z1799,Z1799⟩,⟨Z2673,Z6829,Z2673,Z2673⟩,⟨Z3647,Z7576,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4126 u86 86),Z7779,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1155,(R Z5185 u86 86),Z1155,Z1155⟩,⟨(R u103 Z2058 103),Z6018,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2869,(R (R Z7033 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z347 4),Z4309,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1340 u122 122),(R Z5321 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2274,Z6418,Z2274,Z2274⟩,⟨Z3088,Z7206,Z3088,Z3088⟩⟩,⟨⟨(R u14 Z663 14),Z4596,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1571,(R Z5494 u91 91),Z1571,Z1571⟩,⟨Z2493,Z6734,Z2493,Z2493⟩,⟨Z3456,Z7456,Z3456,Z3456⟩⟩,⟨⟨Z944,Z4730,Z944,Z944⟩,⟨(R u4 Z1838 4),Z5704,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,Z6858,Z2704,Z2704⟩,⟨Z3732,Z7602,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4173 u86 86),(R (R Z7814 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1182,(R Z5208 u91 91),Z1182,Z1182⟩,⟨(R u106 Z2175 106),Z6142,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2909 u128 128),Z7076,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4357 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1420 u32 32),Z5386,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u14 Z2364 14),Z6498,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7243,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4653,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1646 96),Z5525,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2581,Z6754,Z2581,Z2581⟩,⟨Z3545,Z7483,Z3545,Z3545⟩⟩,⟨⟨(R u4 Z987 4),(R Z5079 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,Z5814,Z1931,Z1931⟩,⟨(R u53 Z2728 53),Z6902,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3787,Z7648,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R (R Z7696 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u53 Z1043 53),(R Z5110 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1972 u101 101),Z5858,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u53 Z2761 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4234,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u57 Z1248 57),Z5251,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z6298,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4405,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u77 Z1485 77),(R Z5422 u91 91),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u103 Z2432 103),Z6638,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3331,Z7288,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z771 14),Z4681,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u106 Z1752 106),Z5576,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,Z6803,Z2649,Z2649⟩,⟨Z3591,(R (R Z7530 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R (R Z7747 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1102,(R Z5172 u86 86),Z1102,Z1102⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5958,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u53 Z2821 53),Z7003,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4285,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1316,Z5302,Z1316,Z1316⟩,⟨Z2259,Z6362,Z2259,Z2259⟩,⟨(R u121 Z3036 121),Z7193,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4493,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1530 96),(R Z5475 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2472,(R (R Z6705 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3385,(R (R Z7433 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z899,Z4708,Z899,Z899⟩,⟨(R u103 Z1808 103),Z5678,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2680,(R (R Z6838 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3677,Z7580,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4134 u86 86),Z7784,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,(R Z5189 u86 86),Z1161,Z1161⟩,⟨(R u103 Z2064 103),Z6046,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2883 u64 64),Z7039,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4314 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,(R Z5326 u91 91),Z1358,Z1358⟩,⟨(R u106 Z2280 106),Z6434,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3101 u122 122) u128 128),Z7218,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z667 14),Z4602,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u96 Z1583 96),(R Z5498 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2503 u128 128),Z6738,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3465,Z7461,Z3465,Z3465⟩⟩,⟨⟨Z966,(R Z5059 u86 86),Z966,Z966⟩,⟨(R u68 Z1854 68),Z5798,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2709,(R (R Z6877 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3761,(R (R Z7622 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4181 u86 86),(R (R Z7829 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1192,(R Z5216 u91 91),Z1192,Z1192⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6162,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 Z2917 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4362 u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1435,Z5401,Z1435,Z1435⟩,⟨(R u109 Z2377 109),Z6518,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3209 u122 122) u125 125),Z7253,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u15 Z714 15),Z4660,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5529,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2598,(R (R Z6763 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3550,Z7490,Z3550,Z3550⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5085 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,Z5839,Z1939,Z1939⟩,⟨(R u53 Z2736 53),Z6907,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3801,Z7653,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R (R Z7717 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R Z5114 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z5862,Z1976,Z1976⟩,⟨(R u117 Z2781 117),Z6973,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4239,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u121 Z1279 121),Z5257,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6314,Z2232,Z2232⟩,⟨(R u57 Z3001 57),Z7145,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,Z4413,Z546,Z546⟩,⟨Z1500,(R Z5427 u91 91),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2441 103) 109),Z6654,(R u109 (R u103 Z2441 103) 109),(R u109 (R u103 Z2441 103) 109)⟩,⟨Z3339,Z7398,Z3339,Z3339⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4688,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1773,Z5580,Z1773,Z1773⟩,⟨Z2662,Z6810,Z2662,Z2662⟩,⟨Z3596,Z7535,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3907,Z7756,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,(R Z5177 u86 86),Z1134,Z1134⟩,⟨Z2041,Z5978,Z2041,Z2041⟩,⟨(R u117 Z2836 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4294,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1322,Z5307,Z1322,Z1322⟩,⟨(R Z2266 u42 42),Z6378,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3052,Z7197,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z587 68),Z4500,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,(R Z5479 u91 91),Z1553,Z1553⟩,⟨(R Z2478 u64 64),Z6713,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3422,Z7441,Z3422,Z3422⟩⟩,⟨⟨Z914,Z4717,Z914,Z914⟩,⟨(R u4 Z1825 4),Z5689,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2693,(R (R Z6847 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3718,(R (R Z7587 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4161 u86 86),(R (R Z7790 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1169,(R Z5193 u91 91),Z1169,Z1169⟩,⟨Z2071,Z6082,Z2071,Z2071⟩,⟨Z2895,Z7049,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z371 68),(R Z4344 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z5336,Z1394,Z1394⟩,⟨Z2285,Z6454,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7226 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z671 14),Z4612,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u96 Z1633 96),(R Z5502 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6744,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,(R (R Z7467 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z970,(R Z5067 u86 86),Z970,Z970⟩,⟨(R u68 Z1862 68),Z5804,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2715,(R (R Z6883 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3775,(R (R Z7632 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4186 u86 86),Z7838,(R u68 Z168 68)⟩,⟨(R Z1207 u32 32),(R Z5220 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u57 Z2922 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4367 u91 91),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1444 u91 91),Z5405,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2385 106),Z6542,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3234 u64 64),Z7259,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4664,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1659,Z5554,Z1659,Z1659⟩,⟨(R Z2607 u122 122),Z6783,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3570,(R (R Z7500 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5090 u86 86) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,Z5843,Z1949,Z1949⟩,⟨(R u117 Z2742 117),Z6912,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3823,(R (R Z7659 u64 64) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R (R Z7732 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1088,(R Z5134 u86 86),Z1088,Z1088⟩,⟨(R u103 Z2011 103),Z5866,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2787 117),Z6982,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z248 14),Z4246,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1299,Z5284,Z1299,Z1299⟩,⟨(R Z2238 u105 105),Z6330,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u57 Z3011 57),Z7167,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4478,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u14 Z1508 14),(R Z5447 u91 91),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2456,(R (R Z6670 u64 64) u128 128),Z2456,Z2456⟩,⟨Z3353,Z7419,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),Z4694,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,Z5584,Z1789,Z1789⟩,⟨Z2668,Z6823,Z2668,Z2668⟩,⟨Z3641,(R (R Z7563 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3963,(R (R Z7765 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,(R Z5181 u86 86),Z1151,Z1151⟩,⟨Z2047,Z6002,Z2047,Z2047⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7021 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4303,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1336 u122 122),Z5311,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2270 106),Z6402,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3074 u64 64),Z7202,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z595,Z4506,Z595,Z595⟩,⟨(R u15 Z1567 15),(R Z5490 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2485,Z6722,Z2485,Z2485⟩,⟨Z3451,Z7449,Z3451,Z3451⟩⟩,⟨⟨Z924,Z4724,Z924,Z924⟩,⟨(R u4 Z1833 4),Z5697,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,Z6851,Z2699,Z2699⟩,⟨Z3726,Z7594,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4166 u86 86),(R (R Z7795 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1178,Z5201,Z1178,Z1178⟩,⟨Z2082,Z6110,Z2082,Z2082⟩,⟨Z2904,Z7070,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z378 68),(R Z4353 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1404,Z5354,Z1404,Z1404⟩,⟨(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125),Z6486,(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125)⟩,⟨(R Z3180 u64 64),Z7236,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),Z4620,(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨(R u96 Z1638 96),(R Z5506 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6750,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,(R (R Z7473 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z980 4),(R Z5072 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z5810,Z1924,Z1924⟩,⟨(R u53 Z2721 53),Z6892,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3782,Z7639,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4197,(R (R Z7845 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u96 Z1217 96),Z5228,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R u121 Z2936 121),Z7114,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4375,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1471 u13 13),Z5411,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2401,Z6562,Z2401,Z2401⟩,⟨(R (R Z3258 u125 125) u128 128),Z7263,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),Z4668,(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨(R (R Z1706 u101 101) u105 105),Z5558,(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,⟨(R Z2611 u122 122),Z6790,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3579,Z7510,Z3579,Z3579⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5097 u86 86) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,Z5847,Z1963,Z1963⟩,⟨Z2753,Z6934,Z2753,Z2753⟩,⟨Z3829,Z7671,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34690 ok34690)
