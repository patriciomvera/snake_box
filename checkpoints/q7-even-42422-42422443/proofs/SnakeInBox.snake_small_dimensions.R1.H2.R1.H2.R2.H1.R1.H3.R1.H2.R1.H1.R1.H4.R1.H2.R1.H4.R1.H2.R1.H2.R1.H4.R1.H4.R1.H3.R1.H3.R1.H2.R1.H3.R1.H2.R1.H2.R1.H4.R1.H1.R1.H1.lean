import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s34255 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178813) (lf 999895885439959078) (lf 90117)) (node (lf 127005875364007) (lf 139647037456470) (lf 127005875364007) (lf 127005875364007)) (node (lf 1597507) (lf 1144016568389910586) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 8117504219226196017166) (lf 893027) (lf 893027))) (node (node (lf 1646737) (lf 3506545) (lf 7305766438277950718008) (lf 1646737)) (node (lf 103915460010125) (lf 9371783753541599313964) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1080983764853276758) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488242360368) (lf 1153035863748902932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5570256915) (lf 837765192095219719) (lf 1153035866970128452) (lf 5570256915)) (node (lf 3691405347) (lf 981880382318886958) (lf 3691405347) (lf 3691405347)) (node (lf 1728595) (lf 936845486160740400) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 1153040261929697302) (lf 1040507) (lf 1040507))) (node (node (lf 10403094669) (lf 1080966172666970119) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559987) (lf 139646433427508) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810651) (lf 6789194529629104635916) (lf 1810651) (lf 1810651)) (node (lf 3244303) (lf 122058139172896) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3375437) (lf 999906880556400678) (lf 1335431)) (node (lf 7046897705) (lf 131950456012912) (lf 7046897705) (lf 7046897705)) (node (lf 13758963909) (lf 112155958034508) (lf 13758963909) (lf 13758963909)) (node (lf 2056431) (lf 1153003977911222292) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 3375485) (lf 999920075904090168) (lf 13624254603)) (node (lf 34637770711055) (lf 1144008871808516140) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 9298194960918998990938) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419117745) (lf 936831191234117654) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253525) (lf 1135002772669693998) (lf 1153049061244076102) (lf 1253525)) (node (lf 1499191) (lf 837769590141796404) (lf 1499191) (lf 1499191)) (node (lf 14832836757) (lf 1044938474623098940) (lf 14832836757) (lf 14832836757)) (node (lf 1153060609606910172) (lf 1153012774407028762) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12819062935) (lf 981896878013235276) (lf 12819062935) (lf 12819062935)) (node (lf 16980091067) (lf 9298077847537477845046) (lf 16980091067) (lf 16980091067)) (node (lf 193519952724000) (lf 999906878811570188) (lf 193519952724000) (lf 193519952724000)) (node (lf 3178785) (lf 122058944577568) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3359067) (lf 8117396151526836600880) (lf 1613957)) (node (lf 11745468587) (lf 6862972516317008347180) (lf 11745468587) (lf 11745468587)) (node (lf 126457193447558) (lf 9298140910026889052236) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177901) (lf 6493992585651732906004) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 131950455947269) (lf 8117459208518689669180) (lf 1171471)) (node (lf 8781442908838841073806) (lf 95662746533934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 9372081028500401651824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 1153012774138593302) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 8053489671) (lf 1153049062720471132) (lf 5972893717)) (node (lf 105015642841255) (lf 1144016568389681204) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 6493893502061884063756) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 1044957169676255258) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2617548835) (lf 9060401230) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 8855419040162426601526) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 7674521152677973508110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 1044956066809085984) (lf 3391789) (lf 3391789)))) (node (node (node (lf 335889) (lf 3457383) (lf 8117504237917893689392) (lf 335889)) (node (lf 33538393350157) (lf 1144008871808237612) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 1035947767908483150) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 7969822183543728963604) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 94566926172204) (lf 999907981678657598) (lf 3288604689)) (node (lf 11879702701) (lf 8043618181331607306286) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 138003608715290) (lf 7583965263) (lf 7583965263)) (node (lf 8523800663) (lf 999902481436082198) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064576834265106) (lf 1080963973643681799) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 66524279136297) (lf 131948912230452) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388194831515674) (lf 693631310576697356) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3547567) (lf 1044926379994693664) (lf 3547567) (lf 3547567))) (node (node (lf 11611218085) (lf 139647037456462) (lf 11611218085) (lf 11611218085)) (node (lf 17114325167) (lf 8855355991966666555450) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 7674638246268285353998) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408183) (lf 7674701308757696561188) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286727) (lf 3244351) (lf 7674674288259443916838) (lf 286727)) (node (lf 8486322024707362447494) (lf 1080983766396960858) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13624713411) (lf 9298140900131284402234) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 999917874062229518) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 7305793459875714990136) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 8486421102795223040044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1080990361923141718) (lf 1679437) (lf 1679437)) (node (lf 132507192074417) (lf 8560280123490093989908) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 95666571952174) (lf 140752388128836) (lf 14161191059)) (node (lf 12550824099) (lf 1144009971320143918) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 846777891659677752) (lf 1794259) (lf 1794259)) (node (lf 2089211) (lf 1044957169407819798) (lf 2089211) (lf 2089211))) (node (node (lf 14832328845) (lf 1135009369000722439) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150619963546) (lf 837769592020877366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810637) (lf 8560081960708442816524) (lf 1810637) (lf 1810637)) (node (lf 3227925) (lf 882808885621522464) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3408207) (lf 7969930279830390702118) (lf 1597579)) (node (lf 15637749927) (lf 1135039056553410672) (lf 15637749927) (lf 15637749927)) (node (lf 47834058006599) (lf 112158239735884) (lf 47834058006599) (lf 47834058006599)) (node (lf 1663147) (lf 1153006176934510612) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 3473789) (lf 7231979464182001549372) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 8855473077860397006892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793849485) (lf 9372026973210245202010) (lf 121509793849485) (lf 121509793849485)) (node (lf 9445818464107209818288) (lf 1044917583901622294) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517546404981246148614) (lf 102258474123271) (lf 999920077514702928) (lf 84023517546404981246148614)) (node (lf 34638307680279) (lf 981884780365135924) (lf 34638307680279) (lf 34638307680279)) (node (lf 120960776290452) (lf 138003609059396) (lf 120960776290452) (lf 120960776290452)) (node (lf 2089087) (lf 1153022670011826202) (lf 2089087) (lf 2089087))) (node (node (lf 14966841499) (lf 112159246712908) (lf 14966841499) (lf 14966841499)) (node (lf 1548461) (lf 1035927976699084854) (lf 1548461) (lf 1548461)) (node (lf 15906709701) (lf 8560226075896518934540) (lf 15906709701) (lf 15906709701)) (node (lf 3391779) (lf 122059078811680) (lf 3391779) (lf 3391779)))) (node (node (node (lf 319495) (lf 3490139) (lf 7010609521500759752752) (lf 319495)) (node (lf 11745452195) (lf 9297942734051098345516) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 1080976068808933452) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 999889287162134548) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593089371192508422) (lf 783720902088310828) (lf 8117504244514963456060) (lf 9961593089371192508422)) (node (lf 1450033) (lf 95665565106222) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 138003608600588) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056371) (lf 1153018271696814102) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 138546787024903) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322663) (lf 1080976068271767604) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 666609712812425228) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249067249) (lf 846766893925957664) (lf 17249067249) (lf 17249067249))) (node (node (lf 12013838499) (lf 126452897726542) (lf 12013838499) (lf 12013838499)) (node (lf 1564855) (lf 1035927977907241014) (lf 1564855) (lf 1564855)) (node (lf 135805324288199) (lf 792711602964267022) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457327) (lf 140753058463776) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598057) (lf 3342697) (lf 8117540266714912718896) (lf 598057)) (node (lf 59927477723173) (lf 819749695953223724) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638077641) (lf 1144034160575987790) (lf 15638077641) (lf 15638077641)) (node (lf 16175194287) (lf 999902481301864468) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456911) (lf 1080958477495304236) (lf 999913479236878398) (lf 11879456911)) (node (lf 16174686383) (lf 9371783754641110941742) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418129) (lf 114355853721632) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986667575) (lf 1153025968278323222) (lf 7986667575) (lf 7986667575))) (node (node (lf 1532059) (lf 1144014369366392839) (lf 1532059) (lf 1532059)) (node (lf 11511025036863824265240) (lf 1035947767908483124) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 846753699786391564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 882802288551657504) (lf 3227913) (lf 3227913))) (node (node (lf 30239724199971) (lf 131948912230405) (lf 30239724199971) (lf 30239724199971)) (node (lf 12819308721) (lf 102260353384506) (lf 12819308721) (lf 12819308721)) (node (lf 13282160193960348811304) (lf 7674674275065304383502) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178809) (lf 1153029267752779812) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 7010609516003201613862) (lf 548875)) (node (lf 3288670247) (lf 1144034161046044762) (lf 3288670247) (lf 3288670247)) (node (lf 945866985711370435) (lf 9298194943326812946490) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 811083) (lf 140752387686414) (lf 811083) (lf 811083))) (node (node (lf 5033271307) (lf 3375481) (lf 7969930289725995352120) (lf 5033271307)) (node (lf 1433647) (lf 9371864818334892130348) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 131949449314390) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856721) (lf 7674539171474529533974) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 981880385338818606) (lf 1153035867104346182) (lf 12013756563)) (node (lf 33538930286613) (lf 9371927869829187059758) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 855787289937690684) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366109) (lf 882790193923620890) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832607381) (lf 1144016568994218042) (lf 14832607381) (lf 14832607381)) (node (lf 33539064504365) (lf 837769594302578742) (lf 33539064504365) (lf 33539064504365)) (node (lf 17047478490) (lf 1153022669072302092) (lf 17047478490) (lf 17047478490)) (node (lf 3162391) (lf 122058407641120) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 1153035864956862502) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 138547391594616) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 1035940071327055948) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 846758097832902676) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 999903583497863228) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 9298239971626505338924) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 1080990362460094566) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 6936714444521079078934) (lf 958563) (lf 958563))) (node (node (lf 819738705199775878) (lf 9060335668) (lf 140752388227152) (lf 819738705199775878)) (node (lf 93696104703966975552176150) (lf 1144014369366392884) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106587159) (lf 138003609157712) (lf 48934106587159) (lf 48934106587159)) (node (lf 1720444884832075838) (lf 999906879751094298) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14966841487) (lf 1135019265344110668) (lf 14966841487) (lf 14966841487)) (node (lf 1564735) (lf 1144014369366589494) (lf 1564735) (lf 1564735)) (node (lf 15839592644) (lf 999920072951300108) (lf 15839592644) (lf 15839592644)) (node (lf 3309861) (lf 990906273405468704) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3408225) (lf 7674728336952530599984) (lf 1368199)) (node (lf 12550758539) (lf 918828887084269612) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 1144026463994839116) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 7231916391796985692180) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 94567060111404) (lf 999917877149237308) (lf 1187857)) (node (lf 62125695688721) (lf 819750794927980590) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364581849158054887438) (lf 140754333843470) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8121131061) (lf 8117396137233185439766) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877013) (lf 837769590141796359) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925158) (lf 5772001332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564262040) (lf 7674512144379207122956) (lf 14564262040) (lf 14564262040)) (node (lf 3195139) (lf 122056796831776) (lf 3195139) (lf 3195139))) (node (node (lf 801734203301724323) (lf 8926462030) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 2089151) (lf 9372026953419035902006) (lf 2089151) (lf 2089151)) (node (lf 135805189808295) (lf 990869989521358862) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244337) (lf 7674638258362913259556) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384583) (lf 3457387) (lf 1153042462697816112) (lf 1384583)) (node (lf 97318390292645) (lf 7527109346167288709164) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 1144040757645852750) (lf 5302231115) (lf 5302231115)) (node (lf 1144046262788341934) (lf 7305793440084505690132) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14027202705) (lf 94566053412871) (lf 1153040264614051902) (lf 14027202705)) (node (lf 16174686381) (lf 918829989548884014) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 17181925408) (lf 132505178579145) (lf 132505178579145)) (node (lf 139654554501302) (lf 999907978994302998) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 12550627467) (lf 102259816349701) (lf 12550627467) (lf 12550627467)) (node (lf 12416639129) (lf 1144034160575987764) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 122055186186252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 122057602236448) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120682653817520134) (lf 8926462038) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248526521) (lf 102262635085882) (lf 17248526521) (lf 17248526521)) (node (lf 16175145191) (lf 7969840194643703595022) (lf 16175145191) (lf 16175145191)) (node (lf 3309881) (lf 1153035864822644772) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7674701309857208188966) (lf 1138821)) (node (lf 3825541157) (lf 1135033558861054054) (lf 3825541157) (lf 3825541157)) (node (lf 1459208065542299652) (lf 9372026955618059157562) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1958125) (lf 6789077440436839301140) (lf 1958125) (lf 1958125))) (node (node (lf 5033385995) (lf 3473785) (lf 1153035866164822072) (lf 5033385995)) (node (lf 26941189316623) (lf 1135001672419491884) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 139646433427542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057660081) (lf 792716001010778134) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243006692703223812) (lf 1080959577141149742) (lf 999920076843614278) (lf 1243006692703223812)) (node (lf 93091568025198314593337380) (lf 9298239972726016966702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832787653) (lf 972880880249536572) (lf 14832787653) (lf 14832787653)) (node (lf 14020088513050675347516) (lf 999889287564787738) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 120958896783508) (lf 112159246434380) (lf 120958896783508) (lf 120958896783508)) (node (lf 1423171021246464044) (lf 918834385313693750) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 5973352481) (lf 1153024868095590412) (lf 5973352481) (lf 5973352481)) (node (lf 3293463) (lf 140750239547424) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3424599) (lf 140752387883046) (lf 565253)) (node (lf 3154485291) (lf 1144052852743716988) (lf 3154485291) (lf 3154485291)) (node (lf 109964519030918) (lf 1144026463994560588) (lf 109964519030918) (lf 109964519030918)) (node (lf 7315497005) (lf 936830091722489876) (lf 7315497005) (lf 7315497005))) (node (node (lf 11611021453) (lf 3506559) (lf 8117450201319434911804) (lf 11611021453)) (node (lf 105015105872015) (lf 9372080991117006307372) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 1144040757646000230) (lf 130306960629901) (lf 130306960629901)) (node (lf 974931) (lf 6936723451720333836310) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 131948911951879) (lf 1153042465382170712) (lf 3825410071)) (node (lf 105015777091751) (lf 981886979388424244) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713788950) (lf 138003609256028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304358887647) (lf 8560226083593100328986) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122058542629006) (lf 1144026464598868044) (lf 122058542629006) (lf 122058542629006)) (node (lf 69823216672815) (lf 100063611895862) (lf 69823216672815) (lf 69823216672815)) (node (lf 15839297700) (lf 666610812324053006) (lf 15839297700) (lf 15839297700)) (node (lf 3260711) (lf 122060286918688) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3514795) (lf 7674737344151785357360) (lf 204807)) (node (lf 24741897609229) (lf 1035922479140732972) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 131948912230478) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 8560081965106489327636) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 918828890909671468) (lf 140752388063292) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 9297978763947629002798) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523156041) (lf 846759199962005526) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147495) (lf 7010609507207108591638) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738707987) (lf 100064618463286) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 8053702708) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374922) (lf 6936651388628737638412) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3416479) (lf 828753594659684384) (lf 3416479) (lf 3416479))) (node (node (lf 10773096719422698307588) (lf 138547525812302) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114325179) (lf 918836583800078394) (lf 17114325179) (lf 17114325179)) (node (lf 1108013067185733798) (lf 6936723447322287325198) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3391797) (lf 7674674287159932289060) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384581) (lf 3408241) (lf 7010609525898806263864) (lf 1384581)) (node (lf 130304007577765) (lf 8486340038001930223660) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107553867) (lf 138546787582030) (lf 6107553867) (lf 6107553867)) (node (lf 62129454063665) (lf 7674737328758622568468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 1144008871808172039) (lf 1153049060707205182) (lf 3422724115)) (node (lf 1466419) (lf 1035923578652573742) (lf 1466419) (lf 1466419)) (node (lf 1080978823225868432) (lf 846767996055027750) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13872496543863466033208) (lf 999913476552523798) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111123) (lf 102263641784378) (lf 14698111123) (lf 14698111123)) (node (lf 33539064422427) (lf 131949449314356) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605901) (lf 1153011673955860492) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293453) (lf 855785088431357984) (lf 3293453) (lf 3293453))) (node (node (lf 127005875314855) (lf 138547391594582) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750240579768) (lf 1035930175722405946) (lf 140750240579768) (lf 140750240579768)) (node (lf 16175145161) (lf 1153025967741452302) (lf 16175145161) (lf 16175145161)) (node (lf 3440955) (lf 1153049058962374692) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3244349) (lf 8560081975002093977638) (lf 155653)) (node (lf 6715398561535624495238) (lf 1035947770123173978) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 1007725) (lf 8560226076996030562318) (lf 1007725) (lf 1007725))) (node (node (lf 1384601) (lf 3539313) (lf 7674701319752812838968) (lf 1384601)) (node (lf 130304812884109) (lf 918828887218683948) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504387) (lf 119854821228630) (lf 14698504387) (lf 14698504387)) (node (lf 13577312604388730732592) (lf 999917874464882708) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 837765197262700590) (lf 999917877686108228) (lf 10134659219)) (node (lf 12550856883) (lf 1035923578652639278) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 936845487771353136) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 999920073622388758) (lf 1007707) (lf 1007707))) (node (node (lf 12684845205) (lf 1080966174210916410) (lf 12684845205) (lf 12684845205)) (node (lf 103916399648923) (lf 1144052852273938484) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853197) (lf 7674638245168773726220) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 1044936275599491104) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3391821) (lf 1153029267886997542) (lf 1597575)) (node (lf 11342766245) (lf 1135039055815114757) (lf 11342766245) (lf 11342766245)) (node (lf 1646789) (lf 981896874993238092) (lf 1646789) (lf 1646789)) (node (lf 1958091) (lf 7305604288900155785236) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3391869) (lf 1153042463234687032) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 981879284820557868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 9371981937213971415130) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818464107210014928) (lf 972859988789952534) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 1144009971790233646) (lf 999917878491414608) (lf 1237015)) (node (lf 34638441930791) (lf 918834384642424884) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564237461) (lf 140750105632828) (lf 14564237461) (lf 14564237461)) (node (lf 1153060609606910140) (lf 999895884634652698) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14966546583) (lf 1080976069681348684) (lf 14966546583) (lf 14966546583)) (node (lf 12685107373) (lf 9371864823832450269238) (lf 12685107373) (lf 12685107373)) (node (lf 843875) (lf 999907978323214348) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 1044942872669356064) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3391835) (lf 999900284157624368) (lf 1105927)) (node (lf 11611234467) (lf 7527055302971760164908) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 9371927886321861476428) (lf 1646665) (lf 1646665)) (node (lf 2072813) (lf 6789140490831622602772) (lf 2072813) (lf 2072813))) (node (node (lf 43433863553039) (lf 131950321729543) (lf 999907981544439868) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 95663283404846) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1144052852273938552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 6789194535126662774806) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 9060679732) (lf 140753059430504) (lf 3825475609)) (node (lf 105015642841239) (lf 112155421147188) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401673) (lf 7231763265011608305676) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099197104318) (lf 1153049058291286042) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 87650737709102135901454371) (lf 119855693643854) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564859) (lf 981884782378696758) (lf 1564859) (lf 1564859)) (node (lf 108203214782563297027211302) (lf 999881590177972238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 140752253059104) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598033) (lf 3211625) (lf 999913478297354288) (lf 598033)) (node (lf 59927477755949) (lf 6863008545114027376684) (lf 59927477755949) (lf 59927477755949)) (node (lf 14564270277) (lf 1080983764853276750) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 1153022669609173012) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436088337) (lf 1035922479140667399) (lf 8560181067388035842110) (lf 5436088337)) (node (lf 132503030849709) (lf 8855274920576303972398) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465169) (lf 140754333941786) (lf 5436465169) (lf 5436465169)) (node (lf 8523800631) (lf 1153024868766679062) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064576834265098) (lf 1080963975187660854) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 66524279136281) (lf 8053768244) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 999883789067042828) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 140748628738080) (lf 3383707) (lf 3383707))) (node (node (lf 774711505958748292) (lf 119855693643862) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819341497) (lf 918836586618650682) (lf 12819341497) (lf 12819341497)) (node (lf 66527500754985) (lf 7969786151448175050766) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 999903581887250468) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 999900283486535718) (lf 548871)) (node (lf 8486322024707295297670) (lf 119855693889626) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624729795) (lf 9371927876426256826426) (lf 13624729795) (lf 13624729795)) (node (lf 1007727) (lf 1153040261392826382) (lf 1007727) (lf 1007727))) (node (node (lf 1138699) (lf 3473779) (lf 999906881764360248) (lf 1138699)) (node (lf 8707709976289488486540) (lf 8855355984270085161004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921869) (lf 126451891093590) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419363537) (lf 1153049057888632852) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403111059) (lf 95666437799982) (lf 7969930297422576746566) (lf 10403111059)) (node (lf 12550824083) (lf 8486484154289517969454) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 936849884207251512) (lf 1728707) (lf 1728707)) (node (lf 2056411) (lf 140752387751958) (lf 2056411) (lf 2056411))) (node (node (lf 14832607387) (lf 1135009369739460666) (lf 14832607387) (lf 14832607387)) (node (lf 9224218816401005428890) (lf 8043618185729653817398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2072797) (lf 1153018271025725452) (lf 2072797) (lf 2072797)) (node (lf 3277077) (lf 936852081955274784) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3440975) (lf 8117504232420335550502) (lf 1335443)) (node (lf 11879653541) (lf 1144046255673950320) (lf 11879653541) (lf 11879653541)) (node (lf 56630151028807) (lf 1135019264605536332) (lf 56630151028807) (lf 56630151028807)) (node (lf 1126030764565676202) (lf 738671705165398036) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 13624369291) (lf 3506557) (lf 7674701321951836094524) (lf 13624369291)) (node (lf 97318524510375) (lf 1035922480349102124) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 1135026961187274842) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445818464106941382832) (lf 140747554947094) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10256777044238889312262) (lf 112159112134708) (lf 8560280156475442823248) (lf 10256777044238889312262)) (node (lf 34638307581975) (lf 1080963973643681844) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761350267028) (lf 138003609075782) (lf 118761350267028) (lf 118761350267028)) (node (lf 1720444884832141422) (lf 7010609509406131847194) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12819030159) (lf 1135019264605519877) (lf 12819030159) (lf 12819030159)) (node (lf 16980091053) (lf 1080963973643878454) (lf 16980091053) (lf 16980091053)) (node (lf 15906709669) (lf 1153035863212032012) (lf 15906709669) (lf 15906709669)) (node (lf 3195173) (lf 1044943972181000224) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3539291) (lf 1153024870511509552) (lf 581639)) (node (lf 12550791339) (lf 9371729710346070769708) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 9298239989218691383372) (lf 7047028807) (lf 7047028807)) (node (lf 16980484269) (lf 1153011674492731412) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745239183) (lf 783720896249823239) (lf 999913479102660668) (lf 11745239183)) (node (lf 26941189365801) (lf 1135002771930906670) (lf 26941189365801) (lf 26941189365801)) (node (lf 43435743043599) (lf 140754333827084) (lf 43435743043599) (lf 43435743043599)) (node (lf 1728691) (lf 6936804516513626652694) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 138547525812276) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322647) (lf 112158239719476) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901705) (lf 6051198665889813790732) (lf 8120901705) (lf 8120901705)) (node (lf 17249050865) (lf 855774093314916384) (lf 17249050865) (lf 17249050865))) (node (node (lf 11476983971) (lf 131950321729614) (lf 11476983971) (lf 11476983971)) (node (lf 17114325175) (lf 9298194941127789690934) (lf 17114325175) (lf 17114325175)) (node (lf 135805324288167) (lf 882783596853854222) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522863) (lf 999890387747520548) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 999917876343930928) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 8043600165833586163756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 1080990361923141710) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 1153024868632461332) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 1080958476085460999) (lf 8560226103384309628990) (lf 14026940559)) (node (lf 11879686313) (lf 918829986730311726) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 118753900298272) (lf 7583965257) (lf 7583965257)) (node (lf 17114783975) (lf 999906879482658838) (lf 17114783975) (lf 17114783975))) (node (node (lf 1794203) (lf 1144014369970962486) (lf 1794203) (lf 1794203)) (node (lf 11511308765289750265880) (lf 1080983764853276724) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675162) (lf 882782497342226444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 936845484885409824) (lf 3260681) (lf 3260681))) (node (node (lf 56628540203047) (lf 131948912230407) (lf 56628540203047) (lf 56628540203047)) (node (lf 17248542905) (lf 981886979388588090) (lf 17248542905) (lf 17248542905)) (node (lf 13282196222757367775272) (lf 1153022669206519822) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211577) (lf 999907979933827108) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 7969840207837843128358) (lf 286739)) (node (lf 3825541159) (lf 1144034161180262490) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 9371981919621785370682) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 1153049057485979662) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 3408249) (lf 8117504242315940200504) (lf 1812062219)) (node (lf 26941189349415) (lf 94563771990060) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132727140365) (lf 1135039055815114838) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057856689) (lf 999883789738131478) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 1035923580867362862) (lf 999917877820325958) (lf 14161240211)) (node (lf 31339638464533) (lf 1035923579860729902) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836819) (lf 882808887701962812) (lf 14832836819) (lf 14832836819)) (node (lf 68727329235005) (lf 936833390257373210) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832607373) (lf 112159112151116) (lf 14832607373) (lf 14832607373)) (node (lf 68723570860085) (lf 9297996782744185028662) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241853521) (lf 7010609501709550452748) (lf 6241853521) (lf 6241853521)) (node (lf 3211543) (lf 140750105313312) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3244369) (lf 1153040263003439142) (lf 106501)) (node (lf 15637815465) (lf 138547525812344) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 1080976068271849548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 855765297221861396) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 1153025970828460092) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 9372026947921477763116) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 9298240003512342544486) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 7674584207470803320854) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 8926183476) (lf 1153049061915164752) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 918836583665713204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 140751447810128) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 999907979262738458) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 104463940632718) (lf 1144026463994478597) (lf 104463940632718) (lf 104463940632718)) (node (lf 34638576148527) (lf 981884780365398070) (lf 34638576148527) (lf 34638576148527)) (node (lf 15839592612) (lf 1044957168736731148) (lf 15839592612) (lf 15839592612)) (node (lf 3162407) (lf 122059749982240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3440993) (lf 999906881227489328) (lf 1630343)) (node (lf 1417261) (lf 94563234906156) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 9372081008709192351820) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 7674638249566820237332) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 819749699241558060) (lf 1153040264479834172) (lf 1140973581)) (node (lf 62125695672361) (lf 819750795464851502) (lf 62125695672361) (lf 62125695672361)) (node (lf 12322920481182758551566) (lf 846758100450377748) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389566517) (lf 999900282412793878) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139161) (lf 837769595309211702) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 119852807864372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 999880490532110348) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 1044925280483049504) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 8053702663) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 1135007169977974838) (lf 12819325111) (lf 12819325111)) (node (lf 1108016365787996358) (lf 140747018076174) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3260721) (lf 8560081973902582349860) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646727) (lf 3506539) (lf 1044957171152650288) (lf 1646727)) (node (lf 97318390292621) (lf 837764093925867564) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996995) (lf 131949449314382) (lf 5167996995) (lf 5167996995)) (node (lf 1974385) (lf 7674728321559367811092) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 94567060668460) (lf 999920076306743358) (lf 1204243)) (node (lf 16174686377) (lf 9298077843139431333934) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 846766896543399972) (lf 132505178579089) (lf 132505178579089)) (node (lf 66527500640313) (lf 1153030366324899862) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 102259816349703) (lf 14698111115) (lf 14698111115)) (node (lf 101717040758936) (lf 1080990361923141684) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810525) (lf 1044912086343483404) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 1044931877552914464) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952352403462) (lf 8053768199) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248526513) (lf 1135009369000886330) (lf 17248526513) (lf 17248526513)) (node (lf 15638257865) (lf 8117414147233648443406) (lf 15638257865) (lf 15638257865)) (node (lf 3326265) (lf 999917875538624548) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 7969849215037097885734) (lf 1335429)) (node (lf 7046766629) (lf 1135033558256893959) (lf 7046766629) (lf 7046766629)) (node (lf 13758931139) (lf 1135009369001230394) (lf 13758931139) (lf 13758931139)) (node (lf 2056429) (lf 7305586274501646270484) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 3506553) (lf 8117540271112959230008) (lf 9597722763)) (node (lf 34637904994319) (lf 1144008871808450604) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827885064449117683724) (lf 1144052852273938518) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419314385) (lf 828744798566613014) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182836929063844724740) (lf 95666572296238) (lf 8560280150977884684358) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 1135002771931463726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832787605) (lf 990895278759051324) (lf 14832787605) (lf 14832787605)) (node (lf 14020088513050675216444) (lf 1153011674895384602) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 120958896783500) (lf 981896874993221637) (lf 120958896783500) (lf 120958896783500)) (node (lf 1423205656064065580) (lf 8043699250522946633782) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 193520221225040) (lf 7674701295563557027852) (lf 193520221225040) (lf 193520221225040)) (node (lf 3162395) (lf 891820483057057824) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155205) (lf 3473751) (lf 1153049059096592422) (lf 1155205)) (node (lf 3959791659) (lf 1144052852273938439) (lf 3959791659) (lf 3959791659)) (node (lf 1035937878814244998) (lf 8486484170782192386124) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974509) (lf 972858889278324756) (lf 1974509) (lf 1974509))) (node (node (lf 13758505101) (lf 3539327) (lf 999906882032795708) (lf 13758505101)) (node (lf 131403384938639) (lf 819750793317351470) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 9372081023002843512934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 7305658333195195957270) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 131950455947316) (lf 140752388292696) (lf 5972893719)) (node (lf 105015777091735) (lf 1080966172666970164) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511405016791359471638) (lf 138004280361064) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141304358756543) (lf 1153035864151556122) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122058542596238) (lf 5772001285) (lf 122058542596238) (lf 122058542596238)) (node (lf 1432213954964701238) (lf 1135007169977696310) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1892455) (lf 7674512145478718750734) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 1044953867785797664) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335879) (lf 3359079) (lf 999907980739133488) (lf 335879)) (node (lf 33538393350181) (lf 1080958476085526572) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 8053768270) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 1153018271562596372) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 918828887084204039) (lf 1153049060572987452) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 7527109347266800336942) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465229) (lf 138003608682518) (lf 5436465229) (lf 5436465229)) (node (lf 8121147479) (lf 7231970436092025864214) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707979) (lf 100064484311094) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339772813353) (lf 138546787237940) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388745191374874) (lf 7305586270103599759372) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3449251) (lf 936839987327189024) (lf 3449251) (lf 3449251))) (node (node (lf 10773132748219717271556) (lf 139646433083397) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819292335) (lf 918836584336949306) (lf 12819292335) (lf 12819292335)) (node (lf 1108016365720617126) (lf 7674593210272011567118) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424565) (lf 8560118002699601379364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646725) (lf 3441009) (lf 7674692312553558081592) (lf 1646725)) (node (lf 103915728511117) (lf 8855274919476792344620) (lf 103915728511117) (lf 103915728511117)) (node (lf 99739700883462732043010058) (lf 139646433427534) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577312605488510992464) (lf 999907978860085268) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 1144008872412823596) (lf 999907982081310788) (lf 1812127763)) (node (lf 3691421747) (lf 1080959575597367342) (lf 3691421747) (lf 3691421747)) (node (lf 131955422757008) (lf 936839988602601510) (lf 131955422757008) (lf 131955422757008)) (node (lf 13872496543862660726840) (lf 8560226081394077073430) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550627467) (lf 1035930175722176517) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 1135039055815114804) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369933) (lf 7674593209172499939340) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 882806686598234144) (lf 3326221) (lf 3326221))) (node (node (lf 100617059360931) (lf 138546787303431) (lf 100617059360931) (lf 100617059360931)) (node (lf 140750240579760) (lf 1080966172667199546) (lf 140750240579760) (lf 140750240579760)) (node (lf 16175145129) (lf 1153029266276384782) (lf 16175145129) (lf 16175145129)) (node (lf 3473723) (lf 6789194543922755797030) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3309885) (lf 1153018272770555942) (lf 90119)) (node (lf 8486285992611741450374) (lf 1080983766262743130) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5033746499) (lf 8855419042361449857082) (lf 5033746499) (lf 5033746499)) (node (lf 893003) (lf 1153035863346249742) (lf 893003) (lf 893003))) (node (node (lf 1646745) (lf 3359091) (lf 999903583229427768) (lf 1646745)) (node (lf 6936768500368374268044) (lf 918828887755554860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504331) (lf 1135026961187029078) (lf 14698504331) (lf 14698504331)) (node (lf 141303419363561) (lf 1153040261795479572) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403094675) (lf 95666437734446) (lf 999920076709396548) (lf 10403094675)) (node (lf 12282388643) (lf 95665565384750) (lf 12282388643) (lf 12282388643)) (node (lf 5839151123) (lf 138003608895536) (lf 5839151123) (lf 5839151123)) (node (lf 1007675) (lf 8560280124589605617686) (lf 1007675) (lf 1007675))) (node (node (lf 14832328853) (lf 102262634921991) (lf 14832328853) (lf 14832328853)) (node (lf 9224227824150620029098) (lf 7527109351664846848054) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 8117360102938608271372) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 140749836845088) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3457357) (lf 999907980068044838) (lf 1204363)) (node (lf 11879653543) (lf 1135039056419192944) (lf 11879653543) (lf 11879653543)) (node (lf 1679557) (lf 1035940071326990412) (lf 1679557) (lf 1679557)) (node (lf 1958059) (lf 7674539170375017906196) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 3416479) (lf 1044957171689521208) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 9298140892434703007788) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724082829) (lf 1080983765390327898) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464107210014896) (lf 990874387567869974) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256632912558071889926) (lf 1144009971319816199) (lf 8560262142076933308496) (lf 10256632912558071889926)) (node (lf 34638441930775) (lf 100060793061428) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832672917) (lf 140754334220348) (lf 14832672917) (lf 14832672917)) (node (lf 9445872513899808129212) (lf 1153018271965249562) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12819062927) (lf 1080976068271767559) (lf 12819062927) (lf 12819062927)) (node (lf 139100906021037) (lf 100061330128950) (lf 139100906021037) (lf 139100906021037)) (node (lf 811075) (lf 1153030365653811212) (lf 811075) (lf 811075)) (node (lf 3244321) (lf 140750642249760) (lf 3244321) (lf 3244321)))) (node (node (node (lf 122887) (lf 3440987) (lf 8560118009296671146032) (lf 122887)) (node (lf 12550774955) (lf 8043564137036567134252) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 8855473095452583051340) (lf 4899528773) (lf 4899528773)) (node (lf 1941709) (lf 7010501419716539875348) (lf 1941709) (lf 1941709))) (node (node (lf 43433863536651) (lf 9060679685) (lf 1153030368875036732) (lf 43433863536651)) (node (lf 8781505959783715618958) (lf 981880382318608430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 138001326563388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 7305703369191469744150) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 138546787024901) (lf 5972959257) (lf 5972959257)) (node (lf 100617327796375) (lf 112155958018100) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 7674485122781442850828) (lf 8120901719) (lf 8120901719)) (node (lf 9408965512754617893054) (lf 792723697592205344) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11208532131) (lf 119855827861582) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 9298140897932261146678) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 1153003977508569102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 127558247841824) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335897) (lf 3228009) (lf 8560226095687728234544) (lf 335897)) (node (lf 59926672416781) (lf 7527091331768779194412) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012101) (lf 119854821228622) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 7010609506107596963860) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 1035922481355735084) (lf 1153030369009254462) (lf 5436219409)) (node (lf 11879702697) (lf 837765196256067630) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 101161713991712) (lf 7583965261) (lf 7583965261)) (node (lf 7986798679) (lf 7674701301061115166742) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269907) (lf 100064618807350) (lf 1269907) (lf 1269907)) (node (lf 66524279119913) (lf 138546787303476) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066907) (lf 1153006176397639692) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 828759092217905184) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 119855827861590) (lf 1368103) (lf 1368103)) (node (lf 12819341489) (lf 9298077849736501100602) (lf 12819341489) (lf 12819341489)) (node (lf 66528037642313) (lf 999895883829346318) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473719) (lf 1153025969217847332) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 8560118003799113007142) (lf 155659)) (node (lf 1384489) (lf 119855828107354) (lf 1384489) (lf 1384489)) (node (lf 14161600707) (lf 8855473085556978401338) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 999920073085517838) (lf 909387) (lf 909387))) (node (node (lf 1006739467) (lf 3506547) (lf 999907981276004408) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 918828890037256236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 1135033558256894038) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363505) (lf 693636808134836246) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013723795) (lf 95663283355655) (lf 999913479773749318) (lf 12013723795)) (node (lf 837769598262853778) (lf 981880384332185646) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 122058139525176) (lf 1728659) (lf 1728659)) (node (lf 2056379) (lf 1153049058022850582) (lf 2056379) (lf 2056379))) (node (node (lf 12684796045) (lf 1144016568389681157) (lf 12684796045) (lf 12684796045)) (node (lf 9224227823600260169882) (lf 8486340043499488362550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 7674674273965792755724) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 972880879511109664) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3457359) (lf 999913477626265638) (lf 1597587)) (node (lf 12416524453) (lf 1144046255204073479) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 1144026463994495052) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 792714901499150356) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3539325) (lf 7969849227131725791292) (lf 1155085)) (node (lf 97318524510351) (lf 9298194935630231552044) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 1144034160576233562) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818463007429755056) (lf 6493992586751244533782) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12282175639) (lf 112159246352436) (lf 1153042464845299792) (lf 12282175639)) (node (lf 93696104730989123407855654) (lf 100063611633716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120960373522580) (lf 972891875365814352) (lf 120960373522580) (lf 120960373522580)) (node (lf 14093884496544902529086) (lf 1153024869035114522) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966513807) (lf 1135019265209892940) (lf 14966513807) (lf 14966513807)) (node (lf 2072765) (lf 100063611830326) (lf 2072765) (lf 2072765)) (node (lf 15637979301) (lf 999917873928011788) (lf 15637979301) (lf 15637979301)) (node (lf 3227941) (lf 140750776483872) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3318163) (lf 999903582692556848) (lf 1171591)) (node (lf 11745452171) (lf 819749693805723692) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 9372026965513663807564) (lf 5436416069) (lf 5436416069)) (node (lf 15906480301) (lf 999890386673778708) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745222795) (lf 783720902222528556) (lf 1153035866433257532) (lf 11745222795)) (node (lf 62125695688749) (lf 1144009971319865390) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920481182758551622) (lf 846754801915494414) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 137455463973042) (lf 7674674279463350894614) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 14563877015) (lf 139646903238708) (lf 14563877015) (lf 14563877015)) (node (lf 135801968320663) (lf 1135019264605519924) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901657) (lf 6493920523659648335884) (lf 8120901657) (lf 8120901657)) (node (lf 141304291885296) (lf 882795691481792544) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12013854883) (lf 131948912164871) (lf 12013854883) (lf 12013854883)) (node (lf 1564847) (lf 1080963974181027894) (lf 1564847) (lf 1564847)) (node (lf 128108608413863) (lf 936826793187606542) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178801) (lf 1153012775078117412) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1187975) (lf 3391851) (lf 1153040263674527792) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 819749698234925100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769540) (lf 126451891093582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911023) (lf 7674701299961603538964) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 1080958477629521964) (lf 1153035866567475262) (lf 11879456909)) (node (lf 132503030833321) (lf 918829987267182638) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965201) (lf 14898978848) (lf 7583965201) (lf 7583965201)) (node (lf 17114783927) (lf 1153029266813255702) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550627475) (lf 918836587491065914) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 119854821228596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029609626) (lf 936825693675978764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 972874282441244704) (lf 3293449) (lf 3293449))) (node (node (lf 88858040197222780681601030) (lf 131950455947350) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248542897) (lf 1035930175722340410) (lf 17248542897) (lf 17248542897)) (node (lf 108807751488355205487591464) (lf 7010609502809062080526) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227961) (lf 1153030367264423972) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548899) (lf 3260741) (lf 999902482509824038) (lf 548899)) (node (lf 7046766631) (lf 1080990363466727526) (lf 7046766631) (lf 7046766631)) (node (lf 11953832472922519257092) (lf 1080966173204283450) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 614443) (lf 675621310113693716) (lf 614443) (lf 614443))) (node (node (lf 2885804043) (lf 3424633) (lf 999913478834225208) (lf 2885804043)) (node (lf 26941189349391) (lf 1080958476085739564) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132458639373) (lf 1144046255204073558) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419347153) (lf 1153006177068728342) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 1080959577006932014) (lf 8560262136579375169606) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 9298194936729743179822) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564352197) (lf 891816086956720188) (lf 14564352197) (lf 14564352197)) (node (lf 68726792364093) (lf 122056125710362) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103364428988556) (lf 112159246368844) (lf 103364428988556) (lf 103364428988556)) (node (lf 68723570860077) (lf 9371783759039157452854) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241853473) (lf 7969840193544191967244) (lf 6241853473) (lf 6241853473)) (node (lf 3227927) (lf 936853181466918944) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3359063) (lf 1153042462026727462) (lf 172037)) (node (lf 15637881001) (lf 139647037456504) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 112158239801420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501005) (lf 882786895388737556) (lf 8389501005) (lf 8389501005))) (node (node (lf 11610988683) (lf 3441023) (lf 7305793462074738245692) (lf 11610988683)) (node (lf 131403519221903) (lf 1135001672419835948) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 9372026979807314968678) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 999889287296352278) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 131948911951877) (lf 999920078051573848) (lf 1677910037)) (node (lf 101717107957927) (lf 102259816349748) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 122060287008856) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304358953199) (lf 7969930273233320935450) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 122056126677134) (lf 1144026464464650316) (lf 122056126677134) (lf 122056126677134)) (node (lf 69823216705591) (lf 1035927976699150390) (lf 69823216705591) (lf 69823216705591)) (node (lf 129757942939812) (lf 140752387670028) (lf 129757942939812) (lf 129757942939812)) (node (lf 3211559) (lf 1044949469739221024) (lf 3211559) (lf 3211559)))) (node (node (node (lf 57349) (lf 3473761) (lf 8560172052492199690288) (lf 57349)) (node (lf 26941055131661) (lf 94563771777068) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 119852807929934) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 8117360107336654782484) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 837764092583575559) (lf 999920076172525628) (lf 2214731791)) (node (lf 62125695672337) (lf 8043600166933097791534) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920480632667160590) (lf 936830092997951508) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023543) (lf 8560117995003019984918) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667668) (lf 918834388467810358) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651826838) (lf 126450682937396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278171) (lf 1153002877862707212) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 140748494503968) (lf 3260675) (lf 3260675))) (node (node (lf 29140078370853) (lf 9060679758) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 1144014369366933558) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365787996326) (lf 7674584203072756809742) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3309873) (lf 1153018272636338212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187973) (lf 3285391) (lf 140752387964976) (lf 1187973)) (node (lf 95119232770189) (lf 837764094462738476) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 1135039055815114830) (lf 6107537483) (lf 6107537483)) (node (lf 62129722695729) (lf 7969876226739257507860) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 1135001673023848492) (lf 1153042463637340222) (lf 1543675923)) (node (lf 16174686353) (lf 9371864819434403758126) (lf 16174686353) (lf 16174686353)) (node (lf 131955422757064) (lf 936838889090973732) (lf 131955422757064) (lf 131955422757064)) (node (lf 13872496543863466164312) (lf 7969930271034297679894) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698373275) (lf 102263641718842) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 126451891093556) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 140746883858444) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 140749299908640) (lf 3244301) (lf 3244301))) (node (node (lf 100617059377319) (lf 9060679766) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248493745) (lf 1144016568389845050) (lf 17248493745) (lf 17248493745)) (node (lf 132506789404873) (lf 1153024868229808142) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 1153040262869221412) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 999903582021468198) (lf 1138823)) (node (lf 3825606697) (lf 1135033558995271782) (lf 3825606697) (lf 3825606697)) (node (lf 13758931139) (lf 1144016568390189114) (lf 13758931139) (lf 13758931139)) (node (lf 1941707) (lf 7969669061156398088212) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 3187075) (lf 999917876880801848) (lf 10403029131)) (node (lf 61027123601455) (lf 94566053756972) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114947084) (lf 8855473103149164445786) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419314353) (lf 846759197344530454) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243022086067363844) (lf 1135002772535476270) (lf 1153042464174211142) (lf 1243022086067363844)) (node (lf 93091568007182266614972436) (lf 1144009971320422446) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14161584277) (lf 122058407960636) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050138345532) (lf 7674593216869081333786) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 120958896734348) (lf 981896877879017548) (lf 120958896734348) (lf 120958896734348)) (node (lf 12685107373) (lf 8855355989767643299894) (lf 12685107373) (lf 12685107373)) (node (lf 193520221224992) (lf 999903580276637708) (lf 193520221224992) (lf 193520221224992)) (node (lf 3195163) (lf 936856480001851424) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1220741) (lf 3490135) (lf 7231952435987167510576) (lf 1220741)) (node (lf 3959808043) (lf 1144052852877934716) (lf 3959808043) (lf 3959808043)) (node (lf 1035937878814244998) (lf 8855419052257054507084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980517101) (lf 1044916484389994516) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758734477) (lf 94567060045829) (lf 1153029269363392572) (lf 13758734477)) (node (lf 7010555477762724118670) (lf 837765192095268910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1135039055815180400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 7674593214670058078230) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 8053489669) (lf 1044957174105440348) (lf 2214797333)) (node (lf 101717107859607) (lf 102262634922036) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713690646) (lf 17181925598) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140204310257855) (lf 999917874867535898) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 158331889188880) (lf 8926183502) (lf 158331889188880) (lf 158331889188880)) (node (lf 1432213954964668462) (lf 1144014369366655030) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 57731273252903) (lf 1153002877996924942) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 140751984590880) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598023) (lf 3408231) (lf 1153030368069730352) (lf 598023)) (node (lf 26941055082509) (lf 94566053478444) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 138546787303502) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 7010591491709087449108) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 94566926106668) (lf 999906882167013438) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 837765193437495342) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 140754333909014) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147447) (lf 7674692293861860409366) (lf 8121147447) (lf 8121147447))) (node (node (lf 1270046982567772170) (lf 1035927978913873974) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 31339772813337) (lf 139646433083444) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388745191309338) (lf 999881590043754508) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3482023) (lf 972868784883023904) (lf 3482023) (lf 3482023))) (node (node (lf 10773132750418941878276) (lf 139646903238734) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 140200551833775) (lf 8043699252721969889338) (lf 140200551833775) (lf 140200551833775)) (node (lf 1908841) (lf 1153012773601722382) (lf 1908841) (lf 1908841)) (node (lf 3473717) (lf 7010609514903689986084) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253521) (lf 3457393) (lf 7969840217733447778360) (lf 1253521)) (node (lf 130304812916909) (lf 837764096744439852) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980291) (lf 1144052852273938510) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992432) (lf 1153030366190682132) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422740499) (lf 819750793317302279) (lf 8560181070686570725444) (lf 3422740499)) (node (lf 3959857203) (lf 95665565319214) (lf 3959857203) (lf 3959857203)) (node (lf 131955422724240) (lf 140754334040102) (lf 131955422724240) (lf 131955422724240)) (node (lf 13872496542763149099064) (lf 1153035863883120662) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14698111115) (lf 1035930175722176519) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 1144046255204073524) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 999890386136907788) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 936849882931986464) (lf 3162383) (lf 3162383))) (node (node (lf 127005338427555) (lf 138547525812310) (lf 127005338427555) (lf 127005338427555)) (node (lf 140750240546992) (lf 102262635151418) (lf 140750240546992) (lf 140750240546992)) (node (lf 1080992019110232232) (lf 1153030365788028942) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506491) (lf 6936768496512700645414) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3162431) (lf 6936804525309719674918) (lf 155655)) (node (lf 8486322021408760414342) (lf 1080983764853276679) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13356277955) (lf 981886981401952314) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 8117540248023215046670) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 3391859) (lf 1153025970560024632) (lf 1646761)) (node (lf 8707709976289488486564) (lf 8043699245025388494892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 981896882577490058) (lf 1144034160575987798) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192074449) (lf 999920073488171028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 95662746484743) (lf 1153042464039993412) (lf 12013707411)) (node (lf 12282388627) (lf 1135002771931185198) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 140754334122032) (lf 6107586627) (lf 6107586627)) (node (lf 2072827) (lf 1153042460952985622) (lf 2072827) (lf 2072827))) (node (node (lf 12684845197) (lf 102263642062906) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029082) (lf 837769591484006454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 999895883695128588) (lf 16980353229) (lf 16980353229)) (node (lf 3195157) (lf 855787287454646304) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3359055) (lf 1153030367398641702) (lf 1335435)) (node (lf 12416524455) (lf 1135039055815114759) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 1080976068271784012) (lf 1630279) (lf 1630279)) (node (lf 2056363) (lf 999883789603913748) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 3441021) (lf 140752388030520) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9371927868729675431980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 9298239996915272777818) (lf 112713566560397) (lf 112713566560397)) (node (lf 8892402629997261095088) (lf 122055857274902) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777027746147745798) (lf 1144009971924451374) (lf 1153040265822011472) (lf 10256777027746147745798)) (node (lf 31339772698647) (lf 100061329932340) (lf 31339772698647) (lf 31339772698647)) (node (lf 120960776290500) (lf 936853182742134846) (lf 120960776290500) (lf 120960776290500)) (node (lf 1139548160517701820) (lf 999900282681229338) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14966546575) (lf 112159112495180) (lf 14966546575) (lf 14966546575)) (node (lf 16980091067) (lf 981884780365332534) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 999913475881435148) (lf 811043) (lf 811043)) (node (lf 3277089) (lf 936857579513495584) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3473755) (lf 1153022671488221232) (lf 188423)) (node (lf 11611234443) (lf 783720901215895596) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 9298194953222417596492) (lf 5436416071) (lf 5436416071)) (node (lf 1941677) (lf 7674584206371291693076) (lf 1941677) (lf 1941677))) (node (node (lf 9961448974183116652550) (lf 138547525812229) (lf 7969930291925018607676) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 1035923578652360750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139599) (lf 846753702403866636) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056403) (lf 999895884366217238) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 138547391594548) (lf 5973155865) (lf 5973155865)) (node (lf 105015642742935) (lf 981896874993221684) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401625) (lf 1152999579327774732) (lf 5973401625) (lf 5973401625)) (node (lf 17249067261) (lf 828752495148040224) (lf 17249067261) (lf 17249067261))) (node (node (lf 11476967587) (lf 126450682937351) (lf 11476967587) (lf 11476967587)) (node (lf 12819292335) (lf 9371927874227233570870) (lf 12819292335) (lf 12819292335)) (node (lf 131407277777063) (lf 1153006176531857422) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359023) (lf 17181687840) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598041) (lf 3309929) (lf 1153035865627951152) (lf 598041)) (node (lf 33538124849165) (lf 819749695416352812) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564335817) (lf 1135026961187029070) (lf 14564335817) (lf 14564335817)) (node (lf 17114734831) (lf 7674692292762348781588) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956877) (lf 1080958476085460997) (lf 7969930293024530235454) (lf 9731956877)) (node (lf 11879702673) (lf 9297996778346138517550) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 103360737280032) (lf 5436448785) (lf 5436448785)) (node (lf 7986798647) (lf 999903580947726358) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269899) (lf 1135007170716205110) (lf 1269899) (lf 1269899)) (node (lf 66524279119897) (lf 139646433148980) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245001371) (lf 792710503452639244) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 855780690384781344) (lf 3211529) (lf 3211529))) (node (node (lf 30239724216359) (lf 126452897726550) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248542909) (lf 9371864826031473524794) (lf 17248542909) (lf 17248542909)) (node (lf 66528037642281) (lf 1153018271159943182) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 7674728330355460833316) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 1153022670817132582) (lf 286731)) (node (lf 2751782949) (lf 1135026961791287386) (lf 2751782949) (lf 2751782949)) (node (lf 14161633475) (lf 1035930176930496570) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 1153042460416114702) (lf 909355) (lf 909355))) (node (node (lf 1812045835) (lf 3252619) (lf 1153030368606601272) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 9298077842039919706156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140421) (lf 1144040757645852758) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507191877809) (lf 7305604289999667413014) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 95666572017710) (lf 8560226107782356140102) (lf 14161207443)) (node (lf 33538930286629) (lf 9298140893534214635566) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 138003608961080) (lf 14698569923) (lf 14698569923)) (node (lf 2072701) (lf 828746997589868570) (lf 2072701) (lf 2072701))) (node (node (lf 14832279693) (lf 1144016568389681159) (lf 14832279693) (lf 14832279693)) (node (lf 1548349) (lf 8855274924974350483510) (lf 1548349) (lf 1548349)) (node (lf 17114587355) (lf 999900281741705228) (lf 17114587355) (lf 17114587355)) (node (lf 3326229) (lf 990895278289027104) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3490127) (lf 8560226090190170095654) (lf 1597603)) (node (lf 15637749925) (lf 1144046255808168048) (lf 15637749925) (lf 15637749925)) (node (lf 56630151012419) (lf 981896874993303628) (lf 56630151012419) (lf 56630151012419)) (node (lf 8389533805) (lf 828743699054985236) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 8117423179721670639676) (lf 9887652990688889487364)) (node (lf 105015240155303) (lf 1080958476622889004) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 9372081016405773746266) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 6789140491931134230550) (lf 974965) (lf 974965))) (node (node (lf 12282159251) (lf 8926117940) (lf 1044957173300133968) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 1135007169977434164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960776175764) (lf 122059750137936) (lf 120960776175764) (lf 120960776175764)) (node (lf 1720444884832141374) (lf 999903581216161818) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14966841495) (lf 1135019264605519879) (lf 14966841495) (lf 14966841495)) (node (lf 16980091053) (lf 1135007169977630774) (lf 16980091053) (lf 16980091053)) (node (lf 15906414757) (lf 1153040261258608652) (lf 15906414757) (lf 15906414757)) (node (lf 3260709) (lf 972891874627551264) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1153025970023153712) (lf 1237127)) (node (lf 12550758563) (lf 837764092583641132) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 1135019264605880396) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 1153012774004375572) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 94561490010119) (lf 8117540273311982485564) (lf 783705509597364358)) (node (lf 62125695688745) (lf 7527091332868290822190) (lf 62125695688745) (lf 62125695688745)) (node (lf 12322785372643846045710) (lf 936826794463068174) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8389599349) (lf 7969822184643240591382) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 139647037456436) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 1144026463994478644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601495359512) (lf 7231790286609372577804) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162371) (lf 936838887815544864) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 131950455947342) (lf 12013887651) (lf 12013887651)) (node (lf 17114325167) (lf 9298239977124063477814) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 972855590743441422) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 6789194542823244169252) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253511) (lf 3441003) (lf 999920075367219248) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 9297978762848117375020) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1135033558256894030) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 999903580813508628) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 94566926450732) (lf 999917877283455038) (lf 14026940557)) (node (lf 11879686289) (lf 8043699246124900122670) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 16846143520) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 7674737329858134196246) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 918836587625283642) (lf 14698111123) (lf 14698111123)) (node (lf 12416639145) (lf 1135026961187029044) (lf 12416639145) (lf 12416639145)) (node (lf 9224362949183415074970) (lf 990868890009731084) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 990888681219162144) (lf 3326217) (lf 3326217))) (node (node (lf 88859811084653856798556166) (lf 8053768197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685090993) (lf 1080966172667134010) (lf 12685090993) (lf 12685090993)) (node (lf 13282196226605859799080) (lf 7674692289463813898254) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3277113) (lf 8560226089090658467876) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 1153024869840420902) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 126452897874022) (lf 3288670245) (lf 3288670245)) (node (lf 1459205866317692932) (lf 9298239979323086733370) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 109412288176133264657432618) (lf 6493929535256949604372) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2885902347) (lf 3449251) (lf 8560226100085774745656) (lf 2885902347)) (node (lf 34637904994343) (lf 94566053691436) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947140) (lf 138546787582038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419347121) (lf 738672804677025814) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220629) (lf 1080959575597105159) (lf 1153040265150922822) (lf 1220629)) (node (lf 64324987297813) (lf 1080959576134516782) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352149) (lf 936852083230507068) (lf 14564352149) (lf 14564352149)) (node (lf 14020088513050675347548) (lf 140747823382554) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 120956615032972) (lf 112159112216652) (lf 120956615032972) (lf 120956615032972)) (node (lf 68723570810925) (lf 918834384776822838) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241787937) (lf 8117414146134136815628) (lf 6241787937) (lf 6241787937)) (node (lf 3277079) (lf 122058541875232) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3408215) (lf 1044957170481561638) (lf 303109)) (node (lf 1400875) (lf 1144052852273938437) (lf 1400875) (lf 1400875)) (node (lf 127007083520195) (lf 1135019264605601868) (lf 127007083520195) (lf 127007083520195)) (node (lf 8389500973) (lf 891794094777696276) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552835723) (lf 3473791) (lf 7969876248729490063420) (lf 112711552835723)) (node (lf 96218744414351) (lf 1144008871808794668) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1135033558257041510) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 1153011674626949142) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 131950321729588) (lf 8560280160873489334360) (lf 2214797335)) (node (lf 101717107957911) (lf 102260353220660) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713788998) (lf 138003609223256) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304358953183) (lf 999913476820959258) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 122058542629014) (lf 1144026463994478599) (lf 122058542629014) (lf 122058542629014)) (node (lf 69823216705583) (lf 1080963973643943990) (lf 69823216705583) (lf 69823216705583)) (node (lf 15570862244) (lf 1153049057351761932) (lf 15570862244) (lf 15570862244)) (node (lf 3227943) (lf 140751447654432) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139271) (lf 3490145) (lf 1153029268558086192) (lf 139271)) (node (lf 33538124898341) (lf 981879282806980652) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047159881) (lf 126450683002958) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 999895884231999508) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 837764097751072812) (lf 1153042463503122492) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 819750797746552878) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 138003608666132) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 1153022669743390742) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 918834388602028086) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 131948912164916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 675616912067182604) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 792724797103849504) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 138547391594574) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 9372080996614564446262) (lf 140200551866543) (lf 140200551866543)) (node (lf 1071984270166769830) (lf 1153011674090078222) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3326257) (lf 7010591500505180471332) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1253509) (lf 3375473) (lf 1153049059767681072) (lf 1253509)) (node (lf 97318390243469) (lf 8043618180232095678508) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996939) (lf 1144046255204073550) (lf 5167996939) (lf 5167996939)) (node (lf 62129722499121) (lf 1153029266679037972) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 1144008872278605868) (lf 1044957172092174398) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 95663283617838) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912656949392) (lf 936838890701586468) (lf 114912656949392) (lf 114912656949392)) (node (lf 13872496543863466164280) (lf 8117504223624242528278) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 102263507566650) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 1135033558256894004) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389369947) (lf 7674584201973245181964) (lf 8389369947) (lf 8389369947)) (node (lf 3260685) (lf 846777889042399264) (lf 3260685) (lf 3260685))) (node (node (lf 127005338443943) (lf 138546787303429) (lf 127005338443943) (lf 127005338443943)) (node (lf 104466222612656) (lf 981886979388653626) (lf 104466222612656) (lf 104466222612656)) (node (lf 132506789404841) (lf 7674701296663068655630) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 140752387866660) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1153025969352065062) (lf 1204359)) (node (lf 7046832169) (lf 131950321795184) (lf 7046832169) (lf 7046832169)) (node (lf 1614019) (lf 9372080998813587701818) (lf 1614019) (lf 1614019)) (node (lf 1941675) (lf 999881590580625428) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 3219847) (lf 1153040264211398712) (lf 11476770955)) (node (lf 34637770743823) (lf 1135001672419557420) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939107644646129676) (lf 1035947769116541018) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789224625) (lf 882787994900365334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220755) (lf 1135002771930857479) (lf 140752388145222) (lf 1220755)) (node (lf 93091568025196665124454420) (lf 9372080992216517935150) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832836805) (lf 138003608993852) (lf 14832836805) (lf 14832836805)) (node (lf 114852565098911132447113276) (lf 999890387076431898) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403111055) (lf 981896874993221639) (lf 10403111055) (lf 10403111055)) (node (lf 1548475) (lf 918834387595395126) (lf 1548475) (lf 1548475)) (node (lf 193520221159456) (lf 1153025967607234572) (lf 193520221159456) (lf 193520221159456)) (node (lf 3244315) (lf 972885277557686304) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1351813) (lf 3277145) (lf 7674674293757002055728) (lf 1351813)) (node (lf 3959775243) (lf 783720896652492844) (lf 3959775243) (lf 3959775243)) (node (lf 126457260597382) (lf 981896877006602316) (lf 126457260597382) (lf 126457260597382)) (node (lf 16175177933) (lf 140747420729364) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046280383705464964) (lf 112159246352389) (lf 7969885255928744820796) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 918829986595897390) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1144046255204139120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 999890386807996438) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 8926462004) (lf 140752388325468) (lf 3825410069)) (node (lf 135802102669463) (lf 1135009369000722484) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419007622332438) (lf 639588115048153100) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445881521099734106302) (lf 1153040262198132762) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1335331) (lf 5772001287) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 8486484158687564480566) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798918) (lf 6124994650483552600078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 122060555386912) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335877) (lf 3424615) (lf 7969930285327948841008) (lf 335877)) (node (lf 59926672416805) (lf 1135001672419278892) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012103) (lf 139646433149006) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 7674674278363839266836) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 94567060324396) (lf 7674737351848366751806) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 837765193974366254) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5436465225) (lf 846761398985261082) (lf 5436465225) (lf 5436465225)) (node (lf 8523800679) (lf 7969840199041750106134) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270064574753816586) (lf 1080963975053443126) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 66524279136309) (lf 119852807929908) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584816600607743361050) (lf 1153003977374351372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 122056931065888) (lf 3514795) (lf 3514795))) (node (node (lf 11611185315) (lf 139646433083399) (lf 11611185315) (lf 11611185315)) (node (lf 17114325175) (lf 8486421110491804434490) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642343) (lf 6936768483318561112078) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522869) (lf 1153024869706203172) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384593) (lf 3482023) (lf 1153024871048380472) (lf 1384593)) (node (lf 130304007577741) (lf 9297996777246626889772) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698520779) (lf 1035947767908483158) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510795824) (lf 8560226080294565445652) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5570224147) (lf 819750798753185838) (lf 999913479639531588) (lf 5570224147)) (node (lf 3959873587) (lf 1135002771931119662) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823225868432) (lf 846773493613166640) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1024123) (lf 999917874599100438) (lf 1024123) (lf 1024123))) (node (node (lf 14698373275) (lf 1080966174076698682) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 138546787582004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 1153012773467504652) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 972878680487821344) (lf 3211535) (lf 3211535))) (node (node (lf 127005875298467) (lf 139646903238742) (lf 127005875298467) (lf 127005875298467)) (node (lf 140750106329264) (lf 1135009369000951866) (lf 140750106329264) (lf 140750106329264)) (node (lf 909421) (lf 7969930266636251168782) (lf 909421) (lf 909421)) (node (lf 3522875) (lf 7969786164642314584102) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p34255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c312862103ca19940ff8b79165a0ee439988b70eba1f243fb82a3047a2cf41e183848fef189430c82c9059a42021d7c6df0dc62dd40ff8b2c84c70e3c2b28b6d0e0605e40e2864f0c4a18640f2839f167a08f41db8733116622dc3ac875d0fee21b43e4837b05461afc164861704c629741d7828916fe02f431a8b4aa3bb0e7c59e51db8e6645b68ef82a2a1c7185c423887f10e1098e11c8703076e1ccc459875910da185c31b83ad16fd097e11c864f21c62cf41db8733116622dc3ac875d10da1f2430b82a304c6097c1e48fdca1c7189431090e2a2930bc414350e387a60e1249ec0bd051915960bc81cd038a07942b28b750cda199433581ff15922de45c08b2d127a193c5ac8b810dc61c0439988b70eba1f2441688b30eb21fdc457876310ee189430c84e112820a8c16482cd14ba0a1c8cd838f167a437e17f837a9283181c30a867f052a134a395c23d05fe0dfa2b2c5650dca2d8a33ac6190ce915962dd8179038a18643958565128142061438a5c928305e40e28b728e571cac5bf86ff0b4605e40e6864f03ca19a43338ac917022d6449e8733116a1d6c42f89410b851cae2d18179039a071432781e50e5617042ee8b738c3216ca4a0c43116c524f6312862112791cae42f875b116a1caa49ec3b1076e2cf40bf838c8e57193c31186210c3214242bf86cd22921c8439b8b810cef1c0439546758b6615968b685b882f32d8c0bc866d16ea19bc5c086df0e02168c5ac864f03ca10c42b245c78ab2127442088b1104115962e1885f0eb622d43954179928647741028677159205e45b144cb8c4a188411e8239167a2974181839d070905e61e4817882fb0efc59e41798cd62e0437087010b9e171c32781e502f20be41818b3d047a0edc8f08733018222cc3ac87f702f905e63358b810dc21c045ac866516f2193c8f58733116622dc3ac875d0fee210c43687c923da2cf411e91e1054603041668a5d0cea05e430b86bf02fb0dfc0ab81b282f30b2406086250c46250c49f847908e2132c2638b6d1696438486f90e50e9a06cc5b9817902fa15942578411006119de3358b810e022d643328b790b9e171c56483210c9e07944a0893d02460cf41a3834516c61b848f180c323d61ccc45988b5116e1d643ad875d0fee210c43688390f9247b459e823d05460b2416682cf14ba47bc33a86170996438c840853d08ae051c8ed46758592189431086190c5e18c433a867716fe2d2c87583ab16e612c439351ef8d7e0dec1c783f6a3db2d643358b810e021894310838d02fe055c5b6850308f215828f5c6250c420edc59e8169071947a642091e7916222828f1c64f0c4a18848f08b3d071a0e148f181a3033e37941f98e10a3cb21fc3e451e3859a0e7452e51e18e0208f41db82a90e66477e3e4887f116d4776101866d040d476e1b5806b0fde476643a876aa3af101c21d51d580a208941578202a3a71e1c0b1c89f0f4505860b1800d02c1042606d81bc820f042408386cc80bf018402f808f015d4746002800702b9453e377914ea39f116c27c51cda39a3d941108f72a39b087410f8f82a39700f40a78088a393173422f91b4a38f173c31551c580a647128e1d1c31f4611347da4f9b9f363eac2228fa29f37112c2288f9aa38b102c21c51c388aa11447ce51c1a29a10fc22c845b097546fe38682450c5546d602891b4a37b01441138088a377003c000821903ad46e623f862aa36f227c3e751b5840e00bc21e51b388b613f28d8c05308be02228d7cfc90cf23eda8d6c7090dd61b323d5c89f0f5546ae1118051038a081a8d4c051044a082240dc89d1035469e37f87f50ffa1d8c3af88a11092156c2ae86b30c0a1c7a8d2c66f079e1cfa8d1c7072343190c391519f88d202228cec6010c0e1b041bd8889112e1fe28cdc17f23330f0c635518191621fd28b4c70105fe1b8c1bf91790e5945468c0859a89f71d6445944f589ea020427d50a989b611c424e4d93849e094465ad1510ae132768548d93092242aa635c70d188b09141ce838896e7192c1d5828a955332d455488a10ec622bc6354aa9955246646598cb50e022dcc36991690e3631142bb8c9ca2d30e3c1c98c0d0e1a05a41e19168a3332aa48cac3af0c964616383917095532aa48c28cb30b1646528cbc3890c3e1c9a8cacaa9230a32cc8c9c3ad230d46460e982c904d5463e284856ea2cb1c1c30e9164a30b32d438091850ec622848be8b72a30b22bc8c2518d82d20e1a8c2cc6b19693226380865f08f21cac35c855898d71c046448c6b0dc246128c5c3ad2313162c8c3c7070c861c9a8c2c65f0e55460e3248726a3034564427517f884a16e28bec6d30c6e0e5c38c4c458e361c642b9857b0c5a18dc6228aa9017a109423f84c2a2f71c0439787310d5e17fc38c5179916645de45287f6a2eb0bf41bd51738b161c828b8c58b0e4d45be26d859aa2db11942fe516b8e02210442187630eb2228445987170bfe1caa8b4c2450711459e1af86f8a2cb0eb439351638e021cbc4598759108611d431c91630d7a15628b1c7010cc208e439691618c2e22cc8afc8a510d9457636786350e31456e17f837ca2b322c445751578ebe22e28aac56f0d960e2a8a9c56f22a3143c2888030a29f19b410085daa29b102c220514b8dda1d128a4c57f0ad1451e23884310999451611e823b148d) (ReplayFast.packedGroup 6 0x4682903c65f0e61465e3869196a40b199c3a15163a2c62d2a901c6e30e5d215e37f88af11661d8c3ac88a1108647ea3afc75f10ad47ae2bb91eaa3f715742ad86050d661c5a8fbc5770af62db423f8b4a9b272d2c3e4d19b16b11d7631b8a5c8eb70f0c3ad86290e1a05a48fa475b8eb605a438691f68eb705a41258ac91b262db438191fb170219841cf83d3165a1b8c1dc8733116a22dc3ad875d0fc61f241e1824b159247ec5c083d3165a0ee43718661046e1c341c382f9036e06e409180c1065e0a9c1ac82c907ed0f4e386830307a60e1a8fdc24b1592091452e824f0c4a1c344a183d923f6452c3a186c50dd62cb41c38b75041607ac3a483f316f20b348004b738c6e2dcc33b52018a16143401851fb8e1a0f643a24d938e1a250c49f817f0ae215b436585731b261c341c6838b07620f641ea838f17022b2438086610e6222bc3b188a1074e0e8c5bf8a5d0c6e1c728f5c17516d9477e43b867ea31b198438086e307721cb28b8c8971169458638087170f96420638086df0cb21cb22e1c5a30b852dce3e5871c90d70f7439f43afa2c219da1c0c76310d6185a0bec71f0c2e2284458886a82f32db40bc838102fa2dcc52e417d82fa2de4386817921020ebc5bf863d0c5542061cf817d16f21c3430f83af16fe1c8e3a5872290931d7c42443af8c6e0e862bb8c8887032db423c865f0e0218743148381004e00bc0e281cd075e121c33b88af11661d8c3ac88a1108621b41d08b7f22e20e7c386838b070a055c2b086b30d7a24f452e90810c6e1c62840c7150c2e08e4840517188f21c04386840f0aba1c6c0ab838f07150e8623c87010e1a0e842ae815723bd0e862b9870d237d0e0630e870d231a2d2c8cd8b7f070215cc8df4381a31a2d2c8cd8b7f0e0211e431483a10aba055c314861d0e1a47ac1c083a707110e06386838122e147ae0ab870d23bd466e31a857919110e8632f87010e1a210442187630eb2228445986770e621b8c1d88b2d06060e141c7839d074229745bf86390af21c728c6c629128624fc23e919b14ba46345bf830b0c521c340b691df874e0e2a8c6c6372319466e185870d074605b41c5518d8616197c380870d03ca05b408f850d07160e3408a838f0762048c1a38731165a22bc45a86e30ec61d6c45087e30e321ad41994c898e02103c38b84c791421d8c42088af1911103e23c865f0e021abc359867709f615621d2c8a5108505f649f817d038a088c0f183a3074a2dfc0bc817d038a24fc11181e316e609144a1840f098e0c0c1858b2d0dc611f45a5856316da192e24284808ac718bc32991e10ced131e38683d5070912062418030881f05e40e2893f0446078c5b982451286103a1d2c17d038a24fc11181e30c8e05e45b982450e1a250c1d28727081e2d642638563061618c45a5847d890211f40184563927e250c0be81c50446078c122817916e60e9420786470e1a1c9c2b9846f0ca61c042638303165a1b8c2b1838907620abc396828b115e02b425487631696208426e849c8ac715cc237870102ae158c5b6855d0cee13ee27d8842898f0914386838507160abc0c4828a881f1c3410282030dde0c0c1c586cd0156103c089803082fb07945ac864b046e187c122824b14ba2b242638b7f059a18cc3298701231a1cc48ef817ca31b194c38683b107722cb41d08303070e055c0bf8b6d08f247ec3b188770f8f138433f44c7859a18cc32984c7115e1d8c43b867d0bba16ca263c2cd0c66194c38087310cee0ec41dc86af0d6e2cb4181918d0e32228445187630eb21f1c4358879054a185c263867ea31b1c341c7918c8c972d64329870123d629749008b4b09ba18c4238919b16da480c3b18877114219fc164864b16fe468c2bc86770d5e1c5a325c3a50c960a1a901c701115e47ec3988157076231aa8cdd1eb23362972900d1eb14ba19341d1893ca3d72d648f58b4b23fa45fa8ffc4cb116947f63228b4aa3f71c0442088af0ac247e635c8676a3ef0f0c8fac39f071147ae0bc91eaa3e71b8433b51eb873e47aa8f8c8a9104b21fc41251eb89ba18cc32987010e1a47c433f88770ec622bc33b87310dc60ec48f58b2ca3e311c426e86530e1a0b241668ac907820b0c1c280c10606134c596882d0dc61d7445b8676a3df19f48f6c8a3114a21e28f5c3030709478e8ac8876a3c311d438091a2a37f0e8439351a391661d6442188af0ec622842bc87170d6615628afc65322931c04396508187822b225b9c647237d1f2e8f388ae8ec308a411185b28ceb11e45ac45658ec21f2a0bcc179044608a45b944cb912e217a12fc23d054505f611c82cd054505e60bc81c502fa2b240fe86690ce905f62b28b6d03ca250c148825f170219ac104817d09950eae8af861682fb1ce43358b750b462d6423c866716f21c0c327817d21021d6443686170c6618bc52e8b7f0756468a840c5a310ba2d8c37287f78862170a265c25f17020a444a1866b04121bb45ba85a30aca2db45ac84790cce2de43818179038a193c31083cb02fa1d043a38b7f09c218bc2bb861710d61d8c43b88a10cfe1c741c787f684c7218443f883a84bf097c5ac417d847a05f4265425f82f20ebc39482910aca2db438181cd038a189430c81e5128611e4131908116ea082433885a304be452452e50818aca2db423c8179075e098c38181cd038a)) (q (ReplayFast.packedGroup 6 0x1b32949cf93219a16648695157833a066404e80be905f19642e047338e02197c269873322ae20ba948c40b08754a3e026805105814a36381870518114a2e3818701195d4a2623884db09a54a1e36f86e119191fd637f87f49147168c32e86e7250d210e42188a2a50f07ac2e0528585e20a3a8f3c6ff23cd1c6637f87188fbb0c6413587dd0f8721fc3e152838f36057238dc6ff0e3545d611e9174a43b199435252158a06156a8f3c71923ce4852416c87f10591fd690e87f4a50318a4261527f861a1b3293ec705047a0ecc1bd527ba3ca1fea931c06b24c602ca93cc6670e7d49de33285d4a4eb14242c0852c90832104458884f0b3549ce33482e90d49217e42f8897105549c62bb8b72a4df19642df4769911e1da40354833906601aa936c14b01111e4644e8790a4d7218442351b78e161c248db4887914a221c360526999ba0c9c67e48d187260e54468476b8ed601aa929d2530f291e1e44f8786a4cf0bf418d51b78b2234aa3b9c773236e0b7a932ca6107262a02931d24f0ecd49863ea884d0f05497e07a8126a4bb0b741b587ed0fa1496e0de816382c61dca92cc3b915cd492e5c9924b17ad495e17e82ff165d495645a87e3912e1f8a444c89711121b023ecc8a50fb11df644e877ca4a7223c3d2525187662f5a131c6e50a6e098c2df524f913e1dca926c3b524970edc56c52498ee6227c3c95247a2ee1f823b5c76b023221d43c548338ed2223c41947ad911e1eb2922c0eb0111490e0a98088a4830ba41fe523b85ea0bcc04452378cd20b0a914c40d08711d8e385856d0ad6188c3b152038ade18ac288850f048e47f61218030a3f710342038526988b05a462251f586160c2423e51738e121bac335873e915f1c141da92028ceb1c1c8b9417982f222bc8ee4179915e2cf40bc8b810cea187c30d8619078a48a439f4839912e20e2436c65509ba185c43684cca3c3216441748af915e47d28d0c0f101111ffe40687fea32f0b8415f515b85c20b0a457c8af232d454e3f2886190fe2182457c8af116222848d086450af62d2a457c3950fea454c5b6915b170222bc90d91faa1bf1c141da90dea2b708ec2c7915b0eb62cb28a9c8410e0a2d8c5ac857708f21fda33ac6751702454c5b691e116f218fc31e8b4b0f922dfa8f0c6751702194c8f091fb8cee1b845b151e1a3fa19d45c0915316da18b48f091f58c862dfa8a9c64316fe19d45c08179167a454c8d091fb23ea2d8a90ac8af0fea1cb6380872d0d760dea8fdc67524362e028fac8a1116222bc33a91f31701454e284861b0ae618740b5856e8ceb19d48a98b6ca3d7460445051538b1e187430d861902d60f448a9515b85fe1c1430e861b0c32456c1bd81570762454e2b887638d861d123adc61b0c320f7c8a546758eb62cf43b1874716fe468445088b1108219d48a951a18e0a18b438e8395232f191c52e51538e0a2d8c3fbc5030ab11d8e2bb857516fe19245a5475ba2a61d8c5bf8b6d0aee1d8c5b68b5908f2454c5bf86ff0eb61cec31687f7232e47ec2ae88a5108221e4458882111421c743a486450c8e2de45a58a5d0caa42a4130867ea32f187c30d815723e9454e0bc8b810e8e4682421c8a510a1209e0ba8c6a8fef138426d8b790c7e2d2a3b1c1791702163c3ad47599142159e458882682f3486c8a98ac9242a210c3ac88b3247a2dd4336817910821d8c450923716fe092c3ad870d247619dc2b386af0c5647ac8cb47318b461fda0bccb590cbe05e490a88430eb222cc8a98ac904961c043ad923d0e6248ec5ba83b10cda48fe0d382c6a47b1b7c32c8676a3d748dc8f58b7ea42b0e7c90a523ba2a62b2412586770dc647dc5965239886216fa8fcc85723f1485690a8157246e2dfc380817516da19d42bb855ca46f0e9c0b49215a2a60f0456447238c7a1c8a8fbc70d06060efc1c651978e0218b438b518f88ca02228a9d2150cc21c044a1893f24662cb43718733115e1d8c450918f0b0e2db40bf915316fe0e9c2bf864aa2a705fc380870d22a60e3c38e86351696455623f85090afa15ba8a9c17f128624fc2c0864b8e1a454c1c5915506120c2c3254587a42a19843809233165a1b8c39988b30eb2210c8c788af0ec622848fb86b316b211e42ae81570b0e2dfc38d871723460e3c31b8b4b14ba458e2c480bd0335161e90a86610e0248cc59686e30e6622cc3ac8843231e2d6423c855d02ae0e9c1e18c6b232e29742c39162a3ef4854330870124662cb4371873311661d64421918f0cea15623cdc89d0f3547663d391bfa3b201aa8c7c5730e1a460c5b6817f231e15cc386861d23ee46fc5bf51538e1a18a4127825122a5460e2b9870d0aee15d45bf8b4b074e460a91ac7a50fdb223c3f65233873e484a918c22f0bf948be1cf8169078121b643688a5105148561cf92148fe321343f8522d8a0614e2915c12d011148a63628384a44f194c33b52258cd21aa2438c8710c2d488e33482be89031c343658309061612042b852218eb2228a90fc4dd0cfd468e38184750c6a468a90ec76311421c621e0c70d04960f041c4521b8cbe2d6290cc24b0c55485e21284baa42b0ee4596921382d20f4a8b8d17110714836326920ca4231504294520f848a0e8c906c0bd0515482e4588840a3f31c0c2ae855b0c1a47e28fdc7031086228c8fd52098e021cc28d0c3a70e1a) (ReplayFast.packedGroup 6 0x4d0e1259343256d4d6645c88ab24121cbc2ff86af0e2d4d5e5f784db17c14d5618186cca6a71b5c99f489d8cc22272985c39310f90e761ce930a90d71bb4337886aa6a31b64444534f860a08129a6c24105154d2e12082c2a693036c05953358c6a4cd29a3cb4909b62d5a9a2c4790cc613529a1c18b07194d063699284a67f1c5c3e5872ea67b18442ac53318da618dc998533b8bba228a989c66f26254ce631b8716a66f0b841fd51f98dc61b7465f516ba2d647e299ac63715154cce8ff88a2a2a71b9c0f588a322a60cb2998c3970e3d4cbe2d186e7111125063318940a65b151429c52b98a06151495c92a4a65709441c453298bba175295cd2b90a714c9e369871aa64b202c37c5323817a193412082e105154c86401878902354c7e3b788a0a3b347640de531d8a8a48b298dc6cf25094c66314828aa2cb15fc8b253178836149a95fd2bf0e894b061d192c0a62b045c0ca5313879e1d12988c7870ec94c3e32385b8a5ff11fc97f530d84760bf41be530b848a0e12419c47f0b0615ba277c83309dd4c2636b86cf25f94c1e1d68726a60b22cc9108716a60716343935301849e094490052ff8c9a02f426052fda2d61564302860d0e2e1f2c33b52fba2e214e297cc851109e48848ac92f78e2e4bd62ff8676a5e745642ac860d0ced4bc62ee92ef884e174a976c5410de94bae2848526a5d31f2c38c52e78392078a972c175073e192a971c40708714b862be92df8a124abc937842508d615440a8852ca5bb15ec94284db25b7485445546c1907a1b0296cc66b0dd6117423585d2a5af3edc7d684c91ba54b561148202a5a70e942ac52d1882a206403547218c861c82967c88d0dea4b3642c8890a5973ef47d685331d55108632284210b614b2644388b2a58f212436052c58c8616c2961d22111254b06122838aa57f18941c452bd85860b141248206a57714dc95cc83910894ade1258384a56b18642d852b39f923ef43798f848fab1d9c3ea82dc927b24f48a152b18442084c41752af8a1215f42128526a55b1d443bf52ab8f221d5290bc645242d4aa617382e501114a9e3218674a54b15d423a87f6a54715f4950c5090ad147062ba91c08e870f3c3378742a53f0bf41bf52858af649c631a8716a4df191421285b090ff136c43f52638d9e476e31a857923b6497e8f48716a47320b442352158ebe166a901c6490b1a1c828edc5030af2470623a8558a33b11e42ac517585de0bac04451618c6a15ec8b051698a8a1bd28a3c23d06fd32d611985fc96e720ac41c8536928308e4434493da14e1bcc89d48b18066498a452c70b240521b6238886c913f198c4a0489d8e02476a2e3c7030b8d225e37f8b7284c7168c13148958dfe49c2447c70b1969180e301919c911b1b9491c488b80a64702442c3b522d121fe32d9146905f168c417486b8e1221aa43ec70522e921d6023925e90e7168c93748718c824a12437c70124291fde38187f690cb193449e472b87661caa42dc46709ed16fe2d185be83b300dc0ec41db806e076a0ebc03703ad105601c8414882f00e420b40af806602ba058c033016102ce01980b28253011c0944127808e049a095c047025504960238124823700d408d40c7808a031a064c045019107be02481ee83e301240f841ed809207b20f9c04903e5047601a811c883300e420c41dd806e077208cc035023110ce0258432886b012c21a472f8e021cba2e0c5a30b81070e45281c28f8322943e04823914a208a3b7c8b10edd2166458885a906b22c441a401790ea005a40ac87510291ee643a87b88f5f21d43d7477790ea1dda3e9c8750fa51d4e44787529027223c432480d911e204a3dbc88f0f6d1e5644787948f13223c3c447e7901a1f9a3efc80d0fbd1f1640687c4907b216441e486990fe21c2433c87f10f9202e44b88948fb7225c3ed447b901611ea40cc80b103121364058868903f21344334805909a20123eac84d0fa91eee42687ba8f6321343d84751913e1d42408c89f10211e7644f879c8e9f22743a74807913a201a3d9c89d0f651b0644686c08f53222c360476f910a1b0230bc8730c2d1db6437861688f7207c23d41c38f52070a035c76f00d51d9e3b6806a8ecb1d9c03547558eca01aa00bc755002d1d5e3ab80168ea71d4c00b47518ea2005a94ec8bb2291481e380920686f71c141bd437f8e0a0dfa1bec70506f91c5e37f87168e3f1bfc38f471d8dfe1c728aec6ff22b91576381855c8ac31c0c2b045598e0615622adc7030ab5157e381855ea523014c94852798e1249e2907c64d241d48a60299228988b1c3462252058e124812391c7070e45475e02991d6a537197c8f951c9845247228d2c7092349080e0288202840b0144102420780a2081a105c0510415110602984408877014c21d443980a610e221fc053087d4536029914c8e831c243a0473f8e121cfa3a1c7090e851d163848744a2971c248a5420980a208222b6c70b0ad915ae385856a871b1c341c645718e1615c22b4c70b0ad115be385856e819f01340674131809e04c205fc03b017d078e01f81e2870b1c341c243878e1a0e1a1c4c70d07110e2e386838aa2fb1bfc8be47278e0e1c9a392c7070e491c863838720a51b1bfc946528b8dfe4a2a8aac70b22a94a66130825b1af14a5e21891208e9f1d3c00b5295814e18aa21ec43d081a))) (q (q (ReplayFast.packedGroup 6 0x222a5fd3eb023952f624a80b0a977011c8ec485d910e21742e154b988ce10e2a5bc04b08064b42a5ac06904ba4e8c0ec87ad0f5e1dd43c580af001a0462a59c13d273d028604f80a10c5552c615080c6a893088ca2454af8f4a06f2a56c4c9019152ae1a391d48ed700d43b554a9880616f4219538b89664e2aa53c46709fd207620a8811103952963678718855b0ab415a862aa94714cc09354a181de129405080bea93f03dc189811aa93b020c04285cd0bf9526e22f85cd252152663f88368a92f00dc09d804708ae4d9aa4ac43f0882020401480cea927083c0e081daa92308d411685b2a73704d49cd548f814a0ab4067548d88b24b8a8cfc0f1233d522e1588205004e033aa44c039089e46faa43c093018d521601c91bea9071a8427a5481862204fc08d547f826a51f607a8124a8f70c549ba54798f160462a3bc03f00760a32a3ad1bf0de61fbc1b6547381b651c604780aea8df026c067546da8ca1e8aa35c8690ff60df2a34c77d018d4f7e9ef87a0a8cf04dc093455b8a06156aa32d24f015d0bb617682350d49518e23393cb09f9518623080ef095e13fa9e4c0ef2791517e07784f6a8bb0b8c352545b83ca0b02a2cc4690d3e515607884fca89b05cc0b78030a897194c36b91488ba3011c2e88dc48fe7186430f82c28ba333440248ddd009637f4a2685d1021a17343f98e0b28a20d140fc93b128a91fce0248ddd27c237ac668804b1bfa51342e8810d0b9a384c2dd805900ba016c37985eb109a1fcca25813106420daaa2bc1cd061951360248ddd009e51341a68345009637f48eb80491bba334421e808708be51562db9453a892513e32385b0a89b01246ee804b1bfa3344a278207005651340985451829a04c2a27c04b1bfa021c041843b005a04c2a25c14d1ba6512c705483f902a20faa26c085010610ec8da840d274f0d349d3544b809237740258dfd19a21664702845b0872471421f802d005e10342e685cf0ba21b341a28131010601f410191b309ee18fc35282ab111d51260e281e29ffb0a847fe53878a064e1a1c2c309049e0e1296ac5db25aa174aa23c5b9045e16c2a22c4e509c22baaa21c3f90d420fda325c1750b06192a447c6990d1e18aa240c17f090205fc447838c89031b2c240488f8c52093c128888ea883140c2b0543f8dc64522a02d405112150f637085030d5950ee2b0884911724a6aa1cd2e90ced50de28194368d5b15dc97e46ab8d5a1864355488d8b462232a1bc57723d31c5c8f4919ca86b1b6c2bb854528671c5c96186f4a8630bec374876ea847508c33d52cf8caa168c2ef92cea85f22a4433867a890315c42428480a85b488438c542b88e213329aac70d26a91f3e3ff929c85b302bc3e782d8a853037416b80af0f9f493c3e75427a292183c1bd54258dee508e405887a8d4717c433286a28f5321a43d4542185f61dbaa0fc431253622dc41684cca83b15dc8ce884911561c72a0dd1e90ab5098e2188262a833194c318941789ca19eaa0ac23b06f5504e2ee926ea82307141015389a71222d2a07c589084a49bc297940d88d61542a05d159229150263e28882a80f219c33e5405a2b219daa01c6d307261c62a00d1e30ced45062de9140a7ff13942bd859aa7fb109429653fb87be04c29fcc2a103d94fde06a81bca7eb0c4c0eb410f82620436087810d0d994fce12481fd098b19b415f44bd81ea046a25cc4c50c3a12f2254c4b9095218aa9f8c309049e0e2a9f7c11b27db0da49f5c7f10f194efe222840302324efc20a53e98b7a07ba9f3c1df27cb191c2d953e3800a02c29f0c14b044e0cf41b953df8f2204929eec03301be1d529edc5c508751a4606d8033008e03d43b544c18c3e18a426046878d221a1c31553d98096011c77849018cd61d1247ec92512020ed447e53d78b3244ea9eac4150ef720643bd53d38bfa4f460418550a79f144c36653cd81e213fa9e5c07d0aa14f2625884fea78f03bc27e53c5824a004c0f653c38a1216040b5856aa5ff160c97f52a388fe4a8a9e0c6c30a514efe40c878ea77b19e48a151ef8c5e47ba9ddc44b0ed14ee6377866d040217529dbc61d0c520a1a9dac4a5096618aa1aac219006e011c09c91be869f0d54362834ea767070403087b103b54ec628a86cca75f039c9c5411182221b329d6c0f502311de6033806300d2075c3d8878d0ef2046c00680aea747019c031800f00264e8a9d5c37327530cfc19b86cca74f0d1436653a58f5a1dd405753a3815e4e869b08118a73f03dc08c539d8f261e1c08c539b81ea04643c2879110e94e663d8878ca72f493c3bf42758c8e18ac13a85b2a72b03ec0af81270f2a1e7a3b8c15f0f361dc29c9d15923021cb29c8c6b70d7e4e3e8a4938da2f20dea8f7d1ef0e2d463e020918ea717026c05f538990161bda44dc83d11354e1e36d85450a6d4e162ff9148a7071b7436d8bbaa7031aec1bd537f81f604929bec0d701aa3daa9bdc0e301b2372240fc767103e17ba9bcc5ff0e2d4dde7b790690b324182439c6df210247fc43951d788b2475a9bac1c103ad4dce2c48528a6e318dc38e536f82361e1c3c9536d8cc245229b5c7db06354da626d8c329043159c4105367843646fa9b2c6cf0e354d8e1e2839f070e0e2436286250e7d4d863bb878aa6bb46fc9ae535f8dae1cba9aec83f0a9d4d6e35c860d0ab1) (ReplayFast.packedGroup 6 0x563aaf3c1b30e7606d2adec0f5026a56f2955d2ab024d57960f1830506ad4ade1eb92b6a8431b74a1055e38cd6174aad7d5af024d578632185b8abbf010401f85b89f130f646224d699ad23e2c2488f88abbb168c32d847910d1576e9d78194abb317c49dc53518b464d428c8c63b0d4e46442d955d7824607941ab55d588aa1da2ae9c41329d557462388868ab9f198c43455cd82d61d8aae5c6551751572602880530bb5571e31482888f7307b43dc8796ab8b021c10255c3838a0812ae0c6510bbe1b642e045b58c8e16d2adfc4e901b619fc306849cab7b4dbc09255bb81ee046aadcc5df0db21bdaadbc6450b6955e637285a308f210c4abc8616ab47168cad141d1860a074293fc02d005e49faadac24d049200c2ad9c4dd2a2d05560968154ab63218444644c1817a130490655af802e1e5a915c1b9036e032c91555ad90161db2ad5c5a30cb621a2ad4c65b0701569e017841d2aed569618380308bb31bbc2ec55a38dca2222ad0c7fb2b3f479443382a30cfa0794994559d8cd61bac2ea559b816a066aaccc03f00760a121eec66f07ba452aacbc1e50ba9122e245867ea37318fc8dc559581da02fa243c63910d110262048486a43f195490f52cd83d64b32125c3d704960e22ac9c38d0c4a18a43a286c30ae1564625384b70c55554e2d186e703d6554aac7c8670cfd563630c86230975562e32b867cab1306740769156ab0f1774ac2c1d30b65560e311857090b3216443b44c584021312ac0d2d50c461042abfc04f009a06ea2e5d4490b9616ca232d577010e1194abf47618ec20812abfc1e30b6555f60b48386a59b1b6432885df0b824b3437b557b8c6609b2abcc83d0a7d55de2dc944703c50f5612583d507194b4e8f9850325a622caabac38110ed55ce17895718c821aa2ab7c23d05fe07ac19682a323ca1f92914c2010dde4ee41a885dd06b21bda2b6c5dd0cf9074612481fb03a115ae9dc914f08be48a48e2856e8ad315a4a26856b0ada144424280308ad3143c2418568aadb11fc05e864d098555ae9c4944aa8d71c14a3555599142183caac5569848219043155567a29e53a49dc5425a84a19f2ab2c7c511594ba69749148aac7500c8f5930aa82b0bf41c89414aac30d7c36e86f6aa9308ccaa4485d8b4621721c5c62f071552de22294b6a7df04fc9f7443d80a610f2436c63110d9171e23a85c68f9f1b8c3e7454f8892153a3bdc44d0ef5551e0a39546aa1b1b5ca864691826e1a42a0fc65f283d4f4e23593d2aabf118427b53918c124e428fec2ff23f9229633588a4a87f194ca1f553b846654eaa96c13f2a59527e09f949ea95b0364a5654a988a252a2a51c13b294551ee107947aa91703a4a4542ed8c820bb2aaec13d02314fa610a93e8a7eb08649fa54ef846a17f20e1c5a703854e2e073938aa91f08d4a78546f845253ba9bac20f26e94f6e22f93da911b196c44646a38c761a8a9bec0d926f94dee072937aa5631b7c95853358c5e4cd2991c3a9264520be36f882e90eb04d443a472b8e0a1caaa34c0d705ba51a43e6541184465042982c0e9291d174602285d0a607039ca3749018dd62402324c64926054a4622d92908f9f0ed43e790dea3fb08ec1da837a914b1bac96a438ba60a50fa0b6c47d23ea05b41c54173817a11fc45284c30c5605bc0b9841d23f94d36171934caab71ffc456871aaab346041bd51878b0a461a27dc55d09f64522aabc5ff0c0e4e3aaaac6ef0bb5490e1189242907f08ac0f1454f8276100c2998417107e153aaa9c8870fc20cb2aa8c33d0261553e22980e50ea955364088862aa97116c21f5549a47617f23bdc0df092210643bd80b28a3b147436655478de60daaaa2c087010a080c0158130aa87011c09d8768aa830854a9fc1c103b154f607480cf291e4a52a9dc69304f20bdaa9cc06900c24f540595537849a0aec94a553581ee050408c55338c821a9aa98c039101a1da4a97c00b08294e8e0b181088ef34e8c3bc552d86260472a95d24f29fd54a62b9819aaa4f0a64a435525891213daa91c6190c4a0a1aa5ac06700c652d2a90c7d30f4d547e07580ce822703bc089519f8466467a054c0ab015218aaa8ec0f104661a7c17b551b81d613daa8cc63508ea15e424b524785fe0ccc923837aaa2f11c424b55158efa1e4406493cb801a0492162c08127950af616286250579544e2d186510701544645d9208873b0c0c1df839caa1f18bca01550d8d9e50e2a85c23d1109382670491230992444aa84c6650ba51d062c78740a8fb03d4a3e52cf8db6151436792ceaa0f04d49d655058e9249e2a81d24f29c1540631d85b2822712bc05f411182260442a7fc08d29fd45fe322917ea9ff034c05854fd8c8a16caa7dc039089a46faa7cc45d011152b604994aca9ef00cc07194bb826e52eaa7ac459087153ce33984f4851f00b421c4285850a187c14754f182a60dcaa77c5cd040d53b622d8438a9d7513c0f154e988be10e29efd3df0379539ea68811aa9cb12bc27b54e381be124405854e1811e02c2a6fc235011153762c094db8a1215baa6cc12506d61fc43cc547d826a4e74a3e54d7811a034c06454d581ea534a91ac1bd246a0daaa69c11929a31e1ca67c7a30379533622e8438a9971bb43a054c98a1215aaa63c4670aa153169d48130a777012c9dd54c383920c32a60c019003a)) (q (ReplayFast.packedGroup 6 0x542aab6c2ff0dba0ed4afd96c309f51c568c48379264622bc45a80bd0ae6202c32686dd05fe1c1419092ed22fe109493785010d86077c26184b90bba11a499791c50c46558496a8b7686f31c542c083b50dba1b3c1bc968d07265accab696b6ab6b1994ada556d8b121c52496c6dd0dea24b437c471586f25a341c996b30d9e0ed436e956d0e2a2942b5bca512d6e295ab63c5770af62a1aab6d2e106f25a341c996b30d9e0ed436e8a570aee1ab49c2850125d924b6379859d0b36038c22a96aa86f31b3c1da86dd06f215cc4968635267d24b61bc858112594e164498891244245649c2492d8d9e0de4b4683930b122d1ca1e8b4486f31b3c1da86dd06f21c5631a857b267d0de638a83792d1a0e4cafd86dd250214243238b49125a0bc4a058abf047a542cb258157276e077ca3b811f0331502e17886472bbe1c2c1209569050e121424181df0062047cb5e5281884a55b238ad68d07261b3c1da86dd05fe4a042ff87152292502c45a850110164bb45a386cf287a5a341c98b44ad8b038416f9521aa4206f2976d26f084a17749768526a5030de4b4683930d9e57ec1da86dd0716191c5b58b4705e202f4212928124195b0e0ab819aac2f0bc41e696932c2e0fdaab5c58129910e2e2bb933e86f31b741da86cf0716512c4599177116e219c2bd85770ae61ca48c486730e9a18bc329968d072657ec38296c502ae0de4ab58b470a1215bc27a8b4308de1384b6156c58ca619cc1da82ff2a160dfc11b86472bbe5b145a3892d157e0b8427a8b43050e13840ef867b1e761774a26841f0b615b1699184252ada2b12ab5d26f0bba55aab61cd3310d15b063688a5ead7f01240238332aba7137433d849b0bba574ab5ec16b0331574631a95d0a92352441b956bb876a59e48a456b982ae4552b5bc6350af24cfab57c23d2d5e5ad6237964aad670e54b4656b1815a42a2b57c7050cc208f44345189abf64622b56c6d12ac156be36e832d065e1be40f4813b2b5d5aae1b1836123b1155e35e85572d531c1411d863310d15a9e2728b42ad4b03848ec56a389ca166ab50c4630a595a7ea0a8b7a89f70dfc307861509f55a7654c941516b51cae17f837f0e565a6611d8a48ad2b090414355fbad320e3c1da82ff0dba57ec40587e30fb65a341d6969506be1b44ab0831b06320cbc19682152d121e34a83568983825a22b4dc5450b355a661c791fda3fa1ffc45d88aead2f115c3b456958752297ab49c2410cd20b8c15f56918ffe22ec3fe88490a064524b47c60d0ac15a3636e86cf21bd5a2e2ef888cad131ec40ec52118df2045c90856878cbe2d5ab40c23b2d015a1632f9148acf31984b3c5683879a06da86fc2ff076a555c38c90df2c895a0632987ceacff19b42ea567d80fe01f41b9567b84e209e431556798cbe2bfab3bc3ff23aa0fe22ebc6650bad59d6a4685d6aad7512c45b88670ca655ac33e835905920ffab39c1b5036e0f34981561786b2585a8b3d16714bd542e330950a8603169c180876e883b191423e841d006159c60a48130883b107425d5645aaae4ba286fc8a10c1e460486f545b847a59122e0d45b0b8159ae31f83a905e259ac3525645ac8a0deab37d64d116d59168f5871eac5b1994b16540bac8a1804304940b0e2d59b6160961783ca0cb20b9d61702e5565e33586eb2b2d59ae2c180bd2ada16b443856698b0a4b928adc66f22b5599e3178716accb08c48e5566380fa0bda907c2f1241d598619290a0acbf013c02681b2a6d74dac4535187875a461ab2ec5f30111592e1da82ff0ade055cb25872eacaf1614b2b565b84761f3a176c22d2a460bb2b2cc1eb0ff21f8c1965657875a58c2b2ac47125e319ec97884cca67b229c450888924164cf2b16c63b2c59594e23484f68717194c1c55651847a58aab27c8af2c0222d43048888ac9b1c1411d848788e2121ab25d17906fd59261148208ac8f07acae056458dfe221c44488b3114e4e12b21c58f090159062ef85beac7f197c33b563d8dae489ab00c7030cee22d4b0088b2ac770bf418f563986b20ff2912c2e9244958de17e86d7271f0edc330823d271d58d644488450ab158ce31482c2ac6318f43a58724ac5f030416355cd8b1e5732b16c5f10d4958ae3318471070158a6334870b0c7e1442ae7c4792b9d589e1d482f107f5589617482bca4a7494c095562384424762b10c0170f4d587e312828aac3b1984a86561b8c7616c29c2d3850e2d5866320828aab53168cad456178c4a4832abec39f2af9170e32c85c2ac2b0edc9b6561382ea0f4e1cf83d2ac230bf4b07c23d06f958362c1956caab70e4caad531f85fa4c7ca01560b81960af2a45c2252915119623295df0111582611282f6a5831bb41e5950486070c0c0ba92c0ab4b07243664305860a5692a3bc62909061214a3b8030ac0f074c18c56058cc24ba2b01c1eb0b85580644483a52679143e287856eabff1bbc93b55fd8ca618bc974540ba8162282afdc7f9116a509a9c8c613272157e60dd81b70146033aaadd55b10f9250623c8940abef059408a55698cd255a2afac5a308f256a2af9c7090cde4862af8c58f2bd51d0637683df0e8157be1ef86ed0e7d57b637683df24f1564e2c783d902fe564aadac5f10d4d4a8e2c792a28a2311fc419850f8a1e1444ada862aabd70f7c8a5505f8b2e417aaf4c4e10caa) (q (ReplayFast.packedGroup 6 0x160e17885828c27211442588890ffe184c1be42ed85e20bb2a8bc6012805542e1c88ab8a8bb1d7cb5154478e924812a0bc0e12b7d502e27591d8a65b0e943fb453b8096011c29d528f8caa31f2321c6432bbd160e90686252cd505ceacc870b0b0605ca940c07d09ed49f626d9516a43f0ea40ef93b6a31321442cd501ba3d6251269ac65509c219ea4d8c6510cf526be20985dd2589251617f927c915f08f41bd472b8c62487a1bcc2e32a6507a685190990b2e3e12080c6410cd25172062c8af03d2031417f83b5116645dc080823b06fe055ca0a88b710c20de48c495fb0b12109493786451596251c4a594470bba228c0cc819b16ee048405d965c818b07a417f83b5116645dc080823b06fe055ca0a88b5101620e40628379231257ec36e83210b1245fc937872b2892177428083cd16ca06642a285390a2e1bec193901a8e571624212926f128e252c2968527291e11ac1e6812125520fda0f4c3b5116645dc080941506f246245a688b3020208ec1d288b703d20de48c487050e56151495287290b22319c3a984db1a6a34bc23382c509ed1cae94081008b831af48e044fb8d664702080c0c506f2462445a880b020249bc2ee96ad14bd04060628379231207a455282ff0dba0ed445a87e3116645dc1d2880b0fb62a3c2ba92a5238213ec35981012c2e297a0f4c37923121b740f496bb076a22cc8bb918906f203142e081e92d721caa400c4e50c6219fa2e0c379231207a4b3c83b5116645dc2e094150476031417f86dd116a1f8cb5f88b90ebe202c45b882d0e0a16042848801135e26c43a984db25124a0435884cd0a8a10a42d086f901aa2514b555281a3120de44599177076a50545b249af876a5a722e0c0c503d20de48c48a49047a198454783b5116645dc3958157116e20b4afd87290dba2a6426d85c10c762a3c2c085092c96066c54f84852942565443f95b5155917065478a9908e21d3455884f51a664a020f4c8af0e161b740f4847f0b8208dc322917f255e49bc315822f08d619a433685fc8b8311fc2c185092c9507a636e81e9116e20b40628379231257ec19089af05d24cb411b823b151e16042e0928ea65b07a44d786dd018a0de48c495fb076a22cc8bb82e9116e1604284932d2c9618a44d885c1116645dca0a88b70e0a17c4b4e8b770cbe168c24345c18cd221844168a990be2197c9448aad018217024d8ca8f282a2d324d7c6dd116e219c062837923121ca43a689af0c0e183c11d8ab1282e2a3a4d7c3b5116645dc45b8581136107a62ee926f0bba03141bc91892bf61b740f489af0ae64cb61748669116645dc45b882d076a0bfc1908509251e0dfcb25815726594a3e17486690e1608dc307823b251e23d4547863b0d4e18ac2d9848329422a6494480c10582066c8d581fd289926be0f482e90cd217744599177018a57ec1da82ff135e0dfc0ab940aa857036c8ec540b8b0214242b7932d8c3a1a9ca50819a935f0ba433485dd11721d7c45a87e3116e20b4062837923120ed436e82ff046e183c11d8a8f0c761a9c54c84d72512166c06086f32cd907a64599177116e0a44062837923120ed439486dd0e9a07a44d78573136326c43298509100213d49408d3309ca138461552818e0a21a4b5491678c622a3a4d8d69f156126be8c487290e9a0ed42c083cd21e91d4e32f848683d322d440588b710ce209436e82ff0e0a181c30786130c2a08fc11d8ab1151e179c272867f2852127424d8573082607a4b60888883d31b7428086b30a4e15048b341c389c2312a062c6dd23120de40e183b52bf6031436881e90d62160494085092d7622dc3238acb12962d3411e96af2c9618c45bd82f1276e5af40ef811f28ed07a6323824105c21d4c143828b12962d6c0f081df015a160432f8471281645245bd88b70c62209443395d2818b0de48c486dd03d20314b5d48018c2a5ad2062c1c303d2191c4d788b51072154c129837923120ed436e82ff0b0214249408acb169a08f49c7950b2c960e6c5ad846f1002136c399879b018a057c5b280fb02024cb24d7c8b510161b7417f835f2ac21774ac289ae83d3070cafd82ff03d226c417082410c8e0a1c0e9835f0dba26be2c08509135d07a61bc91892bf60ed439486dd05fe2d6c32f81e92291070e1bc91892bf6070c35986d116de22bc45983a523821d4c5658b4d2a1602f4908c5892d851d4e9918b4c83870de48c486dd115e22d440581c324222dba38ac4db2855070e36e956d115e22cc8bb88b510161f8c3ed871504a60ed417f870509f6593c0ad81590a0e140cb0b82ff0dba0ed4b5f837923122b2c4a2823d271e56bc1cd836110061eb43a981dd038555b645795fb23120ed439482ff03d322d43f1956c838707a40e156178dba0d7cab0832f065a1be409d8127042a1e643c9878702325a2418e556d85c21b741e696170eaf1d341fd47158e2a0de48c48757115e22d45b7880b0dba48461af86f90a8a32124d8c8b5115d26be3ed880b24211d5e2b9825306f24624afd86dd05fe1c142ba88af135e26ac45a87db101626c4579950b02ae056c0ac8555111216942d381990eae045c3d88b4d06be558418e821b03b126c64d886472bbe1b7412082e105160a1c5a680b503a6077c1af92012423484418e47158b121c548c48379264622bc4599177017a57ecab68b0f2d86) (ReplayFast.packedGroup 6 0x272c0184aafa55a03220bfc17f2b261b143659582944314cc7854a1f82a2040c28b94c4904f0c9c0f8464b80a653e225dc411236612ea2b8d67d07ed0f161818c490ae230548c98ca51442287c1cf864a86070c0c2b88c15232632945108a1f2e0e590c65f430386062abc2b88c15232632945108a1f2cd232f45bc857b072e590cb8f43038ae230548c98ca5104e15c460a9193194a0c0c2b88c15232632945108a1f2cd22f341d88571182a32f431a857b078a32fc8fc9709267d15c62b88cbd2326461c65245718ae222cc9108b1707262de258bd193194a5c342bd92e1189115c62b88cbf19224a6c639457198e632c458b83cf0ae2055c8c98ca50b1e464c65287638b021d8a658d57307a22f341d99193194a163c6488bcd05222404658843103d6438480e971d888200bc10555738ae2055c8c98ca50a1255ca2b8d193194a05acb8e9725232632942b884f4ae4b3cdc6399193194a136c624857188fe15c292ec21d24b915c68c98ca50a1215c2b8ed1930b1e3292b8dc4db0af644b2b17c1e52c5d49ae23c87f724d61cc28c9d3310b16464c9985705a29e47ee8fd9566a66332f42bb8b7926622abcb8e8cbf0e9a5c1460a83932e3e0ec41db971aae0b288450f97072e0a468c624858902d95c76b8e83931f123052b8ec5772e3a5c32998cb79197a15dc998971dae3a2282b91c703283a1af4ae7571da4165c72b90c5032b455c7e65f97050f965c32b8ecc912d1a31cab8dd337162d5c662c4819c854719741515717872a08ec1db97158cc2479ab48c6e12d215c4e11882f6ae2308c4b3e82f6ae1f15e493856b58d861b2c1e496b4ae1b5c2438d570b88f25a3491c84d4ae131b4c5bc5707a45e2c5c1dc923317995c169038c72ae074204417d1ff105d49061e792408d6b1ad438c47318dca1cc2b80c1ff2aa956be37395aea71b0f3499b47f58e8e19d2250c7f506f9126625086050931479e8f397010d6a4e32b80d1490d5e479aa1fc3b5287d5bfe8b98204a54f1d1c95356fd8c5e1c62a13c2fd284d5bee35a837cadf3176c2ea840b29d149ee20f81e32aee16dc30e863b0bfa117c20842a3876625140f5927b0545465e1209196a5ab08d41b9438da7e20e1c1c486c50616187c31282512aee4b542038030849f0c24127838cadef107c296568fa2b2482c281968f23e51cc632d8730a6c705a49b156f58a061b8497e5645883e55da8cbc66f232d55661e18c44aaaf555cb2295590e315bce8f588aeade3085c16b87d10f5a1da400481d6ab07560c3a256efa3da34d2b76c0ef236545a636d9168add70bc4355534d8c824d32b28c7052ca15ba631484baadcf0c84a0856e58bba109cab056d9adb215fab71cba7018a2faab70cc09018a2f12992c35926495b7e13780dd04d55b76b6e859f01c2036c13656dd81ca037c1365499a9321e62b6dcbf3018a2ebab6cc0c517954bce90592f2adaf2f3c0628c16913b0edc44e56d5a2de3102b69c3e90d555b4632f866115b9227611e889cad9f2c1c9dc8bbaad9b198433b56cb879a0fda86fc39521bd5b261db9208abaf2b5c1da8ae4a7034824397860f270114feaeb853ead87163c98956c1878a5412419c16b1065548e32095230d514dbe07a813526dd1cb6380865f08e221a43fd88b70e595ae63d787ee89d30b44274867ead6f194c90455b1ab62211ab57c0f7027a539ab0cc6e321bd55ceaf8858f2b05537e1e795048d271a4c315538987a25412941d2830f094d6633482e90d4d497e36c862f0bbe50ca901c6d7271258f28b2c61d2309304e20d960c98230ea4178920c981f0bc4b0c4c038faa087410f86f697f318d42ba86b90d5e497c8e04bed8aea468c9ac872f10921ae48e04bdf9086167a418d3612a0d1f9e3f3883094f3132477e497b895e14ba496c46929bd15fe5f68a7917f2136c2bf8c03254a15d4905884f12f6166a2bfc92d0afe14240b591650add15fe2bf892c971b1b849134a79ad5e24b24bec747240524b6608892d0af615dc5ef92e1180524b65fc892d12f71514607492d982224b46098bf90dc225f44bd8a790b3616740718b8d1122303c36786f50df211541108c0d828647625c6c92d2d6e304a53cd2f90d9e303a496cc1117f25ae46078545125a18143178637181a29e43338749240a55cc60184d710821fda496cc0f0d9e5ae438b8c0f17f21b3c2a288a7101622ac3af96c1171a5ae44be897b12595b0660786cf17f21514b5c92c117da3034b5dc4e10c5e166c4218716ad7315ec2bb8bdf2546300aa65c3df29955ade8ac8bf925362fb2b5ac12d06e20d4ab59c6d70ced5abe5ef96ab875a1922b51c58925d95a7e31e8674ad3b18f43a58674ad2b073c18642ab844a072c1558202a78b1e543db93c487470234063416d8c9a09141d18865017a10940ef816d09855a36281919cad13113c2299518ad0b219c3fd566da3a60472b35c0f50ed5597623a8868abeb1c0cafa564387b2590aad3c6452b4d46e638591b8aa8f0884aa3552781ae549a902c749240956d631d95b4acb31b84b4245c38dbe170aabec3c32af953be23594eeac9f0b84b4a564b88ea15d424e56178c7e1a92afdc5f124dd578e09e876aaba72c1c58a843115fd56feafc80e9037556be17f965912894cde1d49336a40b0f442c79204ab0b4b1c3fb556d8b461ea2ab0c6eb2bc5))))) (q (q (q (ReplayFast.packedGroup 6 0x14248e089e2927323d4474931b0ca6245e272942e91e3197ca1c48eb807e0104471c5dd0b6d01de03b803d008201ec2a8852e918700fc02087e78c7616e2240c03d008249d424089ff142225342e789b5254a21244558643268228e22e7c03f22fd120603b803d007e010403d85cf118615442978573090227c44e88a0b2d1a211c43385b70b721774316863b1a6a4cc2240c5cf0fce230c01f8481137a270c931917f132512062e787e711861204280803d008201dc03d85510a5e15cc367803f0b6e16e42ee862d0c761c5c8f496ef1409236e2a286db0df1120603b803d008201ec24048c3807a0104461807700f615423f3c077007a010403d89d7146215444fc852f0a8a15cc3f38a2511b6283cb46884510724e1c2188a190dd6537a46dc03d0082230e284852a8fcf00fc02084e10b3621542db85b910ce17743168d348f9b140ca0e45cf80ee00f4020807b0e8e469436184818aa214aa1d1c4e519610b667a383151eed0b5e365852c85731b0c296428982863982141c4fd097109f6367943484b702340699397074507f6028804d0c52188c163400983fa1914004405581d25822004c1fd0c7601146e193d900123be407591ce8013015478480090505015613e825b1aba01540fe80451b86012475f82290b5216ac7758eb50922236c12e8ec701d20bda141c25b1aba269424884931dd63c0c28f8eff0b323a9a13ec64703f9096e02a80452606370a02ac05504b6357202ac05504a601146e180491d7e0ac413e8ec684b70154129825b008a370c24081fc80ab096c0fe80451b860a246ae80e701360a0c02a80be851301146e180491d7e0ac47638291000a016ca14425b9dc2096c753405580923afc02a820107ba07f4025864d11f2170c471425b80923afc0228dc305623b1c12d81fd008a370c12982611aba19149d7425b808a370c0248ebf05623b1c148805700b2016c92a4055808a370c0248ebf05723b9c1588ec705220154003800500ae016402e805b051246ac75a825b04a60b64770828505ae5bc43e683150f36387c0c08e9306ee057216cc3a904b7012475f828923563ad40228dc305623b1c0fe82d904ba096c6ae8ee109034e2c0c98ef91e06165c75342d985b20a240248ebf27b2238c47588f12392177c78442d980923afc14491ab1d6a01146e182b11d8e0a440fe861d000a015c02d8cdb0ce655a431f93af1aba097416c428983fa18ec9ec80491d7e173478480451b860ae448085bb1dce0ac476381fd051219e477c83d581d6116c32284f885130a4402b805d00b6011402180490096258451688c3076a1b8c16e89810fa2120440989cd1272281c2f6865f05f611e41af84d50fce0cc20fec0451b8607f406580451b8607f40758ef901ce35740748ec700fe012475f93d907aa080c10494110396173c2e68eb505123c24353825d001223aa1eac3c91dce01146e181fd01d63be4074807f0102012475f93d9261208142e785cd12023c243538009122e28b41db9233130109f6a24825d1d6907f60228dc300923afc9ec8cdb03fa09e2004c0090cf23b1a13cc0cf0052009c05280a7238e571421d41fd808a370c0248ebf27b2336c15b82b105720aeca9b8ec71dce18aca4d840b1e1209e40fe94ed0d4d07f69ec840b0086230c8a6956703fa24044b08031145a0ed44c0817706160f5213cd3d90ce619e48d98ef88013012475f80451b86336c9ec97710ce6012475f80451b860ac411280e905ee002476983f51e15002613f8d5d008a370c129800500ae016c9d280491d7e4f640048cdb2ee2094c13e82791dc23ad4bb9c30f03ad5dc6158948b0b9e54f29fad3f52edf4e64a4f576d81b253eabb5c5170d990c1e18381148f731ee4092576981b652cc9b0d36129c15d9e22391beaecb112c8df576385664c0aa81d5030ec95d8698182e1275d5d7e07b876aaebb08d48c7575b864a51f2bacc57714ad5d5e34d84fcaeab08d48e5575386220472b35c1352cd51e0e3dd8782aea30e5438f4a53966a2d6c1ca8a52a72f4e5c057552baa561e8aba7d6c7151d4f7e09b80fb27bd542e3c8950aa8d30a6ca34574d82a2531aba5c57f17fa10c45f85749811e0374057574791261bd2ba2c7a30f0e54b2ba1c08d015d5d0606983a2ae7f038492ad52105ad0cce92a8332ae7b0d7c53e573b809a014416357398cfa47b4b7e573781aa5cd6b9880c6ae670354a4397318efa542e3d081bca4cb499460f950b170555be373865d076655ba932d265072e0e545a0572f84520812293c1910a4d5cb610e80e105bd5cae31a857b0e395ca62a0852aae4f15d4657572586264fbab8fc5770af6310ab86c6510caa31c2b84c2fd07260c62abcc5032af15c1e1e383fcacd30bec196564388ce13f2ac9c61f0c4a1a92ac1c0db2ae704f40de524588ce49122e1d23d23fe170aa7ccfc32272166489654c5a0ce3fc412e8daaa61300bc0ff843aa55b165c2ca9126a4bf4dac38f51f990fe217c44651938a064c228c4c6350d9e177ca1792709b3744a470684c922313636367925e997f1774b0d4cbd89b632c62bb9189074a48848e086b32e1d3296238941e992301bc039855098e7197cb594c498a06098a60ac66b0dd65722147c45d051e51425e6cd7b1b36363419c822704052de609f836d0fd61e1c3d5811b8236004c0ed4b17939e) (ReplayFast.packedGroup 6 0x1b26226845521f9190e32a8867105a1374b2a45b590161f8c36e835f2d5a0cb42ee9596891b11c432a84cc890f1394952920b109e5a6a19cc63304720b34135431780321b248fa9218852704ec09c909a851b00dc9b342838276049a0bec019009e49b203dd451005a10ea03cc32528fd01de01980db297501d601c8491089a4b42020c6190c4a0a3201fc94523d6457201ec4c9224100ee70990f9054240ea00dc6d30726516a00cc019118600fc4d1803d00ea01ec46184fd003224ac321803b008201e451889a70da618bc25c801b00ed01e601f804102fa238c03c417d8032190c01f862f22fe26b203cc03d003224ac3218079135a34d443d887910164884b56917d2a1e23644aa407992561b4401e807500f6230c27e86430076010425c80771a6a21ec405916913f101de2b996ef0e2d00f603a807b118613f400c892b0c8600ec02089d71396264c4e886d30c5e12e42b98717114e202c00d91691379006e2ee895a803324ac461864300ee00fc020801913ae24144e586d30c6a195c2729285007a22a446e8867003619ea01ec0770032241446189cb0cae190c4eb863512561b4c37f807500f6122427c803b008201e41298239072e0b3417b8d8320a2340424a848d02f9006600c80771186245432a892b0c86247426e8981119218d437f847100ea01ec24484f9007e45f4454857b104a219c24e867f04aa097467a8868803717742da40198526136c03a88c300ee01e414182f700f6122427c8019019e24ac01d803d059a1cac12e801b1a8900f631c823900ea230c03b807905060bdc331847100f6122427c892b0c8600f401f8d031ca63f446808317062a0eac2438879115219fc38c8a2485270a0c461864311d20a4c47a401b80ee00f401d801b007e35446bb8d8306260a6c14c8bcc8507136c4618339125601d403d848909f2006403b80cf007a1cac1418e051b760c541898def07e237a2141c3390e56230c3218a250c6a24ac36986ff00ea01ec24484f905060a6c14f88f72c56228494248f7925600f466a8d331a020c541f98d168507230c3218a250c6a0a0c49595631f1225fa395c8c30c86289431a892b0da61bfc331807500f6122427c8283003201dc067803b007e010467a8fe71baa35dc24a927111522284ae89651053e25fc1ec8fe0867301d403d88c3091213e4141801900ee033c01f84dd067233d467b8dd509a20f447f044d18c620a6c14f872b2c5621da19cc01900ea01dc067892b007a00ec01f83391b763a0426882851cce0fd41878e5e89a30f9c1f98e6d0536394a19cc92b062a0c4c19c83a920f50ce64958315007600fc1d4828507ea4332149c4dd0c6201d403d88c3091213e4495803d007e010437f86d305261c6438b8339092a3f9c18a8e72867300f401d803f1aa20c546bb429389ba18c4331847100ea01ec461848909f20a0c00c8077019e24ac00d80791152228441688670cfe19ec2ee833909a2333c213962b2ac20a4c1028dda867313743188077007a006c01f807905360a5414c962b19f6349c66a8cf504060ce41898d0a850724ac4618643050601dc03a807b124628e451589dd0cae1b4c31784fd09c2242c4da92851152219c33f82cd130223da485c643050628e431780771246195c01d803f008212e42b996671152219c33f82c9059a23dc326890a897f18a425f49478da6599a49fce5b062a412a499c6c52af924be1d99562925724bc4998643128e25b449f803f0a8a4b748bf892a92bf412c6c582671fa90a8e11e82a291c3195cad0456d83d61cc2141c643118601dc03a80790506260417b42838506230c512895f0ada0b3447088f48adb0a0c4618a2512be19844ce8877007e0104aef85b70c5a15b24cec283118628948ac8b8d13f1265e17e938e92ef0d9ca15495f80ee0a0c321891c92b700fc02095b6926f0e4c1ce490bab8e12fa470c3a92b31173e1d482f6873b0edc50242838b9e0e7447088a122b20a0c5c689968507162414148e1873a0a0c2b985cf2cce1b4c2c4892a873b173c32982830ae624dc5c684e50c5e01dc485918d12b624cc36996671152228443391810cfe27c41668977073a238249bc4e50c5e00fc02088b710ce238c33d43a38af613948964283850600f4020852f0a82173c2968509126e2e341d189e2926f22e43af93fe850700f402082830a5a265c284899d287a1b4c49542838b9e19cc03a803b008201ec14145cf918624dc3698077122a173c94288a122b246044f8897f00ee24548c6923312bd282e36b86f8940f1b84a1c49a3a2fe268a502c23d2e2927fe1ca91e692db1b3c369893e8b9f230c2e748d992da0e7446c49f1876e4c2a4e6d2270f96599a2e7c5cf1345270e37190de934b194c33e4981807e01049874961808e59aa49cc61f2aed23be329862f287123ae23a857925a512061af82fb06310c0e63987cb2635096635c922680ef23ac2e784810e521c0403a803b007e010403d8077134e190c2dc88c30e9a18b4323830309fe09644774077890223ac2e7872900ea00fc020807b0c8616e4461874d00ee18b432384ff0ae624e44d688d913461b3c99c88a1129b4564b1e49398e0200ec01f80411272253451282598ca613946d58ff1220234cc33d848d04b255d24a6c6d7007a0104367931b114e2284405920b0dea45a42a0852b0a02)) (q (ReplayFast.packedGroup 6 0x21142f18c1f2516146428082fd1986121c3689351198213bc65d49b18c6213944d845e38d9655f22afc53b065216042c585010b1215cc61c8c871936280431a85e3177a2d9c36989f118023a9c2af884911565c3a2afc4750abe055c8fb49f18da60bf41c98a190e3d178e2c08329190e162461c858b193614ec2b985e316cd26ae22784168bc714042f148eb8baa191ca2445e385f61b4c50c970e8a770ca42c4858b0b0214ec61c8c8717f2326a2b1c3b3003514ee19485890b16160436d8cad18a22fe466143298b12160429d85e306521b845a28bf916bd0ca62f1853b065214642c485810ac521be52b83951671158e5b18b6d169623ac2b18659078a13bc5ba45e38a760ca42c0858b25161b2c28085890ae61b4c43785e3187e18d4942933f114e22841d891590cee18243308889161a0bf49a18c0690df1abc3708c830bc74bf4a1e8bf9186914ee2c585890652313c2c0858b0a020ca429d8849238232aa29dc58b1172325c2c5929b18f113be2f8961a865316042c583290b1214044f886d70a26146428d8573197e22dc45a88b31172218441c880b074a1d7c2a2859d0b3614dc29c853b2452038c22381371602319c43791c11356490c27785e325621bea921d5c10bbe127c37d5229ad1a5b52580c6d70a8a16742cd85370a72038c5804e75826e06f265fd29b0ae6319c36b86770c1a48f42a2929b25e6156442788450b3a166c41c80e3270e14e4580c447026e06f43d087a310361e1c2199507080639d24f8c6d7190a30dc8e08849117258fc62e43298b02162c94586cb0a02162492189f10a3216242c0857306521b3c45a88b3101648849389667187a32fc8b443298d9e1b5c28985190a3614042b983290cee22849bc4329906a1b3c36b85450a7614e497c85370cee1cbc2ce859b0bfe182409b844701c61c5c3b788a7065203f4405947d024a45a437c8e750f2e0884a4249f18d9e1b5c5af8c2f2636229c450880b22b24604abe8bf7018a27c417e8393284e2ecc5809351076248a463f52438d9e1b5c28086aca4775a84294523984ba51ca915c0db27bd489e118822d0509487607b9724a433089419e954502f948062e6822901d20ac46ed812d041124b649694aea3ff03d4a40448b8c62219c245886890db168c218886c935b0e4c4d651f58c1a1824b1a51f1a9c612449ea47fd81f6057a3dcc3a70e5e4824424935a801f08449e28781018e003400787b8874f22e439788b92412197c37088b92d6e0e9c62c472588b6546a1d3c3a711724d7c39292090cbe31e2392c8b926be22ac2bb91f0874f1d2c45c87fd26be47d431e8725071e4e0490383a717e147d62c588b926be15cc45591f1a40e1cbc90486af0bfe1c5c63c51e787920fe28dec6e3179546c63b0834e8447088cae149af8c6220944338497135e19ea8d0d1ed2805467e05080bea32f07e42fb95fea2eb11a427f515b94561e0c0f65157859a562a473c7032cb9127e19393de893300cc01b80390c6a1c7445488250f86127c30a826f0932239a83dc6d320f5126601980390931453693e882110fd44b66af8daf0a66369227cc46109f144068f8871ea1fb22348ff929aa1bf03b417b509b85f6454a3ebc84d0fad349e1dc8d26a0f700dc01a83932c75126627284989fcf0f241fb4fe1864e56f27efc0e127bd3ddea3d83150f5e1e2c25e4eff86224fba21dc02f08752dce37284310cb611e42818b730999006600c9244871b00641c6464b8032192a0b6c01902d9107600c841c860b0064182450f8032143a77cc0192c51144600c85109de30064ac44eeb803248aa2b4c0190ad13b9e00c92429da70064aa44ec780324b9275fc01928993ad600c919e9d4f00649804e9380324aa2739c01922ad399e00c91749cc3006491d447d803211f272fc0192401387e00c91bc9bb700648d84031803200c2044c0190111349e0f58d269bab084410e90089aef366412e8fde9abb575c1dc83b71721278e4f188909a4f1cc48ff96589a170b14a534d0390d65bfa680c01908ce468267dc139024933de074857099eb196cabc4cd58c62505a4dec04b1379256e31b895a925b0cac496401b85fa006a146c04b0519123626e848c890f15d42434ccf808a5db2658c6d32e112f3631b97509473188cb7c4a31876656ba25ec135097928b607b948080f7117403d405585620152515c0d5290d05fe1ec817e944b0f3c8cb49cb879e272a004c047001105ce322817294331c0c99e4a11805e56023a9c7010ea5283e369955a940b1874a3b49f98e06573a4f1c6d128412776234855093af00e4a5b49d18c6256ca4e5c24122b501d624895310eea02c4002801100e910f62e6843c937b038cbb349b589221caa4d6d22122ee0bf4a01860706f5269e17096ca816f0064212850d240211f405b84c2934703d409a93be933b05140a186f893273bc42648ef893030144026804f078e0d3c1fa82bc92ff164c7d9496da54a48e443f495b84760e54b7d871892ab07049fa492d852e08449e2492b8bee4872491c2612e91247600c892c851b112c146491588c64b8a485c0332a0524166c88db70de636ba47bc13f06260da247ac403088a105a474c03301a61d52471c0db01c636aa46ec431270d2366040807f0bf9232636d86550862177c2dfc5bf10be1332461c34f269e0d4a395c0db29c1) (q (ReplayFast.packedGroup 6 0x84c7ab4df7a0ca11448284d459c72470c7178e151a9238f471a81391a89372671289bd1c45360e6c19133089644426c1c455088e44826a2c22100e934fe69f80db01c6360a69fcd6701be3daa69ccd391b92034c6b340d99a8a37dc06f80d91a7d37de6b680d31b99351606d80e301aa351269bd0651a6e41626f4cf6b1ee63a6422a89609b8337a46e080791bed53466a8808d2e693a2673f85971d1138660a181371c314df6837859720c54dee02680e7011146de9899302a0d30354702505fa1ea165c8764de1a6fa4dec6f04e559caa394c2cb8e2c9b13362482f90689b1316642ca90609a8311848db428d823a0a343c54d3981b603546a046839ee6396469c8d888d031a0c2ff86808143305433580a1006152fe2cb9066a96f18bc3679738a36f03bc8db54a78aee1c7a050c0a10152065aa4dc4e509c22a0aa42ca8d09ba2a5a9d0c13d27414a5609f94bf06d90b0612692950581520606b8dcca8ef17f460a8088a22b111c88a445980a61164044513786ee490a6d4cda91cfd39e61468e789b5334e46d4512ba256165c2cc9136a25744ac2ca9124a8eb04f4a68545b82965542a26c0e101ca3ed2496c13712591de66b980dd0ef150a606b80dd1a7d04a607a81288ef33d4c7548d73042e09743bc8960a7db112c4b0440da91a10e4206852ca73b03849ce4831811a20c29d0c141026a3a8a064d7310191387609b81451c394e7606b8dd2a36f53040894d39827a59b4ac14d3780965d92698cd571ad611444b0410b821604c2694c0d70ed51fbe01c836d0fd61fbc408952f237d347e22b94749a1f19cc27e4ce1827a534408e4cdb827e4fb408e4cd79c7a25847544cc9a4e60ba43f946218c4233bc6988cd70b32165c69b85211a7118866778621199234c42cc8d3708ba50d2664cd0f19de04f43108d310b32165c69b8d3919b6064c0c58cc919c203dc9d089b50a3e34a266dc0e3027a347c18894e701ea341466d4d3b81ea4e72682c45d0e0f05342a846218c4250a469e87090e0e33bc6988d2b0b2e038c02584471a7234141fa8d0f028646dc69d822123b200d40198cd7031e33228dbc69d0e9934166988d05236e343ca1ac1530aa146de6958447009608740a180e30a42147c66b8d292ebe01d4670818919911886a1486211a7a1c2430d870708d646dc353874ca36f34f4a1483f508d6118c8db8cef1a6234a469d8597007234e46878143044226f43c583f51a1e0fcc2908d1f2ea6335aa14ccef1a62166469b542780724b42806d6e318c92b561da83b715a9400e13b95949ff7400c7fd821f042240327fdd0031ff6085482250038426088410e90029eb308541108f589ec33d841098f82a3ab07148ea5423889a02348f84fd786220c547eb464b829a192aa10c2212ba9505e1588203844a080a9ffcb3716ce0edc5614805ab760ddc3c6880507314f6609a8325293201e2995d32b00614f5e1e28ea789ca1384614438d86be07ac7534387870e0e241c686c50c4a57221c6c3c118d60e3294cd14f2ace52340179576801f0a640074831906202ba73ecde7099241726bbcdbd099239f24afc44d00e9214e4af92991aed13ee26d859b10a6214440583a509f61be29eac54510825a321c0c23d0701106e20d8030a77f18dc11c86ff08f2198c9df8869108e22a48ce86b326714efe35e86b123d14e9663987cb26711d66270865508f215dc26687592ccd4e6643d8d3484c7196c1315397883e16da3a9c65f0c6a0e5411d88970e3a1adc3a988a8a577140c95d968c8d6b0e5411d86370d6a0dea9c5c6470c5527fe11d89fea66718dcb8b47cf84760e543e745c1a66646321d5c70309ca11d433f8879074a17041d54019809a00629bcc1c703c54d9e0a08145028e38ba08dc13f0626046a9adc0ef08c253928bac4692ead1a7e078869f22e94c7e37f931ea6af020cb3152a9804e4aa2852cdcd1eb60a647b54f099e120c94852534f85fa0bfc5985343839a176a9a0c6e30dbe1b845da533d8b2206da998c5991e754c2e59182ff16654c2616682a2a603166474052fd81d2022284fcf85213e166484c52f3a5e635440718d48a5e7037c06d8e3896f30c4c5bc52e58ca65a1a971c0e907f94b4e0278051069d4aa6012830ca4eb01441148088a4db06a41fc5255a7ae44c2922c081010e0bda921d357245313942708bd89e873c9479d86791e8547de86183771e652e265c48b8723f22e127eec4e518313de630f86192e753d2e52083b914c53a9e371832c9ccb3de47a583131c6500b6016802f061932fe0da9683019d32a659c82fb1715328e5ca82fb1681310e23a85750ab91c4630286b30e2215625fcc6d307265862580cfdd20f20c4c73249f18906121401841d98382083c0ec93992a0d23ae2a28b729087163c9e1471f8b3e210c38e4601a84645a20bbc30b02ee0e1a2f1c65d2c05157e1af86dd0df10e0632b83808a77563c45b43298bc6157c29d83290b02162c94585190d8614042c48573160218046218c0b0c6a2dc4369839305fa1c7c45488a710ce568c4448ca30c1213bc65484e50cf617742d885b70c3223aa300cb010bc6157c29d83290b02162c94585010b1215cc3008b4f254a2124455931b170118063698bf917ce27c417e86010c0a56125fcc6d323b52c06194858b1706157c2c583290b0232bc2c48c53254a) (ReplayFast.packedGroup 6 0x3d3c7508e39296a08744b04d4d8d0648a4a228e65059a0ecc2728a648ef3036439d8779037a1e8c3c3867d1ca6353481f467d8d0648a4a2282fd0cae08f433e968506f91de67b28f671d325d6c71640a18e12065c088841f0b524ec448a80a127a50a3614685b68d071384b53428d87e602d4291851f122a1a0c05a851f0a4624541f9828c8d071de47288d4b0d0636a4720821d298136a673f8da9212e0c4c7f74e41a2361e2c74485972a0e3c12146c28d0442087c10d8fce851b1de47288d671a96390473c8e5320b23f44146903e9c83394433c8455208239048ec8e5500963b12050d3430141335e05a867319ae3b0c76a890129de16da76ac3eb19ad3b0e291851f1d770fc40ce4e519ca254ba72ccfdb29a1394609b81431d8619e476a4d4daa0e54b4759495f9ca2257c6a64d6781c234fa5bccd3f01ca03746b647799ace473494a87790cf235b47be8ea101ba2de42f289609c7b038c00491d88d071a0c8228fd3062639626a5c035006e00cc6a547799ea63e0c7b98e3d06261de26b5d1c31dde35ac33c8f9d1ada3a8406e8eba9d233a448974d6ba39a34fc6b58f649ddf470c7b98fa31ae63aa4a268eba9d23165c89e4cd78ce60f446f485230a3e335a6f4c9011bd1335e33983d1120202d40ce83f319ae37a69e985b699af19cc480917f0e52118c2a882c51a16475c9e981331bd23a4466b8eef2bf139e673c81bc9ddf038414881bd0f42201c1de8f091cf31e9c10f86791cf23ac63d187870f4a00d4a8393bb1ddd335e33991cd19ae13b47d54e91a1ee19e48744de98ce624049e98d0b26fa359e8e692951ed637a46b346c9816a148c28f83e7033902d67588e910e761cdc05a86c92107054c1168373281a513c74695e4a03311742a84ef1a81a16da364c0b51d6212ee2db811582a6503205ace91022a069c05a4421888e1b2205ac42101060214748873b1d6204540c383f70e7219cc25d80bd05c202d225dc18707ee03b433984fd030e06040c4867307ee03b417b8ef12a62406416344218ce63a4439d8115030e0fdc0768eb1254e108413b82eb222216da210c1810312061ca078ef0822b045498195e6822b3a4439d842107ee0ea40c9818d0e723ac43848673022a039c25d808509fa1cec1fb83a9275e064c39c9531057e4066a24917e89773a4439d842107ee0ea433987091d621ce40c68193022a503c9d7411585ae0af43f982c300a218a404f82491cbe045401882c50976467a210d2a7242a0544af39303009a03b433982e105ca3a4c9d7911108413b969c590831dca0c9c80c538ba7163b341918ebca7170c941959008a42b0fcc0cc85892ec2579a05ac0ed242a009c05a883f248a4d5c9c585b6a42b5654801930ea3e348544404e919d623a440c0818905724c4c8f883eb260606ea8f8ceb11d2206040c482b92626061c1e883f701da57e2748ceb123e20facaa84e259c4a51f4748555b9cda51f477255518ce62404a779549256a452aaa4c15329bf0dcc0438550a3e3537c8f883ed036d54c630f96e8aa5f04dc0a18ecc91871bb4461550381260322a73d24526ae1542a6fc3e7036d46de37691b6a8cb52cca838e909ef73dec7178f4d889a25821aac13929f60d547a64e8da89e512208ed507023935160238d448ed71dac4b080f71d194f8e2fe822f2bc136fe0238dbea237165c33c89bd223539e673c8e469bc303846f05295a52a38e2758c4251d614716a328de09d63118c2a894df0ce60f441d480b902a60fdc8e293e29b83541c3c287870f221e8c0de80e301aa370208eceb102395396a8594669c3304f470c5253826e494c0de54df858a4ebc05f809d2bcd3e9e750947d1c71335e66b8fa71d4238e49f68fb4a97b0c9490e4cd78cf2335aa40d4c30d9951960729480a71708cca3b51c588c6145428f85230e1232d41f986eb0cd646b40cc8e73022209cc13f841f271602848e29342a7c709dc13f85b2a4b7496ca7f4011aa624f8c0084fdb843e085c10e94531fb54b4604681092e6a1e8c16694649f6351d4a834ebba39a19cc7d881391d7613d47be4fb192c2011c3398075002213d471c85211f61004601c87690eea1254a5e801125a1415606880e101ca037427e8d6c9bef41546fb4d6b9ace3da474c91c31ad63daa9f1c77527c55346a2994d09f57034406e84f91ad9335e66b84471f5537a626b80df1bd1514e10694531ff54156226845520a9534610c82211fa5530610b8fdaa52b38b433c8e3ca083165c8204ebb9eca19e47c14b79a39a38e45bc8f4e9d5b087418892949c8319e422a82211c8225847564e558432258472a4e9f81b253446dd428d86260a326dfc04b00923aea6a2c049008a36fa698c4ed09ae470c66b8d451ec234c44b08e9ea847355c74fc0751d3d4bf611595a529d53d26028822501113ac67588eaf062a3b2a74bc3131d2d0b6616c831106263d22758c31106263ac28f8c3d107ed38de3be94d69c6b16648354d499a9238d42018e369a3f088468f4289a6ce0a22512ca252605444623594770e9941a601c94baa0cb037c0718d749b73038c8344d499c72352471a94231b7140f622691f09ec304fc09e81351d353d667ac8f609b97113420b4d6b827201d2418ce9f1ad620c46e54d81809a4bf220ccd81207a11342488418a0a33c946c589b520ad3d5ea6080be9c47)))) (q (q (ReplayFast.packedGroup 6 0x3a026abc02d0ce646941628383032e4c0c1e8873f22e60ff40d9861927a605f423185b09aa30f441fe4d4f845e4b9a6a6d1af1ee9352e77b90932056380466bc13919ad352604e80be897f187c25f4d458bbe30ea6a1c10d26aa04c269fc67327ae13942708c251b1a30aa276c47d083613b2698c38502ee4caa670c1032ce1335e193800e96f30534085421b9cb23f6c7e7821b208909fe1198d8084e709cc13f862a951f0f440db4a11abd604c24b0c61d2631257e30c961e8d93397c36448318da2221cba346fd9c32257a22ec45d087d1bee37d86af0df91dee11d946a8ed7194cb864735857a0b0c02886290492093427646c9adee00c2340c577277d19f6231944e8b7315d45b744eb89c22eba146cecb20f20cac80341ed956a0e4c53e402d805a07b4146873707e205342a8808706e60cdc0d18709143e4f3c0cc428d83da19cc14683eb120253ba146c1ed005a053414683f109d60fac0dc94df0e120cdc37691b72ed60652275c14d034213ac11683730eb616c22d5c0350a5b04f48ec44ed8062397c20841ed805a0724016814d281a07b42db42958aee15ec61f41c9829a50342a8808708c63a34a75802b27f600ac0e481310dda0d4212ac255052a096a275c6731bd10b6616c8e2b1c5e0c3c7184433aae6474ca5944218752399c1fb427b832e09ec0cc435587260e5c539428d805a07b62318706839b18bc3199166816b18bca1780b38da65bf2054c57f17fe2fcc5b98c0880eb050c91a402d816a00b403a8153045a0dcc37683cb1d86420a03ac02d016a1c2433981cd0e761cdc39c81ed00ea145c0a8811f203202a405983f704564bf4366911105de4b9a059c3a9073e51241a7948081534654a2485db06a901d63398709016a00b40e6873b0e6e07b439c8541051a15cc2c4851309ea10840ca83f700ea0b2411592fd0d9a04442ee846b0b5617f40e492e7015216ec60a82532cf60b840188e670802102c5088133034e0c8427581bd0f421e8c40d924f102202cc8f8868081671a0c6e584ed088e10cc26e84c90166350a276d089216a0c4473844eb9a9251f44188d570ef63a82210c1cd051a144c384802d0e6e0ea436692e70707021c9e8428d8ce61c2405a802d039a1cec39b81ed0e7206740cb83f307525124146846b045e0e0c2fe428d9ff61cec339926f0a5a13d42858d6b034e3514a668e1901420a348ec81bd1bee10846a68dc11d623bea1c1c40d0bb507b6291851f0a2a06740cb86cd02220e0ca61834f075251220e6c1ed02a214841e881cd005a19cc48084bb1d1a02d439485b1289e49bc30c861f2e9a0b142a8844308ba13ac15f95f889d736fc33984bb29ce0a4400884eb2a5e3a446d3803301b647641108215201113ae3398e9109c213949eb85df184900467ac80111efa3b947ca8ea11eb60ef409c93c51011004633984ed09c213949eb8c250bbe004220cc3a907ed07b60e6802d0ce60f4448084bb1d1a02d43948419258a16c4a27926f0b0218b468584eb07ee539c41f8291005e06fc22085af1c3207b403081bd0f42201c2dc8ee5077a556a2dcc67309c213949eb8c23184230ac2f3827c83db0a342dc8ee52ab60ef440488070f6e1e840f681091af516e62108e3c8b5f3d646988ee51f4d13ae33981cd07a210640c581b6897711ac918441992020ae43a2861927a616c21aad2c508d64f8a146c035007200cc6a741cd8a4602d4016851f033a0fcc3648901032e073437691ab0b5e1c2439a80a908c60b142a88083051a0ea40f181c7057e033a146c6c9037507362d789010e121d149d881110cde07241c191b1061900b601681cd0a3e12ea0e6c02d016a12ec2918eba8143359c5bc402d805a148c0a88ef0805b00b466b87390e6e1cec05a87090ce606740ca851f07ee02842358cb502224c3c2dc861f039a173491f94e6839b067428f85b90c3a144c8d68c15032a176c20881cd02ce00c2050c19d0a3e16da03ac1a701b100b6339802d22fe13d2008cfa31f8235cc7548f831f3604e4008402d873e0fcc1c78cd70e721cdc39d80b50e1219cc146846b01421484289851f03161b3420c905500ea00b4275952f037a54bc6a587a30f4e493c3c3946506aa37246a892391c8d13ae71c8f951efa3d3c7508f13043a52f203ac46b0ce601d4275802da03252741a7802c89d738646a581bd0f4e13ac33e821d042e3aba33ece191a9626f42728e8f1c365da46ad44eb9c3206f43d18787008e541ca058355843a085c721407589d6257c03a867d01f60d547a382171ef50d56023821d06aa1dac3cb8e33064a04924afcf611c2a04e4717467d9d360874a1144199a7e10647b58e531fa240fc1898ce0883334fc33985b90c5a45fc23585dd281a020c09985fd12c206f43d18811083219f41a785db005b00b421c467d839a06f43d187870d0619f41868ea701e60d9408c895e8cfb0c84100867d29664f7c70b49619eca3d1474c8f691c5a08647a640a1851a02843bcc15128190b5e19094571dc901d66b08f0f1e22087403a40a18ce6335c146917f0bba0e7c1d483f3254e0e3c39c87370e7602d40cb8157014216e416b862d1de20d4c09981a70fe603643bc8961151e35346e08ce11d9a0c4c7594d4d9b763a7c14d8e6c951f1a0c914944505fa0b3411e84e5290a2a3c36884a092c303646a68d6d1efa) (ReplayFast.packedGroup 6 0x3efa7acc4f309e202227a9c08525013d3e0e3883e9e233c442ca8597218d3d3612180309e8f44a42cc91349e8b43c42ca8f989e874ab47de85931f6d25fe7a1897f1f713d0e2ca859722453ce606a95029e3b03bc8cf4f139f8e165489d43a7a54a21241d34f119f1a164c7c54f0f9f2216548684f0997e6136c5f24ed58d163b52782c61d0c461aa277bcb1f24a2307a13dc3cb22e609ec1a7822507f93bc6831902d052e43a2777cdbd0532393a775c68b2b193b96a0a917926bd3b5634a862a8b7b3bcc78685bd1d813b4688f91430b7a40e26b3cbdd0af63022577cd6715de15dc5794ecdaa425cb2762c6371d893b2e23584670d4d3b1611d84a096d72dec2bb8b6a9b0b038406d8d869adf36147b780dd1add361607080db1b093b0e65596e1195d3af6233951a9d7711ac23386aa9d670bf492b92c116f53ac61e4836f07f93abe3ff95109d5344748a090349d4f18d42bd84db0e3d1c4638e87110e353a862bb840e898f1c0436f92c92479103e20784c70e353a7e17f82fd165122ee92b83b7115e1ffc45d9081237a5852396c65f0c7208eca0a872d0ffe1adc94e4e998aee166a74bcc17076e2c62748c6512b953a3ea7f84d129ad3a2e06a93de9d13411c7648e5b27b2413a73fc81b086939e609b80fb29c939c6927872a9cdb03eca334d5b9ab60422732c2cd15010d4e18283529cb31b3c8f7416d8b1205b267ac70319e90a2609e82889cab1c0caee4ca3a69e328a729c63322ad269e1d489a69ca318bc69a48e9808a23a247bc21911ed04a609a81289c3b04f470e4e49841e54fa723c22d03c505fe2c7817e9c87195cacf4e418a1649ea1edc3db1dd516fe32d85be9217036c4854e3d8da6497a71cc6512311160e1d485828a231c2c2884d539c9209746a94e179c2e44fa719c6cf2df938be0d083fc9c5b413c7648325208d38ae07596428437514c10d4e259d2e385270dc00328cd38663d095728ffb024c3fe4e179f8e165c8984df781be4d826f4d131277a41d26f2ce8121da4264bad8efc8a1f58cc2874de188aa17aa6e4c48f225236c424891049abb35746e48c1d07662f526e4cd5d1639124e8af91e31349123e2498da1091e369a249c493092a43fa6e0c6190c3e0afa6ddca87059a2bba6d4d44925ce0d426bdcfc51ee219e47d94d7381c203546f24d6d828604dc7684207840e38348378db121423efc0a192d09aaf1b8433b91710a790c361cb839117c9073ea61830d039e0a1a69cc6d122d127c64f894da8e7b500433f458b896213d20c3c0f71d29003e0c3800e804b03842194011805a0044a65874307a200945bc95f9037601fc2c54025805a0044a658743036e06e40a68131004a0b1406745af8432084c7e644a789560672103c4a71a71010609e81431cc500460088207005a010439e86ed02a20e0c1b983f880230104291801102a200b4a0681a9256a1cfa103c011030601020c3cefd20620c9c84c40418ce600b40088041035245cc9e94041802201040c48041002200b433981a928c6081c6ab84630aa2054c0c34207802232441628041013a35240b293e503be1b22102c20710d60812020c041002200b433981a922e64f4c937458ba9e24b8a020d2a70ce600b400881a922e64f4c1c182c50e12162c289851f03160fe41fd94f110d657bc37682f725fa01022c5c58f0ce600440d48d0b034e068c0ce8673005a45cc9e980d90b5e162c6d58e811dfa381409e92d11b820fbc833458b805a15048b9858a8b5f3f0c7e485af1aea3f0c2498fb69ad7035406d8d469acf15ec2ba8b0e8d231a446e24187830e0fe26b0cf851d560c9c7b1403d807a44ca6adc1630e55352e6a59076896f12dc1c99758896f15dc53b44a781c250a2008c3d1002216243399463070600b425385232b1a12e4af7818d29e20fe2253c5890e12355c2318551032e05340a984a7096e06cc98182ad07f9355eac682b90e7d353609b81431dad352e80285bd20b9351605d819a9a7f37848e2400fa0ce40c484c8efd1c0a035c09c800e91870cac193908681433ba476083231dad0046008802d0142148428983830e120f440ca83f902a60dcc435930310134ea40d940a1870600440cc8151033600b438483d107f20dcc4359303014116be2d78c4f0bbe311a2d7c2950aee35120e4ce0120c2035c6a5409f8aea2a92008c09f0a42148c0e481510ce6342c01687290a820b141c18551281a406422192d907a20fbc0c683ad023e173c148886b28a206cca458dbf0022162c772952f1b5600cc06d85af23b23c7410a8f388b5f00cc06d922b23b23bec10a8ebc8b17165c69f41c9805a027c0a88c9107060b140e481b107520ff41b9886b2bde033c30c802708c909ee43588c28393027c016870907a20ff4050ca1f0365027e04f858b0142027c28f85730ce6342c01687290a82064c13d81c9036206b48b9948b07de0ea437e85af29ce0a4469f8ee52ab638941de8809100e1e243d094b325e606f213dd3d307ca45ca0e4c3d107de06cc0e485b68143027c3398d0b032609ec050802d0ce606c48b993d31e8635342198d5b1cb509ee04f802d0706144c384827b029a06bc9d583fc84f70f440d9409f8ce600b46ab8383032e09ecaca93af29ce009c04f83e510d619bc1639173040d355e6ab86c324761cf4016855102a60ff26adce8b0cf2)) (q (ReplayFast.packedGroup 6 0x2e043698cc284db18cc166823904d9131e2d184c6a00f493477b410b8376042c0dc50038d8614aa7fdc6cf0de93db60a5810e858f10c42d18503233a5c2c7ce8847018208dc4308f6d058d3fbe15093449fb72cbc0628b7e95b32b640628b1a9fb303145374fd3adb631e27e8cc730f971f2c9b2483185fa20c27e7cc35018a2e627e0d65110ed02de32680b69f770bfc8a94fab88f255b27d3c3d1288d16d617d85b490b3591c42c8e529f3719147cd453f8a7e1cc27d1c7fb0cd6390a71cce390afd184e30985609f3b11e4871968c9f371094abb46438c62190a2dfc4310b7d0406b2981009f2b0ba4912914f04021c9415e46138e0a184a7c1c2e90e6222340f285dd1b8249ca7b6c1e50e613dae2ef94b69273107c49c4f658da64c7a7aed48d289d3d0e281941a9e3b4f8415e4f118dd20bfc4444f03878606ca767c66905c655c2766d6151d5b45e47da4cd781ae335a1a9d2d306a53a8e70e93a11c7528b601a931114591a866b580d31ba518f6042863c89f31a8427c4e9fa6623c5a6d5cd750b3236aa74dd2551f8d098606e821d04c117ee2fd85f90111375610b821d1baa51247ec4e0d800a001c0af4923811e024c6a34773812651a2130c2610ee6248a703c61d0c461a9a4bdc97b20dd380601494ec9ba312c431084a892bf257ca994db1a00609dc013883e817f1a3c05f427381da09cc8cf4ca99d3e32a26b7c3c909360fda6b3d35707ed1a5e1fb869707f1202636982fd09411a5605e84f48c7b01f427e409f90121c9c31e809e896f04ec0a38e9a86ff378c7b68dcf1efe3a8c66b8f5c840f050c09b8ece813f027c10388091d4a1c9c25b83ed07ea06641bf8ce0896f20247528727040e027c0cc819b19c2052407783c907ee247424d84610e9a1a542d8441b81aa0c44b57437fa8861d348f340bb8176381a149d1391e0e14cc88e4207813e066c404872701de081c04d8cbe840f027c40481b482e3038c9ef41059b123e0c2cb85931b9e0a647ae40bf8d320bc478e40bb9c0216646e8409f813e12244048ea50e4e02fc0828fbf226a051405d81811b62067c084952b1c1902ee0ce81a101760a4c3a641058e4e3a9408281811b6205c4787848920de09847df9135028a3e6a082c7271d4a067405d84af020a3d0c8ba8e87220a002489a8f03089e3daca3e83f52cc10416393819d01763c3c75283eb07da45d47ca8eac817f081c0ce88090e4e3c3c752809f083602fc1bf8d67020a09844bd81718d421d32082c10502ae05c493284b7154a2a7c54c850308f250ea0b8c171070a00c472f931686ff081c4048f0f1d4a106c0ab80bf07620fb46b383c3079a25ec1309265096e2a9454f969106fd25ee83585951ee116e634d926e8527510c278814b0936042a103c809013e1c9c0c0897a813f05a4404841b0e4e3c4404f8db11e1e3a9410381a5033e1c947a1829304c2520c83742939f7e44d4781911901b614cc5508a75076a494a103c80908361c9c788809f1b623c3c752820703420a4c130906f07ea3e72149cfbf226a383406d8145011a51b40de42079b623a940dd83eb07da0a4c103826120dd081e6b78fbf214241bc1038ecc813f106c4048f0f017e027c0b485b89acf35c42ca8dac8b733d946b383910b722d326b3cd670aea2f927ced4431f45027eb63809f2e9d3e6e9d193489ed741bc7df913d1d0e3c0c070821f01ea578a756d06f21423ab47434809817e164220dc0bf1f3a3dac05f8809033a04147d58fa708360fd47cd4fb5876e451a7d5cf6b1f471d347d1441b8c9a258490684c3048e090c20d4fa79ed613d27d1d26d1d493dae05f8f6b1f3b16443934f6b817e3daa7cdc5911d493dae2c88ea50d363daa7cad0a1227a1bcc89a4f6ba89e4f9420f81df02ce05940184f5b8212058ca3941cf839e1b326c4cd8926ee3d6c7b54f8b88fe13d27c1d0a51b12165481482991bfd3d6e2c98f6c817f05ac05f916529b502fe7ad8f13017e1d3253dca7b072e2cea1bfca5f06fe29fa7bdc201069d3dce225910a9edf44ac7da8fc10b263eea7add2df1eb53d9e0b594da9bc73d9c07080d51bc53d9e7b680d71b9d3d6e05f84f4819303540644d1f828e347a788c0ef1a912e2609c8ea292ff49149e64809a8c2060429740bf9d8e02fa2e0c46108b6104224dc37106de02220e4cbe5189e03145d040bfa5c207244bf82f502d6536c0cd8485017d07264bf85090e1605aca6d94c9033618742378623090a02b49d780bf294201fc782849b2d96072224dc3eb101259f20e4c6a70bba58c41fb83b1079206bc24d8f5b24ca0724ada93410e5e22dc45a88b310c2202c9108f6f0afe2e2443988a32e962b7c367916883931a9c2ee95b5041217047b981c907223c2224dc6a70bba3c449328f651ece22dc41295b525d6104c2e08f73061a0e4431c8f0909353dce5ad8b65169a2ddc26d941e8b83292453785c115593dbe1c983951e8e4c6c52e4f698d9e4d4a7b3c72f26be1b8464b4f658af63d1c599839714e13d1e1c9839514a10dfe17e91472d320dfa502c6d7280a1bda4bfc2f102d65af4a6d811f243e2812393c97f1e8d18f6393863d0c9213d22b7c16b0add3d867888f5a9e1f3c3c86a4f439f2e43bc2ca90f29e273d0ca7c4ea59e2644fa6b6d17724421ad2149cd6d05263a927add0cf1f1e16648644f479e8e) (q (ReplayFast.packedGroup 6 0x1fc04380831c3e4014116820d10a6535472d48539faa00dc024852320ae11448df87650f2e1eac5ed95411e4a060c429407b81b640140249077011a0a84a5887810f6e4fe40f78321065616ec6a58ec900f641b40a29696a1e70cdc19f976a9fdf11a493a4fcf81b603546c593af1bcd1dc63b880b09f2b16548384cc9999241c279fcfb11cb53b1e3c395069d0b114c223844d1c8741b482e891520ad370e31d919e999316548364c49831a0ffa4c9c9931b8530e69808e84986f166484e4c3584720b347214c338b023b1a618c6e3071530be32d8c48984308e467a473f8cde1cfa5edc0fb065604925e6c29b2e6d19b633691d6973337741938dc4968b15141e24aed94725372552c42b0bc221ca437caa510de0e5c1c98a76954b3024552839116dd09ae31b8c132aca09aa301c6e50c051cb61c883b70e591ea632d85a308f21c1431b823b0ef6438c3d488a10aaa2f32542c5f124ee5124a8046478752269c17082410c8e0d6414381d31961283e06a80e309a526663288f6a8d031b3c36b95fc8783462c61b8b4507822f6c3408c391f9e2664619862f2a1e24dc45488a115da219c8ac8c211ca248f42ee8fee93330f045ed868118723f3c1e48c37168a0e4c17e86d3133230d436b938f15da19a41748a0f11664884a01917d0e3618b454285730752269c9a6934b013e0dbc1b88ecb26f5283e6398c208d0330dc1e88a0f168a0f045ed8393280622a445388670fb6202c34092c1184243cc27a8c331ca2195433f801117322bb411e9723059a30bc542858f075238725ccc5dd258230cc9dc8f9518691a065a286d317321a04576866f186a0d7c65896ad03a617746648c332b7230c49cb85b70dd653d42e94cc987a21d2466492411e7e377ca8d4a0f8c5e18dc6198a850e92589a340c92f0766283c31785771866481461743c1986e2d14369816907860e7c9198c4507822e645428aed0c6e0e5c8de8c3902fe30bc3408c20a37b0ee437196049fdf4ee46184f958bbe30c242ed197244a0f1c7ca8f5906e2455a301c4310b461c142818479110e21743d488291fde180a8a0c545224d20f636c914082e321243af883d0ab616742cd8171245946ce3179436a36313942708c229e9b0bf47a651af8da645f41cb936a9e9b1b4c1c9936b2a1d1e0e3c19740982718dc38c46c78d8e14a255dc2ff157505be8aa816f182612b61238f4c894712b4251862aa35b1b3ca195189831606e28bcc157262945c632d87a89e7f0ba479f4a878c6e18d454350c3975a31b40f58afc9ffb3ff486145bf8dca16fa8b3c6370c6a2a4284dc35f21350de63348378a2cb5ae447b515fab625a320bdc38502f5455e1749706a2a703145f05147adb232ea8a1c6d90ca259028a0c5a30bbe20c289ecc5109ba31ea145c28b05c254f289acbf509ba2f9a720c6d70ded20261c98808915f1984457497b8a8225ea1c6c2fb071913e607884f88103021c040492d81c224b2103c145040d143e3f9850e89f715d427d43ab8c620eaa305c60b2c010e361dc838c8c17182c8fa443d88be10f22e7c02f1c81020604085ce8ea715ec3a949ff8c6e27fa08dc219023544c610c921ca25f01b403984fca257162427b4ee781e2119c7734a2d827e28b288ac07300da13da803d24b200e4962711c21d1c453f9622b95429b3f367c7f2825d209d42462ca9090a16b43b42cc90f09d731b3c85a46938d121a4a050c0a1064a3ae284bc3251e0d407e09c81431d5540463a48f3e9eff18ecabb4f3f8cce40a274fce9f1e7d230e80f88c31dd1377e042808706e5340e1e5836f0dda340a698c4b128bd07260e48c52971311542299114896f12dc1038b891efd340e6818356850b16b4142417b9a6205ec0184dd99bb2377a7fcc3c906e53b6610c82211ff13ae6195900e851b3ae41468ed9064e4042350cd6b0d4235d2824caa3059a2c32732ce6515d10a9e33082a69fff29b453e8a4705462aaa6d5cdab1b5d1aa635486ab0cca592275cc28d064a0c8c75c481d8b9a5cba21ac403088a207421a4ad9963e2b645734dd9852e37626f6d01120920a646f64f9f829e4b5270ed09721a117062e084f69c2b387470a4e1b808e1e843d287911c361da2751c0eb236538569d08ea30276385271dc453089a3e7a144c28926ce38ea7ebc20b0412009c03f80ce896f051425b4e3b9efe04fc0a18e3a9cbb085410f8ffe839f041c0e74e459fae39141878e5c9bb30a6c6ec4671845e078a2e2c5c50ce13ff686885331dc1377e7fe8ddea2531a0c9a3511bab2214ba88cc4f521e63eda888c59121a9442e2078be8a20b19a412082e31ba143fe2658605273114fe365850108621b9441c84cb0a7d43ce8798c2109ca3162879c4e126d1438e11d87052b51432e17f832ca1931384b4d455f8a8a157a85ac5df2cce47b47285097a19616647c8427da2d209f4449860526594226b729168a107177421395610afd42062cd86f509ae17749ac5079825e0c1a830d6070b6541662ee93b917553abe0609288915f0edc75788ae8387136c0e1505598362ad41e28b1b17a64c2465b4a198a062862822c5df13614106368855e9ba319346e8828a90b3177c42c503f992e0d7c5dd502b8d9e1b4c5b150298c761aa226ac65b086220b443084d52c5e1cc2163c7030cb60b1a80cc6cf201115c61778570a013) (ReplayFast.packedGroup 6 0x4dc0298dfd00a237740378071006e083c03d8dfb097a0a046de8f7700f2094c3c58d41137a3812140c18f050112f603d8dfb00a237740278dc51a8e099c7bb8dbd096b1494140c5231c1e1654705407b80a237741078037009e371409b80531bfa1744222807b1a8e35ac13388b10eca3ddc24a924f1b7a383ca3981851b8d01ee1408dbd0302014c6fe8445009e01446ee820f006e01ec6f58dc52976038400a83e92cbd0a060288ddd009e37140298dfd00de01b403880731eee094c7ab8489134505863cf81608253374c03d8deb00a237740278dc507c60fbc6fc892d002901ee028804f1b8a2e640948281096a01ec6de44b5850204a4028804f173237741098dc5027212d40c08dd31b8e5264736445f888a11246fd85231c150a061ac802100e2117c6eb81e3096a0a0413b83fe896b374c0948051009e2e646e28d6b24a5117e094804f1b8a04e4189830f1b7a37d40c681830322374c6a38dc71c1e248c73693950f2615d47384129809e37140298dfd0a66324470541018fd60da203dd36f025101e618a84bc802b00546f391c5002a379c22f90671eea04046c580db00f6493c03c906d096a3b2409b80fb0e561224392905d0a5b542ca51445f80f241b42cc8f74820301e48368f75102a00546f3845f275e039c03c906d1eea165483893030202162a22fc07920da3dd42cc906709623e5203dc4b51d923dd43c9807b08be21d47368e431cb5117e3c9852d209e12d4764845f0656401403d807920da3dd400a8de71a0e14cc82e9303056e0aec40288158b32419a402d3b50e49117e7ba84b51d9200546f3843b238901ee7ba8d8b01b61e8c25a845e80f33dd403c9067096a3b2409b807b0f46038c0de407b9eea01e4a5f907100f6063c03d924f002a379c7ba807920ce41d40d3852320a101ee3c380151bce3dd483a81a7100a3c9203ccf75096a3b2409b80151bce01ec00c815102a6396c823852d209e34ec03c452d802a379c0d89074896b00548e68de6802b0054792852d002a3c9425a8ec9034641d225acf75002a3c9406a84b507f51e7607a955c80cb1e74a6740159eea0194764813702ae03040da801501aa0f443fec1bd0b221e842a9879b0ff9019600a81af20e90056032801502ae030482781b30542401442983fc80cb3dd406a8e5b28ea396ca598f74802b3dd451580151d9204dc3be87a127ed005640a80151eea28ac3be87a101aa0194429c10328b520567ba8a2b0efa1e8406a881490370c9c21d40159eea0354515801510360c843be87a11eea06f409b8ce11d91206e3be87a11eea2056ab98e5a88bf39d47644065a08e050c0de4015a00a3dd4515877d0f4203540de8f7514561e04406806500ce051409e915b20da396c00a8523082e415a21dc13726fd103622f881d0b9a10ea03dc40d2c7201ea206c40d1e4a14b60d49074896b060c79f440d9eea14b4244807b028610346ad8d8a881b14b425a807b06b2021c2c48c49081914b62969074900b52cc72d452d8a5a20146c58f75096a083439281ad20ce3b2474294f68a5b3dd44028d8b01b600cc03d8143041a17448ec8de71eea01fc04381091e721e8c92784f70a5a1caa402cf7500f60d641069075102a063c40281931cb6412c18896af1d1203540d88de6902b3dd4043945f23a514b626c9066896b3dd4106807b20ba14b46c584b50096242c06d8033181912d625a807f010e352c27b9066900b050c0c9818f2096396c18896af01aa3f3c6f3825303562014827452d80f614b4792905d02860d6410683ff031a396c01a94b30f1620544de906726b623d482b452d8a5a206c429490b88921114836851f20ad214e764807b06b241d40d48e2d030a51f472d481b80f60d6471744b5896a14b67ba8083010e154466444b59eea12d46c5803309124174025807b041a050c06d881b20ce12ac82b844512163c940c2852d1cb5206e82e804b088e242c9ee8f250efa206ca6b91c31bcd206e8e18e7c896b122482e807b096212d483390571eea050c071820d13ad01ee041807f010e411c70f822d046a40147ea907703823dd403d88531256419c49f905d1a6212248e984b520ae100c20a8817101e1eec40d93e929520a449818e7c9a63419c11a8853045a3f5403f80870106387c8028d3123a752fc8384d31841a06247928d31027a063c72d4d3181c600dc02487650eaa1eac3be94ad1bce4ebc0c7819304a6396ca3d904a927f411c7ba892b20ce038c11a807b10a608b47ea803700fe021c0418e1f200a01241068d310eca1eac6a58fd52926064c0c7893e9a97165c8384d31826e05147648d0520d924ae823823500f6214c03f80870106387c106935b20ae517c9e38d31091212cc339892b111641dc82e8d4b080617a4aa684149c8706047924853a0ee1154228906726b6415a03dd0471eea01fc04380831c3e4014024823520ee362c03d885320ea06bc0d48ec91e4a474c22b84510896390a8e9c20d00fe021ca7b890b2a4a419a429cf75026e04f47648e5b0676338203dcf751b1608b47ea803700fe021c0418e1f200a070411a820d209e01ec6f388531d9247360d6907490a7083403f80870106387c11a822d1faa40140e080371eea362c827807b1bce036c83b813710a641b4a4b879717b6471679291c3834e41d2429c137209e362c06d823520ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ae44e042078a8a43246c689c8807f153c01f8749009a013c0d9816b0b210416028804d2c4900fe3a4858b0a9e0ec41f383ed07860f240d483cd040e066c08280bd05be2644493896b137200fc1c9894e85bf1b3c36b872f1166488416f80c5250a255a16fd28512dd04163678051009a01ec36b872f116645dc91082df1206324446b810526710b7e06286b511a501ee4c8892712d623ec17f863700f5081e1e483c307d60fb41d88749192216242b9858b0d9e081c16f86d7267e18d44b780c512ad0b7e2a28a00840f013469f86730b161b3c028804f06fe081c0de87a50f4e1a443e986cf00a6014402186d7267e4e142e386370c6a1be42ee8e5d05be22fca108d368d3f17742d8469193c24b744dc45c78d9e3fec8d693850c6a26e22c5c54f0d3e462c2e3858b0c070f0c30145c780de01b4028804d009e01c40398a290e9a305439d9477143a1a442ef8e03205e3bec875832b0542171a2c5c98b0e9228f406289670b16260450e8921247a22cc8bb87248b0b05ac2c24725847a0edc062896712964a7c0ab85848d3f462c519469189c2276233acbf9015513061d484c08c0705a4b2f45c792ce2604490454f8a9e0f44abf454fa316013402786030b8e11e4348869f0cea0134029804f1326140c2bb919d1b36211c4128589137218d493184db24fa32f42a7910c8d3f28048c585c70d22180c8cd8053009a0f042bb85891b351a4630189fd147a11e4026804f0ceb4a6c28188b3074a15840ab81b48b8f462c3018053009a19d46cd8603009a014c02793c313ca264c2e3804d00a601bc03985511c1119d60268053009e15cc9e18589142627944d089932536136c45c910d0ebe14cc8b7460393b227849e189c5138215dc8c989d48b8f14cc2c9910c8b17014c02885878cca55522c2c3c92cbd15e69608667182a013403882e9079e4af22acd2db0e39137e32a87c689bb1b9c2f144bd95be2b849318ada88bf313c64b92a51955107e2a28503208234344f14409a0361c6a03dc39500f50f5e17e8aba862f1ba42bb8a18858f305c5bd839115610a7ea0192c320810a2e32a847109ba134a140c6350cbe1bfc2bd928511522284412882d22b242a494492070cee096c14f86b72c55092e2bb84790fee482c4278845101620e428186cf0db615149ea91690a72167437c80e309be04dcb114179847a180a0b9ca4d072a2cba055c0ad16fe02ac0bc8674815b092c5b680ad167a02ac14083c502e62b240b583cd266e2d6452e84e1072a0a2c5a584f50ea65c6c8668fb71e762e040c980110322238cb578c388517092c9708b6c82e70a041e2824b16da02ac0b98b4b0b0213d41d141738502092c5b68943051629741d492ff2c1a1184a2a81728517092c5b680ad167a4ccc9518b808503092c5b680ad167a02ac4a19205170205ac20f8b4b0b063be422f424b96c60a2c5a585790c6a092c5c080ab05020f4456491730cde2dd41638b588517092c5c08281159202ac1e7917316ea2d8c3378b59264615dc3ae82c6850302b459e823d04962e04055857707a22d8c8b98b750cba0a0459681eb24d62d62140c24b17022d8c2bb92c116b216141e2424b815a2cf42bb87c91696092c5649333076e29743dc83a9017a484442b424b8f922d2c991824b14b902b6056922f159102b64a180ad18662db2056c0ab0b0e4d8c5c040ab815629740569559167902ae05583c505022db43a5874916fe2e04125c63707422d62055c67301561d3425e8179230902ae25e8253015a2cf4140817912860a2c33795f307ae4adc12580ab070a0c5c2049576851712f4145828116da2b2411c8657059a0eac5ac8b4b277e19245bf44bd815a4772145c0ad167a0a048c18b6c815b0a045b680ad051615d45a544b58ca21384afa91de815b0a045b6828b169611d40568b7f0e8e1d2c5c083c509ca194c4d78259908e22dc12c8558851702b4b558b7e815b02b4140857716d902b625a839514ba0e3c1408b6d02f212f45c087090e920f14317858b159219bc99189cb04822d8c5a586830516140c05685c68b170a045b684bd17021d241e2823d0cae2d645b185858c5e1c0c7ce86b1236512f625a839514ba0e3c90d858515920edc1408b6d097a48240ab88568b0b0a045b693231b2512f61408b6d2412468c8b18b4a896b12d41408b6d0e920f143178b630f9a2d6225ac28116da2e047508b5885034b84140445f95924ccc52e428182d60a0422f874d0b1e0f443b1445f85022dfc5a589430e922e0420f8c331679107e5b1816b16b218d42bd87532536297445b83a905e220942c094db2d622582140c58502f24c1a107d0b51f3104a68a98c4c80f75bcc38c40798062107c7bf405f80be04a46fa405f9ba6014c6fe80511bba008403880791bae078c129820f1a8e35ac02f8dbd00f637ec2018281042a0844a9c8e13002a1224248869f1c090a060298dfd1bf61114027869080f701446ee85ad1c26085403d405f80e200840f18253009e371409b805f096a37ea02fc0531bfa117c01985d1080623d4408880d0eca1dd402f95391b8e12540c28e0e841f01e46eb80710042078c0298dfd00a237740278dc504ee005410880e1041e36f4140845f20d237ea107c04f1b8a04dc0298dfd0ba200d403d8dfb088a476203dc0531bfa013c6e285ad27da384a03cc04f1b8a) (ReplayFast.packedGroup 6 0xfc00f800f00da01cc27f96ab0e99010e2bb8408807f007c3a48022807718dc14f4021941a140c4fa401f801e01b4039801f22560084007806d00e613f401d89d9182a28740298051009e57b44b389fd0862409c779807106560f84872403b801e01b4039897d09ed00860108c15001e01bc03989e70aa200ec4e0803f0aee4abc4f2403f8912013402f805300a2010c02790351e0e44747549139085e10aca2c84250276005488380d70422509a01dd115001d0086007803b00de531c010403b801e01bca638577182a003c0368073007613dc957803d940610c44e2403b80a6013c88b859525950086029804f0525007e00e8a13003e28f401085770b2244fa010c00f0b1200844dc4023a25e003a010c06d00e6549200fc00f00da01cc390858d09ed0076007806d00e64b8427b400f8076003c01e8a2f003e00740108023162e197c01f407180e2248201ec03d0caa00fe01f8543081e00ec026805f00a6180c96b8db9026e06f43d0877d0f2205d403d83c9079a03f419383bf07d2005414c9527018e249c4818095110903f609b81bd0f421e449ef9253024a25ac4a988ff0dc203f4766417586564f2ca58403d807e00ec026805f00a6014402789e10ca6180c4ba803d2cbe055c0ba895925a624c41ac89d50da2480c2ee85df0bb227220bac3b5110a3ba47cc823f026e032201ec60312ea0f244ac80c513a900ee007803f007a273c01d801100a6013c4e083d1216a4b2a038ca1d03d6259a01ec03f001e00ec029804d00be0f4403d403b8c063054029804d00e201cc0fe81750bfa00ec48c89130bbe017c89091330992242201dc071182a01cc0ba85fd007a1b3c02681790076017c150840e82f30ec460a8021009e28544c1865d0766258c96987411a0624ec50482f913da273c1c9817882eb00f41d88c15142e05d44ea403d807a4a9c4ec403b982a00ec2ef89c880770ec4028804d007500f601e92a7146500f6125803d232a28a201ecc1509c601c403985fd0079138e8ca8a1c849701c460a80730bfa07f403682f7049600f448988e505bf0b3400a424b876228a41d683fa807b014c02685df007a017a0fec3b1182a014c03880731ef217f43fa81fd145228744ec89fd09c628ca0fec071182a01cc1d885fd03fa19bc3848f790c560904029804d00a20af416482df0496260c2bf898712f2138e2ef929684970ec40268051057a07f433787091ef218ac120873f0daa0b244358c1509c6285c0bac9f5049605d450644e38a9e234432d84e28a9f2574207832b0a85138e36783b11ed6258c47682ff0f52092c50442df939e27244ea897511be19441ca8f6a801f00fc00782df09c6153c93c86ed0c0615e44ac8909076625d22a7c9e10a9e0414484454f876e180c4ba44e3807e003c16f806f00e627044ea85510a8a43c216fc03f081e013402f8053001e01ec15084e3020a0b7c4904543809a017c029804f0a85138e007803f09c5150e53c8ef289c7103c026805f00a601ec1508105121e092c30189112c4e597c48184790a0623340ab8561109621243ff88ab12b501ee87684c921c9003e007807b07a200fcb4f8a3c881f013402f805300a2409c264903080f7003c1d8803f00de01c41e88a350d9e0f3430183c900f60bc41d48ff907fd003e01f969f001d0b7e01f969e801f00fc16f83b1240e22dc430803f001e28cc20784e30da2252a207c3b1007e1a8c50e8aa50c760d6495888c700a600fc026805f0086013c912892101864b5c6a691d8801f00fc351800f142e180c1e4857f018a2572007c63b0762481c45b8861007e013402f8053001e103c1df922512360fa41e486ab26762592207c03f081e489448d440f8762481c45b886125620d6446286df00a600fc026805f0086013c06192d71a9a476403a842b0bc5003e1d89207116e218401f86cf154a003c271840f007e013402f80c325620ec4029804f0a86177487e88731146132477e925325ad150e01f804d00be030c1ac865f0762014c0288043009e1aac2de83e502724b5c8ec81bd117a386c8f3860313fe349c4a944e38cbe013402f8053140a0efc2ee96d2881f0ec431d865f007e489446689ff0c06240a007c3b1240e22d4405803f001e1774b7543bfa1321324847400f807e1b3c36f804d00be014402786f710e60d6426482f1001d0b7e026805f076227544ec935f116e2184351863b13920b7cb8183bf11be3b3c484829905e200521dfc659076227fc4ba9225077e2424451895885bf1a8c4e488b3244227644ea86cf00a601442ee82df24e23aa42c4899485bf014c02885dd1da227642bb857b035227148aa899482eb10c4372865b08f2010c2bb926b2d1a4aec42385470a8620b443084cd111a138427182151182207a01fc58b0a9e00fc0ba83c505be163c50689d50c5e02ac369943713e90b7e2c581750e1e1d32125c16b2cbd05d601f858b009a013c3a48a3513aa197c1258a0d05be26a4207898702ea3c0a207c75305020dfe36980ac85bf28d497f88f30b0a05ac4b2965f0f9e0f0c4c3424b8aee0e848cd840f0c6e26a4479920f130e081e1c980aa807f162c387854f00de01b4021801f003a0084011807100e600fc3a68c1528ee163c10388c1162e282412589ec840f01bc0398551040e15cc2bb8f6f0bbe280a103c6cf2cce22ac3af820713ce)) (q (ReplayFast.packedGroup 6 0xc842d385a3023633e40f887b50f5633cc72485bd066e1ef442687bb19a600d40f98d13029601242dc876701a20f8469085e905aa192219bc1f31a2616f419f8337198a14720f9c5bd0676344408d8cf90a16346419085a70b4a168c2278417102e1eec0f982a10baf33340d68d1c8b7b046c67c850b1a320c842d385a31a12084c0f887b5102216f42eb8d128b7b342408d8cf904260c842d385a303e21ed43d585bd19a6076c679850b1a321ef4426843d0d21076e2d3831303b516f62858d191a12046c67c82130bc6344c29285bc8bc70c842d385a3023633e40f887b51022142c68c85d78b4a26aa08dc50b1a3233141a2834d02361b3428d85bd9a361654673411b867a34241a683450a1634641908cd30b7a1fac431811b1a2610f469085ad11ee33ca21ec5a30de6088422b85ea8237142c19e8345069a334c01a8d091a3233142d385a50826113c20b8817101e20643d8878f023633cc0e28e8d0d9a01bc21e808b1a2a012c3a780f70bad16f66698d091a3233142d287870f56204408d8cf3038a1b3403785bd1356344a2deccd31a321464a9a8cdf013a067228ac0e301c2345c67f8513844a0f6a285c5bd19a60c846628ce70a1614549d48d090a26336c1898cf30bc617ec348c5ad1a41178e3da87872966175e66f81a31a39142e68986911a12344c2858513064233142d385a30bc605342d287b51022105c228940d1a41144e66282130bad142e673814d0a26346c3488d090a16083410e8cff07b6165c68b450b8a16339c2de8cd3006a16e42d286ad082e204440c878f2966557466f8007033e1d9406a8ccc8d5b11342228d1729da3452348cce70b7a334c19085a70b4a168c19d833d1a2233e434881f10f6a1edc3c388110f0252ccaae841719be0034031819f29623332348c2110c9333fc301c3f51a4517ee1908cc50b4e168c28a93a91a1208842f1c1f10baf4e9c67c45bd8b7a178c67345bd8b7a342466282130bae33e22f1c3210b7233142d385a50b46148c68985d719f207c43da87b310221e8420b80630379175e1a2834d2ed516f666290f28b733314673813d028a050c09b8cd31a32342466c90f319ce04dc66c813d19c2334a263c653251d127619c94091ca50f3e32188a884ab11c432a8631104a20b44338869093a4a2412a84de80bf0edc166805e82f71514873417782ee05ea00bc01728f101460288dff0b2e373a00ec4e50039025e04b87470b7a025c3a483cf17f615ec27284c7079e5b0c5fe86eb1c71131e1e78bf717fa2fa498d91ed098d0f3e1e78843015a476c60343cf812e1d2424492430a8a4c6c2bd92da875b151498d857b0759025e3a1858f2316025c2dc83cf18122fac2e3c6cf0a8a4b722dcc3cf012e498c2dc43cf97e2301c04b896d0afe1bac8d24097812e4a9c5ff409797fa0a441e7874322e615fc2c78bf726362284905857b0912008c23a88ab0ebe22a441686350dfe2fa465e84db0cb656ac2a6859f09a6025cb9b40ad8da61b3c05645bd9086302460d8bff0b7312247848bf30b2715d49ea458d90be21fa25ec74924810eb6a2e88aa82df0eb4570816f10862ba21d6c16f15d22b7c5728553254e2b9c13e9413097905be5728abd0da22b7c0b78ae1287a2b9c1d6969d15c6121c3248ada82df16340b78ae28b1b2b7c5728b8d116648848c38ae726364b8456d416facae05bc573454f8aee1c42263c5770d9e1d6475c90831ca105be26388b324422b9498d8adb157a45f40b78a40898f2b946398adc82df05bc60842d18a06131a167cead0a9d044632b84e50756166c2cf82d1059e15342a591d8820f041c0888194809b01347c0458b8d9e50da2c2c46522ad15e61ca823b04d503766c28f7101ba35c22b4c45308ae443a2b0c14d07b5153e33096c88a870e444cb453b85fe0dea13ec5770d9e09f2288c14526b9003e0078c3280f3003c03c416f801e05ba287c00f10b912b600784ac82f7003c0bd44ed801e3b9a271c00f0bf5126e0079664813f003c04f447d801e3d62232c00f093510be0078d6e8857003c4f84421801e143a20ec00f0d91103e00784ec8813003c21043e1801e5d7205bc00f016d0f6e0078d0086ff003c48e432b801e5d520b6c00f02d90c16007841c8527003c232424b801e0c1211fc00f1df107f60078510836b003c1ed4179801e15a20bac00f1da504ee0078ebe820b003c75a40fd801e463a04ac00f1d2502260078e6680f7003c7304073801e11f2037c00f1cbd01b600791ca8063003c0184053801e0222028c5950b263732027ce3520c5013661b9094807f43bc2cc90e8807b3c0475585991df9008e2ad855d08ea0f02010d05f1f31007ea1794a4803b194c39e400f803a007c00789f50dae013c4fe86cf0e5227942bb916b02ae1644026400f803a003c0278a33003e1b840108a0d06fe1ab2007c01d0a8a007c370800f09ae008c2cd805110a2213c30686610ca60e948ac87f70e5e244450483b10209008e011854500de003ca63806d00e613f400f8729001e014c2c8913b222600fc01e40238a8a007c037800f298e1ca426b85772316008c4ec859116e644ec01f8a1c809f003c0368073075a1c8c32484fe809b013402781b480e344ec510911e80bf14eca254051a2a219da01fc05300a21a6c2eb401f801e01b4039803f09ee003c2dc801e807f) (ReplayFast.packedGroup 6 0x14c1068523217a00e400b80d31dc604dc023806b103203942448069082a431420094b881cb031c8698f930a42435c2cb90cd08ce517c03b40c780ee031c7c9407781a63b8c7c981371b32036c07385210a4a434c85e844f252603cc79680fb01ca01dc29690c480ef0054aa58077043e084486d85cd202d01de06980771dc5039607385212526434c29290bd089e3e4c6cc80db01a63b8c09b804701e2039429990c508b6516421c849b09ee436c200907f09120884a1340e59b3203cc79680e51f2503ce0c280e79f26435c073859521a5039e86c8523217a435c6cc849503363e4c06d80d31dc604dc0d3925b1be9039606d80d31cf23b8a069c0d321b1005e06d80171b31034e7c980d321a64a4c07281a3035e3cb485981ad028a37d40498bcd209608c4078817d2e6e0a4415080e7202d03960d783f881a706b40d18f2d1f2637d40498d05218a0394735813d01a606bc8598bcd209613b486684c91e71034e68290c503463cb46fa814d01a606bc85940e7867a5512072c1a31e5a053469281af035a42cc6fa8a1f01a7024c7c9907f02863ce4b9b8bcd09920a8482590cd0a26405a063c18f0b2a435a00bc0e101aa412c6fa976101aa37d404d80e12096038c86680d11a4a12942598016811737dc9cf40698806111420a4045a49e218a01ac5d919c1005e15680ce8003000466c804519a603d400b8d1900d20a0c3c9800119b201147638cd2802f01140728035199a039c00b8d13094e3af201ac5a50b4e000466c804519a603d401a804701ce331c04687510f261dfc3a780f31a2a03942dc808b10ea51fcba0842906420a4447481e719f2504467980c7043233fc2768d088117000466c804519a603d401a804701ce331c04680d3011503ce00b8d13080e52e407240e7802e344c9ad80e4808b005c0228d12806b005c689803519a6011667385231a32149402240e599ce345c2cb80171a260cdc07e8d188117169c2d28aae80d3005c689800119b214cc079401780d234642d28017135501a60458d1708ce01a4a1a8d0880d301a46698017000233642d2841711ea51f42288d1506420c9c69091c919f1022e00b85a51b9501a600b85a500d23484228841680d3005c2d2841700d211342228d171a2a022c66680eb22ea348a045c151020a33fc235800119b2022c19592751a12335c67c408b8b4e168c0778cc7011633e414c878303dd022e2e6845c802f205c40788110f761df43d18ce7002e110c0348063089e113422884451a32345c6908d15011633fcab98cd301ca03ac0778ccd198e5d041488299081a33e2072c00119b2169c2d18151065649d4684882719f1022e00b84511a42113468b844f1a3220643c7800119b216e40828151275a334a00bcce7101e1e440008cd9002e34640728cd302a2039c07080e30a2a022c67f8d1719f2337c276881b1a11039e67388110f46000473a8cd881cb20643c7800119b216e49d640c7843a087c684948f1a41005e67388190f1e000466c80170f3a334a045c0db0302331a00bc039101e2064673801719be339c0c280458b2a346a00bc7910002336402385b90b4e169473680fb0a6604943a78d1d1a2a0c840458093011e333466380e7019e06c46888bdb19f20ac48e48cff1a42038410f806a8003000468980390b4e1694673801719a634740d681a3199a337c02280d5012603dc3a78e18802f046c6704001802e34640008336802f039466f8017018d039608d8b78802f00d46738463029a005c67f80011a2e03942dc81cb000a024c0478ccd198e4dec10691d9088e245468a41cb99ce175c00b8cff0b722f3468e81af1a2100060008d1908c21c1a07ec51f1a35031e2918cd2800311840638001006a00cc6698cc7029203bc02940018002348422b801719fe087c673822701f90006673801719fe046c66281db000233e40e58d15042a089c10b81f2844f012c070811b0b7246fc3d38ce12ae6334a10ac03703e716b467941cb880e4f6c2d481ca8003084400041cba8de17340e592910c55031e00b8cff19ce01fc041820d018e34847f78cf90002076e22480fd9a2a101ca7640c7841a03842dc8457000233e41138d09087a204ca57400181c216e42eb80490b4e168c14c81ef0f661edc3aa87810002031a00bcce7002e03f4684811b19c2334c0f98d190ac22de4106822b19be076c67941f3802e165468d8d23095613e207ec23107c1005e6738d17002e166468c40f3a91a345200bc6031a12345c08d85b90b4e16940a6846303e63484119827f01fa33340768045198e00cc046813119c203cc00b8cd283e7053408d85b90b4e1694110845503e633cc11580531b0203b46668cc7008a00cc9ee808d0e9e03cc09841f38442046c5bc8ce119be334c0edd76f03b5046e2858d19023633e42de814b03e608541088d2119fe041419bcd170b32339a0f9c33719a600d40f98d130b7a046c67c80490a16346419085b90b4e168c0f887bb067608b419f8cff07c2345c229876701c6339a1f0c46101e205f219fc5bd067608b419085a70b46046c67c81f10f661e8419b8cd3006a07cc68980490a1634642dc954f1a2e11840be8ce701de560c663433b8642169c2d1811b19f207c43da87ab03e6344c2de814b0a1634646798e4904a60cec22984571a2e3484082823519fe350412e8cc68677))) (q (q (ReplayFast.packedGroup 6 0x504c33d49238f3a1b4c491467b8caa1e74317835f0d9e5094b5682c91132224c43392210cf602cc4a384d7226a23942b984c09247248c9378be692474a143ce492182a20f6a48fc46b02a6014a48ec0f7250656ea48dc75105fe1e0a48cc7470e1e1e3c3c0896d0e8524562c7809e8ac3462c2b04401a3161002079d18b01e501de8c58076898f462c26340d3a316034a09ad18b026904968c5812488bf462c22f42c7a3160b1a437d18b10dd244e8c58fd29223462c80c41c9a3160722487d18b1d85070e8c581c29217462c56c4909a3164022481d18b20a923fe8c5903e91f7462c7ed4283a3160a0a3abd18b0ead23de8c58b6a91eb462c74b48f3a3163aca45dd18b11750c368c5830c91db462c577443da31610f2054d18b015113ae8c584ea839b462c0e641eda31607b2474d18b14a523968c5926491bf462cb6748d7a316574a469d18b2cf123468c59382919b462c94348c7a3164a32462d18b2515230e8c592569183462c4a4474da3161d3245fd18b143522f68c58a3a9163462c51148a3a31628da44fd18b123d22168c58bca90eb462c5c94873a3162f12431d18b1775217e8c58b0e90bb462c58a4857a3162b2a429d18b160d21468c589fa909f462c4fb484da3162fca424d18b18b921068c58b5a9077462c55a4831a316313a417d18b18f1209e8c58c96903f462c60d4819a3162ffa40bd18b167d20568c58988901f462c655480da3163022402d18b19091fde8c58ca08feb462c5bd47d7a3162eba3e5d18b17ad1f268c58cb68f8f462c5e947bda3162c6a3ddd18b19851ee68c58c6e8f6f462c57f47b5a3162c7a3d8d18b19191e7e8c58c9a8f3b462c60f4793a31632ea3c7d18b19251e0e8c58bce8f03462c63a477fa3162c623b1d18b18f91d768c58c528eb3462c6604755a3162ae23a8d18b182d1d3e8c58c668e97462c6574747a316329a3a1d18b19651d068c58a268e7f462c597473da3162e0a39dd18b16c91c968c58b6e8e47462c52f4721a3162dda388d18b18551c3e8c58c4a8e1b462c57946e7a316310236cd18b17411b268c58b4c8d8f462c5f246c1a316311a35fd18b14911ad68c58a9e8d5b462c54c4691a31629fa324d18b155915f68c58ab08a6b536c26ec61d0b6512868c58c1f150246bc5a041618ed2058223fc45508ae3dca23dc2fd0dfe22d445988892442545a202c47b14d61014536447ba31629a4537847b14ca0cfc536447ba31629bc9318a6c880b462c5348a6f25c229942e38a6685a715f423f41fd8aee599c4548867105a18bc27091e9113e1af44fc409982d607f2035c80b10ce218431b823b09421bfc32886d90bbe2664a899351228656e437a89b105a60b5420280990aae11240a3847b00d5112e7ee8be686bb151436d883b1132422429b416582ca047c83c40d781ae0e3c1ca95ed06b9035e00b95ed01ae2eb49028bc30aee4efc1d48a6c81af005c37f83b3128a1fec3fc87ff23ca21843ed88ad07a245cc1d480ab0da641ec8be80d715550d761e8917307f2589c1fd8359155629b4164956e81af1f8c17e865d047a07ac3738a3105464cbc45184dd248e0aa4b5f821d06ba03fc06b853508964aaa245c2390f86122c136460382d653722fdd3eb06d517b616e87d70bd917e68a793b9281a47ea2f5c5030db6168c36088dc87c345fcad383e08bd33df484890928bc7168c36c91708993132453b45d790161f6cb5695870429175645b8633280d17369d78ecf260511fe23f80ba8b7b18bc38b88ab0ebe22a443384e109be34d4b5d859f043e115c2a396a48b730e5c05545a9878e4cda2d3c52f28c206722b4c27721bd1586b6b8cc082cf059cacd453f817a5c62274c65709d114ce6ec8dec803f18bc00f452d83064f0228ac5f1235617e4232451382a20222288c2770456528486f8f4f111d13f6234868709f9142e09e950b28fd013e0278f7089f31af435f860a89db395445b923c89c7210495244c9818a29aa259c753050112ae08d8052894f054404f42db81ae0b6c9309486894b18d48a644958c5e11e432a8e5109c2137cb4684d3099a166c2cf821f01ae112c2884481914e22d497b44678ce618f2160c24d058254dc1614463abde377a223c93d1bd20f12222d0d51d0e0c44850443dae3e5c9c629442982a20bd4210c11b00f500fe01f8f96880f02541fb4403a6420e6219ac3350d9910063a68016817749bc2128645242e130c23493c680a3014405d43e1a8920cda1c0c093028a5cda0b8c8a7101622ac36d8545208205c219fd41304f90cee31b87cc866f176ca7485d486570e4c00b42ada9b606a4950429981ea3bfa141d0071ded08c63828f10844f1c141c040e7810e039a10ac6d109010846224856883e71c1441841ef8d8e446a0f3c6c30a7d076e385842083971c346a14173973237aa09acb4d17ca265c5794125826a1c3c09283970726298a09aca6f17260e44597412582e62c8208dc42309c6586a082c82f247903f687a90972145028605088c281e7451c65b40efa10e43c437990f881cf108ca7585b681cb391458040d3955a29fc9dc8fd8818f1b5c1db87cb26d901de9ac874c802f034c77180771cd603d409a8f93002e534a03bcf93018e434c0a885230a4242f486b8597219a01dc22889dd21b501de06390d302a201dc7c9852121ae165c86680ef08ce) (ReplayFast.packedGroup 6 0x19cc3a640b1812219cc3a682530162011413586732e220052022c0b101220e3c1cf8d5d070a194c05583ab13fe01140b743ab8f8e596c40f426b8ce602443a6826a870b02440588d5d0c661eec58e8c1d2ac602aa19cd4551d3509ae00b83f90786082e06f80aa81670f941f38014816302cc05886570c6648cc05580df04160ce40e9826b103e0a96369826d940e05fa135c7010cae0b34319839d076e50549c8917f0ff6122c418420b81be1efc3e18923115245f440f40df872e0e4440f40b3816202443dd9233183a0e5405580b31152219c16686570c6619fc484857903a645fc89e40458e0208e432b82cd0c6645f436988a925d209ac3e191e510ce1adc36f81d504da0a9c729867f09160112058cafd016248cc0b740b181222c743de863307421d4c58692e115e1024604880b1015648cc0b782fd092902c604880b101560e441cb80de8163024405880ab070a0754376866b041608e432b82cd054a394c43c922122fa45fc41883ab2be2203a152c6ed0cd6082c05585bb0472195c16686330bba56740f281ff094202cc45487c323ca219c13682a50cfe2004022d4ff008a3782250d17f272e20c41d5880f0b0204ec29a438581560b3431983390f861f14454888322fa137c417420b84a6074ca249329093902c605882cd012218cc05580df016622a443384df24662fc206fd233103d02c611c82cd0c6602ac05887c9105e12d4421880e816308e432b82cd0c66543c36988a904d6219c0e984df100245fc61440918aae024406f838501621284319820b0e0a08e432b82cd1792168c056826b2dfa074c454848b22fe2e7a250c239059a18cc33584a1015a5bf4454886709be2eb2250c3b311c214ea1c2c3850121037e04880df070b0e4405540df8dd602441ba85570472094c31986731206037c105c92f0155037e0bf86eb0d862f245d687050f9a21b45e18833173d02c604883750aae08e4166863304a619cc3e3890307663e8c29d4091894202442508bf081230e7c05583d1070a00440bf85570472195c1668633105e1bfc8be86d3072e22a413580010f86219c01b81d5091621a41368e530cfe024406f80b108aa1dd44098de10b76082c4e990c30ed2151c80944a18aae195c16683d10c66138426f887b10f221dc26592210ace12841cf838502fe02ac8be87c70ada1f244528427099a11e4007880e8943128440f45578aae05bc57e817f0f7a18cc00780ad286e2c322abcad705fe125657e86550f7a0e5431980ad1086304c7628b0d1152155ca0e417f904e05fc5fe8495193224b49998b0501320f1432987cf1772211445488670cea4ee42ee8e5118b5211604c83c5127a24ec41346759916168c0bf8bfd125a125464c8099078a194cb548c5b2c9a11e44224099892a32640bf8bfd104e026433a8bb8813318ec413892d092a32640bf8bfd26662c14334893d2bb2322c32c86df112a320c04c83c10ea6316a496ca9d092a24fc3a6892c927f209c055902b02fe2ff424a8c99104e24f449f83c10c6a0e74a018b05114e1f6c323493f892a32640bf8bfd127e0edc9918b04927f05fc5fe84951932209c17e893d2aae1b7cafd8c8a927b05fc5fe8207104d24ee05696fc892b05fc5fe882713e627bc4218c830aee24ec3a483c50c5e02aca0188a9114222ac416886724161d7c24a8c5a9277209c641857702fe2ff41e88c5b22e611e4645892d0c6e0e5487188a126e124b60bf8bfd104e2a741d4832b865602aa0bfc92d193205fc7c48a9c82ff209c4968c9912665b041e2862f01560e7c37f839722fa0004454922f02fe316c5828941190524b61cf9213177224b4aac8a9c925b209c81580ab0c6e0e5c8de922f160924ae49996c0924708f41db86612725211664192e107811b1e2f888448d27504c728468d8d7a095223fc09507f908465c4847f042244922c5c3c51782162c5d5467ba48a4d5c2a894551e2516362c687308c37187c30e861b27721a4c26244c380e6130a2b7c67b17ce1b1c5f186d70d9e1a34496856f287218dc1d48a708d1b0e3c2b7c3c1125a19ec5f386c712462e142b78be117c61b5c33b88b3244222d440583c90d9e24ac38585450df20d641fc816b07ee1a5c17882f50d1a29c48cf9529267124c61d292210a9d24b633d8be70cbe2f62495c67b17ce1b1c5ee8be30d9e50f41e049278172303a2b7c6c70cf62f9c5f186d70d9e15bc4938bdc8adf2f8c5ec83c10a121c2c36386cf0cf62f9c36b86530c5e248c5c2929b287222dc459838f10c24884b4596670afe15cc3778b33072e5af4538856f013e059c241824b2ed5249e2bb89cc924719ec5f38bd916662f8c63988dd916a202c820854507812116332863b2c3616cca0896748cf70f045f1867b17ba163c2a28fa717c2490c27a8011224519ee36383c117b22f8c13ec5770a064674422883904fa4e1c46e9082894345f4055444b983a112c60c416d8e962dc41c98397181605b455344978cd218ec160444b972a2d043ce862f0ce61b4c33d85730b120ca42c0966717ce302c45488a7089611d4412880b0942125c820811708265ca233dc67b17e912861af82fb09421e7436987db10160c74b5681d30bba4f9233dc92717ce1e742bd86dd0cf6177449188a9124e2f9c453880b20821504412835f05f62744209944f0a5e045c25049278dba)) (q (ReplayFast.packedGroup 6 0xc4c9dc942b0cf6064471f409380420b241c783c50eb21b3c1d4839f156630642bc81d30eb21b3c60988a7101631dc64a91690b8e1774a7e8c4c8087024c02140d78c6e23c2021c3c50752010c1cf838f010200841e286cf0b22035c52d8b6125ca18dc50340d7878a035c55486cf0dae03bc45388a110164564639867718b22fbc3309169018a416457d40ef98264c9cb95857325be2a2a06bc3c50d9e1b5c32c943905a64cd2021c3a9004202041f280430f1e15f41cf87510fea3b9436888f50b221e0494d88b7116a20b440591690bba4ee43a1887f03ce20cc3874093871e0ea41cf80ef0ca6024c317950d01ad024e164809301fa05d441d86910e46177c4cb80d30d7d05d632980930cee22dc43382c90c66137c4178653012619dc45b8867059218cc26f88410592194c0498677116e219c31984df109a0b2432980930cee22dc43380fd0bbe18cc26f899712261edc9dc87b881df0b241c785dd01de03f607e963d116e22d4433880b134a18cc35a8d390e4503f641d856d02fd03be329862f296e035e15280aa81431394270871081271aec37186e1119a206445788de811713941e040438f060e3c1d4839f0afa47f43a840418c5e18cc1d4875480430fcc1f2917301020fbc164838f0752163c01084bd258224ac8d4804102fe3ffc02180a10246022c40f87c905461ef2045c637011605bc2bf8c0718422fc2045d14501ae2c345898cf515f9010e5c887c701ae2b5a020c3f3004224ac040858f118e4e2436a86c325820fbc25e83a907ca45cc1c78041080a010c43a873f0fae21cc4618863010e2212021c8c70d9e18dc60988a71016010c0458bb3174e171cb518b9a8117304c453808b170e2e9459282fd2e41022e2bb86370f9a4efc569404397522ed43e68bbe80830fcc010892b07ca45cc1f784bd258246a49c486d50102163c1d482c9071e022c0508ce1035a01041af836301de1b3c049857f16d2010c5634093812605bc5628ac107ae1ea451f409383d60a8c7278f211bba024c48e40ef871e205c39082a310ad01068b991a9014206b46708deb1f0a403c794908700820a84b99408b83460282010c39f0041021e36885ea80430fcc077808707520f948b983ef02ea0a448d282e505ce0084042844301fa022c230814081170c848b98f13213e083c0c5819103260c8c0d98e9f051204c40459733005608146ee40fd8ba21504008845d2c860f1407e8db903d237ac1df8a9517de1e0401d8b5683d30d841af8363126a476207ecf8525ae0d7c5ab402187e60f948b983a9010e03bc0ba82910102163c1f7945508fe32d421f81331b060834008870702a206cc0508de50316512407e81e90042165c47b83251c4908362e88f13213e062c0c881931d3e36ac0459733006650ac1108e1282eb0c841f985d107de0f949ab9245235219ec0ba855128aa10fc0c581910326084484f8e9f041e0a246d58323011600cca158221207503be1f980870ba202042c783a907ca45cc1f782c9071e03bc13d886b025a068c92281750aa2515421f82110cf6427c74f81910326022c61c88e30b5608343b48ed881df10141ed852701de218c27587d7110a23ac43940ef8c661b3c6098999115257a45d440878102163c1f983a907ca45cc39483ef071e06b402a827b010e0a448d280a106761014a2a847f196a0f6c09980ef0022149e3c18bb70c6e162a19dc055071e0284202852700222eac3c18bb706762f02293c42302831b0c293900281df4acc07783bd100e1e84084814112090f6e1e28633012109feac89594812305fc3e38bc30f9a2eb2043c3f307de02040d6827b0752015407483e522e64c0c9ab9245292a0bdc13f94551b7e08342a884b704220284202808701220f12043c9050f8a4aca040c3e50102021c17495be810f021c1f28081036e06ec1f9818b1c56385a043c3e5010206dc1f983da81030fcc040808707b7062c75243399f0a3ef468f8fc8810f021c0c58e16810f0534a63408187e60f940dc8081029a3a6c31e82e90d1e1a6469e953c81030f940dc877707e602042a8833881030f940dc83f307de021c22180810562429c7e3903907b6050c0248213032636d43e2c03328551dde07482e9260a033c01380a707e61ddc74d8d3d111d1dde03d940d01cd0f6e75283db1c2d0a5614a880f0aea20c23b4c6ed1b511d4e35a8a750726295236fc8190d6a0e4439d467f8afe1c841c886488ceb15fc5f78c0522be2fea2f7c7930f961ed4ab7879c8ba71bbc2e945d5904242a22dcc3951d8915b632985d51719155e317910113a1153e2c480ba8a8f212c456854e8a77047c01844b1832a12c40cc45198b621464366453581c606f43d1924f011a14d4064414183263c4a045cfb71c7e35d46e98fbd02824e7c045878509b638da06cc03d01b23edc71f8d751ba6541c3c2878b0efa1ddca6b853589b653fa06cc03d1c2a0364a6a8c3889432394062812481bf037c0f641d58da20d940ea87dc82ab04840aa449584ce3d6a245c4510bdd0ebe0b893648757245c9424385935a22cc1c9938123d645ea0fec6bd0d720eba058c045107619cc0588a8d03fa41242c0884309ea2a5c3a6971a83fb01140fe8a468163011441d80ad148e4b84058904883fb20ec05680b183fa2a5a022c04501620b343de83850b72005a1c2c09104d7) (q (ReplayFast.packedGroup 6 0x42341f8911e8017001c00480050096040c00594512225002e0048149005e006414880590052020402d80052e7e094ca248057037a1e8c40880070196002c02e828f02ba3fcc881825d082a36b42448204800f00240028ce1001206ac0038e6f033e389c2a08081005e006401482bb056e0a4402c805b2e7e01941298377289239a46a98205032607ba003c029000e015c02c94d282bb475c0fb8458810300bc00481ab00320ac400280290196067c02b804b20b63c8c147906b01020fdc0ae819112f505762198e568103052c70f845b009d00a6004802f27c20024002804b1f520a3c7dc802f00320ac47b8829100ae017402d8f810052021404191b5239216ec7e286f30bda00147c080290106012c7d4802f010a46d400c82b719de10e420591c723920ac433983d51af500a6004800500963ea41478fb9005e00641588f7101960a4402b805b01023fbc7e286f3291a3e8401480fd8ce63a8a014c05700b600a2040cf71052203f40fb822923ae020207ecf711bb61164040cfc51af63e84379802985ba1f44409848a800b0064065802f05620a44004805700b2012c190833d025a07d410080051f523dc47c0864b1bb6552c7dc8fc51af60202002c009005e0064158833d07ba08040fa812d01960a44002864b1bb6552c190805700b2016c0de87a70fa600a4821906b03d241ca014c17500ae016c13582dc800b0014004802f00320ac40fd812f019a0aec15b8291009634ac82d820509524ed41824005805e0064158829100b2016c02580051b46416cb9f825304ba51247f540058012067c0d5801901960c84017833d025a07d4158802904020a44a46864b1bb6552c07e8f27000a363a07ec32100ae016c07e80051e8207a479e40fd80ae01646d68da71b66361c33c80818de64972002c00500ae0164024804b02121e843d1879b100e493c70683bd0e5602bc2e18639091e271c64488be8053002402b805b00964384842864b1bb601d487786f321ed00660048019033e06ac9818029005e3f5c4809411000a015c02c81bd0f46493c0408d631e5e3c6405780fd04ba093ca0b8f228103015c02c81bd0f46493c3d0879b000e00140ae837501fa36747f18495247242c4040904c803300a49818009033e00bc02c804b00325254111948b1e66368c7f5905b0212058c91c4019801204b4017833d064200a498181ab033e015c02c805b009607e40f390e11e5e3674842948d081a042403a90dd21ee1e8c379924f21de26d400c90e883cf00bc0fc8009069a0cf41a2832100524c0c0d5819f0016016402e804b03fe34ac7998da300ca04248fb87a3075220446d481e70a3a105c87d41ff801206ac01781ff041a03ac004833d07fa2404ada874c841b0024017833d035607fc1fe890103f204b4029845b0c4209e431d874c83ff06ac480812d067a03a47a4845b01020fe431097710d2e1d32014d3030012067c017805700963ea478a8d7103fe089407492012432033c3258fc51f0200a40138fb9282e0c84096954708b253b43f58fa11f66493c24894e083ff0024017804b1f5206ac7cb93031ae2067c7b881ff2e3a50444808f5101fa097463588cb11f20ee420241ff80123dc4017804b1f5206ac7cb93031ae233b402b805900ba016c19e83f71f025234a4a838f07523e840fc890103fe0e7c106889f02de2434483892511964a6c370865f04ca22dca1c950d2c9a1b4c3f7420d9ee2083447c825d03c63d42106cf71053a0edc40a88d504ca54344c2402f80923d7c02b8059037a1e8c9278049005e4c0c6be804b204a0014a46902129c640b4700951e805f012c0249025291a00240d5901d1ebe067c78f806506ee40540409001005e050414786ef08b900be02482910012067c78f81ab203a3d7c0328377202a015c02c81bd0f4e1f4c106900b07521e8c3c3804b204a016cb9f82dd041e53a401782110ce23f2a108c25d293e35f40c68e4c841f40dc33c902d2cfe552a106c04907e240e2102c05900b64ebc129973e83d31bcc03a41e79e66423473d91311fd505d6355844680cb015c02c806523a103f647e80fd12a20edc4b440fd91fa0ee41d9898e81df0f0c0b4839f07120944abe830b0612556403c40e599ee033a049c85310c605fc3c7809302d203bc07287b081df21648cc86b481cb03943cf918d077222dc0b495592afa0e7c1e186b50d8a0e24319862518690396049816907b20e7c1c3409390a61e3c32b886302fe206411e80c507661e7c39d884311fe1b444028849259a0f4423c87b122e61bac33585b509c21fe441584cd09a64a7c43e84270182055c1c785db2bce50449f08ce101c9010e1d4857c8083301c1d08bf080430f940408021008216440b5870b0c760bd417482f125c21604a6e86232a7a467c0d9819702921082020c02105920e3c0218093008203bc3dd83a9073e1d543ce873d04760bf40ea87630da2228c45e838f09c2137c43d88791102202c3e0875f2af61e7c36d854522d21be42d085e512ed03be1d480210086024c02080fd01de0e3c36796fd1152219c01080410592137c62f40fd80420b2463d839f09be30748d080aa81df0e3c010804301261b3cb7e88a7101622a443387c30db60b244cc804107e6137c2a2916913be2a6c4ed8c71073e1be42ee85e50bce2fd45ae836706be08ec2bc8bb12af6) (ReplayFast.packedGroup 6 0xf2403283ed07d20f941e880590072030c031806700b635d4076844319e233840808d61044a0abc10182ab041205747a490df004e19947db815104fe38ea080c3ed07ca00e400b83c30249016e7aa8219002e0c3c13381370fd60da41b6832100b603e61ba84a081870f2402c83e507da005c032803907a20fa4061805b06ea03e2061c0c300b20f941f6801700ca3d5418783d10e7a0f0c068c8fb102d030e03283ed1eaa0f9400b825700b20c3c01c83d107620b241ca80d107860f34472812502de463445b91e5054e030c47440d187ca0fb400b839500ca3d541338d7500b20c3c10c803700720f0c49480d11f86040443796bd02d6338478b901f02c104061f283ed002e1c4c1e8803911ca049437180651eaa09a41d8838a81a306240c78f17145a38fa032c10100b20f941f6801700ca0c3c06883c90432050c01c83d1037a1e943f6836906da005c1d883c311ca1284527881704d21b3c618886f0b025af2080c0d100b2019410c83e507da005c1878037028600e408091d91182233c1ca83c312510406221805907ca0fb400b8065061e03441e48219028600e40de87a50fda0da41b681390dba01641f283ed002e0c3c1e883b105920f0c47284a1149e2cec13481008273048403d40d1828e0acc0d280d1079206ac0d881390406009c65f4139828e06ac0d280db00b201941f283ed002e0c3c0af8d5f1afe04e46b2415faec6051e06a83c900b20f941f6801700ca0c3c01c83e90d4236e466883cd02ba37740a38dc502e63f849d98dbd0f32060421d8dc682bb528411282ab111e437a0a3c3ed035e384209cc81b27661e6205fc4b1033202fc92293c8826f1eac927830f04ce46ec057406587920fb409c83c307da01947e6803900b20f9400b8eb7064e0492032c3c307ca0abc0f2806500720fb400b83d107620b2447281250dc6082c250816f0cc24db411c916c80cb0fb401c83e5002e0f440328375079203e6250808183da02aa032c03900b20f941f680811f9a0f2420283271d6e005c0d081ab00c902061e483e907ca0abc0f283ed00b2050c01c801707a20ec4202820301f2392c09b93f1034a05740404137ae7a293a07cc311080628fc53080f501f246343718332820317942494081802e375c187839910061eb409b9375037e59dc6ee405b802e3d54187839910061eb409b9375037e59dc7b1403984a601641f283ed002e04040a1803900b60c3c10c8081037a1e8c3d581dc810300e408083ed01b6020408ec1b11b69020617093030071016e0d88ff68073051c02c810102860bbc175825307ca0fb400b811d00720c840408dd700b6057606a8181037a058c0ba40818ba2050c01b830f04320da43f487eb0fe204843c887ab00a604dc22180130ece035467d8dc4807304741f685d1028e0164080814304a60f9400b83e9007216bc0ae8037061e02040b980d523b2110c090808882bb3adc7e6832700b606a47fb403985c204740a3810104a601641f283ed002e080c0df815f0f421e8c3be924f0f5604dc6eb80d502ea00e40c0805a826f0c3c10c81d68073047402c810105de0bac12983e507da005c1e881810242063c0ae803906b60d8405540399b72014c22185d102865dcc8ec8dd71e363fc401c94ad026e3fa20afc05902860bac1e883e507da06f46b58db9031e0576490809e823b051c02c810102860bc4170825307ca0fb400b83e902be04743d181bd1ad61a546dc411d8642005c3c387ab023a38847258327061e08640eb8e4f037e080a0a3c05902020f941f681ab035e05747fb8147038240e20aec1af035652ac0df8ff7028f050c1298017061e08640eb87ab0f4606f406a8e1080cb33840324139835e3fda080c25300b20f941f6801707d233c47aa830f043204e40c8832106860d1c1a58f6302ba5dac9ba8fbd0f56051c080419180b20f941f6825307d2068478b81931ec625540c84193acee06fc9fa819199c238fa09cc05907da3d5410c83e5002e0c3c01b82f105de0b84175825307a20fa41d882c91d56011c09c81910642358419382ab2cee06fc43281d70f561eb43d787eb10061e2c1b6839b073247fc0628e3f16fa2b345a781210cae18bc029825f088615943b2888309d1064602c83ed1d5604e47aa821907ca005c187825306d21fa43f587910f56075c0098cfa82eb375cba18d7882bf050c0af830f04320da43f487eb0f221eac0eb801327de33ec710415f9d6e375c72580d50a1505767aa8f631c7e0b648b29374826f11647f6408186d21fa43f587910f56075c9ba801319f63b02032cf1b1bae106c725405b9eaa3adc6eb8e8b1e3501661f483ed1f0a01646c88065034a06846f58d4d1dae03540de87a30f0e016a032c3ed07d2019476b81af214d01961f483ed1e523e141e8813700ca06c46f580d50ff901961f683e902460164b398d9080b70604a838e6280b30fb41f48f8507a2429c0d881af035237ac6a68ed71e52023408480fb0f421e6c0af85530b21015e1158568809718a4312861f095e09ca017c4a3239d00a61fc802107f9006627085bf21fe2232005c5892bb5001e0a181471f7100160038081005e00240d58019000a00a4148819f00ae016402d81bd2e7e094ca24800b00960a3c79e8ff31d065abc18a974521a242741f8913a8097012c79990e11cf63fac032974523ee))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c096840880cf17cc07340658fea0f1436880650eb2015c3c183c70f1e1d34014835911b622448ac8c730f01019602b878324661d4417e87050f1e1bb4b618781078a1d1c36885eb0e86453c9dc8063884e17749c3889b22d1015e02b805d82d255641e1839f049e0e2449c817680af0c8402b85610789016e2ee888d0f01015e3a887050642246c3c786e911621d043c083d100ae24042c783c5168a1d1c28184790fea1b441af904106ba224c448882d074a20d43b78301288248b42d2860900b6056c0ac8a0f2c4239d202dcceb2a92339202cc70f0386164a02bc8430f1e2d143a187810e8e2464281941304c5012639b874c808f4aa40724039837200e40ca9303036e06540cc800b144a4f844d34039837206dc67091b7033614842b98901288e0f74a4a814902062844327875b00721c2442185890a4a146c27a93a91c3a00fc1fb82c900921a7c023404989ea4f5c79b910d06ee5d2a023c4f5008e396433a839306ee44a479b40479232011c42483c110a61ec440c88050c6208f425a404789ea151479e9137224500e649992be806f203442f886f132e1c92019c8d3229100be36b86e10131004e01080128057034439e4013802610a4009802b005e147cb0d402f802600ac17882f524de39ca015c2f305ea000c48f869d07f1004e17882f305ea000c0098589005e1c243a486671f4e00ac1fc806d02fa370c0ca81a709ee0362017c0ef005e01ec00985810b1200dc17a84f7006500de1b881548067164417882e90006387401f800d11ca128409283b902dd00be04282f50235004e0018013024201ec04f802b8e92199c23183f880274f04a82809e801b082c04040038792000c017800d04ee06841f28ce103290036001802f0026053400681308027000c0d783ed03420f34017822b07ca3a6c07882f7002605242554013832a12c46d8400d805620fa001c049005e00e413b82f105c2094c1f68059203e08ac1f2801707a20fa402b86a1000633c401b8d751ba600cc04680af0eea1e243ca91ff025638fc0068fc900264b2c2e294e9081659ea009c46b0a250036023822128423f947db89211f79000e023827704a6005c73a87a10f461e443d9878723fe00346658d5500b6494c67d8003002601746bf81c528220d041a48063044236dc40e86cd0a2e44b2031cccb23b201d42a4976b1b5d017610981f123b216ec2168443087e369202dc321064e50446bf400d8f46493c3d08791015e00340468cfb064250440b94057805e00e413b83ed00ae016c06d811c80b70fb4017803904ee015c8328061034a012413882ef05c2016480f822b07ca005c1f48cf1006e3c5c7db829901f638fca6c80cf1242029c27e92b280af0694024802f007209dc170825300b20fb41f48057006e35d478b80fb28e2492467d405780ae359424f93df2dce35fa02bce750f46493c3d08791015e51cc0068cfb07920c9ca088f20809300bc01c827704a60fb402c901f1d56357c06d81bd0f46493c0579473011a3a540d28dc4807301641f6805700b63b0410980491d5600e46af80db00660f3480f81bd28561e8c927805d1b8a023406494ff09b2122477e80f12a3a3c34228955f1dd901760d88f0a80b751240174057805e512402c805b042608840308057079a00e401783ed207635fca8e903100ba377473a808d0f46493ca7185ad204501761f6805900b6084c1e68221207633f4017822b01d20bdca9d86892a79016e02b83cd00720fb402c802f04560f9400b805b26ae491417b8d8101e2012c80f8321064e50446bf90310a6a377202dc057008e0f3401c83ed00b2407c017822b07ca005c17a805b06420c9ca088d7f0066036c73a942b0f46110c3c3805323fe393c0a8903308a6115c818951d2075016e1f283ed0096005a02bc3ed005e0f9400b83e9006e012e1e183c9024900f6046973680730f3401c802f00b20f941f6801707d2015c981804b064250440b9803d24d2144201ec0d5007a0c9c8188e750f461e1c8ff8e4f08521664819403d9dfa00f42cb84291e0e38840c483112d5e3a52025c02f00ae4c0c1f6803900b20f9400b804b19ba144435182231d82084c77e803d0b2e10a47838e2103120c440c393ee809700bc02b803900b20fb4025809d0302016ca8e81132c35016e80f86a3044636e4023850b1cea36f47278e810f421e9c10994fb2a2a39dc8eb8d768097015c02585111b724f7c02d850b085238a202dcdb927be3a7a025ccd11d16338a01cc3ed00b2407c01783e91d5600dc1e680572606016c6e9804b03023c5c07d805919f61e5c01783ed07d200e4a6c92b30b5a54747d28ccf1f6d012e017805700b20f941f6804b002d016e1f6802f00b20f9400b80570852012e71f80f51dfe00e611082131f923d8c2f88222806f0c848ea8d60805f01641f283ed002e0f441f4803900ca33c47aa830f0432030c031806700b635d40808e3f079200bc04a8eab01ea4fbc6b08225055e080c155820902ba437c01386651f6e09fc2268fa4805f01941f683e907ca0f4402c80390186018c033805b1aea03b402e80171eaa0c3c01b8cf11f7a0ce4229844f08923edc7d28fad2942547402586870cda00ba04ac05907ca0fb403283e902020f4401c80c300c6019c02d8d7501da110c678814d0342025402980bf04663edc22a8fc88203) (ReplayFast.packedGroup 6 0x1774163828d01223a44a5b886310e6121c36c42c7a9e6049416b84e50d060c34a4d42bb99ee377c7cf849b2a36387c1fd8dc100ee1c2439b87390d9a5a5415f42b99e3a06ca15bc0ad0e2d029e053951e8567143418341df879a101a02dc589017a193402d917f084a047c0ef84c2816302c4153401f8ca2177c00f42b18d9e1b4440b42af934e2afa022c04510750aae2028691018a20ea058c0b112160b3420280c50d210a9e3aa82cd0f690a96009841885474b0c2af42a1914e040c2eb429d8826513a12dc25b2c950a660e981aa851f4de4a24824e81df3a3cba040c38ce6030a044c673011101263398048808703bc02140938ce6024a017c02f0085004e00980428513125c021427f8d8e010a13ec673089509ee30d804284f3249c021427786f2010a139c587008509c62e6804284d319cc2d342678a2a010a132c6730801026604c804284c71614021425f8ce65bb212bca85008501e603c804284a3143c021424fa446010a11fd61b0085025604a8042845340a40214225a20a010a111c6a900850866339911884274d640214211a102010a107d50900850836afd804284173e0c021420992be010a102ce070085080e3398f8a83ff3c1402141f98ce625fa0fbd237008507ce76a804283e3303c02141ef8fce010a0f6c47d008507a6339875683cf3bac02141e39d96010a0eecebb0085075e3398d0a8397465c02141c589de010a0e1c67309310706aff8042837f19cc46c40558ce601520d7d593008506aea8080428327585c0214191aa46010a0c6cc11008506269c48042830f4814021417dab6a010a0bbc583008505d6176804282e748940214171ad26010a0b4d6270085058e960804282c308fc021415fac5a010a0aed5d90085056e8c8804282b346e402141558ce651820a8c871008505369398042829319cc2fe41478be2010a09ec5f7008504e62fa8042826f1a6c02141318d16010a095c685008504a63348042823b199c021411b8c82010a089c63f0085040e31d8042820319cc17b40fb8ce613fa07ac2e3008503c6279804281db1d2402140e989e2010a073c6a70085036e352804281b31aac02140d192560222064c2d110a5030e6228169073e0fe41e9967d2e260fea05fc7bd10be214c243870c81771b4c23d40b78d6e13e204ec57b09490076318801c8133021408d409580264042040c35f083d01d609e94d280b31c1441e405782e21c5a021c07500ae010c2bb83c50d9e026404e808113d627a462c8b6105fa0e4c9b288a911422094905805902b2025431a92dd21523a9cb44854d2856036ca6983651c790206021807524c60204057c57707260eba04ec07500862fec13e8bee8133015c044c93307a21c2491981692ab24d8c917957d073e0e24365825101ca579c0e58f6d1acd015e0448c950132015c626409980ea010c8ed86d316f9022603a80430aee0224b7a80992336316204cc075008615dc04496f5012b015c1e0408980861b4c04086af00ea010c36991a325ca19da03ac08925c2026402183c5013a025403a85c7015d01d61e2812900e902be1e2807518ee03145f7409d9086022204cc00f011102561e2807517f6031464a408d875201c203ac07501130f14640804318c6171c02b8c3c8103015c5a44075808601d4595800f25c2210c3698b8f17562e742598bd080eb0f14021884300ea32549708c5906060f0203ac0430d9e0f24421874d00520d6497088db0086224c9108075250a313203ac89122b2224c910804325364a14613407187fe000c1fc40598aba156c23c8c5880af015c02c858900b745fc0ef80b727f90166937917f00ae109402c8589097614ba02cc05700b2188c2a74059884a01641f0405780ae4b848bf926f045e109424495a71a9e5124a74805b0bfa16ec03985910e9a34f488f9109086a01d43778ce10ef201c203aca390d9a146c05d40738dd6019633583e080b745fc937822f03c61094021846b08d2162425c8181031a4fc402d8f6080af047c8bf81df00ad016e53d8393072a296a02cc5890571015e039854e80871e3c02c87590dc2016c0f280650efe015c3c180750e8e584c3a8889d05921fd42a1804307921d5a03ac78f168a1e3c02c875900ca1dfc33086e10fea0f14b5986d1116a22cc40583a50dea4a942ee926f0e1d018e1e4841880b3015c3c192330ea2018c3a3878108f201943bf86630f1e140c38183c50db62d14376805b0fea23cc36885eb0e8619ac0fc835d00b220b403d80812ac217748b4889311220e9441a9441245a022403a8cea8113283c9ef4081881a49ba03dc6d10a061c0c36d888703e620dc2ee92ef270d01d62c482c525b2014c09096b527f9018e02b87830796016c0f2878f0f02163c48087430b1a4a8c387405b80ae1e0c02d875907961e3c5a283c50fea01943bf80630e8e01d43c040638da21e3c02b87830dda1c0c03d82f900c61e0203dc5030db60d5c1a8812306b214e444d88da80c7015c3c1878f0da217ac3a1866b2b3a018caaa4075a546163c0b584f5038600e40108ef080b701ec3c786e10e5201943bf80570f061fd404087512c2a265c45b838f058e218403a842300b6513a040c05724661e0a03dc78f0dc21ca4032877f00ae1e0c3a187f524661d444cb838f058e01d42f98f5d0bb101d61e4807506e202243ab40758792)) (q (ReplayFast.packedGroup 6 0x1ec424387f681a30a44318887910ee0e944118567091a0a2c213914f01a21ec440290e304b50346952887f0fed02d6043858f00b1021e1ef914b07ba193c043884300b1021e4808087103215fc421896d1019021e23889010c621c1404388530f6208f4ad48877208a05fa043c9011a5e43a401e885d108625b442f403d8e0a11c4318823d09a2185c8f0828a8047210c011880500861394439880d002218c4a79804d0e9e00f442f866f10e608b42a288c9224e448c3fb87250e6e081c44c9040807b0ecc1e8817b0459008e04380230522024a011c08710c6231c11688d10e7623fc11680430aea1394428884f0c6253cc42484fb0a9a008c412882d04aa592c145803d19d1008e2a6854b008615d42728631108e215444c80230b3e5ab41c085e7051650ac2ea40878086018e243822c809b11c423a874e8087010c026875d01a215bc3828063030e03b40b186e70db220c417f83c107a245cc38886c9010e1b02031c04d00861d7403188430dcd018e02680430eba018c37680d10ade0f04008804310621514026875d0e220284a798b73224e448c69686c10e721b2403dc2fd00f5018e02680430eba03442b787050db20284a79883110861b9c36483c106be1b442a2850311b6004469694311121010e0218063023a004c07681631aa259f46ef808f89ee08a2031c0431086010c04e806300860274a7980110c5e0f0405680d10ade266c4cf91b1168e308c2a283930b7a1954967829f016a431c2b98c3b173617741d480211b124ee46dd406380860f0405680d10ade46cc0578b4280870f0402e856f009a2d3c17e80430da618bc03183a9152216e40ab823b2a1e229c3ed88a910ce1f0c1c989b3136e30b42de91b31ca210f404785dd29ba074c26e406380ba15bc0268b4f07260994021c063008615ba031c04d00c60bf45a74063809a2d3c07b8063023601341d48ba318a20e4c2eb87f9114e25141158af50ae610f44d396bd094e524207bc04d18a21b4c1c9801301ee2a441d48135114e08ac2b9843d02ce3d9cb5e8483243e14ea09ac3c9002610641ac813481ef0e4c026823b0da616e460988a710161f6c45487c30c6e31440e883c122d2177414c808f863e09bcb6f80f7011e1dc20d5c34f289206aa0e8c04d18a202bc1e041359016236c1e04063809a2e8c8b3839318a20a84168404d80ba0134031856f015a0edc1e086e103e60d6409a8abf15e20e4c46d88ef1122456411f413587821b840268729026a15bc05681d104d623bc2d48f4683a301341e0813500c60ec42b780ad287a07cc1ac8013025208fc45a88b30fb6202c91088db015630fc1c982fd06320c6ca01870b02d616040ed81d3022e18b416094c9035a0744159841c83e7018c1d8856f0e5200a41358013083201341db813503e60f04056943d047e22dc459922105a2304c3028a87148605740b594dd02522a24541862909a908fe1e0804d026a018c2b780ad287a0edc17191f3247a183c2ff8b431012055c5758c230b0215ac61241f38ade0e4c1578f4680c70f04026856f070a2d0c02681f30ade197c09a89ff070a596445a880b14a202ac05688db06b2004c03141f3826a1ca4a79826b09c20f2487641358ade013409a8bf9018a02aa09ac1f30ade2c8c02686d3072622bc5678b970cbe04d433b88f1116a18dc3ed8647080904d637083c0809b04d40264213a9e60284876413585da22d440586c905d620c436886d7002648cc1e085450df20d641098135071e3f9a109c2eb10621b5c36486d10a8a0bb445a880b0df20d6437a85dd00260f1c08182a5047e06ac10984232892546c15e42ed906231cc38842eba46615bc36487290ca620c413586d70da20bac1c789970e1a0f1c0148359140a17742ef93b90d810bae36488310da21ca413583c103931b5c2a28b8d116a202c37c835900e101363948831039248bc38686c90db223748c6400780260134027821d000e1f52174cc1d17e229f4371865f112d0b9e431801f176909766d7825d1fe9016642680590e9d039e00980e685cb30045de83b316110b8e017963e82e7044c0b942d98e46298452c8a51015a458216bc80b0abd0b4e963944085a302b438c42c78e7610c439042b58a8a1cea118c4690291016604e88490a8a212428184870e22210402c82310f71081e2708655105a219c978409d845a02244638207056a301c64f8c6502fe00642ee926f187e027443684130476513c55142b5840e08b4317808902fe0ad40bf85030c5e31b45f885a30dca3d940554207845a08c4103817f058e30a405691da858f18bc15ac0ad286d081e118866b0dd608b40448c07040e30fc632862f052a0f3c38e423180b601ca116c22d00b608c4039822c846734d487188768463203c41784e108f21f24116817f282616fa116c80f106220bc11687c912da05fa116c82f1062203c375866b02fe140c3218847238108ae056871a827b04f409c805283e715bc17e930a814f029ca8f80a503e505660ac8f5283bf1c1444482310dba05fa0d8c265002504060ca922700d902460d3800b0a42048428d811f0a4a16042c481b119ee02440808f9f06e608b42db404783621cdc02386cc820306c41fb8013020208cc11585b6812306b40d882bb00520fdc0ef82c90026015415a826b29e60734384873724fe1b3419b844108da) (q (ReplayFast.packedGroup 6 0x1094a794027804e4c4c36183dd07a22404000801100920224421814100aa02742098a8f19c24dcc9e08043004615cc8ae80ad1152155c412886700d1009e1e88901006a009c03f81bf0dda00041d494cb07e20f446d4875b0b65009e1e88901000200d43ad83a90112033c0138f9b0ec255dc021802329e6104c2bd804907a22404041915d1152219c0568011008e155c272803f009e40b4822829715f1020e421809c806b4c0c1e889010002004402480891086027401a814108261094021802322ba02b4454882510ce01545478ce1032e15cc2ab806989ca4114a8c8c6080ab062c296403587a2240498180010022022438487450c3200d493794f300aa06dc0c5872680ab16cc0cf8ce1021a065ca618518806b06fc01a810f2bf1011e010800080730b3411d83d706f500d60428083029100b642b82cd0e450006024801707a2011c39c8039005a0124044858f118e027402a846729e616241348117023e025c00080910b2a42b46f8806901aa39d40de8edf0286068c83e819b1a8a0fd41bf945b02aa097c2998735006a235c85f4091812237ca000c08900b219542c4809d118e00b402480011f1a3e3c2a282b5100a206436882fd08f2061c35a86330ef608ec2aa85e300e61ec204bc4d7118e18bc16880ad1152229c43387db1016025c7c694a70a8a2d7c62a8bf71ca21bcc7a64097812e37c42ca8df2812f035404885950aee42b403481bd0286267446d86bb06362d7a034d4f3091200043d087a30efa493c40880ef1b2a055412f90b700d242fa048c0d529e6122400090cf215e15340de87a10f461df4927881101de365c0aa825f217201a48604055808e163c04e8089118e00e4016804900023d842b985890086008c088863109ca0eb438f88a9114215646f7814504aa482c79c8c4318a9011e01680491e1e38742c494f2807300e40168049034e387401c81a7033e05ac04e8901014600b402484d729e6547c07580fd1a1e4c8c1ee8ffd05ce377c02a40398072163c02480470122066c0ca85890a4a010ca798c9c812301240238f2b005a42b47c3809d012216242ca90ae81234c0c0248f870112010c01194f3275e457404b86cf2156269c45380e30d060d643ed843324cd011e01c8739005a0124384804703360664981811f01223d8202ac3f700aa0a32048c09b29e603f49da8249081d011e2b98039035a027401680490002022439485890086008c8ae86cf1152229c450882510ce1f8c40580471c2a06540059303144a269c148809703ca0d640488791100e0ef436e82ff03be0cc437c80ff0a62049a048c7a10f0a024474e95071c61024666a81bc808f1624a7980430ae606b4024818f0a4a35a466a8047100e1e8473a84e51db9011e39b851b0e121b3417c858929e6063c02180490a4a35a48c08631035a000404487290122011c19083bd0776583c11393df08e611dc76e8d59207a3b6a048c121023e146c2c48291077a0c8415d89a7012100b60168017009301242c0804907a25732024c729011205ec01e805b0091061e394808900b600f20bdc049015a0274044817b00b619543178043022215ec1d588a90bba209414e927c82f7016c021816707262d442438b5282cf2fa42438bea826b016c0214065847608f435f405786aa23a2024c089022a00342a28089001a022408a813507a24a8c437805700b213845b9867f22e62404024806480af18bc36791b30aee015c4744115822a1b7a09ac0890046045408ec11111561d7c0218089004615ec272969a822b1d4c1cb8395166d044604480432636008a07bc16f05be1a42068c5911b9102fe585839d0afd02d60ab930c81671394346919c814318bc5c6950d02fd021e04c846480a30dc41d483c7048205c413c80991c3d0136021876309b61e7c026854100c605ac01e82c529ba216c028879323f21774009820480a3004c0be404d8f3e01342a287ba809b010c3b184db0f3e1e7401e806302d614242c094dd0e7a1874311848305fa0134a768529022e047c21580512e021eec3c986d123f221fc2ee882b0b664f9c3ed81d311ca0c7a028c16b0b02142429481170f3a1cf417e956b0f961eec368904106be224c48a87d9071e0c6a026c73d02d655ac2c09127009a1f2c3dd835f0bd20fc448a404d82d63cd4ab5858106420f2400990e7122a3ebc6c48fdf07520fc477a8dd5035a1dcc028403d8086008c272803d0f3e53cc3dd826b228100f602184e5004600f413581d7058a021c132804d04d61eec08a83ef075244cc00a85df054e4ee43c9408791ca023408a867d08c9018e021874b087a138a026c08d005202cc1e382a6807b008c3cf87cb008613943ce87050c6200f40b5804d0f7609aca6e85450e7a131ca79846f208234ccad6404d80461e7411e823b0f6a1d54135938c807b010c011874b090e1eea011c04300460284a7980870b1e00f406880be807b010c01180a129e6021c2c78063016a19541ef8011009a201411685451a5a00f4873404d8086008c05094f3010e163c031823d0c62013405a86ed045a03dc088866b040e2152031c81900c62032088c575090e213c428811081ef03440218023014253cc05a80870b1e0134318822d017e03dc2d188c9208a3f0440c40d18086008c05094f3016a021c2c7804d0c62025c0688d350bba4ee411685df01ef) (ReplayFast.packedGroup 6 0xb40e6804309ca01a42ee85df023a00f401081b10392045202fc255079200a4061802d039a010c27280690bba177c044811d007a1b5c01c818b0d7e017c42e418b8086139412a803d076e265c876838f03f20fea02fc6ef0086139401e865300be062c385816b0a120cd4576418b808600f4329803911da217cb1e8475016e5aa445b4089807a194c01c8089102d047601e865300721b44158808980561c8c39093b900be215a034c02d008600f4a0c894d10ed00b612a803d007249bc2ee8069116a202c016838f00e20d6490186fb0da20ad2016c069116a45fc7cd81c724de08bca2484250c8a162412a80c3007a00e412d8021002a0224015802d07924a6415f82312b190226405926f0bba19143688e4122d20d641fe83c90bae218a034d63d007b00e407f80b30da201a4086835f05f603bc12a88db0186224c01e87d900b645fc0eb960680d300e4919803d0c8a02cc07682fd0e0a03fc36892e124de016c8bf80b90bba033c0eb81d30c6608ec24e80fd01de4a6436d850301c607d47d580d48083044408e892f024d00e602086cf04aa00e403483590316282c2a080888317253444840898112010401c86d70d9e027c2b989cc8113010401c86530c5e0e3ca86406980e200a41c783b10d0100e612a80410d9e02241c783a9004238cc00a88a7101600e41ac88db00d2022c166818880d30104044838f1c66229c40586cf04aa0ea4010803906b256e446d83e31142460400a80c3030e065c0c5808b1e9a4fcc98682d51f3610cc10c4039808238cc4509181114e005406183fd07620f341e48215007201a404d408984aa0224061d22f0786030a044c25b0082075c136825f079207a4044931b0269022631788a910ce02240bd426d84aa01c41ac825b00821b3c1c9805b008615ec93888a71016028646d8186808301040bf80a102c602b48d98166814309549708581008653cc1d140418082194c31780ad01560e4c1364041808248bc1e18255018501060208653015a0034b7e88a122b20282020d5590c5e09bc02192e1008109be056955904a60a045f8406984be505420286d100d1034626d873280030004068404d80020132031c00100c509ae00082e8836300040d8426980020b62132c00105c9097e000827c84b7000413240b1800202c20f4c00103d10956000826a80570004015424b800217ba0b6c00102d903e600080f881e700040794077800201da11fc00122cd08ce0008910845b0004487422980024442113c001121508560008e64841f0004141409f8002027a103c0011ab907d6000876a83e700049ff41df8002328a0edc00126790766000832883af000447241d5800223120e8c00113b5071600089de8387000454041bf800222f20d3c0010de1068e0008b30833700045ea4197800230020cac00118bd062e0008c8e83130004584418780022d9a0c1c001176105ee0008bf482f3000458e4167800231ea0b2c0011839058e0008cac82b7000465c4155800216420a8c001177905260008b948287000460541418002263a09dc0011319049e0008b70823b000458841178002321a088c001178d043e0008c68821b00043e540ff80021eea07ec0010f6903be000879e81db00043ce40e380021e4a06ac0010ec5033e0008754817300043a540b380021cf2051c00116b902760008b4081370004530409980022ada04bc001149502560008a9a81230004553408b80022a82044c2c909be004a041d14f2ace3decb8284370e0d01fe237860280e7004c2c086032d7a188c09081e30aa1011e1e38013020604a402382c3049e032c06681f503f60a4c03785cf00f204b4090824b2bed01ae00083c705c207a4028c3c700a1002e00081b11fce0d6415c831b022e002c0cc40538132014a034c2fb06be1b743ed87e3042a0c6c19781d906590166970804280ab0ea41db82fd054a0d6404380b926da054445a88b303a61f6c8bb831d22f23ed2028c0510549011e12682492c8a011c018404f8e16040c00983c70512013c314824104925374b22813a809f04a428485810e1618ac161824f090607ec018813b02f2047c0d68306809318d431b804300b61012023c06f02c900d61af8034802315ec5ef931a800300040b18010806b1b740f59668803f18d400f402789ae056a011c57b0ab1007e2bd91ac8033051c0e2948d041d0046000801301da06241e88d5107f659f46ef95490282004421284f680230254000c0110b1e027404488c700020ea40248027003200d402180230222022c2bd80ad1152229c450801f2416011c0598c7e806b006401380110b1e027400083a90092022401a862f015a0b4445488a71142219c349804797d2315c54989bb137e2d4417e806a806b006401380110b1e00041d4808900b22014a0987b10d6a206423c86330465006601380110b1e027400083a90092022401a804700b2504c32a84e100321c8432486d10c661802023c62f015a0b44453880b282645a201ac0110b1e047404e40278022163c04e800107520224013807300860eb401140278dd619ac00083a907c200041e8917307e21bac33580110b1e02741d480490112010c01194f3039a0444045857b0e3e22a42ac81c3104a219c321854b0a9a33540b38a93137e2d4411d91d905fa37540ea4011800200441e880270372062c0c1852f0e4e)))) (q (q (ReplayFast.packedGroup 6 0x4c02040458006003c02286cf00260e3c1d4839f00fa070c60988a7101601fc0b783cd07fa0d6446d819680ff000c00780450d9e304c45488250c6e04ec0bd81410026005416582392e46050c0b59155008615ec75392dd215205142a5942a80fb003c022838f075201fc04587ff012a1b3c03e823d01120f3404b407d810a01f2045c8ad0115022600183a9071e004c11b86070c1e185411e8719012e22a409482c3105a0304269928909ae05cc021407d8006004c1fe8359075201fc04d82fd071e00541bd837d01120ea403f809b05fa02541c7800f008a1b3c03e831b0fb61f7c453808b8a8e4c6c02c809080fb000c0098015001e01f401285c71f8e01640aa408980060a6c16d407f80060e3c00780450d9e004c11d8c13114e2284405918100fe02141fe83590141021e2a5854d180502161cf838f07620f240ef837a80ff000c00786cf182622848c088a710161f6c11d86370026005417e8809282a0ec41fe8359235e236c65882170ee601f60128fc72736009475581ad1ba501be1c9839702ca556404c4045806605940b3800f02fe000c0098015015a02ac1c980170752026460988a9114221848c094150762057c0ad820b0e620a5c0bc403582ae05ac04885b9028500860018034801f000c009802107920fec1fe800f010e0114075806f02aa4624752406f800600841e4801307fa0b1404340458006008400983c907fa003c04382c502aa3a6a01ac27b04a10086001803504fe000c0198027122600d401482270cbe00ac009934101e6452445a88b30fc645dc02288bb00420e3c04681752cfa377ca78806d0083000c02d84f7008203642d68190808b009c40f838d10e90086a0a802101f220ea01ac003002604a49c683cd07fa59f46ef8035032608d4147917e806b000c0098129011d00ce0018013073e0f0c1fd400f804e003c01992e100861cec420802b09b6329402287208067000c009806f02d6017401983b107fa00d403e8059000601fc01388d30762005417188b7105a4a2438a80c10536109c0d988d704e604bca2d407f804e1edc1db884c80fb000c0b580131d620ff4129816105720a3c02180c101964ebc13181dd00fa20bc424854504ba005203ec003004e197c944882d116e0b8a01ac00300260ec41fe816b1bbe59f4014816109ee07fc3014033800601740b5801304a6009c01983cd02c20ff402182b901824ebc0178035122611c4068403580060f3400982531d620a3c6cf4033800601740098027006a0f241fe802f06b200cc45a88b3101645dca0a881f0562236c40c40358006057c1138027268203cc0198543116a207c43a87e3006901be0018027002601bc41d86d100ba1a44062840507920ff435a835911b622448ac929b0d5901be001817700864e341d495590236004c00a802702d602340b481751ff20f24042807d1ea6053c0a982271226040474f822304e23bbc26d90a5273a10ca034c5030c1a184496491f280cf009c8fe87c680c74ee43fb404d980e2a8c4e18bc2808314ac0ec852e804f017402680ed00c6010c07180ef0082033c01380e312da0352031c04d01c603bc07f92e124de035405c85dd0a8a30ba013c0b901aa009c059404d800603bc00980ff02fa135c2a2820d00c6003c02640418006019c0818041028e016c2d8842300260ea40be827909ed010600180ef00ce040c020806901ea0ea4b2791ab079a093a034c00301c603f432e8041021a07ac05982fb0dd2019c08181bf01fe5564368835f01da083c00983a904963eec8658705047a0a1c13c821f0bc21f943f0955303a6078402991e50fb2141409982a91a520c72033c041021a189c3128629048a0904123824301fa083c05983a900de019c07180ff034e426c93f85dd006209d4083406780060104120827e80bf1bbc12b404181fe03bc02080b9246603b405982fd0e0a1b4402280e30bd60352022c6ef00060062020d23325c20132013c00308e210c432d85a30b020bf4382823b072218e4871946b0c2e1db43df815723c2132ca6d888d0c46177401384cc807b075c0458197261a061a00dc187032e0624132801a807301040a1402d8af604d2014c05d041d0086461806506f50076097811f0565000e12a80c3007a00e400e881f00061624970880f00b6011441d800d079a18ccb40823b00521f1c1b8882f09da17e43e4400384aa030c01c801d103e00f4016938d00421ef400183b7042500b602184e50c6209540618039003a207c01e86530e02011441d800d2d0208ec3e3802d101e0a5423a825910d21ac405b402d82d61604301817f0ad611bc417941f0f91008602184e50c6209540618039003a207c01e86530e020ea4046938d07f61ef41e4823d1bbe59f43e380fb287e34cc45b88e710d201fc407401d84aa030c01e803900420ea49c6801d079200ac36881c90125007612a802107520fec1648135007a1b5c00e402184aa030c01e8039005a010c27280690bba177c010801500be02c407983cd01a64fcc01480671c8e59f42d980fb0fe64ebca62405f84aa030c01681cd0086139403485dd0bbe022408e803d0dae194c380803900be4ee4069857f04760bf407b87f70aea11d40fe860a81ef0954061857f09ca00f432980390c061ec410187b9253634ccb37405f80420954061803900be03da010c2550186) (ReplayFast.packedGroup 6 0x94c00d8003002641bc8508fbf043a5b12004c003278600441e683c3001e0fac1d885730b12010c00a802f0e5e22cc1d2800917da009422f80c500450026001801107860ec41e693c30ae616240218015005e1cbc459922100ae08b2000c003278600441e683c3001e0fac1f383b10026047c6708035008600042b9852103b20614292818f002a12dc06e8009005e1cbc45c875f0052135c09b859b0b3e086c0de87a729123cc482990bb1b42098484540298006003c00883e70762004c3108e1d0052046c10481cf12c207c40d385c9082212b2000c00f07ce027cba6852300020604b3940358006048400783e70026044c2c4809f0a4615440f381e2805321bc1d38114803700b42ba822c802b009c31a82330072476c00d4011801e00541f89549013e00442c08154802b000c00983f7073e0e3c20c801500524b8430180430c3a18a401a802f0076101431c803d015a01042bd943911e2229c97c8661175a2b445d2880b0a8a084201ec0030026244c43a807f0e5a197c45b8227105a3abc0fb403b873e0e3c01d8085122647f403f8819103e22d436882d68077000c017839f071e02b42bd863517f212044788be905ae2fc201ac0030052180c314846f0c3a4b84021801308320fdc1c7839f002a009c11981df047e15ec94288a70fb6202c01a803b012e05fa01dc003114e202c45480270dfe08cc009855f04d6059c04c8563047656ac0bc815b049e172c12b4035804e066c0a885c7030500a60aa8010802b02ac01586cf002a00a401a80c5165250f4593403581561b3c59b943d167100a600a81df0076068a00ac02b01561b3c97080430af6022c00a81870b8e028a00ac6cf0966031459240118006004c02e801107520fdc04985712a92377c04f80150086021c112803c802b000c02e80110752004c1fb9549013e0d6400a85730b02377c2b8848909ee00fc0148035008900fe00183a9023605c413b82672c9d00d60018029015a081c45388a11016456446d81f304ca00bcb668094802b000c009805d00220ea41fb8093002a15c4aa48ddf007e00d401ec003001e04c402e80110752004c07284f7014a374201ad32309ed0056001801300ba00441d483f72a92027a008c08d0022077c0138233002a055c1c780350aee469c1158f4300790046046801502ae003c1f8838f02d601240568011009a32a426485b918262e2c59c82a317ed0046001802f00210126001802f0e0200ac042822d004a0bf48fe806710c61b4428180690c2500960248874802b02341c7800f036e048cab58ce107e2009400a802703be00ec0d1819b0222054405781488077009c119803b0aee151c498807d0fbe224c18b817f030e025e1af86dd0dee0224820403b804e049c08b80910286058c2a2803a802b000c0178015076a0124056809717d6035c53b40978aee50f4885404983aa00ac11688190102207a00ac003005e012400a822d10c61f1c03f85030a8a4bea024c003005e02b402488f1201a50f45d240258006004c7cb8f2f209a0094737409582de089c1c28bf9015a2b54a1e8ad2811b000c00983f72a92023404980eb013e377c89540938216052c0dd408d813e15cc70e808d011f003401580f9015a022a046c0df022a075c09286d10abe1b6c448880b22b2120494d891281172cd404e93a5149d022600181030bba1bcc83040878006004c0c680bd04120a1425f40858556009a03fc0270cbe31cc33b86e30f8d01f6115805d03ad01c6498882908f215dc65e84db1d4e42a4b448145070204242678e7f0f410146001805080db000c009858903da130202bc57b008b18d415b404180920b42011c873074e218a010c003049a03340fb4017901a0e9c40c4015909a1f5c8fe86ac802315dc8b5400f8006003c00980150082005c01080c5008a0fec0b483fd071e0d6403685dd043e036402b84d7008600442bd863501c2031c01182dd0a9a5482036c6cf1c82281444985ff2859015e00181130026036406d80e901e2193c232950d0c6e1012022c00f0082005c01080c50d9e0ec49af88b51166202c9108d6d2636010c02283c9080901160018013011a06341ac806d035d008600b800f0656003c1c783a9015a0084459922112625cac609804300674b8455140218006005c020800f01560e141db923d05c62bf400b800f008202ac1c283b1071e02b4b0c8bad004231b200bc0030082003c022803317e2005c1c783a9015a29f431b802f11e1005e0018041008a00cc5f88013001e0fec00b83b1240e22cc91080ad001a4a1409a40458066000c0078041008a010c367801300ae01c404683fd071e0ec49af88b3244224c460992e114ed015e001800f0082011402181130d9e004c1ac80570cbe31cc50288b511661774405922101b206bc0a68a0b11b603a4078818d0a82119403e838f07c63f446098f4b1e8901f608a801680af000c0078041008a010c08986cf002601f41fd801707624d7c45a880b1c8217740d7818d00ad01f600186cf071e0ea4539863718265874453816f10160534036c5dd1c81011600186d70d9e004c00a857b0c6a4a14181848125f23da445488a110160ec402e87c322b20fec0b483fd12e225cc33b838f14e60d64307866114165b7404340418006011400b807100260fec01983c903ae59f46ef817529e2000c038817500da)) (q (ReplayFast.packedGroup 6 0x7420c83f7006e0e3cb1b931d10a50076001800d00020d6419e8e4111b617740e087b08037000c00a82fd002200343688001079200bc009801b2c6e150c1c78fe706b2236c02a86b48037032442f40078006000409783c9002600240288006800b000c00a8011001a00bc639923d0cee5854304864f000a002c3dc800300020f2400981cb04024ee40aa82bd0272067c0da400b801a000442e885f10a61bbc2a2807a800b000c000812f0246005400883c9002600141a6833d0832002c001802f0cee17fca0188a7101620e43279615247a0034368800100361514a1e853d1616109c8b485dd0ba5006e00182571605002e00180010792004c20c8009000f008403c400580060054007802f0cee17fca0188a70fb641ec455875f101618247b285010c1e20240ab83930c9e585491e8001025a04bc17e8011001a1b441e480130036007c004805100420af4127800b0062032c0d6862907e2001400e8043275e17042bd80dd00ee0844a06854b000d007e001800d0da2007c2ee9169028e2c0a00fc003001a000491980e70382135c58180bf0a8a3a6200dc0030205005600181030006004400083c900260054162801b03c610bc383801e8037000c1c182c500020f2409481552bf204b402940158006004400083c9001e005400d83a907e2007c09581aa8037000c008800d0da200041e4802f2466004c7f3801b06e248f433b80230afe19840e0816f2c1604f200fc00d0da20004919800f071e0ea41f8834f004622cc00f9221126245f453b4023800600bc0009233247a19dc2bf8661040205ba00fc003001a000491988190a8a203445a883910164e1c8b484270bba039c2e984d7015100560018011001a1b4400083c9005e48cc0098123002a00840b786610cee22d441c801b071e0ea400f8819263a203200dc003116a202c00680012466004c7f3809f06b2162446d80431032468c5fb4015800600040918011001a1b4401792330026006c7f3809f06b215cc2c48043002a0c0c240880b11b62fa200dc003000204bc0918011001e00bc0069233071e0ea41f8801b008600740b786610cee22d441c801f006e4c7440c401f800600bc33086771166003400092332c3a18dc4988a76803b162400083c90012020c445840e8037000c1c78011001a1b4401780012466005431a961d287205bc32c815d0afd005600680012466206495c880c8023000c00083c9005e1c0400692330c064b840b5861d08de12142418043002a00c40048017075200440b796d1003619dc09188b5116620e4910931b0d22206411c86390a8a07f429c401b801e0fc41d4800124660d4c1a786ef03ca51242d985dd020a15fa008c017071e00041e48603090612140b58015006200249708043001a0044b1b801b10a5005e00186030c3a005a00dc00d060618d449b8af68023000c00083c90c06120c242816b002a00c400492e10086188c30e800d0da200bc2a28011003e15ec2ee92f90b36135c0734015803a0002008c003001a151417e86030906188c314861d0e161b4400083c9001e00bc190801311a619dc45a88b31172202c8bb875f11b645a41ac85dd08320fdc0738065071e135c0ac80a729da58dc1be85a1298e378c2e988d727be355a006c003000248cc055800d005e004440f82fd002a046c1d4806b0f7a585416788b302ae0e948b1845f002f1604039809e802b000c00880012466207c00680ab05fa037c45787bd02ba011a008c00302fe00340178001015648cc056943d002a00440e98017000600440e98015001a02b40bf943d005e004c01140118006005400680ad02fe50f401780130022006c011c11b075200b4b2793b7056e22848ac86030cee1984586401b80060054008800d000202b40bf943d005e02ac919801781be50e4001800d0cb2198400081030b66051c589804f193d005600680ad02fe50f431a86370086016c019401180060004056800d005e02ac919801300220ea4016806b09020adc3ed88a122b23f9c33b83590cc232c40b740118006003400080ad02fe50f401780ab2466037ca2494390cc200440b7804f180d0046001800105a2229c3ed817f001a02b401794390c1202ac190801305fa3d94658831f0a0a04fc08c878d0fe20dac03080751c45003600080ab24660c84013823302ca01bc17e800d013245f42dc88a70fb600440e98319063e15e409f821d0bf64e7a008c0030156009c006809922fa22a4412863722fe07bc02184130af649f40b3400d800600041e480ab004e01bc9198165046605fc00983a9005a014420c871b02f20d641b8836f114e228403687db241646040218cb12c224a940e9815702c64edca6e40098006000400981fb0492093a000c00300220ec400480010b12160402183c3079a0054017872f11660e9491080450046005c062845e80030004008800d0006003c1f3809f00260664090974d281a08141568154801b00440d480008013000c007801107ce15cc04f800100260f0c0d48199024200d4ba6940d008608142bd8575055a08b2000c003001e00441f583e700260f0c9e18001001206740cc81a503421bf400d853f004a00347c88e691dc235cc7d8400d83aa00441e1800f07d60454437804b001a15dc040802a804b003c00883eb07ce08a4222808e8037003c00883e7013e0b141f580431a92) (q (ReplayFast.packedGroup 5 0x48cc0aa8007032e065408b83930aee11e44989327112622a445083c9104a482c8ce855d0a021ae40ab81b901820024b5180428013000c01385772416467428386bd08f215744988829000248cc0cb86352512594432d8070800f05540028003004e003400380430b8e498c0874007801a1b6c2a28003004e1624003816d001202448be88a71016504c7fd40098006009c1d4802d21a9001e0018027067e0032002c003004e00340c380a30b8e010c970833f024d000e0018001079200349198013000a001c0048817001622dc45a880b001e215c1db866100221c842d1801522d2236c2ee835924de106402182692c9a210200ac00300120014003800d0022002c45a88390a8a00bc3598537058e2102008c00300021bbc00c400f800600040ae800300020144023400b800a00240068c73108100260018007000a00041e4800d002602b4a1e800b001e00240088c73247a2d5426286290c062d4a008c00d1166488498d8f9b0085003e001800b000202b4003943d000a0f240068013001e0fdc1c7801111664884609931b00b2295a008c003000a00bc0068c730cee1984560400f8006002c000800f015a001ca1e800d0a8a0014017923306b20fc437c801711222b1459c886f1245002e0018001015a00340038545079200bc009802d08324c9424040078006001400083c9005e003491980130e762cdc0038ac32c2a4ccc4598a552442106498d837106de01b4021400780060004002873b015a00bc9198051022a295431b88f116a100160018001079200bc9198011002a0014003800b0cee22cc8bb801b003a01440ed86b5022a02d200ec0030036001c00a800d0da200041e4802f2466214cb1b80550229006e0018011002a0014003801b11220074017800b0cee22cc1d282fd001a1b4400083c90e0201a4a20815703b50076001800d0da200041e48013100a45a446d85dd06b210640d5400b8006006c4488007000a005417e8011001a1b4400083c9005e1c0430686090c9e197c33086590016076c0ab884922d200742ee8062803b140c169401b800e0014008800d00020f248ac8c7303b6055c424968f0e9d001e0018015005e001c44988912442456497a9402800f000c00a800d07260bf43688001079200bc0098007005a106424083590fb61be40448e40800f000c00a800d072658dc00886d10002001c023801b0cb248f4a8688b30c6e24c4522401b960650f458540078006017c00040058006005400686d1005e001445a88b310164884003839301764c6c9b28501008615cc97640078006001445a880b1072048c00a8011001a1b4400083c9005e48cc00980070036) (ReplayFast.packedGroup 2 0x6009c00680010a1220cc021931b11561d7c453880b0af6001411980070a8a171c8b488db0b3616740e281d104420d9c22a84e723b1001e0018027001a0004284883300864c6c45488250c6a15ec2c08233032a4b7493e854108264baa000c0050002000c0138233001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34255 : (runProg 6 (evenMask 217) (s34255,get4 s34255 0) p34255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h48 h64 h78 h79 h90 h96 h103 h106 h107 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s34255 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3598,(R Z7575 u47 47),(R u1 Z4 1)⟩,⟨Z961,(R Z4620 u107 107),Z961,Z961⟩,⟨Z1659,(R Z5558 u107 107),Z1659,Z1659⟩,⟨(R u53 Z2722 53),Z7023,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3831,Z7698,(R u68 Z170 68)⟩,⟨Z1119,Z5114,Z1119,Z1119⟩,⟨(R u117 Z1907 117),(R Z5792 u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2884 u64 64),(R Z7162 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4199,(R Z7807 u64 64),(R u1 Z405 1)⟩,⟨(R u57 Z1250 57),(R Z5277 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2083,Z6469,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4407,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1474,(R (R Z5416 u90 90) u124 124),Z1474,Z1474⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6818,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3385,(R (R Z7441 u47 47) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R Z7609 u47 47),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z4712 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u114 Z1750 114),(R (R Z5654 u103 103) u107 107),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u117 Z2743 117),(R Z7052 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3873,(R Z7727 u47 47),(R u65 Z208 65)⟩,⟨Z1146,(R Z5164 u107 107),Z1146,Z1146⟩,⟨Z1950,Z5830,Z1950,Z1950⟩,⟨Z2905,(R Z7196 u80 80),Z2905,Z2905⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4248,(R Z7832 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1341,(R Z5313 u90 90),Z1341,Z1341⟩,⟨(R u106 Z2175 106),Z6561,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3205 u122 122),(R Z7331 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4484,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1530 96),Z5452,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z6860 u47 47),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3469,(R (R Z7465 u47 47) u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3733,Z7639,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),Z5059,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5685,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u117 Z2783 117),Z7083,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z281,Z3958,Z7750,Z281⟩,⟨Z1178,(R (R Z5197 u90 90) u103 103),Z1178,Z1178⟩,⟨Z1974,Z5871,Z1974,Z1974⟩,⟨(R u57 Z2929 57),(R Z7226 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4303 u90 90) u124 124),(R Z7851 u64 64),(R u4 Z561 4)⟩,⟨Z1378,(R Z5339 u90 90),Z1378,Z1378⟩,⟨Z2242,Z6719,Z2242,Z2242⟩,⟨Z3260,(R Z7395 u47 47),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4520 u103 103) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1581 96),Z5484,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2635,Z6911,Z2635,Z2635⟩,⟨Z3528,(R Z7484 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,Z7674,(R u4 Z153 4)⟩,⟨Z1090,(R Z5087 u90 90),Z1090,Z1090⟩,⟨(R u68 Z1857 68),(R Z5727 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),Z7123,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4154 u107 107),(R Z7779 u47 47),(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),Z5227,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u48 Z2038 48),(R Z6284 u47 47),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z3011 57),(R Z7254 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4355,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1403,(R (R Z5386 u90 90) u107 107),Z1403,Z1403⟩,⟨(R Z2321 u47 47),(R Z6764 u80 80),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3339,(R Z7421 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u114 Z903 114),(R Z4552 u103 103),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u79 Z1599 79),Z5528,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2674,Z6976,Z2674,Z2674⟩,⟨Z3574,Z7533,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3609,Z7582,(R u1 Z10 1)⟩,⟨Z968,Z4636,Z968,Z968⟩,⟨(R u65 Z1692 65),Z5564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),(R Z7028 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3837,Z7705,(R u68 Z174 68)⟩,⟨Z1125,Z5133,Z1125,Z1125⟩,⟨Z1924,(R Z5807 u107 107),Z1924,Z1924⟩,⟨Z2892,Z7168,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z422 65),(R Z4212 u103 103),(R (R Z7816 u47 47) u64 64),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5284 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6493,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7290 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4415,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1497,(R Z5422 u107 107),Z1497,Z1497⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6827,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3415,(R Z7445 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,Z7618,(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z4716,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1770,(R (R Z5660 u103 103) u124 124),Z1770,Z1770⟩,⟨(R u117 Z2751 117),(R Z7067 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3877,Z7733,(R u65 Z218 65)⟩,⟨Z1155,Z5183,Z1155,Z1155⟩,⟨Z1959,Z5834,Z1959,Z1959⟩,⟨Z2909,(R Z7200 u80 80),Z2909,Z2909⟩⟩,⟨⟨Z517,(R Z4259 u90 90),(R Z7837 u47 47),Z517⟩,⟨Z1353,(R Z5319 u90 90),Z1353,Z1353⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6620 u47 47),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3211,(R Z7352 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),(R Z4504 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5459 u103 103),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u114 Z2598 114),Z6872,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3479,(R (R Z7471 u47 47) u80 80),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,Z7643,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z5071,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R Z5702 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),(R Z7092 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4122,Z7755,(R Z303 u15 15)⟩,⟨Z1182,(R (R Z5205 u90 90) u124 124),Z1182,Z1182⟩,⟨Z1984,(R Z6020 u47 47),Z1984,Z1984⟩,⟨(R u121 Z2941 121),(R Z7237 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4307 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1385,(R Z5359 u90 90),Z1385,Z1385⟩,⟨Z2250,(R Z6733 u80 80),Z2250,Z2250⟩,⟨(R u96 Z3299 96),(R Z7401 u80 80),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4536 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5500 u124 124),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2647,(R Z6934 u80 80),Z2647,Z2647⟩,⟨Z3540,(R (R Z7488 u64 64) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3800,Z7678,(R u4 Z157 4)⟩,⟨Z1094,(R Z5093 u107 107),Z1094,Z1094⟩,⟨(R u68 Z1863 68),(R Z5731 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2836 117),(R Z7134 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4174,(R Z7784 u47 47),(R u68 Z366 68)⟩,⟨(R u96 Z1217 96),Z5234,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2046,(R Z6325 u80 80),Z2046,Z2046⟩,⟨(R u57 Z3015 57),(R Z7264 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4367,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1415 u32 32),(R Z5392 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2342,(R Z6783 u80 80),Z2342,Z2342⟩,⟨Z3353,(R Z7426 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z928,(R Z4605 u107 107),Z928,Z928⟩,⟨(R u96 Z1637 96),(R (R Z5533 u103 103) u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2689 u50 50),Z6986,(R Z2689 u50 50),(R Z2689 u50 50)⟩,⟨Z3581,(R Z7545 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7588,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z4646,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1706 u113 113),Z5579,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u53 Z2731 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3858,Z7718,(R u1 Z182 1)⟩,⟨Z1129,Z5137,Z1129,Z1129⟩,⟨Z1937,(R (R Z5811 u107 107) u124 124),Z1937,Z1937⟩,⟨Z2897,Z7182,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),Z4224,(R Z7822 u64 64),(R u65 Z430 65)⟩,⟨Z1300,Z5291,Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z6533,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3175,(R Z7299 u80 80),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z697 78),Z4420,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1505,(R Z5428 u124 124),Z1505,Z1505⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z6838 u64 64),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3422,(R (R Z7450 u47 47) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R Z7622 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z4722 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R Z5675 u107 107),Z1782,Z1782⟩,⟨(R u53 Z2756 53),(R Z7072 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3881,(R Z7738 u47 47),(R Z250 u14 14)⟩,⟨Z1161,Z5188,Z1161,Z1161⟩,⟨Z1965,(R Z5863 u124 124),Z1965,Z1965⟩,⟨(R u57 Z2916 57),Z7205,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4272 u90 90) u103 103),(R (R Z7841 u47 47) u64 64),(R Z543 u107 107)⟩,⟨Z1365,(R Z5326 u90 90),Z1365,Z1365⟩,⟨Z2193,(R Z6664 u47 47),Z2193,Z2193⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7374 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z751 79),Z4508,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1553,(R Z5463 u103 103),Z1553,Z1553⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z6878 u47 47),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3495,(R Z7475 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,Z7661,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5076 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R Z5706 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),Z7110,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R Z4128 u90 90),(R Z7760 u47 47),Z334⟩,⟨Z1192,(R Z5211 u103 103),Z1192,Z1192⟩,⟨Z2000,(R Z6100 u64 64),Z2000,Z2000⟩,⟨(R u57 Z2950 57),Z7244,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4315,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1389,(R (R (R Z5364 u90 90) u103 103) u107 107),Z1389,Z1389⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6742,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3319,(R (R Z7408 u47 47) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z859 u113 113),(R (R Z4542 u103 103) u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5505,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2659,(R Z6942 u80 80),Z2659,Z2659⟩,⟨Z3547,Z7506,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R Z7684 u64 64),(R u68 Z162 68)⟩,⟨Z1103,Z5103,Z1103,Z1103⟩,⟨(R u53 Z1874 53),(R Z5746 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2857 u103 103),Z7145,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4179 u124 124),(R Z7790 u64 64),(R u68 Z379 68)⟩,⟨(R u96 Z1223 96),(R Z5255 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2068,(R (R Z6348 u64 64) u80 80),Z2068,Z2068⟩,⟨(R (R Z3050 u107 107) u124 124),(R Z7275 u47 47),(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4377 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1426 96),(R Z5396 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2347,(R (R Z6790 u47 47) u80 80),Z2347,Z2347⟩,⟨Z3372,(R (R Z7431 u47 47) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z941,(R (R Z4610 u107 107) u124 124),Z941,Z941⟩,⟨(R u96 Z1645 96),(R (R Z5539 u103 103) u124 124),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u114 Z2693 114),Z6996,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3586,(R Z7556 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7599,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z4702,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1738 u42 42) u50 50),Z5583,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R u117 Z2737 117),Z7042,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3862,(R Z7722 u64 64),(R u1 Z193 1)⟩,⟨Z1135,(R Z5146 u103 103),Z1135,Z1135⟩,⟨Z1946,(R (R Z5815 u107 107) u124 124),Z1946,Z1946⟩,⟨Z2901,(R Z7190 u80 80),Z2901,Z2901⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4240,(R Z7827 u47 47),(R (R Z462 u14 14) u42 42)⟩,⟨Z1310,Z5308,Z1310,Z1310⟩,⟨(R u106 Z2167 106),Z6549,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3180 u64 64),(R Z7317 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4480 u107 107),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5445 u107 107),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u48 Z2472 48),(R Z6847 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3428,(R (R Z7460 u64 64) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R (R Z7631 u47 47) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),Z4730,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5679 u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2763 53),(R Z7076 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3885,Z7744,(R u78 Z268 78)⟩,⟨Z1172,Z5192,Z1172,Z1172⟩,⟨Z1970,(R Z5867 u124 124),Z1970,Z1970⟩,⟨(R u57 Z2921 57),Z7217,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4299 u90 90),(R Z7845 u64 64),(R u4 Z554 4)⟩,⟨Z1372,(R Z5332 u90 90),Z1372,Z1372⟩,⟨(R Z2212 u47 47),(R Z6692 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3245,Z7386,Z3245,Z3245⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4512,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1571,(R (R Z5478 u107 107) u124 124),Z1571,Z1571⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z6886 u80 80),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3503,(R (R Z7480 u47 47) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,Z7667,(R u4 Z145 4)⟩,⟨Z1082,(R Z5083 u90 90),Z1082,Z1082⟩,⟨(R u68 Z1848 68),(R (R Z5721 u103 103) u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),Z7116,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4142,(R (R Z7767 u47 47) u64 64),(R u4 Z341 4)⟩,⟨Z1205,Z5220,Z1205,Z1205⟩,⟨Z2031,Z6193,Z2031,Z2031⟩,⟨(R u57 Z3001 57),Z7248,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z618,(R Z4328 u103 103),Z618,Z618⟩,⟨Z1394,(R (R (R Z5370 u90 90) u103 103) u124 124),Z1394,Z1394⟩,⟨(R Z2316 u47 47),Z6754,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3331,(R Z7412 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z887 u50 50),(R Z4548 u103 103),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u79 Z1595 79),(R Z5521 u103 103),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2663 u113 113),Z6961,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3564,Z7516,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,Z7688,(R u68 Z166 68)⟩,⟨Z1115,Z5110,Z1115,Z1115⟩,⟨(R u53 Z1885 53),(R (R Z5750 u103 103) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2878,Z7152,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z395 1),Z4187,(R Z7796 u64 64),(R u1 Z395 1)⟩,⟨Z1235,(R Z5263 u103 103),Z1235,Z1235⟩,⟨(R Z2079 u103 103),Z6409,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z3075 u64 64),(R Z7280 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4388 u107 107),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1455,(R (R Z5412 u90 90) u124 124),Z1455,Z1455⟩,⟨Z2356,(R Z6805 u64 64),Z2356,Z2356⟩,⟨Z3378,(R Z7435 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z952,(R Z4614 u107 107),Z952,Z952⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z5554 u107 107),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u114 Z2704 114),(R Z7008 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩,⟨Z3593,(R Z7566 u64 64),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,Z7576,(R u1 Z5 1)⟩,⟨Z964,Z4632,Z964,Z964⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2723 53),Z7025,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3832,Z7699,(R u68 Z171 68)⟩,⟨Z1122,(R Z5127 u103 103),Z1122,Z1122⟩,⟨(R u117 Z1914 117),(R (R Z5793 u107 107) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2885 u64 64),(R Z7164 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R Z7809 u47 47),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z5280 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z6471,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7287 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4408,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1479,(R Z5417 u90 90),Z1479,Z1479⟩,⟨(R u78 Z2383 78),Z6823,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3388,(R Z7442 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7611 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z4713,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z5655 u103 103),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u117 Z2744 117),Z7061,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3874,(R Z7729 u64 64),(R u65 Z212 65)⟩,⟨Z1151,(R Z5169 u124 124),Z1151,Z1151⟩,⟨Z1951,Z5831,Z1951,Z1951⟩,⟨Z2906,(R Z7197 u80 80),Z2906,Z2906⟩⟩,⟨⟨Z493,Z4250,(R Z7834 u47 47),Z493⟩,⟨Z1346,(R Z5315 u90 90),Z1346,Z1346⟩,⟨(R u106 Z2177 106),(R Z6565 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3206 u122 122),(R Z7340 u47 47),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4498,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u78 Z1534 78),Z5453,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6866 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,(R Z7466 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7640 u47 47),Z88⟩,⟨(R u117 Z1056 117),Z5061,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1818,Z5686,Z1818,Z1818⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7084,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z291,Z3959,(R Z7751 u47 47),Z291⟩,⟨Z1179,(R (R Z5199 u90 90) u107 107),Z1179,Z1179⟩,⟨Z1975,(R Z5872 u124 124),Z1975,Z1975⟩,⟨(R u121 Z2937 121),Z7227,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4304 u90 90) u124 124),(R (R Z7852 u47 47) u64 64),(R u4 Z563 4)⟩,⟨Z1379,(R (R Z5352 u90 90) u103 103),Z1379,Z1379⟩,⟨(R u48 Z2247 48),Z6723,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3261,(R Z7397 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z833,(R Z4522 u103 103),Z833,Z833⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5485 u124 124),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2639,(R Z6914 u47 47),Z2639,Z2639⟩,⟨Z3531,(R (R Z7485 u64 64) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3794,(R Z7675 u47 47),(R u4 Z154 4)⟩,⟨Z1091,Z5088,Z1091,Z1091⟩,⟨(R u68 Z1859 68),(R Z5728 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R Z7127 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4171,Z7780,(R u4 Z352 4)⟩,⟨Z1212,Z5231,Z1212,Z1212⟩,⟨(R u48 Z2039 48),(R Z6292 u64 64),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z3012 57),(R Z7256 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4356,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1404,(R (R (R Z5387 u90 90) u107 107) u124 124),Z1404,Z1404⟩,⟨Z2330,(R Z6776 u47 47),Z2330,Z2330⟩,⟨Z3341,(R (R Z7422 u64 64) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z911 u90 90),(R Z4590 u107 107),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u96 Z1633 96),(R Z5529 u124 124),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2675,Z6977,Z2675,Z2675⟩,⟨Z3575,(R Z7536 u47 47),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7585 u47 47),(R u1 Z11 1)⟩,⟨Z969,(R Z4638 u124 124),Z969,Z969⟩,⟨(R u65 Z1698 65),Z5565,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2727 53),(R Z7030 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z175,Z3839,(R Z7709 u47 47),Z175⟩,⟨Z1126,Z5134,Z1126,Z1126⟩,⟨Z1928,(R (R Z5808 u107 107) u124 124),Z1928,Z1928⟩,⟨Z2893,(R Z7172 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z424 65),(R Z4218 u107 107),Z7818,(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5287,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6509,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7291 u47 47) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4416,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1498,Z5423,Z1498,Z1498⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6828 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3417,(R Z7447 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,Z7619,(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z4718,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1771,(R Z5661 u103 103),Z1771,Z1771⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7068 u80 80),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3878,Z7735,(R u65 Z219 65)⟩,⟨Z1156,(R Z5184 u124 124),Z1156,Z1156⟩,⟨Z1961,(R Z5835 u124 124),Z1961,Z1961⟩,⟨Z2910,(R (R Z7201 u64 64) u80 80),Z2910,Z2910⟩⟩,⟨⟨(R Z518 u15 15),(R Z4266 u90 90),Z7838,(R Z518 u15 15)⟩,⟨Z1358,(R Z5323 u90 90),Z1358,Z1358⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6644 u47 47),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7353,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4505,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 Z1541 96),(R Z5460 u103 103),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u114 Z2599 114),(R Z6873 u64 64),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3489,(R Z7472 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,(R Z7651 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z5072,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),Z5703,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2788 117),(R Z7094 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4123,(R Z7756 u47 47),(R u79 Z315 79)⟩,⟨Z1183,(R Z5206 u90 90),Z1183,Z1183⟩,⟨Z1990,(R Z6028 u64 64),Z1990,Z1990⟩,⟨(R u121 Z2944 121),Z7238,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4308 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1386,(R (R Z5360 u90 90) u124 124),Z1386,Z1386⟩,⟨(R u48 Z2259 48),Z6734,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u96 Z3305 96),(R Z7402 u80 80),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4538 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1586 96),Z5501,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2648,(R Z6938 u80 80),Z2648,Z2648⟩,⟨Z3543,(R Z7498 u47 47),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R Z7679 u47 47),(R u4 Z158 4)⟩,⟨Z1098,Z5094,Z1098,Z1098⟩,⟨(R u68 Z1864 68),(R Z5743 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),(R Z7136 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4175,Z7785,(R u68 Z367 68)⟩,⟨(R u96 Z1219 96),(R Z5247 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u48 Z2047 48),(R Z6329 u80 80),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z3036 121),(R Z7269 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4368,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1419 u32 32),(R Z5393 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2344,(R Z6785 u80 80),Z2344,Z2344⟩,⟨Z3355,(R Z7428 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z935,(R Z4607 u107 107),Z935,Z935⟩,⟨(R u96 Z1639 96),(R Z5534 u103 103),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2690 u50 50),(R Z6991 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3582,(R Z7549 u47 47),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7592,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z4648,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R u53 Z2732 53),(R Z7036 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3859,Z7719,(R u1 Z186 1)⟩,⟨Z1130,(R (R Z5139 u103 103) u107 107),Z1130,Z1130⟩,⟨Z1939,(R Z5812 u107 107),Z1939,Z1939⟩,⟨Z2898,(R Z7185 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z431 65),Z4236,(R Z7824 u47 47),(R u65 Z431 65)⟩,⟨Z1302,(R Z5304 u124 124),Z1302,Z1302⟩,⟨(R u106 Z2163 106),Z6537,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3177,(R Z7301 u80 80),Z3177,Z3177⟩⟩,⟨⟨(R u78 Z698 78),(R Z4470 u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1507,Z5429,Z1507,Z1507⟩,⟨(R u48 Z2465 48),Z6839,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3424,(R (R Z7452 u64 64) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,(R Z7626 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4724 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1788,(R Z5676 u107 107),Z1788,Z1788⟩,⟨(R u53 Z2757 53),(R Z7073 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3882,(R Z7740 u64 64),(R Z254 u14 14)⟩,⟨Z1163,Z5189,Z1163,Z1163⟩,⟨Z1966,Z5864,Z1966,Z1966⟩,⟨(R u57 Z2917 57),Z7209,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,(R (R Z4278 u90 90) u107 107),(R Z7842 u64 64),Z546⟩,⟨Z1367,(R Z5328 u90 90),Z1367,Z1367⟩,⟨Z2198,(R Z6669 u64 64),Z2198,Z2198⟩,⟨(R Z3237 u47 47),(R Z7380 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4509,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1564,(R Z5473 u107 107),Z1564,Z1564⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z6881 u47 47),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3498,(R (R Z7476 u47 47) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3760,(R Z7664 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R (R Z5077 u90 90) u103 103),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z5707,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),Z7112,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4132,(R Z7762 u64 64),(R u4 Z335 4)⟩,⟨Z1195,(R Z5213 u107 107),Z1195,Z1195⟩,⟨(R Z2001 u47 47),Z6129,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2953 57),(R Z7245 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4316,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1390,(R (R Z5365 u90 90) u103 103),Z1390,Z1390⟩,⟨Z2295,(R Z6745 u47 47),Z2295,Z2295⟩,⟨Z3321,(R Z7409 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z864,(R (R Z4543 u103 103) u124 124),Z864,Z864⟩,⟨(R u79 Z1591 79),(R Z5506 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2660 u113 113),(R (R Z6945 u64 64) u80 80),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3548,Z7510,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3808,(R Z7685 u47 47),(R u68 Z163 68)⟩,⟨Z1105,(R Z5104 u103 103),Z1105,Z1105⟩,⟨(R u53 Z1877 53),(R (R Z5747 u103 103) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2859,Z7146,Z2859,Z2859⟩⟩,⟨⟨Z387,(R Z4180 u124 124),(R Z7791 u47 47),Z387⟩,⟨(R u96 Z1226 96),Z5256,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,Z6361,Z2072,Z2072⟩,⟨Z3072,(R Z7277 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z634 78),(R Z4379 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5408 u90 90),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2348,(R Z6791 u80 80),Z2348,Z2348⟩,⟨Z3373,(R Z7432 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z943,(R (R Z4611 u107 107) u124 124),Z943,Z943⟩,⟨(R u96 Z1647 96),(R Z5540 u103 103),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u114 Z2695 114),Z6997,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3587,(R Z7558 u47 47),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7600,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4703,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z1743 106),(R Z5584 u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2739 117),Z7046,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3863,Z7723,(R u65 Z202 65)⟩,⟨Z1137,(R Z5147 u103 103),Z1137,Z1137⟩,⟨Z1947,(R Z5816 u107 107),Z1947,Z1947⟩,⟨Z2902,(R Z7191 u80 80),Z2902,Z2902⟩⟩,⟨⟨(R Z464 u42 42),(R Z4244 u124 124),Z7828,(R Z464 u42 42)⟩,⟨Z1311,(R Z5310 u124 124),Z1311,Z1311⟩,⟨(R u106 Z2169 106),Z6553,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3181 u64 64),(R Z7319 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4481,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5446,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6850,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3441,(R Z7461 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R Z7632 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),Z4731,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1814 u103 103),Z5682,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7077 u80 80),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3886,(R Z7745 u47 47),(R u78 Z269 78)⟩,⟨Z1174,(R Z5193 u90 90),Z1174,Z1174⟩,⟨Z1971,Z5868,Z1971,Z1971⟩,⟨(R u57 Z2922 57),Z7220,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4300 u90 90),(R (R Z7847 u47 47) u64 64),(R u4 Z555 4)⟩,⟨Z1373,(R Z5336 u90 90),Z1373,Z1373⟩,⟨Z2213,(R Z6704 u47 47),Z2213,Z2213⟩,⟨Z3247,(R Z7387 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z4517 u103 103) u107 107),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5479 u107 107),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2613,Z6895,Z2613,Z2613⟩,⟨Z3505,(R Z7481 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3784,(R Z7670 u47 47),(R u4 Z146 4)⟩,⟨Z1087,(R Z5084 u90 90),Z1087,Z1087⟩,⟨(R u68 Z1851 68),(R (R (R Z5722 u103 103) u107 107) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),(R Z7117 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4143,(R Z7768 u64 64),(R u4 Z345 4)⟩,⟨(R Z1206 u32 32),Z5223,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u48 Z2032 48),(R Z6224 u47 47),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z3002 57),Z7249,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z619,(R Z4334 u107 107),Z619,Z619⟩,⟨Z1396,(R (R Z5371 u90 90) u103 103),Z1396,Z1396⟩,⟨(R Z2318 u47 47),Z6757,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3333,(R Z7417 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z888 u50 50),(R Z4549 u103 103),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u79 Z1596 79),(R Z5523 u107 107),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2665 u113 113),Z6965,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3566,Z7520,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,Z7691,(R u68 Z167 68)⟩,⟨Z1116,Z5111,Z1116,Z1116⟩,⟨Z1893,(R (R Z5751 u103 103) u124 124),Z1893,Z1893⟩,⟨(R Z2880 u64 64),(R Z7155 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4188,(R Z7800 u47 47),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5264 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6425,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R Z3077 u64 64),Z7281,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4401,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1469,(R Z5413 u90 90),Z1469,Z1469⟩,⟨(R u48 Z2362 48),Z6812,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3380,(R Z7436 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z954,(R Z4615 u107 107),Z954,Z954⟩,⟨(R u96 (R Z1656 u80 80) 96),(R Z5555 u107 107),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u114 Z2705 114),(R Z7015 u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩,⟨Z3594,Z7567,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3603,(R Z7577 u64 64),(R u1 Z8 1)⟩,⟨Z966,Z4634,Z966,Z966⟩,⟨(R u1 Z1672 1),Z5562,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2724 53),(R Z7026 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3833,(R Z7702 u47 47),(R u68 Z172 68)⟩,⟨Z1123,(R Z5129 u107 107),Z1123,Z1123⟩,⟨(R u117 Z1917 117),(R Z5794 u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2890,(R Z7166 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z418 65),(R Z4210 u103 103),(R Z7812 u47 47),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z5282 u107 107) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2099 57),(R Z6484 u47 47),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7288,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4411 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1495,Z5419,Z1495,Z1495⟩,⟨(R u78 Z2384 78),Z6825,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3412,(R (R Z7443 u64 64) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7615 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4714,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z5658 u103 103),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u117 Z2745 117),Z7062,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3875,(R Z7730 u47 47),(R u65 Z213 65)⟩,⟨Z1152,Z5170,Z1152,Z1152⟩,⟨Z1954,(R Z5832 u124 124),Z1954,Z1954⟩,⟨Z2907,(R Z7198 u80 80),Z2907,Z2907⟩⟩,⟨⟨(R Z514 u15 15),Z4251,Z7835,(R Z514 u15 15)⟩,⟨Z1347,(R (R Z5316 u90 90) u103 103),Z1347,Z1347⟩,⟨(R u106 Z2180 106),(R Z6568 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3208,(R Z7342 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z745 79),Z4499,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1535,(R (R Z5455 u103 103) u107 107),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6868 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3471,(R (R Z7467 u64 64) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,Z7641,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),Z5065,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),Z5698,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7086,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z297,(R Z3962 u124 124),(R Z7753 u64 64),Z297⟩,⟨Z1180,(R Z5200 u90 90),Z1180,Z1180⟩,⟨Z1976,Z5914,Z1976,Z1976⟩,⟨(R u121 Z2938 121),Z7231,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4305 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1381,(R (R Z5354 u90 90) u107 107),Z1381,Z1381⟩,⟨(R u48 Z2248 48),Z6725,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3263,(R Z7399 u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z840 65),(R Z4524 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1583 96),Z5486,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2645,(R Z6916 u64 64),Z2645,Z2645⟩,⟨Z3534,(R (R Z7486 u47 47) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3795,Z7676,(R u4 Z155 4)⟩,⟨Z1092,Z5090,Z1092,Z1092⟩,⟨(R u68 Z1860 68),(R (R Z5729 u103 103) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2833 117),Z7128,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4172,(R Z7781 u64 64),(R u4 Z353 4)⟩,⟨(R u96 Z1213 96),(R Z5232 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u48 Z2044 48),(R Z6305 u80 80),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3013 57),Z7259,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4360 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1409,(R (R Z5388 u90 90) u107 107),Z1409,Z1409⟩,⟨Z2334,(R Z6778 u64 64),Z2334,Z2334⟩,⟨Z3351,(R Z7423 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z917,(R Z4592 u107 107),Z917,Z917⟩,⟨(R u96 Z1634 96),Z5530,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2683,(R Z6979 u47 47),Z2683,Z2683⟩,⟨Z3577,(R Z7538 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7586,(R u1 Z12 1)⟩,⟨Z970,(R Z4640 u124 124),Z970,Z970⟩,⟨(R u65 Z1700 65),Z5577,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),(R Z7031 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3840,(R Z7715 u47 47),(R u1 Z176 1)⟩,⟨Z1127,(R Z5135 u124 124),Z1127,Z1127⟩,⟨Z1931,(R Z5809 u107 107),Z1931,Z1931⟩,⟨Z2894,(R Z7173 u80 80),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z427 65),(R Z4219 u107 107),(R Z7820 u47 47),(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),(R Z5289 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6521 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4417,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1499,Z5426,Z1499,Z1499⟩,⟨(R u78 Z2394 78),Z6833,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3418,(R Z7448 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R Z7620 u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z4719,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1773,(R Z5662 u103 103),Z1773,Z1773⟩,⟨Z2753,(R Z7070 u80 80),Z2753,Z2753⟩⟩,⟨⟨Z228,Z3879,Z7736,Z228⟩,⟨Z1158,Z5185,Z1158,Z1158⟩,⟨Z1962,(R Z5836 u124 124),Z1962,Z1962⟩,⟨Z2911,Z7203,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z525 79),(R Z4268 u90 90),(R Z7839 u64 64),(R u79 Z525 79)⟩,⟨Z1363,(R (R Z5324 u90 90) u124 124),Z1363,Z1363⟩,⟨(R (R u106 Z2187 106) u122 122),Z6653,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3233 u64 64),(R Z7361 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4506,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5461 u103 103) u124 124),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u114 Z2602 114),(R Z6875 u47 47),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3491,(R (R Z7473 u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R Z7657 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5073 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),Z5704,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2789 117),(R Z7104 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4124,(R Z7758 u64 64),(R u79 Z321 79)⟩,⟨Z1186,(R Z5207 u90 90),Z1186,Z1186⟩,⟨(R Z1998 u47 47),Z6061,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7242,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4310 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1387,(R Z5361 u90 90),Z1387,Z1387⟩,⟨(R u48 Z2261 48),Z6736,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7403 u80 80),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4539 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5503 u124 124),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2649,(R Z6940 u80 80),Z2649,Z2649⟩,⟨Z3545,(R Z7500 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R Z7681 u64 64),(R u68 Z160 68)⟩,⟨Z1100,(R Z5099 u124 124),Z1100,Z1100⟩,⟨Z1865,(R (R Z5744 u103 103) u124 124),Z1865,Z1865⟩,⟨(R u117 Z2845 117),Z7139,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4176,(R Z7786 u64 64),(R u68 Z372 68)⟩,⟨Z1221,(R Z5249 u107 107),Z1221,Z1221⟩,⟨(R u48 Z2050 48),(R (R Z6337 u47 47) u80 80),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z3038 121),(R Z7271 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4374,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1420 u32 32),(R (R Z5394 u90 90) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2345,(R Z6787 u80 80),Z2345,Z2345⟩,⟨Z3357,(R Z7429 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z938,(R Z4608 u107 107),Z938,Z938⟩,⟨(R u96 Z1641 96),(R Z5537 u103 103),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2691,Z6992,Z2691,Z2691⟩,⟨Z3583,(R Z7551 u64 64),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R Z7594 u47 47),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z4696,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1734 u42 42),(R Z5581 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2735 53),(R Z7038 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3860,(R Z7720 u47 47),(R u1 Z187 1)⟩,⟨Z1132,(R Z5144 u103 103),Z1132,Z1132⟩,⟨Z1942,(R Z5813 u107 107),Z1942,Z1942⟩,⟨Z2899,(R Z7187 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z436,Z4238,Z7825,Z436⟩,⟨Z1305,Z5305,Z1305,Z1305⟩,⟨(R u106 Z2164 106),Z6541,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3178,(R (R Z7304 u47 47) u80 80),Z3178,Z3178⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4472 u103 103),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1509,Z5430,Z1509,Z1509⟩,⟨(R u48 Z2467 48),Z6843,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3425,(R Z7455 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,(R Z7629 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4728 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,(R (R Z5677 u107 107) u124 124),Z1789,Z1789⟩,⟨(R u53 Z2761 53),(R Z7074 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3883,Z7741,(R u78 Z262 78)⟩,⟨Z1165,(R Z5190 u124 124),Z1165,Z1165⟩,⟨Z1968,Z5865,Z1968,Z1968⟩,⟨(R u57 Z2918 57),(R Z7212 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4297 u90 90),(R Z7843 u47 47),(R u4 Z548 4)⟩,⟨Z1369,(R (R Z5329 u90 90) u103 103),Z1369,Z1369⟩,⟨Z2204,(R Z6677 u47 47),Z2204,Z2204⟩,⟨Z3242,Z7383,Z3242,Z3242⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4510,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1566,(R Z5476 u107 107),Z1566,Z1566⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z6882 u47 47) u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3500,(R Z7477 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3761,Z7665,(R u4 Z143 4)⟩,⟨Z1079,(R (R Z5079 u90 90) u107 107),Z1079,Z1079⟩,⟨(R u4 Z1837 4),(R (R Z5717 u103 103) u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),Z7114,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4135,(R Z7763 u47 47),(R u4 Z339 4)⟩,⟨Z1198,Z5214,Z1198,Z1198⟩,⟨(R Z2003 u47 47),Z6145,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2999,Z7246,Z2999,Z2999⟩⟩,⟨⟨(R Z595 u80 80),Z4322,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1392,(R (R Z5368 u90 90) u103 103),Z1392,Z1392⟩,⟨Z2302,(R Z6747 u64 64),Z2302,Z2302⟩,⟨Z3323,(R (R Z7410 u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z875,(R (R Z4544 u103 103) u124 124),Z875,Z875⟩,⟨(R u79 Z1593 79),(R Z5507 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2661 u113 113),Z6953,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3550,(R Z7511 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R (R Z7686 u47 47) u64 64),(R u68 Z164 68)⟩,⟨Z1108,(R Z5106 u107 107),Z1108,Z1108⟩,⟨(R u53 Z1879 53),(R Z5748 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2872,Z7147,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z389 1),Z4182,(R Z7793 u64 64),(R u1 Z389 1)⟩,⟨(R u96 Z1228 96),Z5257,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6377,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R Z3073 u64 64),Z7278,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4380 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1447,(R (R Z5409 u90 90) u124 124),Z1447,Z1447⟩,⟨(R u48 Z2350 48),(R (R Z6792 u64 64) u80 80),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3375,(R (R Z7433 u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z948,(R (R Z4612 u107 107) u124 124),Z948,Z948⟩,⟨(R u96 Z1650 96),(R Z5541 u103 103),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2698,(R Z7000 u64 64),Z2698,Z2698⟩,⟨Z3589,(R Z7560 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7602 u47 47),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z4704,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u114 Z1744 114),(R Z5585 u124 124),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u117 Z2740 117),Z7048,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3866,(R Z7724 u47 47),(R u65 Z206 65)⟩,⟨Z1138,(R (R Z5162 u107 107) u124 124),Z1138,Z1138⟩,⟨Z1948,Z5828,Z1948,Z1948⟩,⟨Z2903,(R Z7192 u80 80),Z2903,Z2903⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4246,(R Z7829 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1312,(R Z5311 u124 124),Z1312,Z1312⟩,⟨(R u106 Z2171 106),(R Z6557 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3182 u64 64),Z7326,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4482,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 Z1528 96),Z5450,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6853 u47 47),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3443,(R Z7462 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,Z7635,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),Z4732,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1815 u107 107),Z5683,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2781 117),(R Z7080 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3902,(R Z7747 u64 64),(R u78 Z274 78)⟩,⟨Z1176,(R Z5194 u90 90),Z1176,Z1176⟩,⟨Z1972,(R Z5869 u124 124),Z1972,Z1972⟩,⟨(R u57 Z2926 57),Z7221,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4301 u90 90) u124 124),(R Z7849 u47 47),(R u4 Z557 4)⟩,⟨Z1375,(R (R Z5337 u90 90) u124 124),Z1375,Z1375⟩,⟨(R Z2214 u47 47),(R (R Z6708 u47 47) u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3256,(R Z7389 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4518 u103 103) u107 107),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5480 u107 107),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2623,(R Z6900 u64 64),Z2623,Z2623⟩,⟨Z3506,(R (R Z7482 u64 64) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,(R Z7672 u64 64),(R u4 Z147 4)⟩,⟨Z1088,(R (R Z5085 u90 90) u124 124),Z1088,Z1088⟩,⟨(R u68 Z1853 68),(R (R Z5723 u103 103) u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),Z7119,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4146 u103 103),(R Z7773 u47 47),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),(R Z5224 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,(R Z6232 u64 64),Z2033,Z2033⟩,⟨(R u57 Z3003 57),Z7251,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4352,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1397,(R (R Z5372 u90 90) u103 103),Z1397,Z1397⟩,⟨(R Z2319 u47 47),(R Z6761 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3335,(R Z7418 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z890 u50 50),(R Z4550 u103 103),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1597,Z5524,Z1597,Z1597⟩,⟨Z2666,(R Z6970 u64 64),Z2666,Z2666⟩,⟨Z3568,Z7522,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,Z7692,(R u68 Z168 68)⟩,⟨Z1117,(R Z5112 u124 124),Z1117,Z1117⟩,⟨(R u117 Z1903 117),(R Z5752 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2881 u64 64),(R Z7157 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4195,Z7801,(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),(R (R Z5265 u103 103) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6448 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R Z3078 u64 64),(R Z7282 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4403,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1472,(R Z5414 u90 90),Z1472,Z1472⟩,⟨(R u106 Z2379 106),(R Z6815 u47 47),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3382,(R Z7438 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z956,(R Z4616 u107 107),Z956,Z956⟩,⟨(R u96 (R Z1657 u80 80) 96),(R (R Z5556 u107 107) u124 124),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R Z2717 u124 124),(R Z7021 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3595,Z7568,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3606,Z7578,(R u1 Z9 1)⟩,⟨Z967,Z4635,Z967,Z967⟩,⟨(R u65 Z1689 65),(R Z5563 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),Z7027,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3835,(R Z7704 u64 64),(R u68 Z173 68)⟩,⟨Z1124,Z5130,Z1124,Z1124⟩,⟨(R Z1919 u103 103),(R Z5795 u107 107),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2891,(R Z7167 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z421 65),(R Z4211 u103 103),(R Z7814 u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5283 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),(R Z6492 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7289 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4412 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1496,(R Z5420 u103 103),Z1496,Z1496⟩,⟨(R u106 Z2391 106),(R Z6826 u47 47),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3413,(R Z7444 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7617 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z4715,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,(R Z5659 u103 103),Z1765,Z1765⟩,⟨(R u117 Z2750 117),(R Z7065 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3876,(R (R Z7731 u47 47) u64 64),(R u65 Z214 65)⟩,⟨Z1153,Z5171,Z1153,Z1153⟩,⟨Z1957,Z5833,Z1957,Z1957⟩,⟨Z2908,(R (R Z7199 u47 47) u80 80),Z2908,Z2908⟩⟩,⟨⟨(R Z515 u15 15),Z4252,(R Z7836 u64 64),(R Z515 u15 15)⟩,⟨Z1349,(R (R Z5318 u90 90) u107 107),Z1349,Z1349⟩,⟨(R (R u106 Z2183 106) u122 122),Z6577,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3209 u122 122),(R Z7350 u47 47),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4502 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u78 Z1536 78),(R Z5456 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6871 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3472,(R Z7468 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,(R Z7642 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5070 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),Z5700,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7089,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3966,Z7754,(R Z302 u15 15)⟩,⟨Z1181,(R Z5203 u90 90),Z1181,Z1181⟩,⟨Z1981,Z5989,Z1981,Z1981⟩,⟨(R u121 Z2940 121),(R Z7235 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4306 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1384,(R Z5355 u90 90),Z1384,Z1384⟩,⟨(R u48 Z2249 48),(R Z6730 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u96 Z3294 96),(R Z7400 u80 80),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4535 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1584 96),Z5487,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2646,(R Z6931 u64 64),Z2646,Z2646⟩,⟨Z3536,(R (R (R Z7487 u47 47) u64 64) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,(R Z7677 u64 64),(R u4 Z156 4)⟩,⟨Z1093,(R Z5091 u103 103),Z1093,Z1093⟩,⟨(R u68 Z1862 68),(R Z5730 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2834 117),Z7131,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4173,Z7782,(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),Z5233,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u48 Z2045 48),(R Z6309 u80 80),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3014 57),(R Z7262 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4364,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1410,(R (R Z5389 u90 90) u107 107),Z1410,Z1410⟩,⟨Z2336,(R Z6781 u80 80),Z2336,Z2336⟩,⟨Z3352,(R Z7425 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z922,(R Z4604 u107 107),Z922,Z922⟩,⟨(R u96 Z1636 96),Z5531,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2684,(R Z6981 u64 64),Z2684,Z2684⟩,⟨Z3579,Z7540,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7587 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z4642,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1703 65),(R Z5578 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),(R Z7033 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3854,(R Z7717 u64 64),(R u1 Z180 1)⟩,⟨Z1128,Z5136,Z1128,Z1128⟩,⟨Z1935,(R Z5810 u107 107),Z1935,Z1935⟩,⟨Z2895,Z7181,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z428 65),(R Z4220 u107 107),Z7821,(R u65 Z428 65)⟩,⟨Z1299,Z5290,Z1299,Z1299⟩,⟨(R u121 Z2126 121),(R Z6524 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3158,(R Z7296 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z696 78),Z4419,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1500,Z5427,Z1500,Z1500⟩,⟨(R u79 Z2443 79),(R Z6836 u47 47),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3420,(R Z7449 u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,Z7621,(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z4720,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1777,(R Z5672 u107 107),Z1777,Z1777⟩,⟨(R u53 Z2755 53),(R Z7071 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3880,Z7737,(R Z249 u14 14)⟩,⟨Z1160,(R Z5187 u124 124),Z1160,Z1160⟩,⟨Z1963,Z5837,Z1963,Z1963⟩,⟨(R u57 Z2914 57),Z7204,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4270 u90 90) u103 103),(R Z7840 u47 47),(R u79 Z531 79)⟩,⟨Z1364,(R Z5325 u90 90),Z1364,Z1364⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6661 u47 47),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7367 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z750 79),Z4507,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u78 Z1546 78),(R Z5462 u103 103),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u114 Z2605 114),(R Z6877 u64 64),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3493,(R Z7474 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R Z7659 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5074 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),(R Z5705 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,(R Z7106 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z330 u103 103),(R Z4127 u90 90),Z7759,(R Z330 u103 103)⟩,⟨Z1189,Z5210,Z1189,Z1189⟩,⟨(R Z1999 u47 47),Z6077,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z2947 57),Z7243,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4312 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1388,(R Z5362 u90 90),Z1388,Z1388⟩,⟨(R Z2266 u42 42),Z6740,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3317,(R Z7405 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),(R Z4540 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1588 96),Z5504,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2658,(R Z6941 u80 80),Z2658,Z2658⟩,⟨Z3546,Z7501,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3805,(R Z7682 u47 47),(R u68 Z161 68)⟩,⟨Z1101,Z5100,Z1101,Z1101⟩,⟨Z1871,(R Z5745 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2847 117),(R Z7142 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4178 u124 124),(R Z7788 u47 47),(R u68 Z373 68)⟩,⟨(R u96 Z1222 96),Z5250,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2053,(R (R Z6340 u47 47) u80 80),Z2053,Z2053⟩,⟨(R u121 Z3040 121),Z7272,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4376,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1425 96),(R Z5395 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2346,(R Z6789 u80 80),Z2346,Z2346⟩,⟨Z3359,(R Z7430 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z940,(R (R Z4609 u107 107) u124 124),Z940,Z940⟩,⟨(R u96 Z1643 96),(R Z5538 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2692 u50 50),Z6995,(R Z2692 u50 50),(R Z2692 u50 50)⟩,⟨Z3585,Z7555,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7596 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z4700 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5582,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u53 Z2736 53),Z7041,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3861,Z7721,(R u1 Z192 1)⟩,⟨Z1134,(R (R Z5145 u103 103) u124 124),Z1134,Z1134⟩,⟨Z1945,(R (R Z5814 u107 107) u124 124),Z1945,Z1945⟩,⟨Z2900,(R Z7188 u80 80),Z2900,Z2900⟩⟩,⟨⟨Z440,Z4239,(R Z7826 u64 64),Z440⟩,⟨Z1308,(R Z5307 u124 124),Z1308,Z1308⟩,⟨(R u106 Z2166 106),Z6545,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3179 u64 64),(R (R Z7306 u64 64) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4478 u107 107),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1518,(R Z5443 u103 103),Z1518,Z1518⟩,⟨(R u48 Z2469 48),Z6844,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3427,(R (R Z7458 u47 47) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,(R Z7630 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z4729,Z1023,Z1023⟩,⟨Z1794,(R Z5678 u107 107),Z1794,Z1794⟩,⟨(R u53 Z2762 53),(R Z7075 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z264,Z3884,Z7743,Z264⟩,⟨Z1167,(R Z5191 u124 124),Z1167,Z1167⟩,⟨Z1969,(R Z5866 u124 124),Z1969,Z1969⟩,⟨(R u57 Z2920 57),(R Z7214 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4298 u90 90),Z7844,(R u4 Z551 4)⟩,⟨Z1370,(R (R Z5331 u90 90) u107 107),Z1370,Z1370⟩,⟨(R Z2210 u47 47),(R Z6680 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3243,(R Z7385 u47 47),Z3243,Z3243⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4511,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1568,(R Z5477 u107 107),Z1568,Z1568⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6883 u64 64),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3501,(R (R Z7478 u64 64) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3762,(R Z7666 u64 64),(R u4 Z144 4)⟩,⟨Z1081,(R Z5080 u90 90),Z1081,Z1081⟩,⟨(R u4 Z1838 4),(R (R Z5720 u103 103) u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),(R Z7115 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4136,(R Z7765 u64 64),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R Z5219 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,(R Z6160 u47 47),Z2030,Z2030⟩,⟨(R u57 Z3000 57),(R Z7247 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z599,Z4324,Z599,Z599⟩,⟨Z1393,(R (R Z5369 u90 90) u103 103),Z1393,Z1393⟩,⟨Z2313,(R Z6749 u80 80),Z2313,Z2313⟩,⟨Z3325,(R Z7411 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z885,(R Z4546 u103 103),Z885,Z885⟩,⟨Z1594,Z5508,Z1594,Z1594⟩,⟨(R Z2662 u113 113),(R Z6958 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3551,Z7513,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R Z7687 u64 64),(R u68 Z165 68)⟩,⟨Z1114,Z5107,Z1114,Z1114⟩,⟨(R u53 Z1881 53),(R Z5749 u103 103),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2875,(R Z7151 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z392 1),Z4186,(R Z7794 u47 47),(R u1 Z392 1)⟩,⟨Z1231,(R (R Z5259 u103 103) u107 107),Z1231,Z1231⟩,⟨(R (R Z2078 u103 103) u112 112),Z6379,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R Z3074 u64 64),Z7279,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4386 u107 107),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1450,(R Z5410 u90 90),Z1450,Z1450⟩,⟨(R u48 Z2351 48),Z6800,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3376,(R Z7434 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z950,(R Z4613 u107 107),Z950,Z950⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5551 u107 107),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2699,Z7003,Z2699,Z2699⟩,⟨Z3591,(R (R Z7565 u47 47) u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R Z7604 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z4710 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5586,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u117 Z2741 117),(R Z7050 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3868,(R Z7726 u64 64),(R u65 Z207 65)⟩,⟨Z1143,(R Z5163 u107 107),Z1143,Z1143⟩,⟨Z1949,(R Z5829 u124 124),Z1949,Z1949⟩,⟨Z2904,(R Z7194 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4247,(R (R Z7831 u47 47) u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1313,Z5312,Z1313,Z1313⟩,⟨(R u106 Z2173 106),(R Z6560 u47 47),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3183,(R Z7329 u47 47),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z742 79),Z4483,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5451 u124 124),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R Z6855 u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3445,(R Z7463 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,Z7637,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5057 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5684 u124 124),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u117 Z2782 117),(R (R Z7081 u64 64) u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z277,Z3926,Z7749,Z277⟩,⟨Z1177,(R Z5196 u90 90),Z1177,Z1177⟩,⟨Z1973,(R Z5870 u124 124),Z1973,Z1973⟩,⟨(R u57 Z2927 57),(R Z7224 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4302 u90 90) u124 124),(R (R Z7850 u47 47) u64 64),(R u4 Z560 4)⟩,⟨Z1377,(R Z5338 u90 90),Z1377,Z1377⟩,⟨(R Z2215 u47 47),(R Z6716 u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3259,(R Z7391 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z811,(R (R Z4519 u103 103) u107 107),Z811,Z811⟩,⟨(R u96 Z1580 96),Z5483,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2634,Z6904,Z2634,Z2634⟩,⟨Z3527,(R (R Z7483 u47 47) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3787,Z7673,(R u4 Z150 4)⟩,⟨Z1089,(R Z5086 u90 90),Z1089,Z1089⟩,⟨(R u68 Z1854 68),(R (R Z5724 u103 103) u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),Z7122,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4148 u103 103),Z7776,(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),(R Z5226 u107 107),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2035 48),Z6253,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z3010 57),Z7252,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4354,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1398,(R (R Z5382 u90 90) u107 107),Z1398,Z1398⟩,⟨Z2320,(R Z6763 u64 64),Z2320,Z2320⟩,⟨Z3337,(R (R Z7420 u47 47) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u114 Z897 114),(R Z4551 u103 103),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u79 Z1598 79),Z5527,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2671,Z6972,Z2671,Z2671⟩,⟨Z3570,(R Z7530 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R Z7696 u64 64),(R u68 Z169 68)⟩,⟨Z1118,Z5113,Z1118,Z1118⟩,⟨(R u117 Z1905 117),(R Z5791 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2883 u64 64),Z7161,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4196,(R Z7805 u47 47),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R Z5266 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u112 112),Z6453,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7284 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4406,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1473,(R (R Z5415 u90 90) u124 124),Z1473,Z1473⟩,⟨(R u106 Z2380 106),(R Z6817 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3384,(R Z7439 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z958,(R Z4618 u107 107),Z958,Z958⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z5557 u107 107),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u53 Z2721 53),Z7022,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3596,Z7573,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34255 ok34255)
