import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32680 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309881) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 1144046255808168048) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 140750239850558) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 7674638256163890004000) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1253521) (lf 3506539) (lf 1253521) (lf 1253521)) (node (lf 25841409253391) (lf 8855401021365870575662) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624729743) (lf 999881590177972238) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 122060555976740) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 963865986829303854) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 8486484170782192386124) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 7010501419716539875348) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 140752253812792) (lf 1728691) (lf 1728691))) (node (node (lf 14832279693) (lf 1080981567239487574) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 9372026979807314968678) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 999903580947726358) (lf 15101305037) (lf 15101305037)) (node (lf 17249067233) (lf 1153049062452035672) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 8855247897879028072492) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 6493920523659648335884) (lf 6107521091) (lf 6107521091)) (node (lf 108807751488355205487591464) (lf 7674701306558673305632) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904807) (lf 1080959576134516782) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843418129) (lf 999887087736193038) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958063) (lf 1153029267886997542) (lf 1958063) (lf 1958063))) (node (node (lf 12147925139) (lf 1144009971790233646) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 1135019264605880396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 999903580813508628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 14899970108) (lf 8523800679) (lf 8523800679))) (node (node (lf 1288063580436119574) (lf 1035947770123173978) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 17248493745) (lf 855765299705135124) (lf 17248493745) (lf 17248493745)) (node (lf 193520556769312) (lf 140752253534230) (lf 193520556769312) (lf 193520556769312)) (lf 3260681))) (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 9371909854331165917228) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1153011673955860492) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 1153040262600785952) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 8486466143189543338036) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579145) (lf 7969849201842958352398) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 140749300006960) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214797333) (lf 98964972961844) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287270038) (lf 9298239994716249522262) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8120901657) (lf 7010456384819777716246) (lf 8120901657) (lf 8120901657)) (node (lf 2056411) (lf 8560262132181328658494) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 1035951066443415557) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 138003608764448) (lf 14161633475) (lf 14161633475)) (node (lf 141302345474257) (lf 1153012774407028762) (lf 141302345474257) (lf 141302345474257)) (lf 3227927))) (node (node (node (lf 335877) (lf 3375457) (lf 335877) (lf 335877)) (node (lf 97318390292621) (lf 9372026947921477763116) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 990910674673270796) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389533805) (lf 972867685371576356) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 1008900883591462956) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 9298194940028278063156) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 1044957168870948878) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 1153049059767681072) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 1080976068271767557) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 9372026973210245202010) (lf 1515673) (lf 1515673)) (node (lf 122610379350227) (lf 999889287296352278) (lf 122610379350227) (lf 122610379350227)) (node (lf 210015244697710) (lf 999917877820325958) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12148088997) (lf 126452763656294) (lf 12148088997) (lf 12148088997)) (node (lf 12027736550504384708614) (lf 140754334187576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580613) (lf 1153035864151556122) (lf 16443580613) (lf 16443580613)) (lf 3326247)))) (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 139646433427463) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 140754334384208) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365787996358) (lf 8560081971703559094304) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1646745) (lf 3408241) (lf 1646745) (lf 1646745)) (node (lf 91277957880799342247591950) (lf 8265123225404600696878) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040648847) (lf 6789095451536813932558) (lf 16040648847) (lf 16040648847)) (node (lf 8523735143) (lf 7969786164642314584102) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 1008901983103090734) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 9371927886321861476428) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110882003) (lf 1153011674492731412) (lf 122610110882003) (lf 122610110882003)) (node (lf 991349) (lf 120959030247484) (lf 991349) (lf 991349))) (node (node (lf 120956615032972) (lf 117656670634070) (lf 120956615032972) (lf 120956615032972)) (node (lf 8523341871) (lf 1135039055815180400) (lf 8523341871) (lf 8523341871)) (node (lf 123710025195735) (lf 990900779739562006) (lf 123710025195735) (lf 123710025195735)) (node (lf 1157564759124345056) (lf 140753059430504) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 7896125292435443646508) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 999881590043754508) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404873) (lf 1153025968949411872) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 1144009971320422446) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226405969936) (lf 999890386271125518) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 8560226090190170095654) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5838675991) (lf 918833285130780679) (lf 5838675991) (lf 5838675991)) (node (lf 12819308711) (lf 8855419057754612645974) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002144061472918) (lf 999913476418306068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 140753058463804) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509830169) (lf 1080983766396960858) (lf 6509830169) (lf 6509830169)) (node (lf 140750240546992) (lf 138003608682518) (lf 140750240546992) (lf 140750240546992)) (node (lf 123710025212113) (lf 6493974574551758274586) (lf 123710025212113) (lf 123710025212113)) (lf 3244301))) (node (node (node (lf 319495) (lf 3408215) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 9298140892434703007788) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124496039062568972) (lf 999895883695128588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958125) (lf 1044957170078908448) (lf 1958125) (lf 1958125))) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (node (lf 11216124826914795094032) (lf 9371909858729212428340) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353737) (lf 1153029266276384782) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314353) (lf 1153025970023153712) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5972959257) (lf 1135006071070359604) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 9372081014206750490710) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 1153006177068728342) (lf 123709622509721) (lf 123709622509721)) (node (lf 208915598835772) (lf 140752253861950) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 29140078338083) (lf 123154362990688) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 855775195309785126) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709622460577) (lf 999900282681229338) (lf 123709622460577) (lf 123709622460577)) (lf 3178785))) (node (node (node (lf 598041) (lf 3490145) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 7527082325669036064814) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 140752253452300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 1153025969217847332) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456911) (lf 1080958477629521964) (lf 11879456911) (lf 11879456911)) (node (lf 417827) (lf 9372026952319524274228) (lf 417827) (lf 417827)) (node (lf 981902380672499858) (lf 6789077440436839301140) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 122058139205688) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 112159112495180) (lf 14698111123) (lf 14698111123)) (node (lf 4228358171) (lf 8855473106447699329120) (lf 4228358171) (lf 4228358171)) (node (lf 122610245066907) (lf 990888685111476246) (lf 122610245066907) (lf 122610245066907)) (node (lf 1720444884563640382) (lf 1044957172629045318) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 56628003282983) (lf 1135033558256893959) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430036163) (lf 114355853721660) (lf 14430036163) (lf 14430036163)) (node (lf 16443285669) (lf 140752253567002) (lf 16443285669) (lf 16443285669)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 6641611587432091074604) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 140751984681048) (lf 14027399365) (lf 14027399365)) (node (lf 1108016365720617126) (lf 999900283083882528) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812045835) (lf 3506545) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 9371927869829187059758) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074081079438) (lf 999883789201260558) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114734831) (lf 999900283486535718) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161207443) (lf 1080959575597105159) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 9298167931624653324364) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 792714902304587796) (lf 122610110881943) (lf 122610110881943)) (node (lf 958517) (lf 140750642249788) (lf 958517) (lf 958517))) (node (node (lf 4228128795) (lf 1135024762902249558) (lf 4228128795) (lf 4228128795)) (node (lf 17114325167) (lf 16845135932) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 999913476552523798) (lf 14967070935) (lf 14967070935)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 8855355984270085161004) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 1153006176397639692) (lf 1663115) (lf 1663115)) (node (lf 1080992019110232232) (lf 1153030366995988512) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 8265060178308352278580) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948557) (lf 999895883829346318) (lf 16174948557) (lf 16174948557)) (node (lf 13577312604388730732592) (lf 140752253665318) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14429659287) (lf 981883680853491719) (lf 14429659287) (lf 14429659287)) (node (lf 12819259543) (lf 8486511197877514797142) (lf 12819259543) (lf 12819259543)) (node (lf 8120901719) (lf 122060555845652) (lf 8120901719) (lf 8120901719)) (node (lf 2023639) (lf 1153030369009254462) (lf 2023639) (lf 2023639))) (node (node (lf 15100813465) (lf 119855828107354) (lf 15100813465) (lf 15100813465)) (node (lf 140749837828256) (lf 138003608715290) (lf 140749837828256) (lf 140749837828256)) (node (lf 141302345490649) (lf 7969714100451206758426) (lf 141302345490649) (lf 141302345490649)) (lf 3162383))) (node (node (node (lf 1368199) (lf 3277145) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1008900882584829996) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 972854491232043020) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 6789194542823244169252) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 138547391594503) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 9298140896832749518900) (lf 11879702697) (lf 11879702697)) (node (lf 712787) (lf 8560226076996030562318) (lf 712787) (lf 712787)) (node (lf 9445818464107210014896) (lf 999913478297354288) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416393367) (lf 1144013270459334708) (lf 12416393367) (lf 12416393367)) (node (lf 1405189058262892584) (lf 9298167939321234718810) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 119311374549144) (lf 7010483406417541988374) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224719069) (lf 1153030369411907652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773132748219717271556) (lf 1135030260460388448) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 918844288368394372) (lf 855780692867924016) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746397716005126304) (lf 972862187813437466) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178789))) (node (node (node (lf 1187975) (lf 3424615) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 9297969756748374245422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989003) (lf 5682272792713718054926) (lf 14966989003) (lf 14966989003)) (node (lf 16175177933) (lf 1153029267752779812) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 1144008871808172037) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 8043744298613848326220) (lf 12148170899) (lf 12148170899)) (node (lf 1531287650886631492) (lf 1153006176934510612) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 2056437) (lf 999907981276004408) (lf 2056437) (lf 2056437))) (node (node (lf 10805797005) (lf 1144026463994478597) (lf 10805797005) (lf 10805797005)) (node (lf 1414164371881672730) (lf 1080987063925211232) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 9224371956933029609626) (lf 1153022669743390742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106334) (lf 1153040265822011472) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10847144904496058220550) (lf 131950321795184) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 14898978876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134155989450916) (lf 6789140497428692369440) (lf 134155989450916) (lf 134155989450916)) (lf 3260721)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 7896017206044386557996) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 17181925596) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 972865486348320800) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 9371954891426951331886) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 7010483402019495477262) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 140748628918310) (lf 1958119) (lf 1958119))) (node (node (lf 1220629) (lf 95666572296238) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 9371981929517390020684) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1153022669609173012) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 140751447654460) (lf 2023543) (lf 2023543))) (node (node (lf 1812127759) (lf 1008926169741606919) (lf 1812127759) (lf 1812127759)) (node (lf 12819243169) (lf 78071969841166) (lf 12819243169) (lf 12819243169)) (node (lf 1144037465621479638) (lf 8560262110191096102934) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3383707))) (node (node (node (lf 565253) (lf 3244369) (lf 565253) (lf 565253)) (node (lf 352267) (lf 8265105209906579554348) (lf 352267) (lf 352267)) (node (lf 44535388921925) (lf 7231862344203410636812) (lf 44535388921925) (lf 44535388921925)) (node (lf 892971) (lf 8560226086891635212320) (lf 892971) (lf 892971))) (node (node (lf 11611021453) (lf 3506557) (lf 11611021453) (lf 11611021453)) (node (lf 26941189365801) (lf 9298077846437966217268) (lf 26941189365801) (lf 26941189365801)) (node (lf 16175079633) (lf 972855590743670798) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363505) (lf 8560118009296671146032) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677910037) (lf 1035926877187244037) (lf 1677910037) (lf 1677910037)) (node (lf 16577454231) (lf 9371954913417183887446) (lf 16577454231) (lf 16577454231)) (node (lf 6510288969) (lf 5903651740395191353366) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466033208) (lf 8560226103384309628990) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2617548835) (lf 1135026961925505114) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 87967574491168) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 999889287564787738) (lf 141302345490593) (lf 141302345490593)) (lf 3277077))) (node (node (node (lf 204807) (lf 3473755) (lf 204807) (lf 204807)) (node (lf 90673421184014633310388236) (lf 9298194935630231552044) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 999903580276637708) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056363) (lf 1153018272636338212) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 810742499852582956) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 9298167918430513791028) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 8560262105793049591822) (lf 6107619411) (lf 6107619411)) (node (lf 9445818463007429755056) (lf 1153040263674527792) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416458905) (lf 1008918475777507404) (lf 12416458905) (lf 12416458905)) (node (lf 1515701) (lf 9298194960918998990938) (lf 1515701) (lf 1515701)) (node (lf 190221619183642) (lf 990879889018322966) (lf 190221619183642) (lf 190221619183642)) (node (lf 1153060609606975708) (lf 140752388128836) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11611185315) (lf 1080990361923141637) (lf 11611185315) (lf 11611185315)) (node (lf 12027664485213765386246) (lf 101161714024504) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 811075) (lf 999903581216161818) (lf 811075) (lf 811075)) (lf 3309861))) (node (node (node (lf 1187973) (lf 3342697) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 8855355985369596788782) (lf 1433647) (lf 1433647)) (node (lf 16040845521) (lf 7010438366023221690382) (lf 16040845521) (lf 16040845521)) (node (lf 1941677) (lf 999913477492047908) (lf 1941677) (lf 1941677))) (node (node (lf 7674638256168252850316) (lf 810743599364210734) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286643) (lf 963882478497087564) (lf 33538930286643) (lf 33538930286643)) (node (lf 1531287650483863572) (lf 990879888884105236) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2023635) (lf 990910677626060856) (lf 2023635) (lf 2023635))) (node (node (lf 14832328845) (lf 1008923973335646294) (lf 14832328845) (lf 14832328845)) (node (lf 8389107765) (lf 1144037459111116896) (lf 8389107765) (lf 8389107765)) (node (lf 15101305051) (lf 140747555176470) (lf 15101305051) (lf 15101305051)) (node (lf 141304359002337) (lf 122060556402776) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15503532199) (lf 1135039055815114759) (lf 15503532199) (lf 15503532199)) (node (lf 5973286983) (lf 17180680252) (lf 5973286983) (lf 5973286983)) (node (lf 65427854647335) (lf 999890387479085088) (lf 65427854647335) (lf 65427854647335)) (lf 3178809))))) (node (node (node (node (node (lf 90119) (lf 3326265) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 138547391594616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 138003609075782) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 7969786161343779700768) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1384593) (lf 3539307) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 963865985822670894) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966939791) (lf 1153003977508569102) (lf 14966939791) (lf 14966939791)) (node (lf 7584211047) (lf 140752253648932) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 981880382318559239) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 8855419052257054507084) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788998) (lf 7674584206371291693076) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1126035163149123762) (lf 140752388030520) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 87971266199692) (lf 1080981565829988359) (lf 87971266199692) (lf 87971266199692)) (node (lf 516143) (lf 1135033558257041510) (lf 516143) (lf 516143)) (node (lf 16980386013) (lf 1153025968278323222) (lf 16980386013) (lf 16980386013)) (node (lf 17249050865) (lf 127558248792168) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 810742498980167724) (lf 12416524453) (lf 12416524453)) (node (lf 6107521035) (lf 6789068428839538032652) (lf 6107521035) (lf 6107521035)) (node (lf 13282196226605859799080) (lf 7969849211738563002400) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 9298239972726016966702) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 8560009904213916385294) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 999907980068044838) (lf 1974385) (lf 1974385))) (node (node (lf 12147957909) (lf 1144009971924451374) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 1144026463994839116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 1153025968144105492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 17181671484) (lf 8523800663) (lf 8523800663))) (node (node (lf 1288063580436119566) (lf 1080983764853276677) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 17248493729) (lf 138003608666132) (lf 17248493729) (lf 17248493729)) (node (lf 193520556703776) (lf 1044957169407819798) (lf 193520556703776) (lf 193520556703776)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 8265123224305089069100) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 1153012773467504652) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811051) (lf 122060555943968) (lf 811051) (lf 811051))) (node (node (lf 3154255887) (lf 3441023) (lf 3154255887) (lf 3154255887)) (node (lf 62125695672337) (lf 8855401024664405458996) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353741) (lf 990896381156114446) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347121) (lf 7969849220534656024624) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825410069) (lf 98964099989511) (lf 3825410069) (lf 3825410069)) (node (lf 1107986675349635222) (lf 9372026971011221946454) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769417) (lf 7969687076654419230742) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 1153040264614051902) (lf 2072701) (lf 2072701))) (node (node (lf 12013887651) (lf 1035951068658057312) (lf 12013887651) (lf 12013887651)) (node (lf 945866985711370435) (lf 140754333990944) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123709890896033) (lf 7969786158045244817434) (lf 123709890896033) (lf 123709890896033)) (lf 3277079))) (node (node (node (lf 335889) (lf 3408225) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 1135001672419835948) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 999917873928011788) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 122056797028388) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 1035922479140667397) (lf 5436219409) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 9371981916323250487348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 140752387686414) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 855785088431390776) (lf 974931) (lf 974931))) (node (node (lf 221203) (lf 1080976069681348684) (lf 221203) (lf 221203)) (node (lf 12416622761) (lf 1135026961187274842) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350219) (lf 1153011674626949142) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884563640382) (lf 8560262136579375169606) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12148121765) (lf 126452897874022) (lf 12148121765) (lf 12148121765)) (node (lf 14430052551) (lf 104460248924220) (lf 14430052551) (lf 14430052551)) (node (lf 16443580581) (lf 999917874867535898) (lf 16443580581) (lf 16443580581)) (lf 3375405)))) (node (node (node (node (lf 286731) (lf 3473723) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 139647037456504) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 138003475005528) (lf 14027399367) (lf 14027399367)) (node (lf 1108016365787996326) (lf 1153018272367902752) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1646761) (lf 3441009) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 8855419035764380090414) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845455) (lf 7010456380421731205134) (lf 16040845455) (lf 16040845455)) (node (lf 7449927727) (lf 999895885439959078) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 1035923578652311557) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 8486511192379956658252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 999890386673778708) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 122058541875260) (lf 8121131061) (lf 8121131061))) (node (node (lf 120957017686156) (lf 117656804851798) (lf 120957017686156) (lf 120957017686156)) (node (lf 1564847) (lf 1144046255204139120) (lf 1564847) (lf 1564847)) (node (lf 15101321435) (lf 999907978994302998) (lf 15101321435) (lf 15101321435)) (lf 3162371))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 8043699245025388494892) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1153003977374351372) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 990899680899006496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 9372080992216517935150) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716473473078722576) (lf 1153012773601722382) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992432) (lf 990910676418101286) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5838659603) (lf 918833289090400308) (lf 5838659603) (lf 5838659603)) (node (lf 12819308695) (lf 981902374564741206) (lf 12819308695) (lf 12819308695)) (node (lf 9076798001593970114710) (lf 1153035863748902932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089207) (lf 999906882167013438) (lf 2089207) (lf 2089207))) (node (node (lf 6509830161) (lf 119854821228549) (lf 6509830161) (lf 6509830161)) (node (lf 140750240546976) (lf 140754333909014) (lf 140750240546976) (lf 140750240546976)) (node (lf 141302345490653) (lf 6789122479731647971354) (lf 141302345490653) (lf 141302345490653)) (lf 3260685))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 9371927868729675431980) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124497688531337228) (lf 1153018271025725452) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056429) (lf 140752387833888) (lf 2056429) (lf 2056429))) (node (node (lf 11745222795) (lf 117656804573189) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914660876304) (lf 8265123228703135580212) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353681) (lf 990900779202691086) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 1153029268558086192) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5973155865) (lf 1135006070465789959) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119913) (lf 8486511200076538052698) (lf 66524279119913) (lf 66524279119913)) (node (lf 123159866687688) (lf 6493974572352735019030) (lf 123159866687688) (lf 123159866687688)) (node (lf 208915598770236) (lf 1044957172092174398) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 29140078370853) (lf 1135030259721961477) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495683) (lf 138003608813606) (lf 13490495683) (lf 13490495683)) (node (lf 141302345375905) (lf 1153022670011826202) (lf 141302345375905) (lf 141302345375905)) (lf 3211553))) (node (node (node (lf 598057) (lf 3514795) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 8264952088618760306734) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 140752387670028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 7969876235535350530084) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940559) (lf 94566926450732) (lf 14026940559) (lf 14026940559)) (node (lf 417811) (lf 1135006070466347060) (lf 417811) (lf 417811)) (node (lf 5973368901) (lf 999881590580625428) (lf 5973368901) (lf 5973368901)) (node (lf 679987) (lf 140749836877880) (lf 679987) (lf 679987))) (node (node (lf 14698111115) (lf 112159246712908) (lf 14698111115) (lf 14698111115)) (node (lf 4094058523) (lf 1035951067651424352) (lf 4094058523) (lf 4094058523)) (node (lf 122610245001371) (lf 999895884366217238) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953183) (lf 140752388145222) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 56628003266595) (lf 1135033558995271782) (lf 56628003266595) (lf 56628003266595)) (node (lf 15503777987) (lf 118753900298300) (lf 15503777987) (lf 15503777987)) (node (lf 134156258181316) (lf 1044957169676255258) (lf 134156258181316) (lf 134156258181316)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 783720901215895596) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 140754334449752) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 8560118000500578123808) (lf 1908841) (lf 1908841))) (node (node (lf 1812062219) (lf 3539313) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155307) (lf 8855446057362144362542) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071978771065159822) (lf 1153006176531857422) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974511) (lf 8560118003799113007142) (lf 1974511) (lf 1974511))) (node (node (lf 12013756563) (lf 1080959577141149742) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 9371954907919625748556) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1153018271562596372) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072821) (lf 140750776483900) (lf 2072821) (lf 2072821))) (node (node (lf 2214780943) (lf 1144031962157006934) (lf 2214780943) (lf 2214780943)) (node (lf 12819308721) (lf 76972458213388) (lf 12819308721) (lf 12819308721)) (node (lf 140202699612375) (lf 1153035863883120662) (lf 140202699612375) (lf 140202699612375)) (lf 3326211))) (node (node (node (lf 106501) (lf 3440973) (lf 106501) (lf 106501)) (node (lf 368683) (lf 918828890037256236) (lf 368683) (lf 368683)) (node (lf 14698504387) (lf 990879888347234316) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 7969930276531855818784) (lf 909421) (lf 909421))) (node (node (lf 9887797121270329483268) (lf 3416479) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715618958) (lf 8486421107193269551156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 1153018271159943182) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074449) (lf 140752387883046) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642899) (lf 981883683873701940) (lf 14429642899) (lf 14429642899)) (node (lf 12013854871) (lf 8855446079352376918102) (lf 12013854871) (lf 12013854871)) (node (lf 5973401625) (lf 140752253517844) (lf 5973401625) (lf 5973401625)) (node (lf 66527500640313) (lf 7969930293024530235454) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319057) (lf 1135026961187028997) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 140754333941786) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 990879889286758426) (lf 123710025179297) (lf 123710025179297)) (lf 3244303))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 9298167914032467279916) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 122055186415628) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 792723698397610020) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 139647037456389) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 9371927873127721943092) (lf 11879702673) (lf 11879702673)) (node (lf 745555) (lf 1153035863346249742) (lf 745555) (lf 745555)) (node (lf 8892402629997261095088) (lf 1153035865627951152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563877015) (lf 963882479369502796) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 9371954915616207143002) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 7231844335302459260950) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224653533) (lf 990910678431367236) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10773132750418941878276) (lf 1144037459580928096) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1630279) (lf 882802290632196144) (lf 1630279) (lf 1630279)) (node (lf 9445746397715736690848) (lf 140747823611930) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195173))) (node (node (node (lf 1253511) (lf 3457383) (lf 1253511) (lf 1253511)) (node (lf 1062946280693907596) (lf 9371756733043346669614) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027415695) (lf 5903633721598635327502) (lf 14027415695) (lf 14027415695)) (node (lf 16175177901) (lf 999907979933827108) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 1144008872278605868) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 8265105227498765598796) (lf 1466531) (lf 1466531)) (node (lf 1531272257321074708) (lf 6051252713483388846100) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2007251) (lf 1153030368606601272) (lf 2007251) (lf 2007251))) (node (node (lf 14832378011) (lf 1144026463994478599) (lf 14832378011) (lf 14832378011)) (node (lf 1414163271698956314) (lf 9298240000213807661152) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 9224362949183415074970) (lf 855766396733718550) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106302) (lf 122060556337232) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10847144907794660253702) (lf 131950456012912) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 16846143548) (lf 1646665) (lf 1646665)) (node (lf 134156257886372) (lf 738678303845810208) (lf 134156257886372) (lf 134156257886372)) (lf 3309873)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 8043591158634331406380) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 17181925598) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 120957016965152) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3506547) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 8855473078959908634670) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395977) (lf 7674566188674247294990) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 999903582021468198) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556941843) (lf 1135002772535476270) (lf 3556941843) (lf 3556941843)) (node (lf 828761849185206420) (lf 1080976068808933452) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976533143) (lf 855765297222090772) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 120960775290940) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228079639) (lf 1008926172358901850) (lf 4228079639) (lf 4228079639)) (node (lf 17248542897) (lf 138003608616974) (lf 17248542897) (lf 17248542897)) (node (lf 1843297) (lf 1153040261929697302) (lf 1843297) (lf 1843297)) (lf 3178761))) (node (node (node (lf 1155205) (lf 3260753) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 8855401020266358947884) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 7969732107153134878732) (lf 44535388921869) (lf 44535388921869)) (node (lf 909411) (lf 1153035864554209312) (lf 909411) (lf 909411))) (node (node (lf 13758505101) (lf 3539325) (lf 13758505101) (lf 13758505101)) (node (lf 62125695688749) (lf 9371864822732938641460) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206673) (lf 122055320633358) (lf 15101206673) (lf 15101206673)) (node (lf 132507191877809) (lf 1153022671488221232) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797335) (lf 1035926879268028468) (lf 2214797335) (lf 2214797335)) (node (lf 16577257623) (lf 1035945570093285462) (lf 16577257623) (lf 16577257623)) (node (lf 8120967257) (lf 6493947550754970746902) (lf 8120967257) (lf 8120967257)) (node (lf 13872496542763149099064) (lf 1153035866567475262) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11208532131) (lf 1144034160575987717) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 855771896774901792) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 1153011674895384602) (lf 123709890961617) (lf 123709890961617)) (lf 3293461))) (node (node (node (lf 335879) (lf 3490139) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651596) (lf 9371981911925203976236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1153025967607234572) (lf 121510062301325) (lf 121510062301325)) (node (lf 1663147) (lf 7010591500505180471332) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 918828890909671468) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 9371954894725486215220) (lf 16174686381) (lf 16174686381)) (node (lf 5839151171) (lf 1153040261392826382) (lf 5839151171) (lf 5839151171)) (node (lf 974965) (lf 122060556075056) (lf 974965) (lf 974965))) (node (node (lf 14563942553) (lf 1035940071326973957) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 9371981937213971415130) (lf 12416622761) (lf 12416622761)) (node (lf 190221619118106) (lf 999887088273063958) (lf 190221619118106) (lf 190221619118106)) (node (lf 1153060609606910172) (lf 1153049061109858372) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12148056227) (lf 1080990363332509798) (lf 12148056227) (lf 12148056227)) (node (lf 12027736542807803314182) (lf 138001057808440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811043) (lf 1153025968546758682) (lf 811043) (lf 811043)) (lf 3162407))) (node (node (node (lf 1253509) (lf 3359083) (lf 1253509) (lf 1253509)) (node (lf 26941189349391) (lf 918829989548884014) (lf 26941189349391) (lf 26941189349391)) (node (lf 14966988943) (lf 7674521152677973508110) (lf 14966988943) (lf 14966988943)) (node (lf 16980484301) (lf 990910676283883556) (lf 16980484301) (lf 16980484301))) (node (node (lf 1204243) (lf 810743599498428462) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 9298122895628379537484) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650886516756) (lf 999887088138846228) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2023603) (lf 999917876880801848) (lf 2023603) (lf 2023603))) (node (node (lf 10805747853) (lf 1035945568885194757) (lf 10805747853) (lf 10805747853)) (node (lf 8389107757) (lf 9372081019704308629600) (lf 8389107757) (lf 8389107757)) (node (lf 139103053766861) (lf 7674701301061115166742) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249067261) (lf 1044956074325377112) (lf 17249067261) (lf 17249067261))) (node (node (lf 11745419427) (lf 1135039056553410672) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 17181925436) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 8560036935707285307424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211577))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 138547525812344) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 138003474939984) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 990888685782564896) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646737) (lf 3285391) (lf 1646737) (lf 1646737)) (node (lf 61026049777679) (lf 9298122879135705120814) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845511) (lf 5903651735997144842254) (lf 16040845511) (lf 16040845511)) (node (lf 8523751535) (lf 140752387866660) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 981880385338818606) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 981896877006602316) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788950) (lf 990882087907393556) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007157) (lf 1153049060304551992) (lf 2007157) (lf 2007157))) (node (node (lf 120957017735316) (lf 1080981567373705302) (lf 120957017735316) (lf 120957017735316)) (node (lf 8523341871) (lf 1144040757646000230) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 999906879482658838) (lf 16980353229) (lf 16980353229)) (node (lf 17249050849) (lf 17181688028) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 9297969755648862617644) (lf 15637749925) (lf 15637749925)) (node (lf 1679563) (lf 666609714691473420) (lf 1679563) (lf 1679563)) (node (lf 16175145191) (lf 990896382364074016) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624369291) (lf 3424633) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904783) (lf 9372026949020989390894) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192721) (lf 1153009475066789902) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 990906278371524646) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 810731505810817156) (lf 918833285130780677) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296204436) (lf 9372081008709192351820) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571222) (lf 1153029266679037972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 127558247841852) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288063580033433614) (lf 1080983766262743130) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 17248428193) (lf 140754333892628) (lf 17248428193) (lf 17248428193)) (node (lf 1585320401054597152) (lf 140752387751958) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326217))) (node (node (node (lf 122887) (lf 3490133) (lf 122887) (lf 122887)) (node (lf 783720904639398026) (lf 8855419034664868462636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12248998395249496195084) (lf 792710504258076684) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 614443) (lf 1044956070567280672) (lf 614443) (lf 614443))) (node (node (lf 3154239499) (lf 3473791) (lf 3154239499) (lf 3154239499)) (node (lf 11215841098488869093392) (lf 963869284357554228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 999903580410855438) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 990896383437815856) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893717) (lf 98965107179572) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287171734) (lf 1135024762164019286) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103972048137830297584074776) (lf 990876590483390486) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 208915598835820) (lf 122060556189758) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 801734203301724323) (lf 1080987064931844192) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1613893) (lf 90166597746724) (lf 1613893) (lf 1613893)) (node (lf 141302345474209) (lf 999895884634652698) (lf 141302345474209) (lf 141302345474209)) (lf 3293463))) (node (node (node (lf 598033) (lf 3440993) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 1144008871808794668) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1153040261258608652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 140748494700580) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 1035922479140667399) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 1080962874669400116) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1153049057485979662) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 972878680487854136) (lf 974899) (lf 974899))) (node (node (lf 221195) (lf 1080976068271767559) (lf 221195) (lf 221195)) (node (lf 12416622745) (lf 1144034160576233562) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 999890386807996438) (lf 122610379350171) (lf 122610379350171)) (node (lf 210015244697662) (lf 1153040265150922822) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 6641602578041397330052) (lf 1135033558256893957) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 107758783856700) (lf 15503794375) (lf 15503794375)) (node (lf 15637979301) (lf 1153040262198132762) (lf 15637979301) (lf 15637979301)) (lf 3457325)))) (node (node (node (node (lf 286739) (lf 3506491) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 1144052852743716988) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 122060287008856) (lf 14564270279) (lf 14564270279)) (node (lf 1071984270166769830) (lf 828750296393383968) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7379454317793767374980) (lf 3457393) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 981880384332185646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159878) (lf 7969687072256372719630) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523735087) (lf 8560081975002093977638) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 1035923580867362862) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 8855446073854818779212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 1153012774004375572) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024117) (lf 140750239547452) (lf 1024117) (lf 1024117))) (node (node (lf 2214813719) (lf 1135024762768031830) (lf 2214813719) (lf 2214813719)) (node (lf 2089151) (lf 9372081028500401651824) (lf 2089151) (lf 2089151)) (node (lf 15101321431) (lf 1153030366324899862) (lf 15101321431) (lf 15101321431)) (lf 3195139))) (node (node (node (lf 1597603) (lf 3293511) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 8265060173910305767468) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 7969687071156861091852) (lf 1663171) (lf 1663171)) (node (lf 16175145161) (lf 1153029267484344352) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 7896125296833490157620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 7674638246268285353998) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510795824) (lf 999917875672842278) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777027746147745798) (lf 963869285229969460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416508055) (lf 9298140915524447191126) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 999917874464882708) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1153029269497610302) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297089471455625232) (lf 119855693889626) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140750240481440) (lf 84669039607834) (lf 140750240481440) (lf 140750240481440)) (node (lf 123710025212065) (lf 720660606801412122) (lf 123710025212065) (lf 123710025212065)) (lf 3293453))) (node (node (node (lf 1171591) (lf 3473751) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 8486511174787770613804) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 828739301277106188) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 1153049058693939232) (lf 1941707) (lf 1941707))) (node (node (lf 783705509597364358) (lf 126452897726469) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702701) (lf 8855419039062914973748) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609772716176) (lf 1153030365788028942) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419117745) (lf 1153030368069730352) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893333) (lf 1144013270325116980) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119897) (lf 8855446081551400173658) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008925627905540248) (lf 6789122477532624715798) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436585663037500) (lf 140752388079678) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88253503491431971867082756) (lf 1135030260326170720) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 140754334040102) (lf 13758931139) (lf 13758931139)) (node (lf 8302034753247350751392) (lf 855768595756974106) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244321))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 792728653582860428) (lf 8855247898978539700270) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 999880490666328078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974509) (lf 990899681167441956) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 1135001673023848492) (lf 10805715085) (lf 10805715085)) (node (lf 1482931) (lf 1144013269855305780) (lf 1482931) (lf 1482931)) (node (lf 5973368853) (lf 1153003977911222292) (lf 5973368853) (lf 5973368853)) (node (lf 13651122103079349665842) (lf 999903583229427768) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 119857170497674) (lf 1135019265209892940) (lf 119857170497674) (lf 119857170497674)) (node (lf 1414164371881738282) (lf 9298194964217533874272) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 9224371956933029675210) (lf 1153018271696814102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358887647) (lf 1153049061244076102) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10846892702916925472774) (lf 1144040757645852677) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023044291) (lf 14764761148) (lf 127008023044291) (lf 127008023044291)) (node (lf 134156258181284) (lf 140752387784730) (lf 134156258181284) (lf 134156258181284)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 9297942734051098345516) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 16846143708) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 1153022670414479392) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 1008901982096457774) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065127054) (lf 6493974567954688507918) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194287) (lf 1153022670817132582) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 95666438078510) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 8855473095452583051340) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 7010591491709087449108) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 120960238354492) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228128791) (lf 1008926169741606917) (lf 4228128791) (lf 4228128791)) (node (lf 12819308705) (lf 138003608600588) (lf 12819308705) (lf 12819308705)) (node (lf 17114587355) (lf 990910675344359446) (lf 17114587355) (lf 17114587355)) (lf 3416479))) (node (node (node (lf 172037) (lf 3457357) (lf 172037) (lf 172037)) (node (lf 385067) (lf 9298077842039919706156) (lf 385067) (lf 385067)) (node (lf 14698504331) (lf 1153009474932572172) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 990906277968871456) (lf 893027) (lf 893027))) (node (node (lf 11610988683) (lf 3441021) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 8855355988668131672116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 999900281875922958) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074417) (lf 1153049059096592422) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963853893275631750) (lf 1008905281503756340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819161239) (lf 1008923972329013334) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769431) (lf 140752387735572) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 990906279982137406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1843361) (lf 1135026961791287386) (lf 1843361) (lf 1843361)) (node (lf 4765294659) (lf 792721501991600160) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 999887088541499418) (lf 141302345490641) (lf 141302345490641)) (lf 3195157))) (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 9371954890327439704108) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 140746884087820) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 7969786163542802956324) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 783720902088310828) (lf 3288473615) (lf 3288473615)) (node (lf 16174686383) (lf 8855446060660679245876) (lf 16174686383) (lf 16174686383)) (node (lf 680003) (lf 990910674807488526) (lf 680003) (lf 680003)) (node (lf 9445818464107209818288) (lf 990910677089189936) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12416393365) (lf 963882479503720524) (lf 12416393365) (lf 12416393365)) (node (lf 1405189058262794264) (lf 8855473103149164445786) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123159866572952) (lf 7674566193072293806102) (lf 123159866572952) (lf 123159866572952)) (node (lf 9445872513900345131228) (lf 122060556238916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517145063587) (lf 1144037459110920199) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 138003608895536) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445746396616225063072) (lf 7969849208440028119066) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227941))) (node (node (node (lf 1384583) (lf 3211625) (lf 1384583) (lf 1384583)) (node (lf 1062944631225090188) (lf 7896125293534955274286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966988999) (lf 6493929531958414721038) (lf 14966988999) (lf 14966988999)) (node (lf 2072813) (lf 7969930278730879074340) (lf 2072813) (lf 2072813))) (node (node (lf 14027071633) (lf 1144008871808172039) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 8486466156383682871372) (lf 1466515) (lf 1466515)) (node (lf 1531287650886631444) (lf 6789122476433113088020) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 2007219) (lf 999913478834225208) (lf 2007219) (lf 2007219))) (node (node (lf 10403094669) (lf 1144026464598868044) (lf 10403094669) (lf 10403094669)) (node (lf 1414164371210584090) (lf 9372026976508780085344) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 9224371956382669815962) (lf 972859988790181910) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099197104318) (lf 140752254009424) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11342766243) (lf 1135039055815114757) (lf 11342766243) (lf 11342766243)) (node (lf 4899528773) (lf 127550328954940) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 999889287967440928) (lf 1892455) (lf 1892455)) (lf 3326257)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 8264952087519248678956) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1152999579327774732) (lf 1663051) (lf 1663051)) (node (lf 13282160193960348811304) (lf 122056528592928) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403045515) (lf 3539315) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 9298194936729743179822) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 7969714093854136991758) (lf 62127843418185) (lf 62127843418185)) (node (lf 2089199) (lf 1153025969352065062) (lf 2089199) (lf 2089199))) (node (node (lf 10182836929063844724740) (lf 1135002772669693998) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 9298239989218691383372) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653068439) (lf 972858889278554132) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 122060286918716) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228079631) (lf 1035947767908483077) (lf 4228079631) (lf 4228079631)) (node (lf 17248542881) (lf 140754333843470) (lf 17248542881) (lf 17248542881)) (node (lf 53332287299617) (lf 122060555862038) (lf 53332287299617) (lf 53332287299617)) (lf 3211529))) (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 963864886311043116) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 990882087370522636) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 990910676015448096) (lf 909387) (lf 909387))) (node (node (lf 13758734477) (lf 3359103) (lf 13758734477) (lf 13758734477)) (node (lf 62125695688745) (lf 8043744285419708792884) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948497) (lf 140747018305550) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 972874282441343024) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410071) (lf 1080962875541815348) (lf 3825410071) (lf 3825410071)) (node (lf 855785096216887446) (lf 9298194958719975735382) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510288921) (lf 6789095455934860443670) (lf 6510288921) (lf 6510288921)) (node (lf 2072827) (lf 990910678028714046) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 1144034160575987719) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 972865487086747680) (lf 13624729795) (lf 13624729795)) (node (lf 141302345474265) (lf 7969741122048971030554) (lf 141302345474265) (lf 141302345474265)) (lf 3162391))) (node (node (node (lf 598023) (lf 3539291) (lf 598023) (lf 598023)) (node (lf 90673421238057828838834188) (lf 1080958476622889004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 999906878811570188) (lf 130306155323533) (lf 130306155323533)) (node (lf 1126030764565676202) (lf 1153022670682914852) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 5435957261) (lf 918828887084204039) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 8855473082258443518004) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 122060555796494) (lf 6107586627) (lf 6107586627)) (node (lf 958547) (lf 140752253747248) (lf 958547) (lf 958547))) (node (node (lf 14564139161) (lf 1035940073407561804) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 1080983765390327898) (lf 12416622745) (lf 12416622745)) (node (lf 1558295504352788506) (lf 8560009908611962896406) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1139548161054703836) (lf 990906280519008326) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413531813) (lf 1080990363466727526) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 855785090914435128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709701) (lf 999907979262738458) (lf 15906709701) (lf 15906709701)) (lf 3211559))) (node (node (node (lf 1384581) (lf 3391851) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 9298077843139431333934) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040730767) (lf 7969669057857863204878) (lf 16040730767) (lf 16040730767)) (node (lf 16980484269) (lf 999917875538624548) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 918829990421299246) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 9371909871923351961676) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 1153009475469443092) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1153040264211398712) (lf 2056403) (lf 2056403))) (node (node (lf 14832378005) (lf 1035945570965700694) (lf 14832378005) (lf 14832378005)) (node (lf 68723570810925) (lf 1080990362460094566) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853197) (lf 7969849206241004863510) (lf 14832853197) (lf 14832853197)) (node (lf 141304358904033) (lf 140752254074968) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127005338427555) (lf 1144046255673950320) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 972881979761164350) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 1153012774809681952) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227961))))) (node (node (node (node (node (lf 286727) (lf 3391803) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 139646903238776) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 138003609157712) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 999895885037305888) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384601) (lf 3375473) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 9371909855430677545006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966907023) (lf 6493947546356924235790) (lf 14966907023) (lf 14966907023)) (node (lf 7584210991) (lf 6789194543922755797030) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 1008901980485435399) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 9298140910026889052236) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 999889287162134548) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 972881979022753852) (lf 8389599349) (lf 8389599349))) (node (node (lf 120957017735308) (lf 117655797940229) (lf 120957017735308) (lf 120957017735308)) (node (lf 1040447) (lf 9372081023002843512934) (lf 1040447) (lf 1040447)) (node (lf 1135030266232520908) (lf 1153029266813255702) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17248952545) (lf 140753059414120) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 9371756731943835041836) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 999880490532110348) (lf 13758980291) (lf 13758980291)) (node (lf 15638257865) (lf 999903581618815008) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1135002771931463726) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632368042000) (lf 1153011674090078222) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129454063665) (lf 999913477626265638) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 918833288956182580) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 8265123247394833252438) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 999907978860085268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 17181687868) (lf 17114783975) (lf 17114783975))) (node (node (lf 1318945) (lf 1080983764853276679) (lf 1318945) (lf 1318945)) (node (lf 104465954111648) (lf 82470016352278) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212121) (lf 1153049058022850582) (lf 123710025212121) (lf 123710025212121)) (lf 3195149))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 981879284820557868) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386380) (lf 7969786150348663422988) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13355938164704931299370) (lf 140752253616160) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9961448974183116652550) (lf 3506559) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91882494582086001678942224) (lf 9298122882434240004148) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579089) (lf 1153025967741452302) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 999903582692556848) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825475609) (lf 1135006070465789957) (lf 3825475609) (lf 3825475609)) (node (lf 1107989973884518550) (lf 1144031961552978006) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622509769) (lf 999883789738131478) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585663037500) (lf 1044956072580546622) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1351717) (lf 123154228772960) (lf 1351717) (lf 1351717)) (node (lf 5167980613) (lf 91266109374502) (lf 5167980613) (lf 5167980613)) (node (lf 141302345441489) (lf 1153018271965249562) (lf 141302345441489) (lf 141302345441489)) (lf 3490079))) (node (node (node (lf 335897) (lf 3473761) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 9372080991117006307372) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 122060555780108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 999903581887250468) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715087) (lf 1080958477495304236) (lf 10805715087) (lf 10805715087)) (node (lf 434227) (lf 9298239976024551850036) (lf 434227) (lf 434227)) (node (lf 14698569875) (lf 5903633724897170210836) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 120958627577912) (lf 811091) (lf 811091))) (node (node (lf 745499) (lf 1080976069815566412) (lf 745499) (lf 745499)) (node (lf 4228358195) (lf 9372081016405773746266) (lf 4228358195) (lf 4228358195)) (node (lf 121510733373595) (lf 1153012774138593302) (lf 121510733373595) (lf 121510733373595)) (node (lf 210015244632126) (lf 140752253927494) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1368103) (lf 1135033558861054054) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 108858295500860) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613349) (lf 122060555894810) (lf 16443613349) (lf 16443613349)) (lf 3522861)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 1144052852877934716) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 138003609223256) (lf 15638012103) (lf 15638012103)) (node (lf 1108013067185733798) (lf 7674674284960909033504) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 9298140893534214635566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 999913480043151502) (lf 990876589946519566) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194343) (lf 1153018272770555942) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1080959577006932014) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 1008918474770874444) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653084887) (lf 6789194534027151147028) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 120959432949820) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214813711) (lf 1135024762163740679) (lf 2214813711) (lf 2214813711)) (node (lf 17114325167) (lf 1144052852273938552) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 990906277297782806) (lf 17114603743) (lf 17114603743)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8486421102795223040044) (lf 1400875) (lf 1400875)) (node (lf 1794251) (lf 999883789067042828) (lf 1794251) (lf 1794251)) (node (lf 16175145129) (lf 999907979665391648) (lf 16175145129) (lf 16175145129))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 8043699249423435006004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206733) (lf 990888684574605326) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488242360368) (lf 1153040263003439142) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268893331) (lf 981883683739484212) (lf 10268893331) (lf 10268893331)) (node (lf 16577405079) (lf 9371927891819419615318) (lf 16577405079) (lf 16577405079)) (node (lf 6510288983) (lf 1153040261795479572) (lf 6510288983) (lf 6510288983)) (node (lf 2023655) (lf 999907981678657598) (lf 2023655) (lf 2023655))) (node (node (lf 1319065) (lf 119854821228551) (lf 1319065) (lf 1319065)) (node (lf 1153025970560958624) (lf 972862188551864346) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 123710025179345) (lf 7010483408616565243930) (lf 123710025179345) (lf 123710025179345)) (lf 3326221))) (node (node (node (lf 1237127) (lf 3490135) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 8855446056262632734764) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 1153022669072302092) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 1153012775078117412) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 138547525812229) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 981883682867068980) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 990906276760911886) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 990906279042613296) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805780631) (lf 1144013269854748679) (lf 10805780631) (lf 10805780631)) (node (lf 1405154423310975000) (lf 1008926171352268890) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123159866687640) (lf 720658407778156566) (lf 123159866687640) (lf 123159866687640)) (node (lf 1711436585663037500) (lf 1153049060707205182) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10773096719422698307588) (lf 1135030259721961479) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758963909) (lf 96763667513392) (lf 13758963909) (lf 13758963909)) (node (lf 9445746397716005191840) (lf 936833390257602586) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277089))) (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907620) (lf 810743598491795502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 1153002877996924942) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980517101) (lf 999906880422182948) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456909) (lf 1135001673158066220) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 9372080995515052818484) (lf 12148170915) (lf 12148170915)) (node (lf 5973254165) (lf 999883789603913748) (lf 5973254165) (lf 5973254165)) (node (lf 2023669) (lf 1153025970560024632) (lf 2023669) (lf 2023669))) (node (node (lf 10805797013) (lf 1135019265344110668) (lf 10805797013) (lf 10805797013)) (node (lf 1414164371881738266) (lf 9371981940512506298464) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 9224371956933029675162) (lf 999900282412793878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358756543) (lf 990910679236673616) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88859811084653856798556166) (lf 1144040758250029158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 16846127164) (lf 15503909063) (lf 15503909063)) (node (lf 129757942939812) (lf 1153049058291286042) (lf 129757942939812) (lf 129757942939812)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 7527082324569524437036) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 17181671523) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243881) (lf 855771894291857440) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 9298167915131978907694) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770662473870) (lf 6789122473134578204686) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 122056931246118) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 95665565057031) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 9298194953222417596492) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 7969822183543728963604) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007221) (lf 122059749982268) (lf 2007221) (lf 2007221))) (node (node (lf 4228128783) (lf 1008926172224684122) (lf 4228128783) (lf 4228128783)) (node (lf 17248542905) (lf 140754333827084) (lf 17248542905) (lf 17248542905)) (node (lf 17114587351) (lf 999917874599100438) (lf 17114587351) (lf 17114587351)) (lf 3514795))) (node (node (node (lf 303109) (lf 3211601) (lf 303109) (lf 303109)) (node (lf 352291) (lf 9371864818334892130348) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 6493992581253686394892) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 999913477223612448) (lf 893003) (lf 893003))) (node (node (lf 13758472331) (lf 3473789) (lf 13758472331) (lf 13758472331)) (node (lf 1450033) (lf 918833288083767348) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 1153022669206519822) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363537) (lf 828759092486406192) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 1008905281637974068) (lf 1253401) (lf 1253401)) (node (lf 16577454247) (lf 9298167937122211463254) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348761) (lf 1153049057888632852) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164280) (lf 999913479236878398) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813465) (lf 1135026961187028999) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 1130500274231050272) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1153009475872096282) (lf 123710025113761) (lf 123710025113761)) (lf 3227925))) (node (node (node (lf 139271) (lf 3440987) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651620) (lf 8855473077860397006892) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 7969849200743446724620) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 999895885305741348) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 783720902222528556) (lf 5435957263) (lf 5435957263)) (node (lf 11879686313) (lf 1008905280631341108) (lf 11879686313) (lf 11879686313)) (node (lf 679955) (lf 999917874062229518) (lf 679955) (lf 679955)) (node (lf 9445818464106941382832) (lf 999917876343930928) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14563877013) (lf 981896878013235276) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 1035947769116541018) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 190221619183690) (lf 7969714098252183502870) (lf 190221619183690) (lf 190221619183690)) (node (lf 1153060609606975724) (lf 140752253911108) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99517413499043) (lf 1144037459715145824) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687883331) (lf 140754334122032) (lf 56630687883331) (lf 56630687883331)) (node (lf 843875) (lf 990896381961420826) (lf 843875) (lf 843875)) (lf 3260709))) (node (node (node (lf 1646727) (lf 3309929) (lf 1646727) (lf 1646727)) (node (lf 1062946280693858444) (lf 8043699246124900122670) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027382927) (lf 6789077437138304417806) (lf 14027382927) (lf 14027382927)) (node (lf 1941709) (lf 990906278237306916) (lf 1941709) (lf 1941709))) (node (node (lf 14027202705) (lf 1144008872412823596) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 8855401037858544992332) (lf 1482805) (lf 1482805)) (node (lf 12544308436063285182484) (lf 720657308266528788) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2056439) (lf 1153035866164822072) (lf 2056439) (lf 2056439))) (node (node (lf 14832328853) (lf 981902375571374166) (lf 14832328853) (lf 14832328853)) (node (lf 4094074925) (lf 1135030259722158176) (lf 4094074925) (lf 4094074925)) (node (lf 123709890977997) (lf 122055857504278) (lf 123709890977997) (lf 123709890977997)) (node (lf 9408965512754617893054) (lf 140752388227152) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745435815) (lf 1135039056419192944) (lf 11745435815) (lf 11745435815)) (node (lf 5436416071) (lf 138004279394364) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 1153011675298037792) (lf 57731273252903) (lf 57731273252903)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 8486313016404165951532) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 6051198665889813790732) (lf 6107537483) (lf 6107537483)) (node (lf 13282196222757367775272) (lf 140748226265120) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 9371981913024715604014) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 990879888481452046) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 999906880556400678) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268876947) (lf 1144009971319816197) (lf 10268876947) (lf 10268876947)) (node (lf 1098979476296319124) (lf 9372026965513663807564) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116066455) (lf 140747420958740) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 140751984590908) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228046863) (lf 1035947767908483079) (lf 4228046863) (lf 4228046863)) (node (lf 12416589985) (lf 81370504724500) (lf 12416589985) (lf 12416589985)) (node (lf 193520556769360) (lf 1044956069896192022) (lf 193520556769360) (lf 193520556769360)) (lf 3227913))) (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 9298122878036193493036) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 999889286625263628) (lf 59928820162629) (lf 59928820162629)) (node (lf 909355) (lf 999917875270189088) (lf 909355) (lf 909355))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688721) (lf 8265105214304626065460) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085556937) (lf 7674701296663068655630) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 122057602334768) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 1080962875676033076) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287270054) (lf 1080981566367072342) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8120901705) (lf 693636810013884438) (lf 8120901705) (lf 8120901705)) (node (lf 2089211) (lf 999917877283455038) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 1144034161180262490) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 138003474546720) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 999890387076431898) (lf 123709890961569) (lf 123709890961569)) (lf 3211543))) (node (node (node (lf 204805) (lf 3318163) (lf 204805) (lf 204805)) (node (lf 97318390292645) (lf 9298239971626505338924) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1153030365653811212) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 855774093315112996) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 981879285692973100) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 1035926878395613236) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 140752253468686) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 140752387964976) (lf 958515) (lf 958515))) (node (node (lf 7969822190145161576596) (lf 1035940073541779532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515689) (lf 9298239996915272777818) (lf 1515689) (lf 1515689)) (node (lf 1558295504352788506) (lf 1153009475603660822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2089087) (lf 990910678565584966) (lf 2089087) (lf 2089087))) (node (node (lf 11611218085) (lf 126451891093509) (lf 11611218085) (lf 11611218085)) (node (lf 12027736550504451858438) (lf 138003608961080) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906709669) (lf 999913476820959258) (lf 15906709669) (lf 15906709669)) (lf 3309863))) (node (node (node (lf 1646725) (lf 3457387) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 9371864819434403758126) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966939847) (lf 990874390923231246) (lf 14966939847) (lf 14966939847)) (node (lf 15906480301) (lf 1153040262869221412) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 963865986695086126) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834773) (lf 8265123241897275113548) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587207) (lf 6493992585651732906004) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056371) (lf 122060556140600) (lf 2056371) (lf 2056371))) (node (node (lf 14832377997) (lf 1035945571099918422) (lf 14832377997) (lf 14832377997)) (node (lf 1423205656064065580) (lf 9298240003512342544486) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 16980353243) (lf 990896381692985366) (lf 16980353243) (lf 16980353243)) (node (lf 17249067249) (lf 140752388292696) (lf 17249067249) (lf 17249067249))) (node (node (lf 15503515811) (lf 1144046255204073479) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 138003609010238) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 6789194540624220913696) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p32680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c44f88388fab227c3ea509f81d6023284ec1e70685426e0ae808ca1330b8416f808ca12f08cc1bd8370a12b0b3c34a82b0a12704f40a58504a1233e5438686370e89157e1b8908b0abd423e2b9865d09ce139411f908d847a00ba845c80f10322172842c73f0e4e1a5c3b950838b463f1e7e388529097229c425474b8e96421283ac0f701192b7640c880e8e971d2c83a48bd859a0ac2439c88f10e51d2e32f837b0e9622fc457874e8e9708cc1bd8805117a1d2c576838715ba0db283bc52f1efd1d2e3a5864b0c921cac1c687728e9741dc5769083159e422c57286730cde288c575837b04661d2c45788bf100a0e1c7c9508ba0ee2bb4342908b070e1d9a845d08b0cee2ada845d083159e197c81490858cea2baa841c67520ee2bb4326864b15d61d2c8428a230ce62b943c4868521062b1426f85890af215b2844c8bd100a1d8c843c6e506d9421683b8aed04660dec3a590850d0a19b45725085915e22fc402907715da4214372838706d9421645e907715da0e1c3b15083915e22fc45e907715da42063918760a0ef41dc56785950c9619241c68f8aa0f73f2c45750798d560adc15650778ef62bac3a588af117e214c402907714460dec119907920f6165c562907f82ce41f626c8558a0f7192c3248f8aa0f30e047c950778ef62bac3a588af117e214c33f9057156d1d2e32f874b06f641d633c8a22a0e722cc43150718e421a243b0506f885e1972819c869206541b633787830ead41ae2588490a0d310942325067882a02323d0c7a100d941963e687fd913e1ff2400c85f1001418e26c8504a0c319c4367505f8d0a1d8282ec6950da921fe43f8646a0b719cc82cc42f208d1e563ca88b0a04f107c33390268f331e644578746a0af107c7ca50558f022bb2829c4af0b99414633f80bd04e5413e4578744a09b22fc42950338ab6156431e9032a0970fbc7c650498d221dd2434c8bd11821e643ca88af10aa41223cbc79710d141262ad85590c6e1b743a2454f8a5e14122a5c349056e0e9a294c54b0112153a291c5290df2148a823c6930cb94116218842d005d410e3a2902120831c8434487628bff175c2ff503f8d320fbc39686108e9f1c343a7503d9f321d820dbc1b706c20eaa43dc79910f6191a42dc79710b540ee4598854a07310ac213802ea06f1d847e2cfc510a940d643888c2a0671b8c3b05031916e20d64478834a05f1aac444c8b111662222816cf91110d40ae332901f0d561fa445f8886a053107c813c8c10f2a215445e8799115e1d1436e8556a04b1a143b150238e2619d42f65021a02622f2438c8a710e1407e11882bb050d3e5e7cb8646909b21cc447884ca03b1da48078286a037191c42c888f10fd406605e8274a02f134428148318aae111c42988bf106140564299013917e22ba3f5c88f0fd5404611a8385051e1da4807c7eb111e2312806c1050249402e1aa806d0ffe1e8644287a08c070bd4381811106810c9602886030532080a18dc31b0dea0c92804c8ad0f95401e26f856e8213042c084870280c3018c0308091015940163988134a0070bb41a04f8d8e5e3e3268bc6fb0e02148217fcd1705fa0bfc7724d179a3a0be468b5001807a05540464fff8c0e19727fec1bb03ca3fee38b831e9ff30dec4034ff780a208ec11e82029feb086c10c826e85430a847f9c1c104893fc623f8fef07e211d41db84649fdf102420584649fdb1a64212865c9fd7014410e808c9fd3084c1a740018016000410881cc9fcf15ac32e4fe5847619fc7f1c4290cb93f8645687ec9fbf1b1c2664fdd80a6103c0464fdb872e0e4c705487d8dd21b9432385fd10fa22cc43747d3915a1f4a413c8ab104d12fe25f808c8e9b201440687990f2e22bc42d85590ab61b7431b874c9fb31a7c1c787729faf1cf433a87130ead3f5620c808c9fa718d431c86ed06da3f4644c88a710113f3e040854c9f9b134429785029f9722fc4024fc99f6a167a7e3c8bf10c13f163ca88c09f1f3e3c2ba4fc38cfa09ca7e0c52f0b3d3efe39887029f7b0e9c0e382b704ad3eee3a084290ae53ee639e867b08521d74379857294af295c5be4fb782ce0dd27dacf9110c13ece3a084df0b2210bc2b64fab8e82137c2c8842f0ae92c56387866906fa1d1a403cb150f3222bc7d588070f2a3ec646087650ece1b6c31987469f570dbc36f8faa9f5f23047d2c8b3100d2c5640288bd06de2b76372876495370b9c1b64a5797021c6c1c3876511821e544038fa516fe1cf47d88a9b02c20dc41b7823305ce295c56e867d0e2a2c543ae4a9b97021c6c1c3876511821e544038fa516fe3ebc6e68371046a0e2c54d4faf8e7a3eba7d8cfa516fe1cf47d881611f5f059c5aa857f1f5e1cf4379842f0ae53ec65c0871b070e1d947d28b7f0e7a2c547d88add06ee295c33e87130eb92c56460879510aa16142bf8b151f362d527d8c7150e7a3ebe33a875c9f5b069c2d24fab86e23ea631c87469f4b2e0438d8fa5115e1e6445e8fa7870e1d927d2c7070e8a1d2432f86670cd22c5452b837915ba02f438b81e304ee17b42f982d71f4710543184fa190a621543cc8795115e23047cfc7450c661d827cec167046a156437583749f37107c2ad4f998c8e23047cbc8b310f93e5626985569f27059c1b84f91917e22f27c7c4e509ce00ba7c6c69b040218427c5c72b0eed) (ReplayFast.packedGroup 6 0x101410b90a1a14212a27d0c71b0e0e3e828bfc7950e8945f633d85850eb945ae269916aa1ff10a487f517b87de12328bcc70d0e4614bc8bbd16f0b4145d61dd83d0a2e719fc05e846aa2d71c347d0d1251f42155c460916aa2e33ebc3b2516f90c621843ca8f911f3d45b67c8855722d718f43b051698c26459e1e98608a2cb216c2ac51638c2614b439a5161a0421d1a0dfc1bf03c9457e88288b8a2bb0634282515b8dd23eda8acc18d1b05455e45c8744a2ab0434802515389de34d28a8d03b0aad453e0da85d2a29b1c3488b514b8a62140a8a4c6750eb5451e4538490a28b211c45051439c8238c42808d5ea2830e1c1738763227f225c46051218cea448289ec09d019944ee3ca88a2a27305742aa51378fe61e7289ad1290ab544ce173836ea263393472087331c2944be3ce87f3059144b60f1831ca257230481d9056a25340543a351278cd21d1a892d03b0f2a4242891c12d0f7a1e4a890c7130bd5447e257842509190b4e16982d1011944761c7869f0ee9446e1738374a2333f1c2d051178cce1d1288ac7291fb1444e80a8748a1fb10bc87e51118e0e443e3339103202a1d12886c5351efd442e29d859ea213161433d875aa20f14342a951058f2e167a881c4d92203107c2ab50ff8aee15b23b8c69d0b1e1dc287ec5790ad943ee6528195190543e639485971ff90b5e16c82d7011943ce4128856a1a71c2429d8734a1971e743f982caa087199c82150bf8b1242f626f856ca11f14d439a502b846a0dd2814c0c31fb5123e329848ea03f3abc2fb8f64a0333c0c3998f7ea0230edc1f84ffd8d3a1dc27f8c28110fd3f6e3c587929f3b14c439a4f8f809642f245fc033219522ce3a0908e915b0e0c7ce48ab846643e2453c04d21e521362eb884c914b0aec815489f8e823e3a44ec03f1ff9226e3309028912b1a34808488f80a63fc2446c5d7217d221633990d291071a1c80f486d8cfe4062435c3951fb5047601a811c8bf7175c2fd41cf806e073a0e8c03703a1073601b81cc879300e41e440b1806602c2056c033015902be01980ae816700cc059412d808e04b2063c045018d07be02481ee83e301240f841ed809207b20e9c03703a507ce02481f287b7012c1ed43dd80960f721ecc04b07b10f8602583e087bf012c1ef45fd8bae17f2420c8b310811e9645f87a4908f22fc436483b917e211a410c88510411f5e44287d68f5722143d547f1910a1fc2415c88510751e3e44f878e903f227c40f47c1913e1f023dbc89f0f6d206644f882a8fcf20643f3484f90d6213a422c86b10891f1e43587c690ff223c43f4879911e2232421c8a711491fde45387f6904b229c4214817902e209243bc81710f120f640b883c905f205c417485f90be21da3f9c85f0fe51f7e42f87de8fb3217c3ec478d915a1e3240ec8ad10391e2e455878a8fb722ac3ed46ed913a1bb2440c89b0dd91e9644a86ec8c8f220c32347a39102191a036c7a500d91e763d1806c8f371e7403647938f3601b2008c79300211e463c880108f1f1e3c008478d8f1a0042407c80f103223243b14855870e059c1b786eb06e21914372863f0ec6230445988550ab90b7633982dca1931cfc86450e38962438a86ec67121b9425611d9094a0931cfc824506d8e7a41b2802c04f20090c9610d8324a01b00f480650078e82401a150c0a305413f6639f8fd88407014410143f180a60fc23b9c73f0ee51dd639f87748ee31cfc3b847778e7e1dda7c5c73f1f1515c63a085708adf1d042b745758e8215d22b6c7410ad915ce3a085729f7315ec7dc47598e7a1d6209ac04f0269033602680cc817f00ec05f4125807a04920f2c03f03c90f4602083d08ebb1cf43ae475b8e7a1d6a3abc73d0ead1d5639e8754a19f19cc86750f986f6059c3a68f92a1ef094c1278c40a1eb0e243b4478b8f16004285ec3f7217943ce066809f01421972878c06d023a1ed43ce4dc19b8237f40c78caaa1df0fc41df8702a1db1384271802ea1d7387c78c859d1e3d43a60c58185012e02fa873c04d00a20aba872c0530a451da634587210ed10b7616e90a49eb71c843918b3c9d433a847ad50e38d2610942494df59bea33ec1838e10a1c3013c0288346a1bf36cc6ac8199193d437634984b10da9429634990a4a1b708d4839c38521b522c683988b0a1b71a3480950d98286402a3f2c88f0fc9435e7328d1f060e3baa54dc2351535435615b8286a1131a4c25c86d4a0271d1c80990889ea300f401d80150026062c0c188058aca05b23ccc79910093a8675085f71ea1434e16d8276a1a30b541c583aca19f00ec01f82cf047609c27e8cfd10dd943362c685d28fd322fc3f450b9a17201b2865c06d217202ca864c6910ee5431e34984b90d9d431634986d0a1871a3c305485390a622fc430859ea1831a5416a86d0a17f1a242fd479f913e1e7c03650bd89564286850806ca14701b485181cc9fc3054404647bd91561ef244bc8b3112e1bb23dac8ad0f691e9e3d38fe1059542ee1bc8a26a17342bc3ce50b78f9a06b285ac7fd0fdd402680487a68997132c0464899914e226437647b191561ec2859c7210d1212441e98769206a17ea858c873101521363928503109a17ea857c8ad0f4d42b60ad80f3011923661bd837911b142ae07a808ca15312c42c350a7878a13c2852c4bd0da9428e3e9879ca143)) (q (ReplayFast.packedGroup 6 0x4c663d087330ffe0d5a98bc0d9262b0244056531382ae1552851c1b921454c463cf879b0f5249ee3da927aa61f05742068554a61b217c3ce530b882203c422b84cca51f03c49475137a26e0b12984c7130eb94c1e0b58169005d4c16342871b0ec5470638b91c0a607044c0b64917808e245c64153018f3a20047f449438cf217aa48bc9170e2e012c666894325fe336a4a1d2f918de13bc66492f918de245c2f08ce5122e0124655832d196e1ccc4a184ef060e33242f48ca6922f012c666891725ff054c28a92fd881a154293ac42f0925147e28c851f0e05245e0248cab009633345ce89170a32147c93a4a098f961ed408e491799b60124655804b199a4bf43028ce5066a0cb41008cc7210a32dc39989170712282297ec0491956012c6668b9d25fa0cd419d832d0c0604d297ec08907e20efc19d9274a5f7401493a52f9829a403297bc1bb03c9493e26c924ea5eb17cc11285ea9cc719dc1e685f298a7314c73182511d7d4bce1d586cd074d4aa629d871b25521682978c0e722794bbe36286bb0cb94bb621485770ae14bae16d86d0a5d310a42b652e791421ce2972d1610ec11b6684c86d78db2192436b52e38ce2130c36752e1829e04d296fd0150ab94b7638f853525b71d1489d8734a5b317ec39a83d30a5a1482965d2cb0d514b5e1e984990919211e42388aea5ab22dc43c86a8a5a7137c29052d187de1cb429050b78f3e42da8a9cf5922a63dfa967c8c310861cd2803c589200d4b362c490fe8fdb036c16280ad215e1fb2276c7630c7e0db2186c7f71086226418684ed0e714b2e421888aa593189434786cea58f490c3b152c5a2ea0f441db8520a58721942cf52c18e7e1cac95fc2ed0e054af63428663093e1aa295dc23306d94ae630982b70d554ade3978702a56b12bc83452b38df60c72958c1e30cf209ba929d2531185224e3f38892a55f0bc4090831ea55b049c80152ab8e1e0de43a352a99f6a1d82953d02d0ec14a962fb8f86a547137c8c151c18cf24702950c70d0e893fb67f683f0a53f04440878702a3d3109435091e883fb09040fe929d8d360ab293cc02501ce07ec066446f82a649e2233c46f0c9a119a94dc46308a2197294cc11d069e20043dd52979072129a35ec64f0cb611aa359c419099a1af4359865ca52b0c5c09252938cda18c224ac7170be5123e24784949b17012c0238d8a8eef1a5c3bb42c78f3a1fcc16352918b3a3dfa3d7c8170f5d407e07b84cc9f03407c7c0528f88b613328c5c57d23154a36324865308d54a2e29d852f147947a633f91e89f131a9c7c4502f8cc240ba944c3fb0f3d4a1e397869b0402182a942c7150eb94a0e226845d0cb90d161088037008e04f43d0433d868a1bec19e5281884a11aa92ec0e524b949fe0898702a4fb16ec2a647d98bc604223d6c06900ca01ac0e687d90f761eb493dc11d001202b293cc515026949de19783270e0549d61998702a4e71f54938c7a9015949be1db83d0a4db07443e8c1f10fb61f42935c1b903e149a633c865d04c617b2933c08f018d499637086e924c71d8c930cfaf06d940be8178744a46b411491a525f8e1a1d22833c04120cd497604a80bea4b7109492b5259841207c292bc58122e5495642088a2a4a7210c39b5251909e22a2927c71f0a6a140a926c7a51141380606a80d31c01492e07080d719293b3e7028ed50b3a3b3a924d0ed0a49491e3909041206a2232922c235051540462049010a487210c46152418372073291fc767247b3ed42d1523b89a213d291cc69903fe184291bc11d0f6a1efa91ac6990cb948ce10490caa4631a343b1522f83323262916c7070e9148ae3869126a45314bc2d052278f561ee2912c3bf09d1488e38d8764a44314bc29d8b3ea43f043409a521d918e22e43b387650c661b6c3a24f93846a3e4a90dd20d2065486638d91d8a41b217442d8add118e483290bc67d0ead4076346901ca42b1a6439683ef0c11484e38d920ea42323047d28fb6a41f0e243b2520d870e1d9c3b2863f0dca0dd2902c3892409482e1ac920985da3fea903c379153548163468766a4070d641d552018e563f628ffc3831ba947f638e8898a3f71c543ab51f985e6080a8fbc38323eb08d47db51f3870608d442e8add1f6d47c60c69062a3df08ec13942b184760ac28f6c7170e0547ae15b81a7074d47a611d865ca3cf1cac8f2c38d234d478e0b38372a3c31cac8d351df89a615628eec1e306451dd634e8774a3b7411432e512d8e2e44b28ecc74523af40843b251d589a63e828e9c72d0e0545ee34c917aa3a319dc8e7c7170bd547363208556a32f1a7c8cb51cb8cd21d128e4c2cd0759471e2988504a38b14c427851c38a62418a8e0c1e30bd946fe4348764a37b19142ad51bb8c26182a8dcc23110f546de3878748a36b02f433f91b384760b3413951b1831a06446be51af91722c528d6c7a5115d46ae373887ea353022c0438554a34f1a743b9454f89a2153a8d2c707222d468e32d8272a3431d341b7519f8c761d828cec69d0eed466e85a82caa33302042664cd79b2e064c66b5197871e1dda8a5c4d1229546563da879aa327078c33c85f2a32302042aa518f8e1a463688b901520ad462e2149172a31308cc1738372a30f19f43ae51858e4614bc3b28fb50b41460e214857d0ae50bf64128843113213d417e8738a303) (ReplayFast.packedGroup 6 0x51ce0838124a8e3215c42e889915ba190c1ba430d8e120c32a28c41307a106c60d8812328a151be0b39457883e515a262c23d098951b6326865b04e950dea1b816ca8d700fc01d826ca8d305b4083818aa8cf1a7c1c88f8aa8cb02ec05b80cca8bf10ec3564495892a517c2f654638776517a8e3c71f238d518621c84f8a8bf10541e8545d805605b2a2dd27f02d9477638b91dc9fc719c47f1545981de02faa2bd01b1f3551562988b48a8a7075c13a54139c22504c6b754518b0202f40c5544f8c2a1aaa230c6f90ae9113e22784610cb95136324944b8ca61192a24c6870d55511e0c580ef21d151160ed802e87730ee41e8483d907a01b2803c579200d510e38f85310e7151060ab8124a87f014c1f6802e843b087410151478caa196c8a3543d82a604d294ec20125394bd69bd85eb081e4bd21e0c3c109d150ee1e892f5a5ea18c42f551458e3a1a0c30a85fd228a1cdaa1cc46708d6010481c5437804e13a2a1ac4d3112d3e8e2f68fa30be5454684084d922a22302a19c2db0ce61b52a18ce6904aa316a959c6ef256550be0a88134a85b08043979287067e184c1a48736a857184c35554298af215bea1193070ade15c42739427886a00baa12c1ff0389508e27284330ad9508621480bd283f19fc23644c583ae071225fc4c5097d41e692993048d371a6c94382010c2641e2a0ec4cb281b22bc31f940ca83708ec339865c8abf059c3b387650c7e18f4371855ea4b712bc92d52cd89be4b328b0c41f22691f9e3f388ba899745843b144c98992132aa0cd2ab20f6481a95dc2e706ee4aea9f8c22927e142ce2eb90b2a67f083499f431382aa0c4a94cc143253143be02990ee9063107c41853ed82964fb2932c63b24c9229634388a4913b086444e53e784524f9a855c04f21554f061ac93c08567089c159534b82864d2a9aec40126b902c606b80b0a643081c990529388364a4aa0bc4130aa14c2633b9308a82b05349b44fdf88263f7a920c20724814a560aa9294a59319b496452398e5e48e2933c0d124cd380606b8e00a497038c925488d8e42223298ec0e52639245e02289168eef1c9c3bb51938e2e464a7ccc5d71f324102a09c19319694f4617893d0a6131614984508d817a10a4459846d0cba05a40b583cd2119504616791eea81f2b7445d8748a81b3f2c1b64e638e2e078c4368e63047e08f401782f102420c8aa05c57f27795026214857d0ae1501e9bd8608a80b1c4c8365403a1160dca7e2cfc50ec55006319863924c54ffe17693fd86b244b29fdc72f0c214fe620d8554a137089c84d460d8d3618329fbc22103c94e4e9c983d0a7eb100c0718792a7e7105c2a853f1a13218c29f7c6a122794fb639983548c1f1cb430753eb808e04fc3cf51cfa39e07929f4c08b010a1a6c34782e2839f06e40e753e78d7e4f9613382e28f5f01ac03180b30f5e0f229f1c6a109214f860a5879ea7bf19cc36953dd81d244f29edd0af2729402680481aca73703c49cd53d988ae4dea7eac2291fa94f5e05280a30cb94f5607b82290d960b8a9e9c0f509994f46177802ea79f03dc17153cd8d261094338865ca157053c85553cb8e5243229e4c58525094f1e14f93c581d2229a9e1c8890d594f06176831c8567088c13642ab85661954155487b8bae1a0c43d53bf95523e345c253bd8cea4c229ddc8c90ecd4ece0a793b3026a139c2b653b983b207129dbc67708d54ed682f8fb50b494ece0a793b1a676487c2b953af89be164c2b653ad8f8e231a9d5c6f906814ea61ac9002a74f1bd41a053a58cc24aaa9d1c68f0c114e86802933b0e054e7e28d813490a31dfc86445458f4221442a2539d891e40449bd84250d32124a9cdc457017d4e6622b83d0a72f026c1f8527f822a49fa9cac08f01a202ba9c9c6770bd9098e131865ca72306e40f6538f881a023241ec83d094d4e36417806c87bf1e4c41383dea71710340ad850d0b6615329c4c7a9015e4e1e21b83d0a173024406e90b926ed09de2df815b0aa909b6136864f04ed4e160148203256f0bd495b4a098b3a28240d643d9876a0f629c1c40f07e14e060ae937f883615429bec01d002a104485551ed85da47b29bdc3b708120f429bcc4130a994dde06e8441015d4dd604880aea6e71ca42cb919ca6e30fdc1ec536f845602329b6d29f02694dae19883390e054da60828134a6cf08947ee528980964a229b2c015003a02329b1c0130036023293dd0af24f53f7e22f83d0863310642e08fde8627049418983190e05026e34c860a8133026404d865ca6c314449ad52f784324bda9afc083011602fc01383d0a6bb0ed42fb83da8163023c22080b0a6b7054c90f5359807603b4046535788e611f432e5355891e1094246928d263b1a8498e53538e0e1d1a863c66d218d4d467eb8586a69f1204244865c853f0a5414f865ca69b03c4226809b017d4d2e07f830702394d2601683eb04054d1e105834ea68b054c2888134a6871e749a0c801069d4cfe02483fb0bee1e7499ec7df03e14cee28b811102693f3e0428fcea67310bc2b95337840600940665335840e06e40e853338456088c2f64fd581ee3f52998c03907fe1e82997c44101ba02ca996c30502860472995c217069d4ca620b8554a64f1f4c992c7fb069d4c8e33e87830ead4c861849240a63f039498ec09501994c6e01f803b04e9))) (q (q (ReplayFast.packedGroup 6 0x137c3a091ecaa771c7c29884d10e12210ca3d88991f3a2dbc5fe861307064a1c54c55398caa4142a9bc23504662a648da8a54aa6b0b543c455258d1217fa839c37b046619a4839540f859a0e9a889c86f281e1c24889541d870e0de41739401283a4aaaa07c86f0e12503c26981671f42477c42d88b929e32c2ca1ad3ff14a9503e9ff940ea22750d426981671f42477c8898adaa86b2d4c565871b070e0de41738765280223043ca92aaa81f2d4c521871b070e4ebe33491d89a2f1c742fe86152936079c2fd873506920cfc1e9852d1a2d1496292930f0a554c06109930090df0e3443751ad8d2242328b4c429275d21be4378fd18e56545a599c71f0a62134442588430a0645a47ce4b31a5f2060a2a5c6152936152c3554b0d8afa5082585c37b245521be1c6886e952741348ef4a4d86f2503a437ca4d0e1254949b9852910a221bc5498b5115b22cdc26982e70a621c7c56a8a9707063f448fb4a938e122c2c5988a93236a2c32585c5290e122d345938acb0cc21344298871f06f20b9c9558beb235921bea92937310a221bc5a88ad916e62cdc5b682e70c2a50d44518f9c90df4dcca928851149a1c2434e9535224a21bc5858a9316631984a784b0b84760b348da82ad03ce2c342fe8b3122222c2a586cb3322222c32a9ac709169a2c9c5a58acb0cc2134438f85d72a5f0b9c8d692aaaa5b2a5c56ac23b059a4a72549cad515260de40b3874d1f25444e1bc9112aa4b4ffc5265369a02a477a526c85126d20e349b98a4d0a521c24a928b5115b22a5c59b84d305ce0e0c8fb85310e3e3f465fe8fd0aa4b1c24a9686612a5e53c63a288af209a059c8ef4a4f81fe4a62526d369071a4dcc428872b0d3e4804a338a4d294e08047c6848707d60aac15a83a50742090c19f8f51290d293638494f1149a079ca928349149e1984a9a88a30f2a44943a3837b148554d6384944329362cc2527cad505ce293aa92c709067e0cf41728127149e1984a9284d3224a1d1442488b523fa471c598552594862c9c5a5837b245652e445a4a4f969a134c52754f196a2294c56c8b3716da134c119837705ce51ec8e1c80923c529363849525224a212443788a32386049c52682e50dca0d041a494430e6e2ccc30a8b30949b134c3848a4f0cc217f43a28a4d115e0dec1198b699f96478a527c709149e2da41bd922b23fa22d28e1d1c30bfa53c459851c396d22ccc38e91c2aa6706140c59531812e05b2a97ca892a562b2aa96ca4f15aa2a4c334952b87065062a92ca432a4a2b2c4238b14a6d3549c9b4552984360b8a9b4c35905da1cac1c6833f2916048c9b493a8aa4f0e349b95525969a17f45a548518e560e344284f9387063e4a2c9c59328cd521e1799486aa473c7c79487331dd55486075913caa3f196c2198435263600baa8ed07b212d546e2988f7e892b511424a4323807e00f419155198afe3ecaa8bc595233954560b08faa9f331a247cc55118d1e544281bd03720ad544e3129214aa231894a0385eaaa1f059c9068558aa1b216c82b550b9a663df42778f56aa1315ec3ae5507913240ec8e655058d2612c436950c38e5e430a932c5991efd1bb697c834089db4994376889915ba230c27652658c864992a07d40f1535540e78f8f1109de347aa0dc695283554062098554a9ff02f40c354fd8b2a519a7f2c73f0d3e3f92a7dce4129f3336c0c98d9aa9ef16547fe54f590863e7284ec127213953ce31286d2a9e314c438f9062a9df15f4a76859528cb519487152ad9086212c29892aca92710a48c184e509ce524c32e52ada55a510aa76c67109624a02956c349255a1412a75d08b23bd53a66618d7f03263892a73c4b129cb109423454e3859e08ec8285119a232477aa70d46d08d9537e176812306ba0c7aa6ec6970c11493638f924d1f39536e81d91dea9b3126424754d7899e5242a6ac6130c2a48545a55445808200fc2f94495a88a1252a69d4d116953f1e7e39056a9a3184c90a50a78e122094421873b0e72184c37190a70bd551d62689474a99f13448e354cd885211aaa65c6131f39045e09984e3022d5326397833ea98f189494351fd8bae47f2a62c5311f3a530ea5484f0a98347043649332a97f15e4a4a54bd8d321822a5dc12326d152e638694b6a4af16d492b54b789a251eaa5ac42f0ae152ce24c85cca9631a9c7a554af8cee11a2a56c4050f3d52ae3508492a953184c1e285ea851b0124022828c976b2ed443f54a780a2014c308544f8d06513aa52c8b50e91111e20f8446a94706ec1a154a18376080a2fec6830c2a1c742fe549f81fe0472a4ec035007213e241cc839103e0f22a4dc6150e3a1cdaa4cc6770bdd51ee2eb947aa92f0584a4ac42f0b1615c2a49c243048200ba43dc87b110d524608c84f4a91f13bc71e46bd817a1af4828548d908a2202a45c89d0635522626f8702a6671c5c8c991c103c647748969333082a09b405c9000a90f0bd40174f9d8e123e72a42c55d0c8a0dc2a21c7092885471626891c4a86b1c24a1a506f8d4241baa41c201067d4f2633d93c8a9033dbc2208c609f3b1c7c7ce5403a8063e6aa3fc641113151f62988b40a8f71c9444c51bb8fd621e414386ab03ce46eaa3cd2ff091d50d62eb871d2869131617784c4a8af134c34382350cc63e6ca2b86e10dd251c2a3bc6970e4e182aa3ac53109e9) (ReplayFast.packedGroup 6 0x1c2498288c51186230443c88431f4a522c95d8a43057a133c37384d1164e1cc438182f305ea13b4544823510fe107455f8adb035e06cc0bf826d1f86077c11f808d005e0f8c1e583c295b74c144618843118a21e4342871b074e152c1a48b4b29a241e255fc2b7074a1aac2a594d289db2b5411d82cd169609cc0bf854a857b4c144608fa52576290c46287eb11860b9c3428999132a1c6c44b91fd09da190c5a5837515aa2a2455f8bd1057a0afc56d8bdd20f20e8c30c90b717752b6e1a48305074e05f45d04abf856e0e94922818f177517ae4e78a2d169a031c38493c915fe198c176871506b20c7c3428675277a05f41d382b715322314461887910861aac2a5861316961a642f5872f280d2a661c3930494ab1ba43758663118a230c43c887f104a51843564a2da80a031a4e7c9cf018e28b41c0838b15322954a058b5294d719bc3c1875a94ab1c240b38a6b14aa2dd2535c1670cde1e0c3ad91fb0b0a2b6c58982e723e63e6a516c0c72816273c3848b5309a6059c516852916721664298871f1e3a303479f836722ca2202516c9cf16a6059c063940516ea1c245168a9907062956a2b9309162528b6398816709a6273c063940516ea1c24516904b1f362dbc58993c92a6e46d456d8a5505ce0ddc8fe91c2945b217456e885910e6215c5168a3915b60b9c8fe8b6f15aa2954119837723c528e61768359067d28b60f382010bfa2dba4e7c0c713971cac1c6877b234d21be17391fc8f93059c8fb9471101251fc2ae47bf91823e9495d45038c4a1b42186c1192415068e34a87410ce2524a080c37b2a3a48aa063c70910de04045bd871b018e2b64281838107162a5c173868d046a068c18688c31182212c7d2837502c23eac2948b3709a214c48e39141031a30441ce8bbc8f670b5415545038a060404437838716f5140e2818101018e2b64173886f16f61c6c3848529166e134429884ed17fa0ddc44c8a5311861d8c820868d2a5a2db2281c101018e2b64173886f16f61c6c384830d034623047d292bb14a6140c54b82352a2a0dd2281c23b059a3ecc7d581790cf209ca186cb5109a6059c90687650aba51fc461428789a6543a063c2f710de04045bd871b139e272c38480c707020e2c54b868d0ec6230c412884b10860a1c59b84d10a62510c7ce91c70a06424c10b83fb02560d3c94c87f90ffe13dc41387a101864d7444a4287818e0e04080838b152e552c437810116f61c6c3468763118e1f1c4608fa52076230c421835905da0bdc4e789cb16a2134c0b391f70aba0bac174842108461e443c5878d10021f243df830d050e2cdca21932b1f390a1e27e8731050e030c84e430d8e12150439c8147027a0682143c12d035a0682063c2f710de04045bd871b0e120e1c063830d152e1a3411a8763118a230c3f588251096210c1438b3709a214c4a218f9d238e085c095929909e90a1e1ac82ed0e620cfc0f38287056e0e9c3c7cfb302e63eaa186c10106b20bb44378b7b0e3654d40d188c32a962cdc26892ad145a1bbc0be831e83471d945bd40c790de04045bd838705ee1c6c4e789cb16a2134c0b38765241a231446088c70aba1f943f58fa50f8e191431b863d0842108c42a8fb705d60ba43c787b310260dfc0638a9703461cc42948b370b3214c479f41a386b20bb49d4833f024e079c0d091eb050d031e1ac82792a6a069c0d081a3024e031c93393a901aa4acc0e3825882030c34889886f02021c2451c838107161c6c384941d14d61a343b188c31182209442588430f2a445c5858ab1143a15f4a1083c529e22afc268853128863e748e384f7042e04ac94c54f18afa3eca51cc38115b60e2c5268a98903b1954139410190de444c18681010e360bdc1c0870914721d9446188c1104a212c421879528863e7488b881c947321bc889830d02021c6ca7888c10f2a54f458593ff147155362be92e8a13b427444a54f187021d92080c38107162a6411a954b29e22ce429884d105ee1c2445a88af104a210c7e594431f3a085c27a929901fe04041ba481d842e1c7c29884d10e12471c281909302560fec1a792990ff613dc40e83b50791552e3a084df2a931cc48f6509da13a0692aa3c66d0bd555160fd833eaa831c04a4384330ae950d645a91d7904a13d2516c4d12a824ab2186d4350a520c3438d91130e1228b455f84d10a620e1c38d87091e7a2ff48ec87650afa199c46182fd156128b61868387061a1c6c8eb9435222621bc38491170e8a19a4aa295410afa4ffc5165545a86a4ea4a5dd4bb24152afea0e8abeaa830d6417686ef0df21cbc959831f29760cf40dd8219040610bc2b9816f2a6b0eaca9a83a6aa770f341e1548b8e1215041a68738a84f508ca13856c886b05ac21a8574a86b444c186871b0e120e1ca0e94351f6615f4558866723b1458e90a916325a150d6398911310de0bb41ac833f286a3eac0b9817707560e9ca4582db0f1150d67d99112861b21bc1868b390a521c24a1a8adb06f20b9c3a4953b116950d617b8359286a14c4268870906f62c2c77288b5104a210ca9d84f51f3a0bac10b9298861b1c24437953d15b60de43a488af116a0b9c889954114aa3ecc2be8b130cce54ac54c823b059a2b545b785d70e3a0c341a483a9074e1e240bf95438ce609caaa0cfcb05ce0de4119953faa2a0dcaa9ec7312226)) (q (ReplayFast.packedGroup 6 0x1f5c3ff42bf857e128435655dd8a5e2d12aedc3590751536ea6d88c0abb31c8c8b554f78d0a1d9a3b8c77129ed48a64589228abaf22c47e055d5871a1dcaa7bd4f7169d574e0b39368aba3160479155cfa09a3f2c45655cd8d2a3f8aadbc6612b6e4a82ae5c49922dd458e38286f322c5572633092a0a02b3e6c80a914cab8f1bd43779482ab8b012c024951cab8700d401c84faa6d34da495055c187d214aa89dd13b229956fe3c08770ab7b1e0490050fd8b1643f2addc69505aa1b4aadcc6610e8a56de4578f9120bd56d62888528ab671c74330861525b5211e33085fd108e1d12ad8c6ef23c93f167e2907cab5f06d490152538e36494c54c55ad86b24c360da83a68c434c3431051498b061e148a44fb59f6a1d92ad5ca99093e3f22ad4c19719bd45de386853b0e3645daad3c58f2b35569639594f6ab4707ec12082acab430b6c828521d85b6550a8dfd027243a1d9442d86e32201455e45885a2a0674f5ca2d486990d240cc8df876710b61b6c3199156ab3f0434acec09d02d9566e1c68774a6df10649b7559999c6064c6d25585836a5612a6cc59f07a65362acbc77b22113ff63bf8ffcab2b090483755938ece4494460559187c6123a97ac3ef25e92ed63848661176a3e72851c2072145563e76c8d1309de3b2aac6ce2d1c8213bc67e558b8c2617baac4c42509621192830c4b10d2641823f9c7f305894ac611d82cf2561549620f887e8c17408c97b860a8abf0e1c2af4fe38e823f8a9f6c21727d953ce33694f2a0bb1d0482e4ad587162b52a8ec7212a49539e33894e6a84b0bcca1242fd8e160bf25eec2cd2a391ac6331849f106a21e422382530d6118d62698bdd0e8e18d431b84eca9bb1c9ca6e46d185b61b42ac3c37714cd561625785d0ab071dfc824558184420ec2922c18f24891de63bc8583229155462c19550aaff2184885557d904a210c52a557b89a6134459755798cea5112368d0510caa1b42959d46b0e8215f495955778c4a17ba8c8c08523211d6e3c2875aaacf1a0c30a9566aaeb218c2cf54d58c265352ab9c6830d51500e1199402aae30e3c9b9556f8cea1c4c29d8709104a210ca61556d878a184c890556b8f0243e2ab4c77b21f1559e96590d2a0a7163482954c3a986434aaa9c5832aa5559611a836ca9ff1cb4a7f475b8b061d6aab1c2cf27bd512e7d2903b289555863498490aabf127c33186acaabb1a14354555b88f21972a79c68f29e545be8b7859ea3b71a4c8ed5559885e15d2837c74120dd4ae68e092b9256152f63c394bcaaaf1e1ca69c1b529a55556217858b0ae91c5638a906caaa71e14aa8c7150eb1553e90a8b00aa7b160c53555398466199443f4a6da36a29b2a25c55d0c8a3eda971c6710986106c209944b25c544ae8958762aa6b12e42e983b121121b5c3269534aa6f08cc50a5535a2f64a4e1159292a9a712e4a69552d8cfa47eaa8ec23b04dd545629a859e8abf21547d7855eaa132b74464880d10b613643b1863d0ab952f626194bcaa0f196c15754d38af2534aa7fc3ef0a55535633787832181534e2c585d0a9a352cc0ae85cea98b120c32e54bd8ce22652a59c5cf27e61742a54c25f04ce1972a49c1b5076151d60839440a8e318a4396868f07ce1822a30c6130c2a48545ac543f8b1a1cd4354852d296510ae05b842b08d5507633b9039283a00ba2a5c6830a95223630a888ca84315e47d9541d879a119252ac70914a9125633687170929501ea0084caa6e308c415d8258a55b047c0af517f803a45fa230c595085e1184a7b46d18ce20b6c95686d0a6bb1e641b645038d1e140a995c67d0eb54acea9c908ca55b15f405e942124c71794442524d8afa53fa8f5c68f1665474ea1f8610a39b1c24a3a48bd8d3e22f28e3c6610e8945fe0398124a037175c345901aa23b089c800511381020b8a879c6630576517c12c509d87d20f0a840c5550a4d2dd61668b74a0f71efc982505d89be474a81bc4290af628b4379856c9f874e349b84d538afe29aa5eec8b5115e226482691cc976b45fc45145038cda140a5d0c59522392dd611d92b096df08cc1bd8b0b20f60db25a6c6150bf52d2e342908096731d84461950711812c9e2988de295b70b9c565c70909a2493255fd37b15131cbca5e4a5589a25312521c843104a1c2427d94a90e6928b633d9508939f0e1c95d49998d1e265e3978b32932b0b5482e47bd85ce1c6c2f5c3850d1a08d4931428f8d1a40da063c0c70bd60a3a063d40b018d17ae269950f139d13b644c88570aad0af627a90f30aad0a3e4e78a2d169a0af41c0930511823e94461884307162a2411a868513322654063871b0e7a1c243898fd7277a0e5c1cd839d0b0a2bfc33184ed15960b9ca45837502ca058c14784cf0dce13447cb8b270e621c0c19894d50cc64c144618843118a21e4342871b20f21aac35487350bd60d2c15f849d087214b43de90b70a4e04b49bd8d52851f4c1446287eb11861a1438d889923fa17642ed878b0f1a1f742f5861b0c3207c43cd80c3051d17ae98288c31086231443c86850e3641e435586a90e6a0d2c9fa44ed8cc623047d288c510f21fac3f2823505da4ffc905831d148604640e382bb248a1ab452a825906ea10ec0c78bb4857b273c1c38a2d169a031c9de858515fe198c7eb86750e2617ac56589cf0d0a265c4cd871b0e7a) (q (ReplayFast.packedGroup 6 0x23260f18b4f0b2650240b08b7916ee09bc08083831f511dc65bc8b7703c62d3c2ca826e8b272de45bb8b0f0cce232456b92ab115e3f2c13781e3169e54ac54a9625257629445bc8b7704de078c5a78593166a2c3c33388c915ae4aac45a82e729721dc2464cb0f214a078c5a781690e2e2de45bb826f0e560bb496094890ad2519c8a68a95115e0e0c7e588c929be04d2852c1e3169e2de45bb826f0b2a078c5a790a50df25562852c1e3169e2de45bb826f2a2e2de45bb838d04dd3ea6a338a9496f3078ca058b4e91931cac903962115ad1d5e0ff93fa83c723245bb875716e21e0c0f1885b20ae46ba3abc1e310b61d5c82b8b0e8eaf3ea4852875716f21a144648b7727922b5c173837714a246d454a838324221d9a852c2350466429454a4fa98eae157c5bc475791922ddc3ab867b161e107c8db88c92ad22dda3abc8c916ee1dec3ab8fa914a146de59a84d903c6216cb084fa991922ddcad892168eaf1d5c4648b7704661dec8fd8ad705ce0ddc8db8fa9238623245bb877b0d3a43e459a84d911321c64aea51b791922ddc3bd841f235f44245874fa983c6216c37385568eaf23245bb87050ef61d5a464cfa911922b5c1bc82e703c6216c0b391af115e3f2c8de91e2a35f3ea44648ad706f246da7d4cfa914a1404e3cc83729f5319a41bd823302ce078c42d8b6b2c31232623088c9161d2dae56e88bb0e9d2326a8681e2889708d4af74445a43e06121b3c44b0c6e1112137c3670cd229443338b0f04de2dc45bc846115ae1c3ca718a95070a2932230c9c9138e398a1b3c36708c11b8616d9411071605ec1d3446196f20e1c5bc84610d122dac3468a9504de531c5b8446184de2dc45bc8371046a08cc54a8a5108c222bc7c890410ee111861198a51046a2a54955846084df2de4137864314a10dc680983710dbe4982321c37b0c8623043ca922a8c870dec11986850cc20e1c1b8c7630db6404a137cb790cc24ffc56b93a506f21c3c45790db1f2258bc54a41e383c62ddc137836786f22b5c1bd963084df09bc52881e316ee0dc45b888b9274a47d2137c1e316ee22e491541e393962de41b88b71118e09bc56b93c9161e0d9c81286db0dc2078a1b3c9cb2c7909be4e58b79101a09bc4e78a5084df0dc44e58b7916e2231c388826f0bae1b845b59025070a2b5454a426f93962de446381e3161e46d4af641e383c60dc45b889cb16f21a141b386630f46107c5a7857f1f66232459a87231101078e4e58b7906ce08bc321823504662a5452882cd0cfa09bca0581e3169e2b5c269871111021c843b8cad516d50d9e3b883671f522de48d789cb16ed46be3b8836706d60b9c56b880d212e58c23b8c371235e1b7c45c87710e8e2dda3b8c77113962de23b8c3870ee147d69ff8ad6a35f2dc4330866316ee4c2458747719f522de445c837116e21b7c8608b770ef622e41b88b710dbe43045bb8fa90ee22de2860c6610e8d1dc61b88b7124022a5434382350e560b9c56b86e92a5a294433287a30ee24f245874771883e1dc27d4c6e506e22dc4463902488c34ac456b4371917258b48fa8461169e3f5c5bb837114a22dd456b82e706f21c3c7d4880d23c50dc6406962d08c22d3c7eb8b7723ea0b54119837b235e2b5c0b383710702576a852d1b514a111863368460932b0dec3a34461ac5a47d416a963914a220344e489c7132a430485284b708c22b5cb1d862f0119118611982e725760ddc1b9816108c258f61c38b78ac7747d416a962d06ca06bc1d85639a3ea58de3399635847641ba8faca95118e20344288b790d1a0e14b1a8b4f2c6e47d2b1ac85116f20e1434688c72c6a58de3728762ac6b21445bc83850d1a2034815816110a22de44638fab166a58ce3918762ac5b231c406877f0f062de45bb962d152a0e1491892070db62b5c839963185da0d648968a50ac5b58b4528877f16f2231cb17cad520e22daab16c78316ee22e4585431f8e2e4dcc1ac82ed0e564ea4a0a831eac571e241d856299af2064c65e4ff1850a3fc2a44c741291150361c582ad05a604c41b0833c9193134c5a786eb099e191420e8573119205841c3837491931b8c56e88c90ec1203e37586e3070a203c8155401a802501ca068746ac4f3e341008487055558961c0869f0b2a3e2ab11d5ff16f214bc5a353338cf24ccab10c38d2751587e64e819f1aad1fbe65b8d7103263852162c20f058a1fbc3ea879f000e0732b0ec1b90fa24902851c0492145586e0b39619a3c61bac2ac561789325856a368468a9c319fca70561389b258460b3855cac1f11d41e1560d8f0e174a847c71f211d56162c09584ac171a2c2fd54118ce65042b04c1a903564d0ab03c1bd04894b6638e92d8a5d719cc975514b8e3e452a85fc579217d42163c0838d210958161c3837b0995580e349848cac03097406d8256a2db41348b655fb870a57eaaffc53b018d57f61f4848ca2c716348b15065828e06b4832834ea6834d043c855fb846a4072afcc78705b657de1ac9492abeb3d140cb8cdcabe73f2c7c88387210d57c68108766a47714bc91d55ef87060dc2af6d205152957ae1c38370abd353fc1f7917b247204cc82250878ece1d9431f9086abcf210443155e5878a13c2a6dc16729b6483c37295e3a9d647da278c4d109e1578607f82eb205548de07e8139246d13c629784f0abbf) (ReplayFast.packedGroup 6 0x25341738a07141a2c5445788b91f961e5c1b981611852069c0da89d29acb16cc2aa4c29807a00ec0c149d393a626b6aff85a092fb0c8c488894d06ee23ca4aec66126d11cee900873b12ba1dec501495da8ce1dfc3ba86610b2a574c4d6473b8efe00ec020807d00fe1ceca3388e513ee25744b18c290cee3e3423a847f08d125768c7859513491cee39d8781018d1cee01d804100fa01fc39d8857116a57244ae863111ca519c7c694fd08ea26d426990570aae25b420e94ae92bb1cec45a95c9007e0104943895d0cbe17ba4aec77b00fa01fc4f3871d2ace30a424f896c8e77210c39d89538e3a1854869473b8a761c244a9873b0c264a1c47289e68e770e44a33908f0e760d244ae877b13cd25767c68201067a239428d898c92a70e44a33853b0e12198495088b90f2e167c24f895d211e1cec1a4897d1f1a0804ae3833d288a146c33b895292fb165c4be495d80fa01fc3099287185225726b0c66929711d662c187850eb130a601f80410cee27fe31885ee930744ec7ce479985ce1c4433383790f320dba488c2cd28d52396389957891bb0e1c1738379280d0c8e38b82ed0645181e11d867d26351776028804f0e021be41a342c580a2013432d865305690156488867700a90176074952880ab244433680451902362c4c182c51852362c02a8da30c0e259402e89fe80ab23941628c2900aa24440228c810092359410f85dd0bbe36146b0844111ba09446b580e905c527fe1628c291b162594220926f1b09239633c8910858b01146408055263d017620584091b2211046c24055809235940228c81052e35ac13c800300b635dc6b780550fda30a202ac9ff1ab601246b2804519020a5c6b58d6f04f2244402a805700b20174472925d04d605ec6b08ceb06120b12472c0491aca0804a338911009619fc47a903511c927fe0248d65008a320414b8d6b13fe35be48880451902091c1298c290cee49724ffc045190201246b282a71b020a5c6b582790006016c3f68c290322351c0bc8d9c930711dc6c84911808a32046b780c9008a32046c58ba9269e01146408d6f01d201246b2927301d636440418d8b0caa070410186051b461b4c3038911071a27fc1f788950e46260a939d273008a32046c58ba9269d49ce0228c811ade03a46c080eb1b22020c0248d651b1619540e08f8b040618146d186d30c0e24441c289fe9adf01146408d8b175235bc24488a68c0f181c3538d6a9adf011464080491aca362c5d482a3269d181e3518045190201246b28d8b175203a410d829705c635bc9a78ff7009235940228c8101d20a5c5d48d8b1ade181c4534d6f8d4601246b2804519020a5c10d80e905c649cc6b783a11b4949ce1348c29008a3204123800300ae016c9398d8b000e2ea41239641269e097cb1f5641848e099cb1fcd771ac20c0c0e6512f8d4e101489756058cd25812b1ec21b07320cf2930c21324c14cf60dc8063267958ee14d80ccac730fdc3d0563187f61e82a96c0e92a5958be1159066ac5b084c94c5625812a02740c4561985ee4be29f0c3f927c1584626884f8abdf053c90f55ed82ce2c1aaedc4170aa556ce0829344ab63024406d80acab0f228c39a557582860844183834eaad3023c056552d853644f2a84c0ff2a11547607e81390259002e00580aca1e303f4878550982820472a71c255248122263558889218152e6119935ca17742ecac38aeea957094445f45458a02151285dc37b2175504610f8202a8131b2c1d8538f84264d9e06f82caa5d307dc11652e78e66402a960c2e7257608cc0c88372a5630c1c94c526181be4192185c2e706f20c2a1d7c38b075d427e20b909ea06b41c481a951ca423031c0f151f59c8e3df42ce8f74a3871c6c38495ff22da4b9a8ded5ff0e713efea438fbea36f199c383861525aa445a8d7ccdf1b42064c72351ad8e0e56ca8d0c4df25d1232621788c8a2031a742128496a14b55d481d879522021b7488b506ba24a218a2a6c07700e615327f2c69300a60134212906a9f5301cc03b855497171a5c39394a6971301cc03b855096fb16342a84b798d26193423886ce96ef103420b848c96e300fc9b34b5d809e014c2954b1b8e620bcc3814ae5853e229a52ec387241e3ebc81549f3884215724f8c5011b492726029938e876f109422b83b709211dd64e48b8913e222bc7c8877493e327cc4f8925f229a2c2c1bc8b1b14ba398c57249c99392502c5ae477596e22e2c1c3877496e327245ae8b4f8b2a2cfe34e8b35871a3e2a550c151243d27264e48287171527264e58b8913922b9459a8a5d06f21c3c173816723421d341c191e3154218e48da916116352cd64e48ae517122c544578fcb209a0df4119961a93932e2459a8a5d11560dec119838302ce2a843a689c92c352cd65c48b35231e2c6a59ac9f313e2398a3b8c58f0ee12c3e1bd8233070a2b5e3468370952b12d42e64a51844e0b8a0ebc71703ae4f024e4c85b1172497c1bd837914ba2dd457249c7831e3312464c69d092d1dd63b3876520821a343918b7d1542412c59f463f89b25424a258375118218fc3b147718f021dd22c9c42529551186173870f26b909be36f874683c7078c5a787411392271c5bc8b7704de164c2be84610cbe19a43308a51235a2dc2230cb7916ee09bc0f18b4f0b261dc44648a5108c23f9456b952b1529))))) (q (q (q (ReplayFast.packedGroup 6 0x248411888e5141a19a41c1935c839321444a6406f8e56575201ec8e50079010672c88df189500f624a806f007a07244fb875f003201e401d803f00fa280c02082e31cb230dc3c488db110e3e4454c4041892a280c03781c913ee21f4346803b007e01041c29305118a19e443c85ef0c261aac3578663093258544b6406f892a07244fb806f10f900f624a81c913ee21f401e806f856e234201ec03d092a00ec501806f189651ac47688df84aa3b02037c0790392006403e82e30e3612544fb887d007e010433c91930be617bc4a4870511bd00f624a81c913ee21f400c8079007a00fc020807d00de0b8c1d0831b1292280c38d870b0cf217bc46fc613070a17ac181907880df12540e489f710fa01bc468c2bb11bd01be0378495039221f43af8a030f121c6c46d88d1110d236e475871b092a07244fb887d0d1a00fc02086ab0d5a184c2d785ef11b625b433c8441087623b45e991b891d712540e489f70cca237ea3588ec91b7236c38288a1107e1aac35686130c2a16bc4f3896d088247148b1898c91b700fc02094450be2197ca15406f892a07244fb887d092a236c24a803d007600fc13688ed05763084622830900dd236e01e803b007e0e8418d894911b630941818c2291b70c241838c4c8393072446d837711bd239e18183051a11237e46f871512821c6c43e8385246223046a9903b1f4a22b449748df892a01bc46d83770391236e43e8495064623944a487bd140523467c8920e8bd70b9c2f541c9807600fc4428495039121f600c849511ca246a2d7c03f00825262180c70d0602481224ac70d092a1984468832310fa12542d7870d0d0a19fc330803b007e0104136946d056e11a424c93c3238d23561bc860691a30064468832311f1234600c8495274a22dc43c85af11a2235433f86610d0a00ec01f804128d60adcb0b86ac91a3190c24a45af91a20e2446d849512d24c142d788c091b712548a688d9915e3e44a7b45af9f4a16ba468c495003223f48a688af1f220e1c98289148c0f0e14303487d91b2436a39dc71b0e71181e11a8ad686e30dec1b8457b8e0e1c3c4a04495892a181c7d3871b0e422784336857a8c0f00ec02088c11f4a1e548a694e70b5f0c8c00c88fd0b5e249a24ac495115e3e4400c890f24261dd22d7c385240d12568a689630eea1c6c38685af11ce12548b589a48b5f0064839890e8af700fc0209576892b010458643198e1a199c8949056860340848e3427199f634a42ce8d2c849b231443c955c8393239447640318d0a1aaa00cc73b039222bc7c8907100621cec00c81c9115e3e4454c88b510861c1c38d8271049a184c39a866d2bfe0b543c39088839300640e4866900621c1c4ca42718e7600c438d8a990ec21d9412689db0c760e04309872f0402412c51c898115b624f2126c03f00824a1c4ed866d0bdd072600c81c912220c8c46c41c98e76006401887070e36072412686850cc24b92126c03b007e093411d90cf059a274c4b1424d80321cec018871b22d61c1c01d804111b6237c47384290ce252f423480c72bfe572a0e4c73b003200c4383871b0cce39dc8ec4031806224444754031803219a4386873b00621d1c4578f9120e22784a6387751696412c4c4403186fa0c8c4a04019849a072400c860711b600c401e803b002a004c2c2816d031109360e48019007600fc4b688ed047619fc166827083932394501801912da0c8c4a4873b039223047d289ce839300ec0208a9929ce27da018c67b00760104214857b08d900664728a0312fa0064298898d0b1a00c44da8579007a0104055cd3109de3d52018ca030032150429f85af06321c2439d84d3083e415c42b885b118e2a644fb90cf11da19ac055824d006201be19189488063433c47688d10e7609e4018803f0082072c0e487930cda531c3ed85ef13ce07b4309868910fa47f200cc31914061c2421b873b00de0054009801916fa26d4269905710ae216c41288c709ea2a644fb8495298e25244f3830123f92df64be85af00f601fc18c8a030e12309c47682550af22df42a8858d1e41309e39d871b007e010486789f71532230c42186792b161cd25bec03d007601047bc8f532a1616d4a40497d8b5e01ec03f83190e76280c90885552bfe56ac4fb90cf11da094439d838b05aa0e1c76145af80f601fc501873b007616bc2aa95ff07160e1c62b45af940600f401d80410b5e14c44c6858d184e13bc62e45af8b5e01ec01d807f18ce2df463045af807616bc63185ab18c916be01d85bd0b4e31aa18cca03086e1cec03d8079007e010403f897d0b5e48442aa95ff187a39acad58e7f088227dc73a866d063217ba2d7c03f008230e42d78c3d807a00fc61e8d0509de39ea61ec03f008239b261cc03f008230e473785ab1ce130e661c803d007e110461e85a91cea13bc6814c3d807a00fc73e84ef1a0d30e601f80410b4e16ec73784411cf125f603d803d007600fc020807f183e30e461f84ef187625f461e5035883e4542740c047224539de1c3873a9caf1b8c82f45af9cda3a0422085af1ced38ae1298e569c1b14d438f87389be3420c8814d918cbe51126c5c6610e9d36167ca86452c3535be33391609aa306646ad4cf99be20c247064c299b5e48bc6a84b159c56523c67c49d38cfe09c24bec5a70aa91cee39d832312fa244447988e50466) (ReplayFast.packedGroup 6 0x1f6218807c92a703a4b1d405d852e01724a6c2072721137626e89f292931cacb1048c989c2427245ec59511910e3e1c788bc822f0bd408b49418e2e537a49ec71727811bc638b92ae80ab011c02a43138de21bcc37783129277191487949378f0e54d23e4c3830f9124d638e9566925719dc959491b8e464572484c66d298123ee327914691c31c3c52648d78c9a547a469c66d2a21233e38d9078917b08ec45e42298026106c11490ac823b03f408e47698bc61aae30290ee8d034cec97d45ed81c258e21ebce4b1e9a065c671428f8f2a3e9417392ab0c720db20f5c347067e0444a17412b809a014c247892d03d60a3c2cc842f09224f8c349869902562714489898514ae0e243b488c3118220943ca83d7277a27ea1ebc70d222e259caf28464825707ac1478053009a123c2cc842f09221a64340865527c604ac1eb89791212270c39190f5118a21e49de89d10cc25814a9588e1257224da1ebc053009a123c14785990d56462c029804d091e0a3c2cc842f0d5607ac9f184910d0217b483888c511821e54ae488c3109621e43f5872107ae264448e88ef07123f3433282bb11a6220a355c04d00a624b40f5848f051e166421784910d0204ac2f6907111821e54ae488c70f2e1c842eb86ab12aa25bc94284d1228224aa2f6c1eb051e014c026848f0b3210bc248869912fe2d2c46087950bda57244f545ed83d6014c026848f051e166421784910d3225fc5a588c70f2e1aac4af83d78e260f5a095c1eb051e014c026848f0b3210bc2488699125a1c1436d812b20be23043ca95c90eba27aa095c053009a24b409585ed0e1a27422f6c7050eb904ae36d81eb051e417c4638797025617b435589548bdb1b6c0f5905f11821e54382828f07ae57244c8412b80a6013424781eb051e166421793e3125a17b436d905f11821e54ae4812a8d57127c48d412b8db6417c4608fa50e0a04ac48e9285230e23ec4e788d682571c143ae896f119e127c09545ed8db6014c026848f03d6417c46288790fca1c141478599085e124434093e3125a11ac05483d7231624d448e88ef0cca08c415d82590d56071c30985ec926b1b6cadb43d780a60134247828f145a1662147c28f07ae07ac49a8fb312ae008403b83d100e6013402780770aaa26c438d95ff0e1256ac7b78f5319aa36544d4843f033e476453589b8926b0a1c0f54755883e1d5244dcda10332337a43dc18f18fd1d560b3865ba41a3e52147c3d71f6607ac02680531336256414789c50d26124443d89c30cb624241c4876914d6409c4e8465b8cb60b54873428f9f66266c0268053125a01cc02780770d0a0a3c35093e3058a196c1c090e710f6270c3908763113627441cd875490f71cb4a53428f9f66266c0288909051e40fc4e1428f8e420a3a1ebc053009a109424886990d024f8c7f28fb303d621ec4d4891307ae295a43dc87b126a268448683892b264ef44f54935a0e2230c4218953050e26c2469c5f70d5521ee4cd890913860f5e1c48769118240ec7d288ac83d707ac4ba89350d26280435089230ca60134038804f00ea45cc47b82e3057632bc6b48edd033e064c762839d1c0907ae49a869913de1a4c50086a11246234c4eb849f10f63ecc4c9812b80a60144021804d009e363c7528f5d199e04a409581eb03d20f541eb80c5205121ee49a86931402198c4eb849f0d3227bc35089230d0201340298051137e107c7528f5d199e17dc140887b0d5124d60268053125a123c2488425085e25d42cc89bf126a463c50749358eba24be0398053009e01dc49747558eaa24be37786f3210124b6324864d0921249e0cb819f1aa9248637786f30a4d246e026804f1b1e333c0c985a2900f0de440349158292051c39c4911832e0654640490f80a20134027838b067a0e8415548ff895e447c247931d251923f6ae488f9a0422d2a479c3310e0523b624594c486431c5c19048eb8e2e4be2472c151267649da46fc2532b61236e009936e91a3178c381487d806603443c9477382ae5402357d1e10b3116be025853d0a5e3f0a2bdc33d23f20d0227dc71b0e422d5a279c49f220641344309514892b199411882bb04ad0c7638b831c88d304fc09e8ef88647004c37d870116ba427401741c9828a038450440a782e60434af7809d1f6605b203fd009262d01f612180cb014d01ee27d86dd09e501e64068add10b622ec2ae86370e9d00fe009804f1fc100f6386913480270c8c009403b8c92195413a4019994609fc6fd40178cb611a2009c03f0076239401e8013141a27f49d2803d0032004c490803f11ca28344578fcb0706481a00ac6612a55004e1c6937300261a743958f8b0ee600541d18f50802b1cac00a807b026a00fc00c801700fa0d0419e86f50406364495588b52a56006448a8b3311fd004e472801900f60054009807f12360e349b9898d14061cacadf9517139a154c4da816d0a6a059c8ff403f807e00f41c6894c807f00f44a6803f0f0224d447289490af6250401d893d0cc201ec00a807f26e624b42a981350a6a01e43939517125e444496e89270c2616ba03cc013003201e40668941007624f403e807f127618c430a8f4119b2067c6cc403f807e00f48f2894c807f00f4395894c807700f401d8851140d00ee01e81c910a200ec01f8885007a23cc4728a0d06fa1c2c173803d0032)) (q (ReplayFast.packedGroup 6 0x11662d484591ce1262626989889a83388c66081931af9322e396852698f335046d78193191531ce63c819d0322066c6394c799852063c0c68c7891e7142c4794c81a13235440c68c80a13336d46a88ca0a11b3dd463484411ead26d610882131cb1010602090f713692ce66378cf1033233b2276c4ed1671420e20884cc94a303bc528426f86f608cc334826f06d9420630a92d8a0f3198c43c8835088655b435450758e2e1cbc95f50738e1e410a46dc15901ea236a822c23b207319e432e437184660dc2587c669161d0d968c991c1225a4ccc20a836505ad40c6208901ea05306f40f250218ca2195c24850098046033241cc0352621129e1fe8839094d3fae94f92e09b53134c4bdc70912f535460c78d509a77021c8894c87990e36a40c98d3a9fc714bc7e48b4a991f049c86f818d0326323a677cdc919de0c1c6dc4fe18b3a3782695c59d1a553f76074808c9def385477e859d1ded3f56212869909213f1e027805106793f1643085a09c57059ca7591e29a07014410f808c98a7142c1a14c4989a6340a25dcfc929ed12d625d84b5011930fe6298c3f049e09546244c3f9c5630fa7e1d2911eed3efe042808b05c531461288c509f17351c0c98c909ebb230c8204f51854a11cc32e4f41870629ca1b5c36b11313b8e34992749cbf127c91e4d1b9cbe3b8c1838d1a90d30e1c0b3886890e3084c85b45fb82e6382a27fc71f10e2210c8fe85fb09fe1cd2790d2cb211d3a9638491bc9cf757fc88c4e799f8e442a73bc9751402127c4eb4a93952620fa73ac50d0a512f4e2c58bd29ce302248cc4e6f925a1b52736c663093e55ca50dc37b143539aea5389e29cc708f49dc4dfb8e621cbc8084d9981fe4ac26c8c0fd2659363e01980db0f413556331887928be21fa147c379051d34c62bf91869a53137c2c880129a0f038439c8735122a4602276c63d0c7613b2682d3730269340e8b28b6a99c754345b54cd985da0c72657c0350282037c3c94ca3842a44ba62fc6eb06dd2dae46387670d1a1d943918c5f11722dac9119041280a27b45c14c5f918e311691194f70ee92daeac98633254127b65a2904b154d279639595be93bf052c9a149d9883e4b7c88b49c182320d247fd499d8d2619bc3c186ce92f714eca61495b84325282315c099017d07e60fc862b21851ace20c84cc8a431cbc34c94a7207e0fbc90a81ff00261bf44fb843122f6125c075809f114e19dc3594013a42a40fc10f81ff07de1cbc34c94a7188a1484a7f813302a62784009849692731a747c5490b85765122484c0bd28da45ca471c665195d23366158c650a02317a426c0ef05c520cea8393e28feb1344426410982125102225c62310ee1fd2224c039006a57fc03d430f88922674187940b13c9112618789e508924c244ad4449889624e40198039083e23342248833104a134c388949c919b0c3c4f286630cd6276447188558e264c8a225c30f13ca23340198039279221544ad841f277a160c4e0844b06ce112424f866b13b2238c1768908889720cc412844b0e12277a42ac30f1fae2792225c4d329390c3e019803910aa242c4ad8667061e33644ce430f885e242c4ad866710aa112c4ec8693006600dc01c80350e1a1d1c45b88b5106a1f9441287f706ce112427c961109321914375897b04ba0c3c2c888e3127212349bd91929217112c4ec84b1121626744f686692316238a4f6c70d089627643498039121626747f1822f10aa00d43a388b5115e20947e584f92c221baca9f897a9217215438684d3293a2094a52485590aa0dec471485586f24ffc49c444b8896256c8a688b5104a22dc41a844b12b62dac4ce8033007200d438684f906ce133c24f90fd1381112e3308ce311c6112c1bc8ca31271112e3518855133a1d04330842519c6238c8f4890b0cfe233430389ed0d3a165432e823d047e227c3868161218222bc7e5844a99c700cc01b837b19c532be019803726e12dae351885593b219846578b6b10a932be3308033007232bc4ad841f089220d445b914c90ab27643308033006e3e4c485885511c6338e119825d0fca22dc915485593b21984019803910aa256c66cc41f0e9e40c42244855a3d21cfc42a89ec995f23341bc837b12722b6c4714ca3919a2b6a631d32106121f5c3dc811c98bb0c1494c40138026427a4e4c0131391315e0098fbe989b004ca064c45802657a236cc0130db130f600991da9873004c8e94c3780265072613c013290d308e00994269843004caa041a38026068a5e9c01328512df60099446897f004c25f456f802615ba264c01309912d7600990aa95b7004c7314ad780264f4252bc0132135293600993f0941b004c8464a0980264c1a503c0131fa9280e009923493fb004c92449f7802643b2169c01305a527ce00990e885af004c16b48b3802622ca4f3c01321312786009904493b7004c81c489f8026227a4e9c0131fd527360098fdc805f004c017408d802602324e2c253219526d662a82511cc91a7e34f869704052696009841720e9265687d819f032e357a4c6c45703be4d7a4c4c59b238524de2c689368bdb012c2f6407f81b201fa4c0c04b27c111861bc84608c7f1c8c31f497d806e428a4b6c7231f8923ee32c88fa86171c3c185480f8d1a203a4b4c2072c39211e3838846823b04e408e496381fe4cb21ecc3f507b1) (ReplayFast.packedGroup 6 0x359a69ecd3921e604346ff4c899a7a32240c98daa998735148854c7f98fe06540c98cc298ff35fc0cb8c7e9a8b35140ca818d1bad35166a281911afd33ae87a8ceaa57f1a4c24b52b98836105c36b516188264582959c38311c14ac656e93baa55f0134029848ea54b07fc01742bd89a60af261ecf67254a3ac2178c2ef05e2091461e513f8e4244fc83852aba04e41c2953c6712a094a468b68860a51b16843cb8b6aa50b0e14551527787062a922c9c425053e164a14ec1911e990a4e149829d0cb949d693a8d499a92066c0ce8c829a93324c0cf8d48a4eb331c6c181991bb549ce0c88f3a9893059c62450999f56161a7c5cc811f1642628fccbb3031a2eaa610c43518412f068fc8bc0a4df566472544cb8e0e132a935cf491b42067c66f526780465102925cc27068149266ef81911e6d48d6383902e83d71c040f54c8182c23202485c665121548c61af963ca45f081c9354d9f81be367a909c4112731073e10381ce884f109ca9d469f84321a7a464c42d119146ee34391ba927718f449d4a0d8cf22832651c0e31945237638788dca36f1a0c8db4c398e5a30e28ffccdf1c8e063c6f451f997fe06445d851e59bfa359c0c98caaa3c357d472151db83ea0d0a665c04b008a332a6c4c04b1b11474e3a7870d286947168ba937b0a55470e5e18bab03262e72816cfed03824e5a7c4c425289a12327aacf771f123b7a633c4050c3d113e7b98c6708823d52154c2a9054a113a812d025205a00c28decf3729623b1a8dccc272991468e8d180e101be3b428d1ce0701c638da43ec87d1c1d367675f8f250d4e3c5a66eccdd1c86064c6ce50d9806a43628ccd2a70d59379e6f38e42a327392c6d2cded031a36928c0c37d19e9458e0ba8c868be707642f94e49836a14a25f9cbf31c913d467a888a69ad708441058e4e9963381c6588d6a9a3305040a38d18a2c3105c2334cffac52387a135ccff04d545762c08528980f301c72651599ada0654764515181a6036460e51478ad250da889d12f03153d1e7a38e3aa1df444c8f350b98272050c6b84e51884a4f8a687d0b91dc118d6386863499ff3944687830319fd437e09d81471ae142e674785f71d9931ce63990ee9bc3334c6f081991b251f2626c87c89137226c6f4509fa13e36dc6af819b1c51427e84f8ddb032a352284fc19122b12b962418ae49c6b063c6634d4b9eea3b743538f86990f321c84f4c95882e1332643cc871926064c6a44c87831e06346414c75990e32540c7818d18e9325664a81991a95323e85c8dc690f738d4647887b21bd379e6f3818d1b3935666ac819f193d44ee21784250b0d338601a90b697e72fcc6705135812e02fa00bc64f002d44be2b28586960318545804d89808e3622894c3330569448e56b8ffaa2271e042944e5184d60c241828e508773104c1dc408b8116444a88cc08501021542889c0870aa138d66478d448d3f06ec34f4c7b98f638d2885cd591c4a066c6d94eb7884a507a40ec64d23451926324881c99d31c2c44b958699cf33a46734e538cfe11aa688cfc725d2023267cd36526c605b267bc9e1092109ae7298eb7060e3442131c26b04c533d61bc8a6299e733e46798cf5060633da883c66125aa43ee38790c09a73009469c50ab832a064c65f4ce7a156339c09e8cf4a1ef27842464c1f806a00dc0198c1ea1eb065469050f3804e5172722c40d220d31c62128490985331c46144d7b848a34e6014816c995b066c6d64c7b9c0a1a9c722492798f6249c6bd4c8581c2101485b4c7381be32b2614cc2918e632140cf8d38a1df367c65650ed831a06546ec4ce9828233a26cfc0e31b3d384e022808f00661e7c3d887a9057602b26ffd3d7005d21f66ff86a71c250e461c8833c8f631ec443e50e98fa607426f9c0510436023267cccf9060a0c1c6f950e7890e3b3286dccb31b8e06646b650cf9c1632cc0c98d6ca173382c0c68d6ca15b167476b4995932a331c71481931b052e8e10b8ba29a87350c0ca8dd49c03038470050ab8286050409c8d4c9fbb01347ee4c79a6c602fa3d8c7b124cd31c66398c79032e06546384e2183ba0d8c18d4c9b9c42326a84fcdb7194a06646af4e21924e3882658c19319613d1e66981931b2533a60a3813b19d138060698cd2995b38049258cac97bf10445ef48898cc21c1c4444bdf81e22f7a6d1cde11c7606346c94d9f81aa326a60ac63117160232204c05308120232607cd9f032a3d1a603cda7032633925f9c1931b452f7e9b1939a97ab012cb184ba981d6420a5d1c40726312e6e07884cc972b19c4ac440af972a02bc749859b180e2e8c2ce8c0f081a4c4a5cac0af1d26166c5ca8c070b3a4c3c6074b9597be02bc749859b180e16746078b9b172a2ea25cdcbf3060a05046c88195032606343dd8bff17362ec4400952d1fd22f52057c0af17812e56206851502a6154a057cc1b180e427c21b8c1502e605f40bf8bb117462e545f980ff01ba024405787a90f6e4cb41d18bdea147056c9bc509f8e821cf42cd85871829194632b8651092542761fe90b89d731cfc3a085989d27194432b848c91e74be438b88f2862b1c5c18a87029d1b0994a2c4e879d1a3a1c10a82091d253a1e7468e87041a3ae2746c20b042e084c746509b9d2a082475d4e5b860a0c2472d4daf8cba15ac8194d7d82a627226a8c2172959))) (q (q (ReplayFast.packedGroup 6 0x11ec2328c86856b1e2464341c581f239c40b4840b038a3e1423d81351329071620580f91ce205a409a842f038a11ec23e80eb0ade15b484186b3227a1bcc38086f9056a0e841a042f19c7e06546cb42b584820ab40dd85f0838b102c07c8e7102d204d40b586c120620e843fa81c5088a0bc417786a104820c740dd82b4838b00b42178741047a07140dd8cd9024a062c134865d08f215b437c924a838b08f42178741098a04940c5826504d2071432e870108f215b2360c40b01f205a41d386c106b211123fac42f0ade28242b4960e8d83102c1d380f902d210bc2b5930b17361064360856d0de6250a360c0f902d2102c1d3856b261610bc3a0856908f211d41e18a09047a197433e87888ad7062c94a826c881703e4205838b0ad518360a58ba28bd303c489a456b82d21114178835908ca0ec227bc6f9068511969de8788888b39c498881251736062a205d3ff01f239c40b4812503162e6c217840b1f0a15b43c486f3230d102e0b5842f0e8215a423c81d504c62824613823d038a1974194867d04d258aa178cfbf203d0aa6b03824503860c72135c71b0a7645ba0eac41108160f0a0d1c53b0e1213da07cc1d525ba03e433894cd0176462c21582a9034619c4a6684290e8209aa154c0f903aa462c33894cd01764b74215842908ca1d0413582d525d24a9c504841505520b1c1d3426ba79a1a4c3388465263e09ac12288fb076e223c7f78625205a1bbc9c941d5896203e607c818703aa0612135c65d0132581a0eac1d524ba505443d41d58d2610bc33988b281f303e40ea826b06b21a4c96e856b23ea05ac3a0844505aa1b0c32e82f12c0e0c72222c69325ba15ac0b58741074e0e2c66c96070cda1972135c1d523ea386c07c8a6b217609ac1cb82ff870e3892135c0f903aa386c53590bb25ba1a4c2b5816b0e8209ac386844505aa0e9c1c091810bd241bc36982a50482184c2488a0907d60bfa222ce1b14d647d4222870d21760e9c1c091810da6184c2f494f305fd17a6821933284d703e40ea92dd0ad605ac3a0826b05aa0e2c1d3426b9c3629ac85d91f502c229ac79a869304d611165be86c30736505432e8ff3067909ae309869326b9075607c816903aa12dc25e89f3045b055480083630249075607c81d5097a27cc25b842f0d6e1d0409189e7011a0ec46bf81e1045907560ea842f0d6e4bcc1c0849901f205845358741088a09ac16a83b11afe0a84120856f08ea18342f4426b897a12dc217838102c21d0489e86c1093211d454485e883ab4bcc1c580f9097a27cc25b842f0d6e05ac0b48741227a075413586c1a8463e142b792bf0ada35fc0e086f9272d1ade363940884d711d425b8a8904d507564a08cd913ce02341d881d5048a35fa135ca6b024a021c1358445a1761112135d2f314d64c8413583b125de0a8461e426b8d8235fc1229029005a0f442f740f982d21d0433982db04d61fd496e91470ad637fca0d8693047a1b4c50486b7090e103c16380b901f11fd613584b7097a0b1e1b0835f011909ae16d8673048e05a453586a30e820e9c1c0826b25ba386c8a3856b1bfe506c349823d0da6282430994f327fe504435b83d326f6121c63987f505fe42ccb118f6f1df23b5471e8cd51d563d4c1098147008a09fc01c83fd058d1fd64039623170e2aac5a4868b0fe9201e9a7924711862e0ca7a8b3c8d6f0b6c33986930da612441e1931f24c50bfe1bc8ab315be260c560426b85b60ec41d38a6b0d8e09ac8e084990702091c0b086a30e8210bc25e82ff283644f49bd8a890bd2588c823859f19963be476a8e3d1ebe3dec432821301be051c1fd88250892432a2f4c8070e1a17a4911907115bd17a646088c70f2a1e5c88b8fc115590bfe0b4842f20b608f42b78a09228e583a135c2db07621b1c1d3838102d205845358741085e416c117823d0ade28248a3847507862a2413582ff088b588c78d42ffa69e23047d295ea84d70b6c1d886c723820f141d3941b047a08bc35b8499070219cc123816114d61a8c13588850316077c2f48119024a3fdc09b8e8705fe588c5c38b8f16921c9452192c285ff4d3c7ad88c31182210c7d2931b10261ff488d932284d74704123816104c605d493486ef0dea1c141359623170e2d2457782ff09e2175c39284d1291909ae1c0934f1eb6230c46088431f4a4c6c40988150ffa1fc46738445066a04dc743826a99cf0d0c6738203040a09ae991826b26ce33ca991caeb069e3a9279ac38726464d3a712cf3d1e6a1674712535f87ee4d0a8c0c65f243246043a552198e0e48629aec66d0da54d3e3b292230e462d12991c8c31182210c7d29322a6670de41bd8a16a6474ccc36f9322a6674ccc1739322a6672b1c8478aeaa64740aca9b8374a64329645708dd7170508b61d382a104594c6e88d837ea6330f4c8a55313abce167a988c08501124c1e09289f2888b505422252e98482573278ac8c104df3e943ca826e85531a4c2178741096219c423294cd05520eda70dcf1b1c36167478a52dda5ba390a263c4c7098202328e7c1bd0442473a96fc23d005d4b767b9859d1ef1416e3a0905aa59703c4315510b9a423bb41838e66a1eb32840cf8d5a9aff1adc6bf504795da2e3c4708aa89bff19cc8234dd7870e4aec7d7922289db134c2764dab88f6321a6bfc6c10cb935166c68da70bee) (ReplayFast.packedGroup 6 0x3f9e79d859d1e8536ce09e81471abd322675c8c888593084c16490b5069d325e0a38c969aaf1d047f34d439a86426a529ca53032e06446494d4f99da064c6374d4d890e149a69fc0f305c5325e09e814b1aad322682c859898ef322463b8c970332353263bc18f031a31da656cdb30681204e4098d3f195a353a64fcc9f1bc91afe35a86bf27ad34fe0ca81911a7d40b633686d499ab3cf466a819f1b29404e01683d09fe70fc447d4fef8e620d0a7f0c5e504d93f6e82292f69f8b1c6c96387389f8708345ea4fbb8e62492a7dcd15119ce30d27d7ca4705762a32145c68d0515181630294109f071c04293457b8e6215ea78bcf171e393a2601789f72b8127f6291805313f938e6181897c9c6703f47404e099c661ccc71c4e039c061ccc7044e5b882e09da6d6c20d042a3a2268acdad0b3a3742680ce5b1a020c0c68a4f7b81c644da7b7c23d13ed3d8e66285291e7d37c624f8df09ebf45b47e24f179e2e167470e4f53842e4d0a79ac59f0e6a126430995ba9dff0e149589564846f08dc7ed4edb8a6a46b275ec68d046240f2755c71b0e0e56e2736c3f72141222e30a84ff111639b2743c04d00a64afa72ac7070e1e2b12722c4b521ed390e3978a8901360fac9524e3d904a473212dc665057608c412d4e178bae44fa6ffd0b12c150f9631483e49bcf1c1c39a4dcd95764ffc51b4ce989a235fa62fc2e719d11a7e62f948486431a7c19044db8bb2136c44c4d6f8e1e35ba6d9c21d068d18fe173863e911318544444db18cc21c1c34292e49aff1c3ca9743e587ca2a226bdc77b242d35ce0ab8e44907b035c41e4b799f5e0bba3d8c0450f611b6634992af0ca62ddc36c46538c9a194c3674a5196f255822b7c56f14a2389a6adc16715793276047827f193935667e3924a9a8f00d48ca89629a87082c1098e8e99cf45440688ca4999f14ecaee4c25806a00cc6124ccb8a5e332a051c0a31af5332e29d8af8998b14ec2978ac493ff27fc6d88e230336355a654d0f32245327e7f08db6838b1a8481485df11da071264ec2130fd932367e18e4a938b084c4e24c7f81b6084c63f462f8c5e18b404648b391663234711429d853a392a648c41122e932364598db1033a3272639cc731bd911ce23986c50d764f1a639cedf18d634d47938c731e0531fe12987a711bd31f607f8ba298e7258c91388de93a7274c9cb4c518c9a194c3694c47832e06746d94c3b812a4c7c0fd802e838b4bdc0e2456f94a215ba616cf3f1b2e066c6f14c0b891a4fbc2474c058df21c048ed429183820a441224445888a587a5dfc049008a32a25d1c3052c5909f613e8209226d2b0620083f51ec5271e5608191138d2b066ec8197192129465288ac097370b549ee4ac1a1da351a365c0f70d961aca32ac64927bd193e32786550da5294e6db8ca5033a38a2225c6bb089529460c8818d1b0128b624580e90d862b9250ecc2d1ba2094c6e149ffa362350a459c8b31baa063c66048b38322065c646488f998a36040c98e26902b31fc6ac94e88be719e42f948139c2e35cc0c68dcc900f0e9c36183aa88ab1154aad47f5900e0de43fa480795b20dec50e47f586ee294a360c70f05ce404a055c0ab242106869d681a08d6f378c71f818d1b2d02ae9de80aa8cf7085c94440f981f20e9a205c6c11cc2314475e40ab881602aca0a8184855f0abc66a456b977e15ac60245719efa36842808f668adf36d40cd8d5a8817102c0558de68ad7167460544658dee1bfc1a0444b8d8a0b6c9654427896e12f480042af999e167464f40ab881602ac96e8f8509621e2205bc789075902ae20580ab25ba17a40c58107016e567420580ab25ba17a40c5941519b902ae05580b70b3215ba055c0b70156166496e40ab85b602dc157840b084e02ac8799212884f062c083856a815705d40558f78881702dc2cc42af816e166435b82db0d46091c1578eff1f063b6c7218f79271e084c203844a85df0e1481542af9dfe3e0c3998f7884d71c341354293882211b2126c24d29ed03e61ac8124816f02dc8fa80f908c908b6100833c844f0e1c93b41c5a0520aba05bc0f9038a089c7dd8185030e139c05d80b702aa04941b184ad011902de7dd84e7030e02dc272802f08ba02ec0c28429249a1d0411683b107560a4c7df8d3b05de0492116cfb90f11089e0e280f90e8208b407b840b0742089c7c28479095a40040c5930b017a4a0c3fa824114a1102e11681c50816062ca0a84271f0a55341cd87012755109e205818b045a03dc0b481c501f211e4256842705de10a43a08677141a197409282411a750bbe1778123063a08840464427838a11d42b484271411131637793a6881708b40e280f90e824c2c3fa857108ba02f49858479250609040de93d50bdd08b60e280f90ae2071425984ad081610a407c822d08da19ec3c484c4845b11e40e284b3095a102c0c5892b02d210a407c874108aa1974403822d0761201e0c58169045a0e9c150818b282a1e2451686ef0dea0d0a360c6c1188e095472a46c184a6093c61d440b838a03e42058571a06e15be3c48f848817071422e80f9261624ac0b5874108f211d425687f525060904b0381c10386102c043875713fd102e05d84c502d204d420544c5858e0ec2205c2c7081511160ca819718f9102e1a186ef145a1e220e2c0f9085e07140c28571282a)) (q (ReplayFast.packedGroup 6 0x19d46d4465f8cbe2ab457d8e2b15fa38fe1c3828f86f257cc14788af1f6138ae32f8aad15f62144395838d15ee0de49d288af209a3f2c6c2951715e1197e32f8afd1c56214457b4e2b95f2197c57e8af319960e3457d8af30cc24a8445c8797115e41348d68af521de1ddc2d0859515e2161c8ef81911e79197e57d8af915e6197c53a920511821e541c48707149a472c30991c11451197e5798717070e0d64905838b0232505411693a915ea1c6457c8ccb2432410432f8a43118535fe2698f5e9a2f08cc17383771c55293638d9223132f490c86949738e3a44fa427c85b0f2e213c83e91f10b4124de5fe876f18191b661d0839f1329026e397809a8ca7212c48d464d847e4b7a2e9d36b225112e625c808b0ba643342a3c5470a92279a2e9c93701150ebe38392da8633106c3298b768117022c428959b0b4e04a2045c31902520ebc2dd85a70af216042e9935b2232235487994511a72022c88c838b23920eac0db81e527024bf4605864d0bdd174e18c8129075e16ec2d3858122321b644b985d31f1525ce98f80cd24ce060a36cc38b2392271c2b7925d282a060a2e9d11925fe50f4804848e853b0a746f643af8b4e0d64378920b287a05dc8c9431989720ebc18c85d2875f16ec1d791190b4e1b649ad88d48db316ec2d385810db2464c0a9943d0aa2008c4b992b88db3055c36c497385b651640c143af875e0b549c086d692db0eaca9683b08db3154420d86d891ab498c8c948ab8dea0cfa18cc58d02520c644a083648633160c2c081290b522354349943321a2134c18c8fa1070e25cc3468167115625b451e4319a42e42ec18c803d157525ce53d8a6f24ee284a46ac5810af204a42d48693286607a44b9838b11a925ce2c085790b521a4ca1981e911aa0b541d648d591aa45d4569952b152123565b28acf11aa2a32367c66d0c5e1b3a437c9e12bfa00ba322c4b90b1a453a1b2c7870cda431c31290890c5a293217ecf3f1e5613bc69041e98cd2199c515412982521e04ad381298af216042c1864506ca04a42d585c116ce2d7c3428b0716c61c2417e8973118a230c439887910861cc40f48a8f07161d5c68b8b5883d31cc4421871b0cc61a144db89b30eae2d6430a91470bfa513ca4d81e925b2557439a83f901c6133c43789de92e72a645b342fd96ce1c6c5968a9909a214c44618c0d05fa2094568830d861a4732094c5830af219141b28b5f0b022c1c3318b6716c60e1c98288c5118621e44258843025216342e9849928c25572094c9b71366166c59694cf2a3614c47ce81290b5239047b8861b19090d96322857912e61604581866706ca45d43ba497386ca1c344b8d1c7115e15067c883d7870e53da1b2c6450af2160458489bb137a2d841b285ab0b822d941eb8b2f0e6215043ab8b5a8a83453445a8843116e21cc38686670bae1a0c38e8615108e46b48db949b25b2082c29f85410942133c6bf934287af45344578fcb116a210c4128983239a510c309861b0c2a2d6c9438a9107064accaf0929886cb15e43228b610b022c245b289710ba612641b291b715a62d6c00a8a9107163e3423b83d692e316343868997165d191614386448cb70e1c91146458c8a17042d585810b0625c45c68b250cc6059c82b865b10b2215c384884b108625cc71f8f530eae2e1a7a9c8790a9538fe5a490f7299e38fc0ca8f3e92e319142e085ab0b021c348c78971163e2c8c33091c702ce00f445b88b5115e21e482691b90ab641f458c841d22f62bf23abc69922f64b441f7875709c62782322c2870c892da694190568c8b160c2c08645171a2c94269816720ae215c42e8add171e1c244b9920315de0b9c8fb91fd15562e1c56a90bb2806299a4b9c3810716515c55546458b02463c4b98971163e19840b3803d157656bc1ac920b29260e2c591817703020adc53f8de5186236dc3438dcb0a7e150406c8f53246900f60b3870d05ce0de43a3803d115e19145b44365ab5e0bb41ac893d29260d941c581e1279d4a0e42d88c729ed49de1be8318a4d31a1c374c23523ee1ba4a925263a27a49ba925c2db0761466e109919b06a9489ea90926ea42f19a43338a36a42708d488d4ebd8cd23af28edc915216d46e642186610e1a1a0ca278847235a526c30a8209009214fc8dc86a893fb04cc4fe51b981c6277a4cbcb650a6246b48e38b5b116a1a644cb51b18d0a1a245bf51ab8d2a558a219c027005a10cc44f51958a4645549695187abbe55d21d7c2d5075d460620f8661238e27648d588b6a2eb0e1c90c516f8d0a57c46c551478e3a2d3232dcb8f1642107c32d4b4d8d062d3266bccd71c7d44fe2eb861518bd448e1c18aa89b6b085489b4cfba8fa1dd2675cceb19f5328638d8736938f448c4e38db5033a3282891c9c71c4d43dea2a8b8e94a70e045294fbb9f8e3eea360c3790d813bfe3468efe94a329442474c3b809a30ea876c59b2c4542d629d95aa98431c046104a0d8e822832673c0a919cd07ae37c81ea95830ffc56045af87ee16ba84ec035213939ee2cd8e7a8ed3103c3b44a0d8afa2832859cfc723710dc633483709b3308446cc50b187460e741a050a18286351a6b0c37b1ac1426e01f8393132920ce3508832a0df01dc03884cca0b314a40555047880e4faa821c591282940de39891ed0a2e400a818c67109061a4c23d93c70da9) (q (ReplayFast.packedGroup 6 0x10dc6698c79088230723ebc053199a0fd468747d585ee013c64180b318de04743dc87d700a24cd465540b385ee013c641813b0f8a32dc0298ccd00a232ac0108077062e329c5c48c8f183a0954a71897d0faa0fd43d48cc9270e02ca647c04f034e458a5c4c1a722a205d40278c868f8b013c6418b891a561f146478c6e8f8b013c64187c502f605d4652818d19251f1660e80331712014c66687c519ce344c1fd83f519ca33242f28cb3194d344e6958051009e32ac1058c83027a245c9a147c59a562e240278c83027a05bc6498103025a1f144008fe91a2534ae6958c6f060a32f2695c2f722fd344e0cd81f30732331a5c4c04f1906014c666850119b613f45c44d0f8bca3322670d17f18dd32ce0288cab040e013c641813d196631bc8bf82f7264e4cd2659c307191f48dca8e4c4b840a312c1048cb703e6106407b909a98970fe4652814119ce00cc48b820b0f361f4c2778cc90bca329c183933497af082c74049b589de336c66f815d0b764fe23ddc3090239189e18b92f68bf723ac0c141f383e6382c4da8d1303e6382c3dd85fb1ada371c0cd8ec9072a3aec0818ec1060a06bc94c81f31c161eec2fd90db1ada371c0cd8ec9072a3aec073804d040a350c10b808d054e3b8431393368bf73b740f985fa90d7055ca0a810525f2401428591ec8f77323c4da8d13034e21ac75d8ec11896371c4b187bb10022f5a647cc4b1d82371c1b48ec8989705cc76e4bd782860d2418283a919c20d3a5eac649103a41124dac17d1db9147620c8d02868b085c5ea41f39dba069c0f98c8f068a05e4625434583e635b40d38c8f219e3b7c0bb8d1322b23b042b28345136a11ec769851d1c56011c6a98cb31dc22f5c85b87a10b361ee408e82f7061239641118d3903ca091c9a88437117d32ce0f98d6d034e323c8678edf02ee344c07e8ec1068a11ec7698ca91db2563c0e483090bca3962654c15d0b4e4fe25ebc20d06523a3a1a2cebb034e07cc64790cf136a35b476f847b1da6147404e8e2b009a011c6a98d2b18963b740bb85651a2632a47608d910f721eac1a287a11cb2350c10b92f71dc21794123932f1d9526d601a80331a2605d4625451d87ee439a0f9cedf1a8e3b640d381f30b3a3b4c23d8cb3032e3b2419583b083e7351c76c81f30a2e147428d8ecd1a1e344c01a8bd707f2012c6a989b5216d2f5e07080d31da611ec65949b583e6145c6bf8bd71b523aec6a18217136a3b842f1813125f536a60d3832b0759343e5eb91ed25f1338619a8d4283e707cc769847b1a8e3b640f98ed319c250546bf813502a23aec68980351aa6245c65980d3032e3b2419a8d4326860c147604ce187f211d476641f3a82a35fc09a81511a8e3b646a9859d080636a401381f3122e32cc0cb8ec9066a350c67041f39db2100c2ce80e102a23aeca0a8d13006a02046a98bd7019a121c766804b03e60a8c4768ce1042e26d42ef8ee083e73b340258f8d04f23b64201808701123a3c6a1879d1f1e1f7c35181f30c62343a6d4cd7f026a02040278da91d9206440cb8dc7196602749f7913d2b4600ba6d4cd471db2100c2ce8d7f026a0544a0a8d53066a3a3c6a1804919c303846708d129aff351c76c804f1aa6069c082810d1a26371c01a818f032232cc7648e2b08f6121c7698ecd0b3a0cac19a92111a86175409486a31f1d351e6a98d7f1b523b7c7648ebb26c24d146e38105066a063c6898e8f1a8632cc0248e2b08f6121c7698ecd07ee351c7604e2b81c211ec7694da99afe0cac7644d7f8322371c9b08ede9aa72f5c0a481470276050476c8ebb1ada344c189c105282a0cbc19383130a161c0a695cedf034e11ec2438ed31d9a3b7402583f702f206046e38c8f1a263b040c88ec906560cd475d8d431a8d314e11589cc975334ac6974b338b3a3bea57ec1a71e8e1674a7c4afb841608347824af9a3da0bb4629487b8b0e21ea57bc52f16e52bd60b08c8695e70de41bd8a1095e311fca544aad991a484250dcaad06f2286a556ca4906ee2b423f3c4170b8e155212bc669224e1f9c12b4a2987560ec41c090d492cb013c8724889886e0f149bd8443083a125c5d4848c90771a0c444477d82ce134ca25455992c215644e58b228ab30c842c192110a5e15fc4b089650e3e1df445484d10e2619d4ab7897b10ae219441f85590b4220ec0c6854e92cb272c584496186421c8c26893bd0b0615fc908896512c2417c46188c70efa55bc582496586424ef42c192110a5e15fc3af87830a5249924b0c52f09a21c8c3ba896512c22c0c3848a2894eb1a645994a298efa35fc8b688a91a0e55fa3bec52f109d1de654480531c85197e91191eb11850c8632f832115f61e142658afd06422bec32f8af92aa2160c556932b14520e1c2658afd06422bec32f907b2a7a2bda265c32115f61de432f432189962bf43be865f0f022524395838d00de28e41768359282a0c823bec77d15ee198455684cb15fa197ca9595bd14e91df62658afd0cbe1df4ad344cb95e22bdc342866115e60e1c1b88607145229d456a8af515f21c842654af395e22bdc342838706e20de451493ff15592bc632f8af106f20dec55695f914512bc6579855f15e12bceaab865f8cbe272c32f8af31b522bdc3c18d530b3214a46658f7e9b532bcc57e865f15f22a64461940b15e2210c412871b0e26) (ReplayFast.packedGroup 6 0x41e42ab488d8afe04aa438c49f0b734c244b544ff80a6013424f8c7112dd0be63c18a048033006417c87850f0e27ea17cc01914de4abc2c689e3158a006483888c3108616ac30a8f9d277a264200cd2af13c62b1483888c31086231443c88730e4217d42dc85b10b36014c0288043009a013c03a807711d21a8c33086310b1616344aa8707111a526c30a944f192e1cd415b8d9f10660be41fc8901119621c400c42f98e0e210c39086150e6a526c3448db109fe0be428092611ab9255683888c1224a26c2474d2af13c62b1483888e91227162c2c6898512ee3f94813895491d34abc4f18ac50d1223a481a858b0f0e26a2474d2af0b16278c56288e9083a41c44608053009a558489289a891d3278c5629071118240ec39085d711d2584c4ab48e980a601347f2925b1ca223a475e8912958b4abc567858f15892b3e3c092af159e16344c94acf93c6282c3c38a010c2a2ed24f1d2af156e278a562c785141d2ade02980510d324fea4f1c9e30b1e162c4f789a10e361e148b589ea94df1e145024a23921e24724dad5ff0a5e262a4bed03f0b31251602980510d1f1a3c9fd4927885e15b40b9955891f3457c3a748f3830e51d40c547578e364b3c9824549a42a40fc10f872d0d32529c91c80130612138c2a48e44896b485481f821f12ca04c425a875691db08c480d48bf8a6a440c42b904d10962184a6c924e91130b9c44b474b884a1d2a436c71715ae1c0a410c67f047a19723eac0bd1d6d1d760268053255e4404837474b8cfe1972394c67f0cba08fc7b746d195ce0ddc52f469f8e2252da1ddc68d2c650c061808aeb07763f5a180c30114de1b443ba869f159e1d2c3948aed0d0a0e1c1b8963514451ca61dd8ba086031b4434f8acf07760c04ad28aec86030c043ba46d18d3e2b3c4288aed0da229bcb1b8a2306f657cc457922a8da31a7c567885115da0eec5879205144623043688795229a2ada34fc28715da0eec8f3455790b2231472b855687771a7c57583bb0ef62bb21ddc3bb050e2b3a34fc3bb159e1a7c4068add10b622ec848469f87762b3c0b3869f24362bb234fc69f06f6288c1dd8acf0e961dfc3ba8661071e29bc8fb95cf0dbe413a1c7c73f071e08ec47694668d3f0eec56787290abe059c57687d507762b3c3a186a31b161e24457904d1f9641f434f8ac507024dca394c3bb159e1e042af8aec87771ca40f190550e52078c2bc88210e52078c3c387750eba2bac1dd8ab711f245321ddc86d0e52078c3ae8aeb25da058482a83871ff20eec511486d8e52162c0f147d58efe1dd2394c7d5156e1d74575914d115e3e44394859b0b2a2bb43c4920520e229bca638ade8e531d7457587d5156e166c3948aed229a22bc7c8920520e229bc56f904b07160e1c7b147298eba2bac3ea8ab70cce166c3a0874b128a453445b883510f221b456287290efe465c3ba8a6f093e1a1caaf842f0d3a3eac44482bb0cba05a4464864d144521b68a688b90f2e3f0424f872b1ffa1dd23eac59b0eba15f43ea878922d243bc4368cc51ef121b63ae859b0faa16543c447d58efe15f43ae8aeb1f662bb42cd8945158a45e40d390588ebb1e0c3ba857f0e961dec57687d50eb920867d98ac48fab1bcc2a087d4877725140da8821161a49341dd84e7141219340ec886c904310a492b954c8fab1c1445787d50afa1d4455b911715d51f5687e81e3085e1c1445788610ebe1d2c4a28fb30ae61f544108ab7222e1c4c5754821a50212646628fad20b11f563af894502e241623e2c1290b991eee19c88f328291ebe0a380df10e1148664d90ab124d0ed67f38e28813338a471a8dda80fb026403e4311825633da127c14b049e38e2184d04b0a4109de1849508816732f40598ca504ee05c43e28cb7009e0e5493a42778166329413b817d19bd09de60e80b3194a1f1465b80511956013c641801f00ea31bc09c8311194e09dc3d781e5048e1eec06d83b48f5f31bc0278c8305ee04743dc805119560c4465387c5196e04e40598ca500a6333448b85e519ca08341fd8d8f076b0e7c0f9431184aa318a13bccc90166329403b84ef19be09dc66d40b380a633340288cab009e320c00f8075034e04ec0598311194e079412387d5183a45448bf8c6f03161eec66483b51042083410487af19ca07cc21b844119a6312c36585bb19b520860298ccd19920fd4123804f190604ec0398077122e22fc22084ef19a6336c2dd85548f77014c66680511956245c2f28ce5041a0fec45f84370f751f5e0bb8cde8fab013c0d38c8702f2337a3ddc02100ee0f42188c0b3009e320c09d8053199a0144655807300ea00dc103831119921f548bf8c6f18c61eec12387b917be17b466947d580a232ac059804f1906307412a8c6319c10c460288cab040e00dc0278c830276014c666891707ea0c4460e915104aa1e6c63190af18de337c98b817719250c461888c6f016645fa188c0511956081c01b804f190604ec0298ccd00e601c403a807718c61eec12387b918f217b43ea8cd281670144655804f190601cc038807500ee02cc637831122a2037c70081f30fae329c63182470faa31e23ebc01b1d1a1f5622d8cde86230bdc0278c83016631bc08e87b9104200d409d87c5196e014c6668051195601cc038807500ee3f0c67287d5194e0c443eb85e519920ed48ee83c9136a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17042e58cdc8257006409584b1050104ae141804d0256282c4eb801f003201cc83789751d0e10bc4df88bf13261f9c4b242838256282c4eb801f003212641408783141e1c1c7f28975222e22bc45c904d0f2e167c29a89930b22415c4df42818256007c00c807100ee133498487888257007c029801d0036013402787810efe1d7445e876f02da30a4021c3a31f8d007e00f8043036a014c00e801b009a013c2c788bd02da3e2a021c019003e0a042d4812b00850a06095804d009e49ba095c01f003217242db89651326014c027812b13e23daa095c01f003216dc2e48f7e8087013402791ae803f007c00c80430962014c02688bd26a204aa021c053009a22f487c812b17160064039807100ea01dc266928f086e1614229854d24223054140828300862772141c54d003201c403b84cd086e014c02882811f02484491080438cc20134059805300a2013c021897f12ee35140cc93688087013405980190932014c02788cd006603449ca87a9008626848358fc08087014c028804f1d4235147c080431582185c9f542818a9a014c02889d113d626442978f80825743e4140897921de04aa140d0f90a9a26d47be412b80a6013c2b8401f93ae007c140812b13250a0600f828100e60a0c9fc8f7c8507275c29d8a0a8503014c028860f187a27ba00fc01f050625447eb8a0f003212640388077099a2804229866125421c3445b887923a20a04309957313dd0a0e4eb8fd7141e006424c870f050227bc00f8a010cc224d4505401f803e3f5c85480188503014c028868f13ae006424c8051140240fc8e388b921da4412010c13d17ad007e00c8073003a008403b801f0b220a042588283141e19bc2bf91fb07a21534092950a8507006414084b112ea007c2c8899313ae1264aeb914c8503007c2c8801900e201dc266857d1326275c095c52f0a9a3df200fc42f13ae006403880771d0e1334a7889930a9a41da00cc281003e00641428a01025606d414189fb255e16344c2858b2bb226a2095c019003e0a0414292af140204ac2b182c5221215fc4b3875513510b16500804d009e27ec71f8c87127e05f4905428585020064026804f050a04ac16280190502007c14282f902560134059805300a2013c0b9817d02fe352493a8de1072a0e6406b8d43167207cc85c86a7083a12741fb84a312b2491c7ea89c2883b0134059804f1c2630ac0cc8c3085f304ac0298051009a013c17c841d02e649d41cc8832883b013402782c5858a49ba17cc12b255e0be40298071009a248c47d812b009e05cc93a8de1073239dc0f99051057623da17cc04d009e0b162b18c86850b013c0268019036a49bc2c5804d0032013c0da807500e601dc643807119f10a0e0398071003a160caa8910926564c1a140c01923cd010e0298051009e3db47c085011a89007e00c84cb003e010c8248595003a006c0b6804d009e49d2021c04d00a655841628520803f0064265801f0e56432200fc281099600640298051009a007c7f2956112ea107416286671246282c38391170166300474e8ff1116d007e26586a30032014c010804d009e01dc0598d831e763cc41fb801f1a460a1421b828307a23cb200fc01f05ee132c00c8f3b00a63cc41fb804d0166035c0288e9d009e360c14086a3008600d409c811d1e9a1ee44158fc30f4206642548f4f0412376c21b866703e63d2490c86b50aca13fa00fc4cb00323cec0298f3107ee013405980d700a23a740278d8305021a8c021801f00ea4b248bf8d23006a04e417c84a91cda20dc1048207215e07cc734939503ca099462d42f9809e360c02680b31e9a06646ed91bf1e9215944d0907312650a1606b84a9106e42bc0cc93951bb605d462d428388823d240c08c5a8503132c00c828100a2013c83686ef0dea0d1a140c04d0166014c028804f2ac20b1448e82810506067c6b34281809a014cab0842f058a247420e8fe512de1a4c059805118023a741428281286623bc33587a310b60be2290c3870706248a265c4cb0032014c02686932ac239bc20e842f0a420e347f2804d009e282c4ba89bf0e0e0e6488b88af209a2bd42ad45219fae0e3450744cb80321a8c1c092af1fca01340298a510c2655842178fd7099513fe4d8896b204e41c43b287191cd5132e2658a051362463c4b544cba4461c6c38488c31182210c81d873505f2230c42195ff1f3a244a17cc96f20ae26e200cc019255e014c026804f099613fc3ba82f90ede1db40f187431362165c248898b084a25ac24f8df1034e14823a1c053009a22f217cc01905f21d0c27f878889970be400c92af09fe1d0c3c4876d0e0e014c02685950b2e124421287b3238e22e43cb84cb12b2266c888897889972e2c402895f1db6132a402c49f236e54544bf47b392ce26a488889848b73014402687b28ac7007400d880489ff0be400c877f0e86014c026812b2276558217cc019255e0be42dc856313a201cc0388051009a01d403b89fb0f122e2c3b7876d182a27ac27f861519a23aa479c82831445158e3bf8053009a283c4a2890f13d6247483888c120763e94438812b0ac65582438c8ad137116e63c185b88df7014c02786fb1f0516e63bd9309255e0064028802100ee19d4389940b12fa50ea2abca990e36265a17cc2f9140a1dd400c81e300321dec4388a0b0d0a22342dc89b1083e) (ReplayFast.packedGroup 6 0x2244197cbc7065a2f6497c8143173d07be0348067026e176c2ec85d7005604cc804810504f22e7c0a18bd9065a0cbc5e381ef0fc220bc1ed8be7081a314c4e948918bb6175c0f8488d852e4f722a2c139006a011c1fc854490f71254449890a90e330ac60e81931869108e8fb91651019108621084230f1521be2cf8499133921b64e78387256121561c69582906f165c1844831a45257220fac663093e24d20ecc1d91cc650940fa8fa28e872de49024583a7fe06222bfc23d28a50d9e11f84310cb906260c48367139615fc3899309277a34c458485830cc62d4c24f8b65126a2d6c56a8a910d0e19f435486130e8519f6aff8b53220a22422bfd3bd0b0a15fc4e58367031219f4419830116460b9c331849f09a6415c418885d01522b748fb91b3155115fe33e88370eb615fc0c4483789a6272c1b381890cfa1d6caff93bd0b0a2aec17389731632059c56a91df23e629fa3f3d469030d15fe908853d893e39e2275c53d0f3d0d9e2bf83010fce20dc14392110312091c1b384bba6122c121b3c38729ee23047d288c510f220d438889af13560b9c342849f257a557c7f184bb247e184c10a8b2b0a7a14e40d58db50f3e2a6c81587a911be48541b38b5709d6385a41bc67d0eb51f9e3898d308aff062433e8833216a1c6c41b867d0eb620ccaff87e70afe1d7c0c4918b29e2126433781a7276920de14381890cfa20cc85a85570c261854984954f12c1062633e818910671d6c9084805850255220eac28103a90ace159826d04320cf2376cff712b609d2372c5990a365582027c04f1c21062642a818889af4bac20c943289ab0d6c0ee8cd886db1cf48f694d7241108de2cd95ff19c614bc59541898b361b9411b93c90b0a02f48be91090dde1bcc37a87050eea0db48da8189230605a47d9866f25c242c20c4c2270b362d845668a8b2bfe1c6c173868d14ba3f140b08349030e06241ce86ec86db565c11bc9cb0eea166caff86e50cfa1c4ca058b03134e268c5b0871b27fe0e1c566876505ce230c46088c7108655bc8538a431f4a1e5ca4584d509ae0d2c18285a10b3e0dbc1b681ab0936059411b47e7aa322582372c6e50e2635ea372d3090eea134c33e87e709a61d5482b885710ba1c4c412884315ba25ec52a86e50e3a2d0c8fb8b8120962a923f3d50f163d1f160758f508f670d6451c833d0e6250523d1c72111b90dc61c3837085a706bc169475d86f608cc12b4743957e4482394c7870b551716a5d89488a471cac51c44b587de16342a484b50a4515262c683ef0a9117060a985708b5716ac2e085c50b7a1bea00cc01910d91c3e00c87288df700643e244b9803212e2326c0190c991b3e00c886e8d6b0064367436580320d922a3c0190a8d04a600c8128811700640454433803210ca348c01911b51a3e00c8cf68cdf006482c462f80323a22307c0190c5d177600c911c884f006421340ab803202aa263c019098d0b1e00c82c68b97006469e45b9803230822dbc019287116a600c8bd28b1f0064b17457180322692114c0190451158e00c8c568a9b00646264521803224aa27fc019186d133600c8c268997006446b44c98032308a25fc019097d12a600c84c8883b006456d42f98032295a16bc01914190b4e00c9358858b006450442b58032281a142c01920cd0a0e00c8a02850300644fb419f80320b4a059c01905ad023600c89e680ef00644f040758032276a039c019113d01c600c9000805f0064017405380320232028d0ad1da1013e5998ef4809b3cfc2ce8f3680871a0c30a8b4d25ae1aa200fd2d526a50076348865c80371a148cc40198032007c0da801d00360134027804302da3e2c2da8c868087007c0da804300e6014402785790b1643f438086f90bba0d0c1cb94b2803f007c9088043136a014c03887230032126403a89b122d628147f1877514d61e0c2c2935080eb1c2400c8499003e09ac26887230b3e04ac7f1886510c21a34421916d120a1cd44dc94d5135101c6021801f003212644c5897709a61c6c948859e80a7010c908801f00321264029898b04d6502c4c84053803e1c8c0219211136a006424c940b00a641bc2cf812b10c21a347c88765070216e448e826b1231014e00f875f2816010c3919211136a01cc00c95db0932013402784b10f1202cc6cd8193033e3ed42d24043809e010c00c804d00a606d4140926e80a7014c02780431f52148a021c01f0ebe006424c80510506069c0da804300e201d4296859112fa3f9403b85a310c23e4483889a1214a257a03ac59100a2007c3af8283036a014c02789210df601d40388043034e006424c8fe500ee168c4308f9120e2481448687310716438203bc99b12b24aac4e14071850606d414289d1034e006424c923d00e101d682e897c80e3007c8388ab713d5010e14181b5050a0134021807500e601dc00c8071099a53c467c804f24ea01441ca82b50df63fba15ac04d009e007c3af889b1a92006424c852d058a12ec908404385060e740214285803201c403b828485070a0c00d801d0b2205b2141c019009a013c1418281190d0a0e2c8801f0ebe01cc029804d009e01dc2aa892105063f948be82b485070064026804f20de21ec3c18282850b24bc836917d09990a0e00c9109125e41b483742818b8e16d44b2412b9f921d8200fc019009a013c00f812b0b6a)) (q (ReplayFast.packedGroup 6 0x2e645f1952d179e037c036821304122f641948bc68127206c01c809317d613bc0818b9e8127208c3ef811b103e1ea440b881b0072018c5d3804700be176c2ec81cf17d2035c06780f301ce03b40368bcf17322e4c0498213041e02c40478bc717b22f14123878b0c4e03f45cf40d7839e2fa40ad88230fbe046c40d8827007217642eb80d7102e208c0318ba7008e017c2eb840d1392081403680e3179e37cc1108bc7267a2f120e7c15b082e04de2e485548237175c1ff83fd08020fd45f58be917ea2f9c0ad80f50a3a2dc45e3922f1789040e0318ba7008e176c2ec817b02de2e4c5d6809102061e2a088c47b17e103ae23b8b9880cf02544a9406380c62f1c088815106562f8c08d8be500ce0814106820917ea2f3c14280f301d207445dc4067826e2e7c01a811b17ca04440a88063178e01240338beb00be176c2ec85d703e21f843ef882f039e088c0758bcf03de2fa4201879d019e102406b41ef882203dc01f40eb8222073c11185db0bae018c5e381f10fb604dc5cf803502362f941958be30092019c5f5805f27ea2fa42088b5d007e2ee407581d1832e2e620e7c5db0bae018c5e381f10fba1f4c08d8be5022205440338beb178a073c12381d10806101c5f48bf5056a08ac5e78bdf04a22e4a0e8c5db0bae018c5e381f10fba1f4c5e281cf022204dc3f088770fbe2e7c01a811b17ca0544024805f0f3a033c2c78bf50c3a0b0c0f741378222018c5e385db0bae041497c929505ee2f14103926c823704440318bc7026e2e7c082811b040e4a545e2413780ce13bc5f5411180ce2fac09b8b9f022213bc5f2411197b2018c5e3820b0bb6175c0f887dd0fa604dc5cf81d1178a019c5f587e110ee04442f28bf483a3176c18381d0826f019c5f58bd90bb6175c0318bc7041607c43f0887702222fd408d8be525f2179466c411b8bb6175c0318bc703e21f6c024806717d6017c01c83ff0f262fb40be8181177203645c941118bae1ccc10b84070c3d035e1ed8be680c70cb45ec806717d6017c2eb806317ea1ccc10b84070c3e21dc401835480c70cb45ec833b06662e442ed806307820cec1998b910de6046c11480d7179e018c10f832d17b2019c5f5805f00960fe409b8be901c604445f285e519b22f1497c8037173e0c1c980413780ce2fac1fc804b00be10645ae8bb901be04445f294630bca10dc22b8bc529562e4a08dc0d7179e018c10f832d17b2019c5f5805f0bb2175c27e851917ce012c1fc83dd105a209c4008fe905ee4be45cf8035195e4fd45dc8be908322d7206bc137026604c415a8be906a614642708be70236035c06e8b9918762e4a1a9c13700c60cb45ec833b06662e442ed954906a61c0a09bc063065a2f6419d83331722176c09b83c18e0647b41a9c5e325f22f145cf8307230e074209bc33b06662e443798137023608a65f3840f0d5504de19d8b91026e2fa40708feb177104de10f841916ba2ee406c80d317262e6414b931e8237019c5f583f90096018c1968bd900be176c0888be50bca33645e292f9006e2e7c3cd830721d104460338beb07f2012c02f85d90bae00e4998806d0ffe20bc1ee853109de0d4cb0c8b9e80c7087c1968bd906760ccc0338beb1722018c1148211042604445e28bcf037617941928be507821da409b889d029a0ad408d862d00ba1a3a1e0c51717e10cbe3518128826f52a426583c08237176415a805317d203cc0778bb91726167422084a680cf054c033811b178e0cb45ec8229042e142c9bf8bf48237019c5c8820b040e083408d8bd9178a2fd4398850b064e234208dc20b041a2f649c08bf480cf0cbc09b85db0bae046c5e381f10fb61f740248067173e00d42ec935b175a03fc3c6809117264d6c5dc8b9f006a054c02f943d005606147ef8be50fa22fa407083fd0f251f4620b927c865f176c2eb811b178e07c43f0882f0bb20cba09bc5db0bae046c5e381f10fc220bc2ec8137065f13f428a83e117cd04de2ed85d702362f1c0f887dd0092019c5cf80350bb257bc5d680ff0f1a02445c9817f17d9046e1978bb9023614a42df8bec82370cbc5dc832d17b20cec1998067173e00d402f8b910bb617642eb84fd0a1614543818be7009604dc5f283f507ba20a4416880117da05cc0bf834f175a2e4c08d80910f1904de20981370bc22fd209bc03502a604dc3e8882d019e2004029957504322f123e8c51517ce012c02f813707f64e32197c153066a2f8c1978191243e2eb2197c51117e108a65c8820b042e08445e38bf5178a0ccc19d88d083df2f3c1d08bf8826f17642eb84fd0a2a2f9c1fd83dc812708241068bcf04522fd2033cb9110d5017e2ed85d700ce017c5dc8141028e04ec5cf8bd9174e0cb497c8bc70fa2176c09b405f80be2fac0a28093173d04de17b8317026d024e0be8bec80bf017c02c80670bb617642eb8093174e04e45cf832f178e07c43ee816f03dd0cbe0498ba7027a2f6409c8b9f06522f8c0b7819b175907be5d681030f1a02440bd8b92826f07445e2409380be016403385db0bb2175c0f78b99026e03ec0868105175a2e7c04981430f1a2f643ee832d03e22f1a09bc06900ce04dc5c885db0bb2175c970846f200a13f42858be723da0f7441687df03e20cba0f7c06900ce04dc5c885d90bae039c0f792e108de401427e850b17ce47b41ee882d0fbe) (ReplayFast.packedGroup 6 0x8a478c80711af2037c0588e1f19fe06340ca8dd31e4e3c34a9681f300823f3c072818b038a046c79341c5842a084c1348f288237143478983f709fa387c07080711af2037c68f8139006a38ca020c0711af2387c0ca8f0d19fe06346e9952d03e63c9c07080df1a3e04e401a913d090e0a9c7898e9907ee08242f687b9023a0bdc08d827903e601c46bc80df1a3e04e401a804717f6328c89b8f29048e010411281c484d332a477540b19e4608a478c80711af2037c68f8139006a011c0b9817f1ba631540cd80dd1e4e3c349c58399072a3c4c0f98eeb07ee084c3d080b10f8613f4a8e4229882e15540ad813780e204dc67f40df81be05f479141cf88060792087c1711ba5037e7918e1f00e235e40bb818d1ba5021e0708f1901be03640698ec118aa32f425781ce80e33c9c04380710b6656d2058d09d21463c42038c071021e02c462a41e588f63c62038c07118aa043e04380ed82fe3c8a038c0711e3e043c789851b03ca50540198eeb1e3e052ca8180ed090e040c9bd8cbd0f3607be21b93da821f043c6e9803300e23bac78f814b010e053c99d8bfb00960fe40f789810f421e743d487b910be4c5412382071a3e540c9a5949f1e46399417b85ad0bca4bdcaff8f291d3217dc30f4207840e50520f7c0711dd607bc081950280e3021c1ca8f0d00e232f4087819d1ba5088e1cf8ec0821f021c049c1731e4501c6043809300e216b47914071810e0cb474c92e101ce402435094151a3e0cac053848317f6239438b814f26760e7c357835f03e60ab42b98209047640a40bf852900e23c7a049c08701ce053c288851b1e3e3c4c1cf8395009607cc7868f2302fa05fc68f8c25028a11ec9b98f192a06163c79486d719461a9c13c8226810f043c791859b010e024c2b286af041f0e342cc40939c3e043c10790eb1ba6063c049420f821e166cada410f810e387c114810f1e26121c0878f1304463c7c0f28e1f010e035c48b9415041d088e0878f1326c2374c70f818f090e32f2087ce1f17f6012c134815326c2374cad98d1f006a088c775818f03224d1499d8cbd1e1a008c08783390e06254c0f987af24c20fec86b85e31e51088e13493611ba6088c70f4269810e505478f83f91c3e012c04380d7041e08a65508dd304470644111420f9a3e00d470f8f1f0292540c85b81039dd6084408140879c3e035c288851b1e26083c114826918aa021c130410382063992043cf1f07f2012c70f81490b3643ac791808704fa114ca814087a1d611ec043427d9dd6347c01a86cb01ee3ca4a9182170f3a217ca8190830d46188a134c5111c3e0984875847b1e4632f40bc818f1ba508a611482618b1a4842114c5111c3e43ac23d8cbd032e088e1958f0c841f145c5fd8207aa924be20f7c14d020a2fec105821704223a647948e650bc61a020f2c40308ea3c62043ccbd1c3e3bac0f98bfb0152065c786818f19fe3c9c6e9810d268a3c7c0f78e99193a091c0208339040e3c4c9cf851b010e05340f2808908fe48241f89397205218042ef865c83cb00b41df91ed03c9081e13f8213028e0fe43d841ef9c3e065c19a8f0c83a304a42e741cfa4ba2fec130826926ad04de23d8f26823705e4791411180ea52ba081ceeb042e179479440ed8096245c075c4871e2502c606e80d10161035e07080d301633c64049c47b197901fe0b98dd280e339940a2811918aa01fc78c809300e2101c794869121ae3bac1a787f90ff61f6c3e9894d248209e412393d50081024e732811901a2036c65e8ec1073e435c77593470ff21fec3ed87b5129a4d2c13c92f11ba501c60248145023200d4038407f98aa01240a28119006a100c06e807180e201241cf839503e6010413e8f0c80e3435c4ef8eea80db0d8cac0831c80c7094403f405f8d4639c201ccbed00be01b45dc803917d6024c0318ba701622e7c07e8071008e176c2ec85d702fe2e4c06b8be707c220a43c6809102e62eb206bc05f08ea2fc201cc03917ca017c208806d023502c60318ba717da05f45dc818d01ad024e02f8063174e14045f8847517cd01c601c8be500be00d45cf8037178a00cc5c9809317d603c422b85d7061e10440318ba727b2263464885e517ce01c46458bf50a022f643998986812703c42088157131a014a02fc063174e03ac5dc805f006a00cc5cf8b9302ea03b202fcbf900c62e9c0758bb917e2040c5f6856501262fac2d3819517c602c45f485d90bae1dbc2cc848709fa2f9c1fb83e1105e017a058c0eb1772018c0588ba6820703ac5dc806301da2e9a075c03917ca024c5f5815b082635945f8409381262ee40758063174e066c5f1839d17f103ae5d6817317d9024e5f4840301d62e7c5f8803500c62e9c0c9805f173220bc049848717cd024e2ec85d70a020f7201cc5d90072040c5f583ff09de0f245cf809302062fac2778b9f17da05f40368bb88207040c5f484170222046e5dc815b026d0446081806d17d1040e2ec803907fa0f242208b9317da040c0bf8bb88207176401c83fd079211045c98bed00c62e9c0bc80ed831a2eb2075c063174e06345f680d782ee2eb2049cbe908822e4c0c08bec80db018c5d3819302222e6201cc093177200e41fe83f517d201b45f340b183262e62036c063174e064c075403981262ee440b803900bf018c5d3804700be06340c98195175a))) (q (q (ReplayFast.packedGroup 6 0x160c9848a651646199424f841f046e0da47cd8859106a1ac4ab68442846f3f5c3bd878503c61e0c3ba807d16ca4c24591858314ca08cc24f824d0cca00e49de87530ea24bd4a3783830d064efa03ecfd70ef61e0c3ba878503c601f45b2858314ca4c24591849f046e09365a390ed10a6440a11bc2330cca08dc5c285d70d0651ba11bc5f5242a40fc1f7861303ce22949df407d80fa312425d407d99c63f5c3c187750f0a078c24f86630d0a1cf42c18a4729ee093446288c1118e184c43c8fa50f2e557c95d8faf0602167c11b867520461a8403e81db10090f96905830087c3140c4ad435da49238da09cc13907c101b6254878700d90d6e1ad835d00a50f86023803521e1026652980988793064c65343c189a645b4450883f0e1257fc4c490d309da13d410b82e705d64a621dfc161070204021d5d2cd0b160eaa1d9c8b511863e7a1d5c42f0e8215dc33b92ed21fe4ad447f84af08d6508c04b8115079e3fb427f939d04824c7a1d4c83f104a3e4445a8f9e874b0bccaa242ad85564c74156439f87460102139c23b04e6192c5ea40f3806603ca1ccc177015505560aa947286c7368472391af032a54b47a4435395522a4453f8a8722222aaa00cc36306a6055c046841305be15c417089c905b6018429483990d721b0c247906920425584464850f0a1218ac218801911e50e660ab82df0ae2023420d82e1139229421b1c157011a106c16f8571133a0d8c0ab8181011a104ca73436386a614a40bb909886a7055c046841b05be15c417089c90f0e294200ec73f00390c8e33894e4809b013471343118252175214cc02300521cc44fe42838f12010213fc23306f6059c3a68d8506e6216c36f88b9239509f60b3922d04d31d34457904d1b0908a638388c31182210c3ca91a51a0d088e2dd85c302510796b09885910ba2b7437441d7a82a487c0c141cf8776230c44a884b033214120e2c3790081068634988a681fb03f462e4075817a01d20cfc3870ef905663988af8826f16142ac411b87261b62087c42508a9037e24580de80fb4f5c03e410b8dfa1c3a081c38d0a4503fe17a8029021a32b2053c0a7075103ce06d89c481db36ac8c940eb81aa384a06fc0e915c9037603b832281af444c0c140a780c20eaa038c2d501bd01861d291e700c248c407981af00a60e641cf833d074a03740b98071052e49aa038c3a507320e7c0388061246203cc0d78053014e035c06e817301d9037619e846501e649d414b9337019a1a641f28431013e40e469f40d7814e06bc1cc839f00c248c419e8465098a0e940b781250216035c9c240a7873201841cf833d074a482c801893d02de1cbc06b895a80c3053c079839f0732018405386f1127a482497082210f66014c06e82e301bf51c44ad40dd829e03cc1cf80a7127a088402983f3073248243d9817d02f60bdc1d28297122e03746348f0118323e1c66f8033042e21ac06889df1ef903761cc80a7073e48243d98299052e24f40dd814f01e608840da86f102fa0ad44e68310814f018405383a500e2037c1cf839921760e1c97c8ddb1dde348c06e80ff060a4a6497b820b1d3901860a782cd073e0e641d280610de224f4176920903ae401412f8267067e05f44ad8c190505018616680a7074a01c406f839f0732091c030810301d63d02081c38700c33bbc7a48ddb02fa05fc6918c5b12c60c1452787b90f560182053c3a500e20e7c1cc816f02e6482c05382cd01db3d2407680b080eb19fc03a829322e503b669983051e0103ae1c18379155502c61c38f40814f053c0b7920b02e2029c8aa95ef02c20e9403880df024e0e7c1cc90bb02060cfc17993f701da0e1c0758d2301623a747348c5b286206e43d640ed874a01c41cf8399034e067c08780ed27d20f9c3084103874a01c406f80f3029e05bc90590bb02e2029c0b08127073e0e640d38df325ee0fcc07582010206043e1c39430820742ec076c0ed070e02c2076ca1f20e20e1c0d040eb983e245c1c38d231dde02c47349431198e050c1088a1101864d0a06fc3a51fad03766918eef1cd236646ed40d7852e49d2058cd011a35024e37788aa81230e1c8914087817a09b448494e1082202ca03fc47d0f89010602080711c3e035c7934071808201c46bc807f197a03440cc810f18a901fe79380ed0082315406e81e48083010465e80711af233fc0cc80931ba5010679380411e3e073c03f8041090e3c4c23d8f1921d63c8c0b980e700823c7c0388d790a02037c68f8139006a374c0bf8c55010e024420a8f291c6603ac0814091810e01fc0208f1f01be347c0388d79023600d404880b1076616ba08dc2050206056402940b1806a4fac9c440878082037ca81407f80823c7c08d8f1307f2037c68f808700e235e409c803500fe387c0c68dd319fe0654786952d03e602c4719407f9e4601fc08d8f1300823c7c06f8d1f1e46540c0388d791e4e16b4aff85450336040c1ca8f0c8237010478f80df010e3c8ca81937b086e114c78c8403252e01c46bc80df1a3e1f04a8e40eb842a088a043c0411e3e14c40f180411e3e01c46bc85011e26037ca8195d126f50106020811b1c3e021c2cd80711af2037c68f8139006a011c67f818d032a374c786952d03e602c485b811b00e204dc78c8f2719fe0fdc075411b836a0102058c20904263a641948eea8083) (ReplayFast.packedGroup 6 0x26ec4de923b1dce3c3c59782132a92133c8e983ff13bd0ae62d68b0b116a209415b837b0cd21c3408c89bb137a05f439483a716a614f41c0838b020210dc5b78a9126ea1bac15c87a923a613e41ff84ea8f630d6417685ad00820dec8968a4a8e8b16b4386835919b2071c90581190f622d8433083c505ee26ec4de8745116e22d43f2882527fe179403d84f91496133cabd837b04665524b008bf70c1a2f6a3d8c3c505da16b490589410f621f0c0da84b92bee01b404684130ba91f0e5b295ff0ee61ebc7be47b1a41604642d68b650e0e1e1caff807b104a22d49ff91cb14951ebe2d680410f5e0dec52547af8f5e01042d6837915a61ec45b0870d0f860adc1668a910d0e40bc30991c08f870d641d847b1808216b41bc8ad306b2492a3d7c17d0082482c2d6837915a51eb60158023026635623d5c6930aaa4fe46288b76861312d418445dd8bba0b6c4f9457182ae15c23d3c04510791e9620d815d00a51e8664c8cbf0b3a3302141c58b1529009e013828286a7009c1a940d7804e035a3cec02722751b4601386d08f27009c57b478d804e286a3c5c02723611e260138cfa8f0b009c66740b7804e02da3c1c0270fe91df601392848ef7009c8974779804e33d23b4c02713d91d6e01390ba8eb3009caf64753804e3d6a3a8c027128d1d3e013894a8e9b009c3c4474b804e27a239ec027136d1cb601389b28e2b009c4fa4713804e2a3a387c02715391bee0138a708de3009c54246dd804e263a36cc02714c51b2e0138b208d8b009c5a246b1804e2dca357c02716a11aae0138b628d23009c5964681804e2d6233ec02715cd19d60138ad88c97009c5b64641804e2dea31fc027166d189e0138b828c47009c553461f804e2e3a30ec027162118460138a968c17009c5554601804e2cf22ecc0271691173e0138b868b93009c5a045c3804e2a8a2ddc027164916ce0138b8c8b5f009c53345ad804e2d9a2c9c02716bd161e0138b7e8b0b009c4fc4583804e2bba2bbc027158d15ce0138ad08ab3009c5124545804e2b8229ec0270b0d14c60138b1c8a47009c53e451d804e2c1a255c0271571118e0138b1688b7009c51a42d1804e2852165c02714910a7e0138a3e849b009c52c41d5804e297a0a8ce1b0aca3c5a072d31f03ee039402981fb263a025409a8c3b00ee075436740f99782271c2b780f9014e0b2c98f931d09563e1207cc9c70ade03e40c381830e5204140a6941506120b2c1d380e902a22cc43d9821b266d054614b87b3024903e649c8bc1138e15bc98f931d01ca147492e8151030a04140a6941501f209341688fdd053e0f8c9aa4151804e1094394845b08c6164c24680b7074e1b4c0a88c528a3b08ec16682ad065a0e9a255d1c9075a497414a929a859705441ac80e3a01a060a035c0e310561fc4255806b0595143e19594152411143617994a281a3023c06887a7015914262e785710ba105560aa818a8a0f05f40b785728a0734546e744e98e360f02270c04b008e141a265c6131511132634e874a877b0ef4017442382ce573c45791c70dba1b7c211436f85ce0e1c1b744c58c26317a25dcf91233e1e92013d149004d129e9bd83d119220214605448b8e46134423f40738052008c93f8072890716b422e447f8e22450223ec38708db059c31f446b87164722232c8c9005d00e61ac803888bb169c09444578e3e1364a3f961288ab1c7c218444d86b20bb4397838b2905110e0da81d088631c2c17387c882271c0417981130991104633f80bd030e06bc03081b3010e1af440e846d0822077c02941d9847a0bcc0ec40798e921d3c36e86df0c7201e41b944198e625222207ce091c1d1006173870b11310fbe82684d92c2619043d242bf8d0e0afa0d8c4d5036219fc05e84bf0afe16da0f2c41f03c9007e330801e859f18b4163424da63e0a54167824c87cf055c05943578ff60d5a1b6c26504424d34426844b25de1b1422b91ce853f117422680bd053e0b8a172d13d030d09369e6925c846f142caa44009801249c20c4d60d0df501f635186fa80a30144703402780fa009c38d9211078208dc03e8027049a0624172940b159a375c52242e580fa009c9088387149a488c46387970c2657fc437424d849a009c03e823703121c4ca05917d1456375c557424d804e484485a807c846f0d6490481190e2e01f4013871b2bfe19d452188c30cb504de384871b09da134c4c482e522da0d247fd883f292100e61c580a6804f160c12689cb026e01f433a940b1066127c0138e791495009e09b824d0cea20cc24f807d1396502c01380391cf22b4a01cc2e70cea1d6c03e8137139620cc126849f2816160c0fa8237004e0ddc01c8d170e5e19f434c860b0c262b2c4858b2f20962a42126c02713965014574858314c2502c68b8b60804f1c544e580270e2e1d6409b807d28162d8490587092bfe107c08c82bc804f482c09b95532422127c03e812113961cf4a0581f5046e0934876853d165e1c241ac90750e5e0db42748845004e22a4a658778849b01f409b89cb2aa6484424f940b03ea08dc396921100fa1c24aff835926260db211bce7916b504de4e5807d26121c248a495ff277a08dc1ac940b026e2c24398836d02ce2a4a11bd30915764c242c1940b146e345c584407da81608dc1c3807c846f01f47eb87830eea1e140f1877b16ca)) (q (ReplayFast.packedGroup 6 0x18c62c404f80aa146428a81890a6602bc027851f2a9223ac33482711bea0c1c2ce8e7c812307240258ddd1e5e024493c83fe8123012c02a832d06761eb47788f2f03923774184919d00ee105c140850b01963d84a088f690e66024220bc04b00aa0cb47788c030612552497c8d271b3239cc4ad86a11fb50ffe0c88e2e83930014acf8054800b10bc21990bd1f560154024804b29e205dc002832d1d46342c28a8416800b10bc21990bd1f5601540bb878f07fe0014024804b074e22347518d0b1bf23a4423b851502663a9c0e48eac88670ffc02a846506761d04a0a85750866556437984e71fd630ec0c14669870e253a304c00500b63484776910b253115d602a832d2bde22341d344658092012c75183ff085e0154a0a81eb1a1615d4aa6935b082f4dec75684ef1d3d0ffe02a83ff282a012419a8d0b06563a44002805b02664a621ffcfab00aa0caca9680490662106419a88eb1d22342c745800500922e8c74b4319932a4d8404c421d8d2612dc18c8c8c82b71d0c29141339a160c1474b4111853e0de450c40f5853e0ddc2bb40b5836a056c05a80f5082e46a402940b58a5202d40d982c6816b0d641af80b5074618241ca8085082610343c7821d25f21444099848f263e0334b128025022214f210ed2150e6208741a386f50dfe1c041ff421d843a4cdc69c9274822f0e1c3ad40b58c120e8c03086d7072a14b40d3911506b2009c0d982c7242202d43ad878f0f1a0e1c94640b588260184139823b02f605c405a82ad022e07ec2324609845606cc3d2430b8e5e182212dc785242108b67dd822d07e1071630f81c514ca0dec0808040838b04045ba81c50c3d040630f81b50cd20404591914d116a1fdc12d8a65059a0e2c1d3834906b20c0418581c70cf22f7212dc61f06f608cc0808b23229a22dc3f286690f0e1dd433081b50716096c18086c102c21b140b38b648d8b1e1c1069494820319a430f87870eea198410691b514ca08cc08083010d820584362949516c91b1633491b514ca187c08083010f0e1dd4330823302ce1b02080c61f0cd246d4532837b0e1a449c45b87e504661e1c3ba8661036a08340808161030e02a43d1825c8203187c1bd823302020e0412d46698f0e1dd400d8a650cd24ffc18046698c3e1e1c3ba801515510b9698f82e48bdb1a7c7ae439982de0e621fbc1af0366014a153c581082107f60fe942d253a080417a824318710a9634c854484c74054591420f896e56420f7d5c91569050646c95c8812b25b48fa8c8d0aca02546328e411ee2166c48b8cdb15fa065c7a1832b1dee05047b2851b041d0506720814101c2166c1fb81ef066a3aba0f7c119006a082c3cd81ef01ad02568fa81791c82050408c80351ee2323464f8191031e3d0c66d8095263e098c4a98487054e1ee40f98f651d5e09de10485ec84c7304c7208c9f23ea166c697818304ee4c7c98e8e7f054a4a6c3ce826324b9190e66d859d19a5180e48a8c848a6727541c28906843703a414b821b06124cda24ac58103b5108e287834287531c341d484f480871c74021437da39a2704a21431f8dce1b8c81e42898036284c1448faf08461b62144c01b0db219845098383002a0c04386954b09f252ec4a48a650e464762106c7290e99072e0da874c8037072c14482bb0cca006c30f820d2a560c02106c61f127a1c340e3875c80372c3c11882bb07120c7c27c83bb118a1fac14588c3109621e43f286650e46409480e820d03ce184c00d84050d0e026c3138f990bee0df4436830086fb238c49e81c7202e3f3449d85330f4d0c7e3438b0f10da0c04aa594db0d550a260e58aa90c86188a12dc3591f7a24f20e5c38d0e56072c311831f06020df487d88af209a3f2c6c295171519072e395838d0e7e072c12b871706b24ea49058603029a341212bc3770601072e118868705760e343b881e30cca095c2fa86c5060212540e5866921f622dc3f287eb10f2096c48586ad2abe184c633947710ea079c8579395051119a61c682570d8a0c043958668892b095c43d84950c261f8ca3b87e903ce0e0c44146c58e564ea43bb873f06b240dc38b929f20ea1b143d1c1c712791b1643d861329ba545c91242578e560e3412b8669060228e44ad893c8cd3345ca8b86aa84af0aec118870d04ae071c49e8015060113e636287b1168e13e430386430ee9181e36284f90f622d1c5878a83298e2cec344837089f328f43d88b470cd21b1427c83010f461dd433093a50c0e22bc5418f9115aa41c459d47a38d8a0c0472a87b1168e1b1433487c50642199c3038a83298e2cec34487a28f8b1ec45a387c5070a46d454147c58f622d1c36282e70cd250043908b3b298e238454147c38b8a0c02334c6c506f20dec33447b18d8a2d3c59591e70efe1dd433087b109f200f418047b184fe1b120e2c1c506011d164f281e28cd313e418045f186f60102045c7290115107620e832089f34ffc51e44eb9c8e56a47a444bf9c0a35a40ca8ec48887489c8c943ff8e06250c0df85f0817302e490e41e18b1a110a0edc6772416250449e812103b6078425f842b09fd0efe1ce804085730d6466c81c7241216b438687b127fe292c3348b0b0eba0dec11988b7116a0adc3f288252c02097405482b9077e2d4c5f783fe877f06d498683bf030d0ffe2d6870d06b2482408c874505ee) (q (ReplayFast.packedGroup 6 0x1fac462920480db39346fb821100820c0c6fe8085248225a43e985f70ff638c41a783511b6644c428a9414800f016c041821107360104181814700760e34030838b127a0d3c3ad87fb0f6a0244067806501c20364069800711aa01b46438871190605d408e805680db54b423d8da2800f051c1088303069e1fe43ed8381056e0cd4003824b00da06e44a681f10516403c838409180b6051c108839b00820c0c1a787fb0fa60e2c03090650002024419a80e7020a025c99a8dc0812f03bc086809702f244d40b6842901564d849ad850b0ad902ae2cd838d00c23ecc0554105a66a310a073c33101d254b403390090bf6060c6358b97029a4e82048c39b012254b40338c2b031a30c2048c061190e21c40bc836280031f4c857830304aa00040564083873602441cd8041127a0184041805b066a35ac727804901ce329c07fd52d00ce2cc2073c18f1d0a36ec9b08e7f01ca4be468440e5828e032e01a8305268614e4832409f8ef20c02041c0d30106019c65340919ac6064c0c68ca72a5a36ea041cdf701b23102003c147006e0c0c1a787fb0fa6073492080072686034c06c806d9956019c621403b848e016c1cd804100c201b401d8d5f1bee04f41818211069e1fec3e981d2807701b4041952d05b6091c02d839b00820e3403081470122041c49e8175024a5104a36803b22a205dc044809f035a1f2c3e690af0ffa032c1818211069d032e65395691881027e2cd8f8523ea02ac80f84750e62042c293409180da020ca96824700b60e6c0208061028e02441818211069e1fec3e981cd001a4a6402b40918792358a036c39b010654b448b824700b601041c98061127a0cd497c8d6b010a051c0368ca71a12034c01a8305268641941f985390166054c73f406d86060d3c3fd87b50fa601b2042cdf71bfa33f467991872481020e49e82d9059a091c02d839b008201840418c87263e033404f867904e9020e97c833500c6051c4738d6b069e1fec3da87d300da34244b18dba80db0734920800d265a3432031ccfd1b6e36646fb405b87260e6c02d8c4f00c238540338cb7031e372c1cd839300b6313c0bc8f0080b70e4c1cd80611c2a00cc05480d900b601b4781808300c20e6c1c9838d1c2a01b40318335010a3a52041d3610106060a042c0490b36385477b8efd1e023c0c23d8475196e3bcc0c783f91b9615942cc84fd02620ad47828afb0bee0f7a041c33117c205340828f0311d64e8202dc3930736018402d806d9ae238543f7818d2a5a372a02dc39b072601040308e1501b2018c0d687cb215e016c12a8e5d048e02a45f0808300d648441c9839b17c204140a683310082018470a80d900b6095472e8221015202140c380e30bf604a403693a1229d0216a0a8be1029a05dc2848517040d01ae904878327ee01ac0c1408382a61eec904878327ee038c035c18b0af234e2031cbe10292346486f87bb1df9016e98a80ad1b96023ca968cb680af353c67e405582f2539429e404f8c863292025c6a30e9900ae0258bff0e822f04acf802a809703e489e8081010a4c7c9ee95212346012c027802b1b023b1c62c8e271e6e015409d8253075a015cace9473031615e48c8804d2421015e49c810700ae062c394820d0aa61a8c02681ad00d61f3a02bc2f500521cc41848cac8057013c49c93dd2a424c7c1d383ad06b20e1c08b8649103a123402b802b020e062c10693df29e64e0c07f85130531015ea9093dd263e1924136913d01020274ace9473031615e410691912422550c0de86cf21da0bc202ad13d010602149ee9521013a4c7c7638c591e6e00cc02a959d2a96446402692110af2173202ace271b0204ec38b82f70056041c08a92b70ac633ac9c283f1023a3a6c79782770f71013e6bb8f0b032a3872025d31f0096013c086809d2a424f7489e959f0102075c21790bf2a964dcc1d380b7064e1a4c3d592110d9e013478b8e63022d013e025931f03061ecc97c404ba63e0cb402593dd074d012e1968183282a086c1d340058d460832001c0490392000c6df800500960e2c74d404b80920da474b40058092000c0e48dbf000a012c74d838302ce240a025c0490006012c75181c91b7e2f2c02a931f06620cac7488057009e0e74759405780b601246858133149d013ea0a85fb0a3d000e02a833500aa000ca0a832d009e0c6c19d919d039200143048387137a253c0b38cee809f01540019415009e482c97b404f80ae032402a81c90006013c10c833b233a0cb41d3814f00a6029c0e580598c1e12dc8d5405780aa07240019415263e060c073900925c1013ea0a80e9052e402498f92e10305000e0e480550612024424484810a32018c5d8954900063f6c4ad40038392018c02a832d1b92086c6e280910a2a378c19d87ad0262039461784771bbe0f8c02b80591b72094400180e71a0637ac39986a72335000e0e4821b00c6371402a832d06761eb409880e5185e36e41288dd9012211dc6ef919d0666000c02d804f04f21fb2031c0550122145423b8489065a0cec3d6813101ca086c18480630d9e032c4ad941105020da402b80591dd230fc78e8ebf1b3a09c4792428180ae01647638eed1e7e31647338f4b237a0944138c7332335018e02a80910a2a11dc196833b0f5a04c4072821b233a0ccc0e4805924f206ec1d2835d009e3b1c0268e271cce) (ReplayFast.packedGroup 6 0xe6c0208009066a245c00580251bda05dc7c240258012003e0a6933b040d002e5e18bcd028e034c0c7820b1766306c9b08c1301962e940bb8c18800f0e2c030839b000232945ce800b004a016c00483351956082c0a389170442010400387bb0b8200846378cd3199a00d4182935e800f01846528b9d004a082c0a389170442336c0728c6f029a001c60e8033006e03dc9ea82e300a6003c67286a307e633342fb806c806f336c652891719a6013c20190b6800f01845ce800703020abc2ea9210804b3ee40038e008043145423794bb00524fda005c05b073601846528147122e002400082210082091c16c82651f72307419a8cab0416002c6668d7d19b6003c6378305107249ec29f8356801f2e74a0a8519040d002e02d839b0002002419a8cab0416099460e80611f72091c65281470082002c6378305122e20e41fd83f51a1e3392005c39b0002099460e803300c23ee4123805b194a051c5ce891700121eec0a6833519b632ac1fc820b001642dc67282b5009d0026000822100b60e6c02080611b6600dc12382cd05b20994133825f004a011c46a800f0326008406f80091f72321c4388c070066085c01d81bb12b603f402b810700ba33341fd900b26861ccc17b944119b501767ff80a5077900ee10b8033008e36cc8f280fd00ae002c666803b19b6101c973403b82ae2722005c0330cf64cfc3d4800a80432e74a9691f88013009400781930736018401b82d9059a2354000825f04ce0994123805b1b66010406f8fb9190e21c401d91e5041603f402b805d00c6336c666820b0066011c1fc850100421e7c004403b83760cdc2f183251b5d003e1cd8061006e0b6416688d5004a00041338265048e016c6d9822100822f0c61a80df00663ee4652808f015a1ea440c87b70f82364467e803b1c9a01747208065025a003c0318e3107f226041ee820b0bea256c6fe40659786450c031c48515e1017620d83e68077011c10b8d51208e38ec2b88e40804b0e6c0308d5f000200dc1328c2b01b200cc5d5826705b20b34123805b1b66010446a80df122e320c04780ad0f5242bc3fe87cb035a00940dd8d6704160172012c39b0082016c0308001006e099c5d582d9059a235406f8c8704ca30ac1238d5f01b2320c04780ad0f521edc0318025007600bc21694a880c703ec083932d19d900ee030839b00b636cc6af8001006e099461580d9048e099c5d582d9059a235406f8c83011e02b485787cb035a1ea43fe8917006600ec020402580c20e6c02d8db31abe000401b826518560364123826717560b6416688d501be320c04780ad215e1f2c0d687a90ffa321c48b8033008200949eb803b807601763cf83f301660d3c1aa83050a8633b40ab8d9a8077085c1058da7064a359a01bc00104420e6c1c58065175601a402d839b00ca01746b3820b009201846af8037185603640198db3190600ec3cd90b7215e018c9ca406d8e661882031c4370b36321c937877b1b4100ee032838b00020e6c1c980610076364c9ea8da700c6101c6cd40638076364c110857100c64824814403b880a0ff401d8da680c703dc9378bab04420b8c0318d9308e24bba02ec00107360e2c4ad92f705ee0184905833700ca357c01b8c2b01b200cc02d8db300ba085c1a790650ffe166c1a28d8d00da245c937860d1ae6366a036c0e9090e235202ecda7010a189402e40658716000402d839b00c2019403682170106256c19b818d010a54b402e86251bdd021697b87170376301c9378c872386177c19282a11b5d020e02d806d04160e6c03091e50736016c036820b0716085c75a80010442018407482e327ce020a036c065071601841cd805b00020884020806d1a763efc7ee80fd0326321c3eb805680db19b40364083979a06848f2406d80ca011c1c5803700c20e6c02d8db3008203f40368fb9010641940c9887100ae00cc00c934319b6013c20393d5180d020e170838b000208841cd838d0726018417b93f720524bdc0df8fef11aa321c02b8c891a7200640bb85d50d76355a036c2e1073654b40c68bb3034101961c5803700c20e6c02d8db3000208845e1806500d303a4171866d03410196030839b186a00cc5e1800100b60e4c7dc806500d2085c1058e4d1bfa06ec97b83370c0a0c9490487d90d1d01a6030839b186a00cc7dc80651c76329404780470002016c02080fd19fa01a4726808307fa01b2041c0330f3642bc9bb806d8bca38b2034c061073638ec61a8ca5011e3ee4019800100b60e4c30984051aa2402c9a187a922620bdc9ca937700324fdc21b8e2d1f7e404a032c0470002088402d839b00820e4c03080f727aa0b8c726821701fa33f400c8e412262101c8054063880a0ff4603803b8bca361a01bc067073600dc0bc806106c500de0308c86800f4f541b6400180b60e6c0308007007600dc0328069000230d403181791c8d00ee03080070736016c01b806500d2000461a803b02ea019c97c8c8680770e4c66c40019bee0844020830300024c9201bc39319b2016c030839b000e37dc1088041060600dc01d838d07260e2c3ad806d04aa30d40338917194a020c9a180c315e61bea041c1431b664be467e406d80820e2c6fb821106060e042ac8a11046a020c6fe806d248225a430987d30e4241043fd88c3069e0d44421814b1bcd020e34681e71452))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c90886b90d9a007433882d50002018400c93dd0052172c32b86e5015d00a616a8021001e15f4030800105be007400683a10d9a1ae43c3801927ba19c417090e30f3a124402a8e7502be102200cc57d03064c7c22894650dca30a2007c00d0f0e484436683a1003a008433882d505c20004030866f0856033400791a125ba00640c287310f5a05b2007c2d505c20084338800d0d9a10ac066801d00c21e1c33786b907420004007842525022e5437283b71f75003e0108671001a1b34215801d00c21e1c33786b907420b6c16a80012546355c14882450386024c20c400d804201840069211001e00a425891f480530004006802105aa0b7c17084b1014e1e748308361139a163cab0931f29cd003e010800f20c10036014802105c2000403080a7001a130c2c085d525c60be2006c01d0042018490885290cde15f42cc8c8d0982003200ec02105b60b54000806110aa53bc3388425003a1cfc3bf90c90dde029c4729031014630a2012c7130f1a17ac2b94023a3fa173a010c035004a484401182db05aa0b840008061004244d49ee802d0ef6035c00c82fe805b0b5401093dd006a009490882db00c200b45be801925b900b6771853c8043000403080f9006a009490882db05c2018401b853d0d262df402d8021030e0064361802c806f009416d82d505c200040308741006e1ae436193c50c56035c0c38561040e30a201bc035004a4844011800100c20e1c1da85910a5100d601a84b7011900d6366800100c24bcc012921105c202242ee853d0e82013c03140258002015a011c851004600fc16a860b1522463c53f4023806a00942c48022804b000416a84df05be0b840308037086a033403280251f55019639885250af614ac1f68d5880c7029c10e82c680bb14f4337403785be01843c38547031200dc254403f806a00fc02e86cd0046018416d853d16fa000490882df05c2008400c8e25055e311c0128814805b15ac31540239f56017436182e105aa1d040d086b900020184011865d1aae159c8f0402382d6017436182db0d921b341d092110002008c16a806105520914b03875b005a0544a2885ee80bb4844000802305b6018402e80631f561dec79392030eb5018e26f874100020b6c0308b7d00b611cc103881480bb0004053921105c2018429e85dd096e016a010c2db00c2008202dc06105b62df48fa801900434974010403f800200d401182db05be01843c38547006e023425494710baa15e425c85bb0b5e16b42e7841f0cd623b482b4035800200d401f80578f0e06dc1b2403f85aa000403092110a5200fc33790ed0a7a1d0402b86cd00b61dec51688b280b700ac771405780c214a401f921105b60b8400080a700ae08741ad875a80af00040308529007e19bc29e921121da0b543bd805701ae4c7c4594057a42243b4294904313fd013e16f8061084e112c06b403fa4220b8400080610efe215405385950a7a47d425b85dc80774844945837b04b500de00081b6806b010400080610d9a1dfc36187870cde4844294853d1e2e43b43a0815101be22ca019c71b0e46181a014c5470c89009601283e3041e164401940258d26009401f85910a364bcc403802880671a4c25b892d005340842e540258d2600fc97988071dc619442e540238efe4f2a010cb9b030d003e16f82e100021e9436480a6801b0b54000806100560b7c17080a7007e046a005c2ef06ea08cc1684009a41e23143f5868d05ce491452e400784ae027a000c0070012254c033952d00020cd4110805b07360104030800b001a2f0c5e68bb31836304c105803308f62e9460494150b3a0982006c06107260e6c00082210012001ca96806712a60a6c198800b06720284074800d0e2e143c7fd83150a3e04c499d800f00fe11cc9f2400fac060c44556400d80c2002407f80068017008c07485c102a635f49a2943d1d2608dc07140078002002419a822100b60e6c020839300c2245c003800b001a170419887bb1ff6003c086936108de123a007c009000208842e0800f27ee00840149345091d003e000806104ca060a006c05b00c20e6c0068009066a010448b80070016392c004805b00c20cd41cd8dfd041601040128db7001e00ce1828a4e804b002419c833100b601840008335073637f41058e41122e0e341c980251c8e15940bc80331f7205dc726913119fa101c86c402580c20e6c0128e46801f003c67e40258b3600041cd8041072601840bc845d02ee0b6c035400d80c20e6c020805b0012000419a8917000e002c1c6814701a6063c012803502320c1400680cb0c1a082c6e08eb31d6a04341988339006e05b4a9980330d7e117201bc5690bc64daa019c5990bc6145c381400d8736034c6f2805b0002002419a839b1d5e082c7bf8041060a046401a814704420e341c9806124124a649a19065069e00341f980950ff211d424c80f70fb63d9402981f103da04c434583d50bf204ac5644025800e016c030839b0082002419a8917001600cc0128d2f001e3dfa019c0610736010402d8009066a245c003800b041634340078eb2804b001c0c780d300b601841cd804100120cd448b800b004a33c469a8009021a016c0a3800107360e4c9048033035a2ea469985651a7205b49fb823f014a11e481c40338f9a1f3c3fe933127da34942f28d36804b001c0c7805b00c2) (ReplayFast.packedGroup 6 0x1c341ac9209023248ec9ff8a452a9628ea02ac7752a4e0e3449c80350b3614a4004805500b609f402b405b80120de42e28ac280af165459440558e56002401a870d009e21043ca9125247648b408c837924161654566404f8e3e166caff884910c6228c2a7859f0b42510c09381930932069c0ca834913fe1e8479e8341013a1594981403580aa015c027803500b60024aec80091c7e2b3202ac2ed00ae013c01a87230eea0e1c3b288c3104a210c1be403580ae00d402d804f00122ca4269805480b7015c02780650e4648440da857900ae013c1c3805b00120a3c3b288c10f2a09bc8a68069297e05a403381b114d9019e55a806714f101a651084951461019602d803524222a04032800906f20dec5618a3b036a019e1c58359281d019602b804f070e00243868749115e3e447e5908680c70d2401f405b80b60eac908405ba422015c027805b00120e241dd88c11f4a15e43ca842f0b1616a487e94b528461bcc2538161212e17cc8a68a3080b700d402b804f0012016c5878a3a80b7015c027868d071200d4004828f0ece2b0c4608795229a107202bc9e52421013e031805b0012013c5b080572421018e0278b61001200f4574405b801200d49088483044616ac04585bf229d013e01a8b432422013c004849524162c7c08c914d116a38f43ba404f806a2d0c26880090e1a2ba41bc82e700c6013c552920715ba016c45d8fd30e8d013e5748063242215e40278b1f05ce00248da8b6f14c1018e031803524220e0411381eb03f616a2031d0fd2421016e38f8774809f002490894970f3100d601a9211009e5084176805b0572018c9fe8a4480c70024587837115161a242268b5480b748440da8359007e16ac3ba800923aa015e0b3901503b62c7a027c0350012013c269805700aa2ba202bc03d001101567d08774807b059c01e837905ce18e431b83732116156a027c0352422013ca108b60809f01541c3804e80ab4844a108acc809f4844a109211009e2c0c02a925b148901561738b6f0011013e173800906f206d438686670f323584a0c8161200e2914545846b071616ac784403f876200040534035aad64842016d19306563c0a014d4790b99004e1bc837b14410026009859302ce477c00483810026164c42d8b6b071a16ca004c77500521ac4009859300124dcc27485b28053004c2c984d300521e042d980090b1a0e1c184858720822304009859302ce48342d5944b0aba0b9c20f867d03b614c2014c009005a1dd4ab585b30e360e1c014402d83c20022014c0090b1a004c2c985490f1644acac28530803b0e2c166802d04e5004e0048591003a16cc00484df1f563ecc00981610b0e00a42e18387208223047d2954b0cfa0dbc36882cd02f209ca014c01d0b66002426f80130b0e1c847d58161241e23047d2801d0b660e2400492132a9619f200ed527001300742e180290b661a342e4872307121d8c4608fa51186002401f8337006a0584909867d127a256c53a8774806b00742e185c9005216cc391800903ce00fc44a80c5018257ec19a8329006a1ac40da868d07121d8c4608fa52076230c42587150b0a31dc7c582130b16164c26c91f708fa059c26e909305d20bac9a0403f806a1ac40da85c9005216cc00e85c307121c8c00481e7009e225401f80c102ce271c2c58592809f00742e180290b6617243918389006a1ac400481e702c200fe346876311823e94afd9213056e56b433e40358b9200a42d987230012079c00e85c30efa483c11a8895118623044258fa5006a19f488d85b30b921c8c0cc854e806b00a42d9801d0b861724391920f11823e9446188250012079c3be920b0232134429781cf05de1b7c91d4029803a170c2e487750e3e2d3c2c984310b8a19f2010c70b09b21c7c44b8c5f1092184c8b3924e801300242d9838d0eea040c33e872b003a170c01084550b91004626c871f068e0cfc09383490a0a494470640098b921c8c00e85c30012482c08c920f09a21e243ba88c30e12475a004c0090b921c8c00e85c30cfa483c173869f118500262c3872f00120bb41ac84231471002633e8009000200742e183890b9211b42c987230bd61b441738a5d02ca058c0b0920f1186212c412868d0e2a1614268871108fe136c2ed80110a4220bc2988029006a1ac42bc9555030a1e24273944112362ef201acfcd09e20f1c1ed40299c9206d41ce825b182100262e48723003a170c1738a5d02ca058c1c4920f11861a3438a858509a21c4423f84db0bb62f243c887df24b200245e88061177500762e4838b003a19f401485b30e460e1c01a803f0b0e2b540ea9171139d00fe1c3867d208223047d289cf03aa08ec1668037855a09ca01ac0290b66172400e867d0402161c3c585d7091500b60b880b68053007433e838b0b921dc43ba87930d621c7c38582e729fa164c26c83ef11421cd430992870b0e175c42788808043545c2c9401d803a17142d9401d889a1e2c2e485870e4a0e1c3b188c3104a0c343ba401982324732007ce1d1976065c785400d801e00640bb80210afa00343c3801d00020184014859901f100a6014800f00320604006878724221ae436680210ce20b5401693c506461bdc37e80af0ee63532016c029001e00640bb800100c230a2014c0190002505497c814d127a1ecc038808c80330084007857d001a)) (q (ReplayFast.packedGroup 6 0x3c557401d80da12ac173801d0d961c2c0cb815b0716068c46188430e36003405081fd08c6385c26786890e6223144398dd708b6025c11d803705622f7405c8219001203040c9832d0a5611ec0694197834623047d28523070a01b4255921302b605840cb415b8346230c03684ab003a1b2c173832102b6148c1c285ed02ae118a0adc6cb0e3601b4255870b02b6187429a81a31186210c39a861305ce4a1c34f84628347196c365401d80da12ac0ad86cb0e161c6c3af804b0c3a0b9c0d1832120be230c421801d035a029c1a492532936184c90a8462803b056c365861d0ebe012c03684ab0e16068c190802706ee00720d1c71b0a6a2d2c46188c710861e5c39a87390692029c01f8001034e07cc35385a480db056c30e875f24161b2c38d806d0a761c2428e954b064214a426883990346012c0138a99182237941b588c28347056c30e86cb00da1474aa5832109a2482c08c8717070e488c52688c30c2620940d183c5020906ee042803882b7003c143851c803b116c7d584ab05ce1d7c0b0801d02b506b61c5875902b5066e3c7803e832f3eac3ac41899ba235d40cd8f0682eb073402541558a6e11a46ca41358cb208fc11e8804823700fc09b913880ff003403f410982122a8400683a682132a8490f811b074d02c618c8164815f352c0394081a35e487c8ff40718f0243bc0c4400f8b1610bca5f81ad0af216a487e90bf02d21be4adf80af036a0424a0a8aa126b604d41d2920b00fa0204038913d1922003c58a82fd032e07240584109836a02bc87e858b0af2508ca5f8169085e42fc0e886f90e0207ac1a093a918760552057d0fd0df21c04379858b0af252fc21790bf0b5206b40da800103760e5c1c5807103c202bca0a935b031601f403585e8815f162c87e85790df21c042d48c05068614340ff80af03164c7c66e40afa1fa1be43798579035a52fc2c5874102ea0424136807d050654840578cb119ae504c5f9873305110786287850d063906ee0da842f217e15e42c594d1007d01be0f186af0c7e184422a867480b7016c0b985b88037549c032801b09f2198495088af209a41fa00dc0650cc2006c546952b0f85006e00d91b513ca078c582849f09f20194330806f06f21f0a00dc0650036040e0b3895c8037291c00d810316ae015c9004103948e13e4032837b0b8a1c34180912705ce1a7c45a406f8a5e23e2032c6ab02ce01bc0dd867f02061a5c393873f210a01948f48837045e188c87784f907060784180911b101a216c83e41e18e7e1c5c819825b1bca37543b78de28377040c39381bb00ae3f62081c6ab00de040c0f086d91a2e0c04ab885c483c319fc1c741038d56059c037873f0376188c11a83830d3a109441091df10ba2b7488d830109aa080c081406f8d96198c355816703c2189c34b8f9b10b2217456e806f00ae49a431141e18d961aac3a281d98d06175c0b38663083e127c7cd8859106a21e4a929539088e557c35482350472185c3f641d7a8322aa20eac00d00e503460f98cdb18ca3bf4129821301a1074e2228d4083a30744447405180a2159476741d1922243d20e7d2a1116a209403d41cdaa4e43ba00fc6830c2a007a0e5c397072a0e2c22141c9996a0c1463640a59a060294a0841c38ede01020dfce471b4206547a441bb80361b620dcc5af0576182a065c0910195015e1c6937312721a74395873f1f1a589c100848707d60e841c881eb067e015c12190b28193125ca90848c81831a841e983e30bfe079c2a640098182032404b800d074e06e40d7800883730b341d382d323dd06de11d813c83633eac2c8816b0c5d06b604281ac806f08ec01b4059811612bc025401d8d460072004c059001100ce0198008835b534c004400d801a00220d0c6a303dd02e605c8008833343140044193859e00220c4c6a303a105b61f0800882cb1a8c18840278d46009a0b1c4d7001101ae351806a82bf197c0044157933200220a9c6b5001105468168008829f3cd4004414da74600220a4c6550011051e327800882874ba4004413da0b6002209dc4c7001102de35180b6826f4ae40044133a54e0022096c6a327a504ae3518c9482531a8c84141258d46116208ecb950011046e3518d3a822b1a8c359411383f20022085d0c30011041e3708008820b551c00440ffab42002207dd513001103dea79800881df214400440e991a60022073d4c700110396a76800881c7506c00440d9a866002206bd3cd0011034e9ef8008819f1a8c98540cd85ba0022065d0890011031644280088187437400440c1a12a0022057c6a30c6102b63128008815718b400440a58c520022051c6c70011028634a8008813f1a4c00440978ce6002204ac671001102463368008811f12f4004408d896e0022045c4b1001102163c3800881071b54004407f8da60022039c6d7001101c621284af11fe4edc98f84930d324044a26406d8a7604da035c67903b101a633182be80cf1d0403940658e7e132202dc1130b71000e0018bbe80af1bd42e94055836a00d61ac803e80270dec8e940098026015401a80090b36015c530837b004d015e9ff801300aa002401a8ae906f2166c0134013801221a471f8387002622bc7c88c448027002438692a1229a497c8e586330ece230c412805700262b340f78521231615f416b800108f23d1202bc009006a) (q (ReplayFast.packedGroup 6 0x574c55e95c9071a1cac59a8795009d0046a9380b5003a02fc00385350056049c38f8b4f0f1a479c83180111092058481d907c805743bc01587830f0206d4038816508f653ea015c007071a43bc05a89ff03a6027400e871f0e7e1cac01585950f1a43cca2d8d590e0a0d24706884f115100aea33802a816b479c1ce8fd1036a1e0c00381a70f1a059c73d401d816a03d2008c78121de007439f838d01f21dac3b68011030a50546614011828e1e0c2be878d00761c244ff941503064c7c94d829505460e9c1938011016a044468b8576828f00ec45940bf93ca1e0a00ecb4f0f1a005400e8707231902d61bd8110805b157c01e8a26805300b429485c70b7a16c47249119016a0b9401440b5871602d2014c02919b900b6724802d007d02d62949119005a392405a80bf03a216c44ca40bf801e051c879809d227a00fc05f840d045902fe35085b10b7a171c246911f07720054227940f017d051e2b785b1213d02d62948e49005a4d6c01f85b101f102c60078528805b00b405880850a5102c6016815d27024fcc0ea402d82ba43bc05887d10a52457400294170b4e00540168179028d00b60588529016a43bc00285a7069200b414e40b186b205749f980b10aa2104ca2692fd21de4e04296830b031e065c2ec861f0b06173c2688972832f057497e93f3016215442098f89031e057497e938127e602c42a88413289a0c2c3a9868522c202f429483490a5a16c43b080411186001c42187090e75063e0ae85510162458405e841325fa4fcc29483490a5a1c340c78f890b620104003873b24862a620c9c8430e75063e0ae92fd27e602c42a8841322c202f429490ef0eb601042d88f88816305749c080b50a524fcc05885b107420e5c07c935b18f63dcc60786a7097d02c60ae855108264fcc2949381016200046a540b1802a423405a85d1016249748e4931e82b71c7cae788611142167c2d08739211e101403641479eb231ac2208f768207496c00a40d38e123f1203cc16704d201e2060c077013e1764060842f0047187c38484d10e82024432e80d30b060b9c081886502ae008a081c4d10c3e1c7c29a859f0932028400685cf028e175c26240d381221c2429a87172afa21942cf8499001a482c0a381190c26473492a908e818317642cd85990c3e14d429e8f788143003407b4077803a006403b85d90142005424f86630b3e219442588430c3e24d48a58f9d0b9e0f4c26540a18a5e176203bc0150032127c00e80770b5a39e430f40778032007400a8d290b9e07d430f40658b3614a200cc01d0c82010c00785ad0d0e182c34185cf0c7a412c2ec81672c260e2c00c4043803a190400a804300c901ae1c580c08087003c2d6905710b2198c42e8add0dd2182c42b884310f221cc20f858d06121a842e785d72a7216bc18485cf0e62198c30f87092102010c37984e300d601da032c01d0bb2005433180a107160192050c01d002a0284007801d0bb200542d6841f02ce584c00cc857104a007400a86630182482c00c861e8183217456e8583018216bc3ad9188818306d442b884310b221e48e48ad50202173c385854a8173456ca9240a18bb2198c032c60b001e07942d6401d969e0e3400a952713ca007424f872b21de198c8d380a10c7a107c34889390b8a01942b9853505ce1c2c44586811e42015c309871315120e0c23a8f3281430054a9389e5003a1cac8d3849f21de198c49c80a10d22171403285730a6a0b9c38580b900ae1a04341888a81731c4c3438383046a3ccc49b847b1f2e191c660886315ba16940c7921281431cac8d3806509e617142bb81d91f2a0b9c300885d00ae2b748fb86f0803b18fc35784d9083e584c8f385c510ae019403786750e16015c173947b0c95005600a801d0b7603bc00e80150b760e3439580a12a2e1472050c01d002a16ec36580a10c3a02e4190853509b2479c2e284ab12e6115423180570a45008617380208173005400e95270b75028600e801513ca16ea00ac01513ca028400e8abb16461c1c0da8359127a00fc0e380851b9a1d7415b82bb074e0e2c53f40a1803a003c01e8b08802b007400a8b13014202e402580c115760de401340c186b2552c01f8321034e20c205cc01d02062c22050c01d01422c2400e8b2301722aec9598a7f018206dc51b40c1803a2c4c38383790e9222e43cb88af1f960b9c8c48d61032226b205cc01d1626552c905832127fe332c08c8a37242e134400940a1803a09fc51b8b2304fa0de49ff8aba80db085cb044015802a040c0774015aa4e2d3c57f832101de479c00d87070e3e14d42e28aaf274a005445a8a771086015c5808734803b007405081b500da0d6401f80850d0a0e1c1b8959327fe003c515406d814202e400e806d06f20b9c77f8a7b001e1c6c8b58a7680db028403680b914d200741c2868d2b2502e614383870142007471f80b90d0a53dc1b888c5118621e4421801d0cc20e2c05081b5018211341ac930d056e0b340188a330c2a28ba060c66107161c3450b830115aa152c55940b9801e06ec55740a1870e028400e828f0602488c46087950e362ac44928929034202e2050c0a106420074aa58869160a48649ff81e8817309ac8bb853b04510286391801d0eca0a3c46188c7104a212c3cb870d09a21384908852f11fa3f048c2923b2b8608a408c83e480db) (ReplayFast.packedGroup 6 0x5472f808080771a141c38287007501d603b815b0afa39ec0f1406f80be012c0168099004e484401f834900de127c00a857d00ea021e0f181d101ea11ac17391df23e6051a03ac685093e00542be8387050e00ec355859d01a501be025803f06c200b404c802700de0adc03a86850d5a15044434075800201dc0e891b50166051c25683831e7501be025803f005a048c908806f016e0e041948075010253dc2be815b03b224d4088407580be012c01680990246484446088c720763e943cb859f01b601840f188ad028d01861438713242615ca02fc04b005a048c908816100be018403a80150cc6033c9508081010e231a06dc59104b5033e025806102c2484445c80878f2e168c0d38086815f16440e94099a4160d640be803e81030f5c03b4075809605849088087034e168c03a8080810f00fc05b832b01da368a040c57d10c23e44a7b816703c501d61b4802680c305840008061013211ec9398e3a80bf058401681230096484424c849f002a017c0f9800100c2427c90195b525f20ed40c1819108be563202fd211093e00542be802700961a9c1b4816703c605042ab86aa807715f40f1814125521aaa016c04b0246017c01685910076009c03a803f010214440ae93f92652352c00081be810348448fa8f7d2bfe12b4259835b000d01d602f804b242206bc0d9806103e601d47ba80af094612949fc8f7d01020a14233817b2a150206112821f04563a0c758824f1e0101d6025806103e606cc0d78c19005a017c09184ad08ea11ec99480531ece245c66f8f7d040a03541fc80751bd2226c0ce8517040e3d24699839521423c0203ac06103e605c40b78c691a660514075403b884a02f433f8e5308221f5423c8c1921e6043c1b3864d0fce01d49be81df010d00b602f804b00523df4908825b03a638fc1c3916f198a00b401d405f8246012c06d80cf034210bc9088015093e3dd402f847b276202040b8889a819f036c9088015093e048c02585911eea03c4067847b02563d5c7be8115235e47fc0869530822b05ec2778d3281b7484400a849f0cc6048c025813b034e06cc03081f3025a13f47ba8c1718d2168c23a847b022a04a406d88671ece337c7c38f57042a1a9421e83d910fe20b413d82490fe504b6025813b00c207cc0d99211002a127c0918029034210bc9d98f7518d23df46d0847b025a045409f8cdf07e63e1c10a80ea8277484400a849f00963dd4025812308f613ac0c591ae8247012c7c2813b0246012c908853d02e605e40bf845322a605f414e919303170cac01f417f991a06bc0d9806102fa3d54639858f22a505ce0258c1b024605cc0c58e5b02fd05ce8c8879d02e600fc0ae930f2652302a0c5d19303060c4c01f417f809606bc03093f91ea905e60b98c8d007e12b425982c68277012c908857d002a127c7bb805f02763eac0bb932922a64dec8ca413b809648440148f7f03a6096c755907709f1048e02581230096392c7c2803f02f20a741958da4824705fc7c24121951a2a640c4411f9f4a446a03ac1af023e062a016c0bd0cfe15fc01681230242021c03a85b7062e0774029813b0366012c01f402d8cfe02f4710818b035e06cc03080530d7a20741494011802200b2060c0110181008e008802280d7004403541d78022075a0dcc011037101660088058804f004401340b7802202da002c0110009012e008804a822f004408b41018022040202ec01100b9071600881c483d3004413141e580220ae20f1c0110f5d0786008835283b300444be41d58022485a0e9c01121d90746008875a839b004447841c980222a7a0e1c011123d06ee0088ac8835b004455441a380222d920d0c0110b31065e0088a72831f0044569418980222a420bac011165d05960088b5a82b7004430f41478022182a092c0110bb1044600885ce821300442d740f9802216b207ac0110b0503be0088ae2818f004451340bf8022299205ac011149502760088a408127004452d4089802223d2038c7410de61be426f936c80df00441c580b680af0044337404fa2ae4692015c6eb23c5008600680c28037199c1d7401181de004402087810056004459f876f0b2a006c0278b3f0b2e0044010802b0f021dbc2ca801b00e2505434e873f00de024c90f810d21e6172c0449533024a24b41f88057021219fc3bd409380de2cfc010802b0f021dbc2ca801b2bfe22ca037c0110056008459f87810ede165400d807108f6567c9088503032201ba038c04f00e257fc6ba4071832a01beaff8e18809f57fc783402b80561e040ba402b80220102010c0110042070c010801100821dac2cb90ef0b2a006c1cf81b3035e1cfc0158ee51e0e013ca5d9415243e4db49708d1d1ba2024c6cc819d1cc232e497b85e7071e4022027c18902e63c6a015c1b52bfd008600883bf127100461c693730b8a2d3c0089527005600843af807713ca46d403740218056549c008875f00ee46d487780210e261a442b983830a5e1c4426882e7003625cc38f838d0d022ff456588970c26212498c94dc80431d7c03b91b502ce00842bb86f105ce578a010c75f00ee19fc8da90ef0e7e006c29a869d06ce0e3439580210ea21d3c37d870902b5008638f853509b2059c38582e708aa25cc1f7870f114200847068baf069243cc2e58d588057006c4f2869d2a4e031c1bc866121de)))) (q (q (ReplayFast.packedGroup 6 0x484401380b1018100be000800f085e027c3a0873109be16447d594891636019c21a82c501ba06c436783cb02624ca4962402b8032009c000872f022610bc04f87410122028407480e7015a1974379810b029a070423a9349058a5562013c019004e460c000857d29e2003c072817100ad009e00080190afa02543a084e709ca137c04f808b01ca035c08e807f085602ec20a802f0142050c7f94019800203e4013921102b657fc0068019024a134c04f809101f604440158613026601fc00a84991cf100ae0ad871d0bae1c2462f90d301ea228c90588412921009e00080268033000400c9211004f003400fc0850195006627e80f909a6166c29781a100ca30347bc815b0e3e059c593907d02ee215c905840101e900161628faa80030004386800512e20002008c1d7060100160008661004e001400881ad020254ac02a83008023000401380110032003c0f2401982ce405424a801480230004383801103a243044578fcb1f220014013800f003200140008661031e54ac090401983a200f47c981968023009c08180050002198401384370032004400f800f096a078200fc7070cc21a1c00f4019848e001400080270032012430a86830e0e00ac0e1819706f243ec883883b116a128424e8209226e210c1a6949a80571a0c3838661003f54ac11a801f001e063a00fc16723010066423800080230724a9580ee800b000401381b507160714383800515aa46d41668037002a0e9c0f3834906b20cb48a280ef06f2204c0b0800f1ade0592002c001004e07143838279000a005400881d1218222dc45a88af10e6210c7e580310032073404480c70056024c38e8615003e20eca4d8de7094212740a5834b226d00ae007903f016a443c04e4019802a004438381d1218222dc43988af1f9600c401d8019046600ac00792870c2640fc4c181748057059c01589d88077005438381d1218222dc43988af1f9600c445a8843071606d42cd85d70e3a1a0c30a801f1076526c6f382b7058214b4155832f24ba1284a9c843b18664b04832403183a2079c10085fd01260066077918902ce003c0b240118e0e0e2c9058359127a11343d9930d038e079c15b875d108e024a002c027038a0004013870d0cee0e2c24a81d1218222d44258581036a003c3508425095e41a4940842b079a0f3c05480bb099a0b1c002802900fa00649f18031067a0cfc09386f70e32197406f822f048213fc0978011299e05d2008c2c703a24304457904d116a210c42588b70fca0e2c330801104ba071c68886130e6e18d48ef94cf05f6356a018c1f71876014c09792ac803337eca419010800b16042c690531f76145447f4001804e166c000815b000a00648da81090cca08cc24a80f503a21c2c173800f01f2059c8f184d300d620248fe84570222412c09240058002051c34380270b36001492d8042800b00040a3810903721994343800102b6009c2cd80430706001440587eb10f2220c485944f03ce184c04d8110800b0e0c2c092bb03b603d2000c02700020e1ca7b80051182188c81d8fa5115a00c2002c005236a005400080270eaa00c600786aa800b00041c380050d0a009c36c8665046600c4355855f29ee001c46288c11f4a02e40ed80148063003c0134001804e003c1c39305118240ec01d8005004e00049ff805e800300c430a8387260a231c3e388c11f4a40ec01d80010abe059c02380630ab21d441bf854510222b5437d91f7101e0ba417584210ab9018e1c3930511820b9c0cf4047808e01140d240018062185430c861b070e4c144608fa51186210c462887900761c6c0028027036a166c16585730e5a1cf4340870b15aa1c4c9098161054e061c0c28015263e01a48ed92f902c2184c0da8c87185232042d88001072e16d463a86a7081d00c61c3930511823e944618843118a21e401d871b000a1a1401381b500c601bc0078709119e1d5c0a58f9d00ea15cc348872d0e7a0d2c29f803102c20a9c00a8663287d00c688d92130c7200c47bd955c80eb009c1c3806f260a230481d9057020501be031803b004e06d42ac870b05ce01bc00782ca80df0e1c98288c11f4a230c42188c510f21a148fb8fb705a208bc31c838b0d36152c1264063870e4c14460903b0076001401393ff001e017e0ed82cb0097415c00a403b870e199438d9305118a230c460887910863e94384803b00964094aae8ca10eae084c161840325761d3c3a889de809700ec30a8613009641ec37d92870a89012e30a9305118a199411882bb20f61514152872f237500ee38493051186210c46288790fd61f94332871b0d0a009c0da859b0076238c15d890b11061ab414686130c36079c24c860306b2482c3d9800110fa2edc7018159005100ee00280270e1200ec0ed801516d2003c389403b8cca24f40e38359260a230c42188c510f21f9438d8685036a166c1c5844d261a152c187874b056e076c35690250466005430d860304b22eec6aa4005804e06d4197852d0b0200540028579070e1d5435586850e12018c7e2402d8d5615cc6eb82ca804f00b4091804b2422017c0138661254222bc7c883d70cc24a8445c8797115e413401d8015093e3e6c2cf80af03c500ee2be936903c5009e02f804b005a026401392110076069c03786390cc600542be808707ae0e1c14388c1023e15ca01dc0750076) (ReplayFast.packedGroup 6 0x15f400a911711721e5c2d081a90b3e126c0708499116a212c4128667012e091c294800d2b86027c09e807f045e08f400880f7282200643bd8051000648cc7564019800200346e18dbd009248ca008c005031a064400894cf08c206ea00bc70d0012001400b911724be005400e81d100ae57642be878c802f000400288af1f22005c0198fa6802f002c90888b90f2e16842cf80e1115e3f2c45a88431096209438681d1002e006491d944309e23e74a6783fd042e06540c69133027100660e88301258202fa00bc1d1000a06ec960809c80170004002921103a600cc12d8017070e4ffc3b28f152515002600292110012002c0e980172bfe008a005c0010032001400481a100160e8c1ce8529001a3c7477d8ed71b2e30b410980fd02de34b200cc001000a00240d0800b074606bc294800d2976487c97c80171bc63c7477d8ed718fa34b2004c00b07460e740d780090e020082004c005085e06bc0d392110a0e482c00b8009243e460c00c4009885e141c9058017034e4844004857d0033168400a886310c21e547c8914d001e0e1c00c40098002002c1d1839d067a0014013842f0a0e482c00b81b30a520034908933902e205ac0148487227a3c6c00481f7003a0fdc1f98ef918c23b546c4815501e500a6000800b07460e7419e920b002e0014294800d00561334179802d25ee102c014402d8002002c1d1839d067a06cc0d7800d036e03141599349014a2a244ad402b8002002c1d1839d067a482c00b80050a5200341a0872f005600a404b800905661bb2015c247113a102a00bc0052422005c662402980160e74002852924224a2c66a4027801606bc1ce83a3124e016c010c0712755005e002921104b638fc0e940098002025c006803704763fd40044007802e002a002c00100423eac0b4816b0b221e3c21794f1013e009c3a0800b242200a41c08397071603241f4937b000a1334048865d038219340de8fef0bde4bfc30980a31e2e074452680068053000439880211f5605a404f94f10b221e3c21780270e82003490883a706c20d7c048803b0cba155402992c5011e23240268f170c9a045a013d54b0043484401380210e360e1c3b288c70f2e00a42a1859f080a2932014c02b004e0084014802d0e360e1c3b288c3104a1124463879710862314439802f242214ec8698ea500da1682017c90312625714226899e805b009c010871b070e1d944618825089200b40248045112900b6010868d0056009c38d9211070e1d94461884321a63a9403692a88057000401380210e3648441c38765118e1e5c4608fa51186210c46287eb00520bdc3858e3f1bae00b4396873d012e14ec869948b1d4a16842cf814f042e06ac202871300c2432c346924480530a1c010c001004e008400781e5031e4acc0c4904b02ca1c740488001001e063c1bc925f11721e5c45a88432566062438392110a76053a010c00f242201e4013802903a2463c892853b002a218c010859e805348440078167004e1c1c90581190a764da431b82bc804f00040138023001e068c0b3827f03d202fc09a80fe80470a1c355870d070e00a49ff802280530004355920b06b2113408384fb275e291a013c301004e00ac0148301005621a4013402b804e38fc3554027801e00f40d1401780b2005a010c499002f000400680ff017a05247f0801680170004006800b2422027c06180150cce00840d381af036600ac0178027009e168c05f886310c20e1c3ca8f91222e1b6c3b2402f8002069c06c84990b4622c4950402b8be2002a013c49902a50086000800b001a030c00a86672422027c1d6803f07020084013808d02c643ac1ac800724320742013c001007e009c04782c6804f0004006809f02a10086000800d0235002e0078387004e0004010800b001a003c90886ab070e00b452680970c260662010c001001a002c0079211006a008409b920b007205bc0bd838700561aac38987090a761a340f980411f8a379463f8c648057003c014c387004f312400740218002002c006800f242206bc0d9855506b6029c1c080210d562934905853b0082184c80c817b01a211ec0394021814e0e040078b6b10b6012c0008020801700040069211013e002c694878f0b22066c1d6832b039601cc04192931919002e217800b001e4844294825b00520c042bb910d09a23df42b283871bca009c91140298002003449e920b06b20bb4a5d803f0072141c0b684f6804f461432988c28017002c01387bf0031009e1c3800e8017009c908800f0db20e1c1738019118623047d2802b05a2002c34681611f560a7c014928b1822122a015c00f0e360e2c7a68c010b221004268829e804f003c1c38019118e1e5c0009211013e033406c8163058e126401f81a70b45008e5238b0f1519006600790710eca481491186270e461da2007c0010032003c908842f013e009c0ad802b02221c7401d802f0e2e03d401883d10086008c092404380021d0404f842f012219742c88fab000a0584aca81bd028e03242f7838324260f4c3098dfe8063000400c8027001e00bc377803b0122027c021937b006217842c891c500fe4b4c098932880870064007802f0e2e03d4379815b0056044438e85d72bfe1c2421788c9078604941e984d1202e2224424403b8002024404f808d015601fa017c019004e00bc018c019001e)) (q (ReplayFast.packedGroup 4 0x1ec8e68739222e167c2d083fd0dba5822001c001001600149088003001e00cc00b8011000e0c042bb87510e9e1bec2688385241e1a345268fc51186085c42581572296424c2a283fb0bee4d0cafd80d51129001e00080190022000c00b8005001e0b9c00386f109a2385c387872f070e057a003c0010032001c0018017000a003c019800b001248441c287bd241e1a3411a88c3118e3f1402b88250f2e0c142be859f00f613d400a8439087e0c7a00cc0010022000c00b8005001e00cc00580090a52484427c862305ce13449078a5d1186212c44c854f031a2ef2003c0010022000c00b8005001e00cc003802500320b9c276401980020014001800f006648441e083008023004400bc7090e220c02008c001071609e40028003001e00cc00580090a520034908801106020e1c71187651d8606ac0d488c30592064a008c01100020014007803324220b9c1e080170d221d0421780e31bae0a7a00bc001000a003c019800b2422134425d8861114202440a740118002001400784f909a20b9c70b80e70c4d000e000800b00120014006870d002e015c003857d0006005401983b30cce445c42191d9115e0e047c883a70ec20d2431d873b0602001467484f8800f0024002800700b9000e0008017036e0004908800b002e1c34004800500ae) (q (ReplayFast.packedGroup 3 0x7c00285290012002c001920b27fe015c08c941502ee1adc0d0857d000e13e42688011001e02fc0ea801280230004002800709f21344001920b282a002c004852900ae05dc35b8eb9034215848f68719001a0d641d38381030204649ff92110eca46141d488c30db2212c48d8a1c800f000400180052416505400580090a52015c0bb86b71d7206842b091ed0e3215f400a811927fe1c5c003800f03aa073c00d83c50c260412003c0010e120034001835900120e9c002920b282a002c294805702ee1adc75c81a10ac247b419b87190afa00541c0811905ee48443b28a4d118623044638dad104a210c3ca87972b86) (ReplayFast.packedGroup 0 0x800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32680 : (runProg 6 (evenMask 217) (s32680,get4 s32680 0) p32680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h42 h46 h47 h64 h78 h91 h94 h96 h103 h106 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s32680 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z961 91),Z4720,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),(R Z6597 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z7428,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z168 68),Z3808,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1141,Z5281,Z1141,Z1141⟩,⟨(R u103 Z2016 103),(R Z6914 u47 47),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2806,(R (R Z7561 u46 46) u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z395 1),Z4220,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1296,Z5682,Z1296,Z1296⟩,⟨Z2198,Z7086,Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R (R Z7729 u46 46) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4606,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,Z5865,Z1553,Z1553⟩,⟨(R u78 Z2389 78),(R Z7262 u47 47),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u96 Z3300 96),(R Z7848 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z5084,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),Z6736,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2691,Z7455,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z214 65),Z3858,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1166,(R Z5307 u124 124),Z1166,Z1166⟩,⟨Z2046,(R Z6943 u47 47),Z2046,Z2046⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7611 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4250,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1338,(R Z5705 u124 124),Z1338,Z1338⟩,⟨Z2236,(R Z7142 u47 47),Z2236,Z2236⟩,⟨(R u57 Z3010 57),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4632,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1650 96),Z6133,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7289 u46 46) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3708,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),Z5164,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z6805 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2731 53),(R Z7482 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1195,Z5385,Z1195,Z1195⟩,⟨Z2068,Z7004,Z2068,Z2068⟩,⟨Z2899,(R (R Z7651 u64 64) u94 94),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z557 4),(R Z4302 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1390 91),Z5812,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u42 Z2258 42),Z7179,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7789,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4653,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z6340 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2494,(R Z7331 u64 64),Z2494,Z2494⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3758,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1105,Z5189,Z1105,Z1105⟩,⟨Z1969,(R Z6874 u46 46),Z1969,Z1969⟩,⟨(R u53 Z2755 53),(R Z7526 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4164,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1228 96),Z5410,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),(R Z7034 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),(R Z7687 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,Z4497,Z599,Z599⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5834,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2322,(R Z7212 u47 47),Z2322,Z2322⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7824 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u114 Z905 114),(R Z4698 u124 124),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1791 u39 39),(R Z6532 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u114 Z2600 114),(R Z7387 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z4727 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z6672 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2660 u113 113),Z7432,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z172 68),Z3827,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1152,Z5285,Z1152,Z1152⟩,⟨(R u103 Z2022 103),Z6921,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2817 53),Z7573,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,Z5686,Z1305,Z1305⟩,⟨Z2216,(R Z7094 u64 64),Z2216,Z2216⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7737 u46 46) u94 94),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4610 u124 124),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u15 Z1573 15),(R Z5869 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2428,(R Z7274 u46 46),Z2428,Z2428⟩,⟨(R Z3311 u124 124),(R (R Z7852 u47 47) u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z5129,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R Z6761 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2698,(R Z7460 u64 64),Z2698,Z2698⟩⟩,⟨⟨Z228,Z3863,Z228,Z228⟩,⟨Z1175,(R Z5311 u124 124),Z1175,Z1175⟩,⟨(R Z2053 u39 39),(R Z6968 u47 47),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2880 u64 64),Z7621,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4267,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1372 91),Z5792,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2240,(R Z7160 u47 47),Z2240,Z2240⟩,⟨(R u121 Z3037 121),(R (R Z7768 u64 64) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4636,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6224 u47 47),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2482,Z7295,Z2482,Z2482⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3718,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,Z5170,Z1079,Z1079⟩,⟨(R Z1949 u46 46),(R Z6826 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2737 117),(R Z7486 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3886,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1207 u32 32),Z5389,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2073,(R Z7015 u64 64),Z2073,Z2073⟩,⟨Z2903,(R Z7659 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z564 4),Z4306,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z5816,Z1394,Z1394⟩,⟨Z2275,(R Z7187 u64 64),Z2275,Z2275⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7793 u46 46) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z869,(R Z4664 u124 124),Z869,Z869⟩,⟨(R Z1735 u50 50),Z6413,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2498,(R Z7350 u47 47),Z2498,Z2498⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3762,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,Z5196,Z1118,Z1118⟩,⟨Z1973,(R (R Z6880 u46 46) u64 64),Z1973,Z1973⟩,⟨(R u53 Z2762 53),(R Z7538 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4176,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5414,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2131 u106 106),Z7042,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),(R (R Z7694 u47 47) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4502 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u29 Z1450 29),Z5843,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2334,(R Z7234 u46 46),Z2334,Z2334⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7830 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z924,Z4703,Z924,Z924⟩,⟨(R u103 Z1802 103),(R Z6545 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u114 Z2606 114),(R (R Z7394 u46 46) u64 64),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3598,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z5057,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R Z6685 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2665 u113 113),(R Z7441 u47 47),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u1 Z180 1),Z3831,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,Z5291,Z1156,Z1156⟩,⟨(R u103 Z2026 103),(R Z6929 u47 47),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2834 117),(R Z7585 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4239,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,Z5691,Z1316,Z1316⟩,⟨Z2222,(R Z7108 u94 94),Z2222,Z2222⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7747 u64 64) u94 94),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4616,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u91 Z1597 91),(R Z5914 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u103 Z2438 103),(R Z7280 u47 47),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨(R u53 Z1027 53),Z5134,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6778 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2717 u124 124),(R Z7473 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z251,Z3874,Z251,Z251⟩,⟨Z1179,Z5356,Z1179,Z1179⟩,⟨(R u103 Z2059 103),(R Z6979 u47 47),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2885 u64 64),(R (R Z7629 u46 46) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4283,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1379 91),Z5797,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u42 Z2245 42),(R (R Z7167 u46 46) u47 47),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7781 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4640 u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6284 u47 47),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2486,Z7302,Z2486,Z2486⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z5175 u124 124),Z1088,Z1088⟩,⟨Z1959,(R Z6843 u94 94),Z1959,Z1959⟩,⟨(R u117 Z2743 117),Z7501,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3967,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),Z5395,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7025,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2907,(R Z7675 u47 47),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z580 68),Z4312,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5821,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7193,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3196,(R Z7802 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z888 u50 50),Z4668,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1760 u106 106),Z6457,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2504,(R Z7357 u94 94),Z2504,Z2504⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1125,Z5206,Z1125,Z1125⟩,⟨(R u103 Z2005 103),Z6901,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2782 117),(R Z7545 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4185,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z5672,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z7067 u64 64),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u121 Z2931 121),(R Z7715 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4509,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u29 Z1471 29) u61 61),(R Z5847 u124 124),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨Z2345,(R Z7247 u64 64),Z2345,Z2345⟩,⟨Z3258,(R Z7836 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z941 u27 27),(R Z4710 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1815,(R (R Z6557 u47 47) u94 94),Z1815,Z1815⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7400,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z5079,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R (R Z6700 u46 46) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2683,(R Z7448 u94 94),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1162,Z5297,Z1162,Z1162⟩,⟨Z2030,Z6937,Z2030,Z2030⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7596 u64 64) u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z440,(R Z4244 u124 124),Z440,Z440⟩,⟨Z1330,Z5701,Z1330,Z1330⟩,⟨Z2230,(R Z7127 u64 64),Z2230,Z2230⟩,⟨Z2999,(R (R Z7758 u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z716 15),Z4623,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1640 96),(R Z6061 u94 94),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2450 u79 79),Z7285,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z5158,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z1925,Z6798,Z1925,Z1925⟩,⟨(R u53 Z2725 53),Z7477,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3878,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1183,Z5361,Z1183,Z1183⟩,⟨(R u103 Z2064 103),(R Z6996 u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2894,Z7641,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z548 4),Z4293,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1386 91),Z5801,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u42 Z2253 42),Z7173,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3075 u64 64),Z7785,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4644,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z6309 u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,(R Z7317 u47 47),Z2490,Z2490⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3738,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1099,Z5185,Z1099,Z1099⟩,⟨Z1964,(R Z6853 u47 47),Z1964,Z1964⟩,⟨(R u117 Z2750 117),(R Z7511 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4126,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1222 96),Z5401,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z7029,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2911,(R Z7681 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z589 68),Z4488,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5830,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7198 u46 46),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R Z3207 u94 94),(R (R Z7816 u47 47) u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u114 Z897 114),Z4693,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1787 u39 39),(R Z6493 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7367 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3800,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1129,Z5254,Z1129,Z1129⟩,⟨(R u103 Z2011 103),Z6908,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7554 u47 47),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z384,Z4190,Z384,Z384⟩,⟨Z1289,(R Z5677 u124 124),Z1289,Z1289⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z7078 u46 46),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 Z2937 121),(R Z7723 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4596,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u29 Z1507 29),(R Z5851 u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u78 Z2378 78),(R (R Z7256 u64 64) u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3293,(R (R Z7843 u46 46) u47 47),Z3293,Z3293⟩⟩,⟨⟨(R u91 Z952 91),Z4715,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1827 4),(R (R Z6565 u64 64) u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2633,(R Z7420 u47 47),Z2633,Z2633⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3587,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R Z4722 u124 124),Z966,Z966⟩,⟨(R u4 Z1836 4),(R Z6644 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,Z7429,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z169 68),Z3809,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R Z5282 u124 124),Z1146,Z1146⟩,⟨(R u103 Z2018 103),(R Z6916 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2807 53),(R (R Z7563 u46 46) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,Z5683,Z1299,Z1299⟩,⟨(R Z2210 u47 47),Z7089,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R (R Z7731 u47 47) u64 64),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4607,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5866 u124 124),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u78 Z2390 78),(R Z7264 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u96 Z3305 96),(R (R Z7849 u46 46) u47 47),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z5085 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),Z6737,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2692 u50 50),Z7456,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u65 Z218 65),Z3859,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1167,Z5308,Z1167,Z1167⟩,⟨Z2047,Z6944,Z2047,Z2047⟩,⟨Z2859,(R Z7615 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z478 78),Z4252,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1339 u94 94),(R Z5706 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2237,(R Z7144 u64 64),Z2237,Z2237⟩,⟨(R u57 Z3011 57),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4633,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1651 96),(R Z6160 u47 47),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7290 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R u117 Z1065 117),Z5165,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),(R Z6817 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2732 53),(R (R Z7483 u46 46) u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3883,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1198,Z5386,Z1198,Z1198⟩,⟨Z2070,(R Z7005 u46 46),Z2070,Z2070⟩,⟨Z2900,Z7655,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z560 4),(R Z4303 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1391 91),Z5813,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2259,Z7183,Z2259,Z2259⟩,⟨Z3158,(R Z7790 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z854 65),Z4656,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1706 u113 113),(R Z6348 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2495,Z7338,Z2495,Z2495⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3759,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1108,(R Z5190 u124 124),Z1108,Z1108⟩,⟨Z1970,(R Z6875 u47 47),Z1970,Z1970⟩,⟨(R u53 Z2756 53),(R (R Z7528 u47 47) u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4169,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1231,Z5411,Z1231,Z1231⟩,⟨(R u121 Z2125 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z7688 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u29 (R u15 Z611 15) 29),Z4498,(R u29 (R u15 Z611 15) 29),(R u29 (R u15 Z611 15) 29)⟩,⟨(R u96 Z1431 96),(R Z5835 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2323,(R Z7214 u64 64),Z2323,Z2323⟩,⟨(R (R Z3233 u61 61) u64 64),Z7825,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u114 Z908 114),(R Z4700 u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u103 Z1796 103),(R Z6533 u94 94),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u114 Z2601 114),(R Z7389 u47 47),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z4728 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z6676 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2661 u113 113),(R Z7433 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z173 68),Z3828,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,Z5288,Z1153,Z1153⟩,⟨(R u103 Z2023 103),Z6923,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2819 53),(R Z7575 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4233,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1310,Z5688,Z1310,Z1310⟩,⟨Z2219,(R Z7104 u47 47),Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R (R Z7738 u47 47) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4612 u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5870 u124 124),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u103 Z2429 103),(R Z7275 u47 47),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z5130,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R Z6763 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2699,(R Z7464 u46 46),Z2699,Z2699⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨Z1176,Z5312,Z1176,Z1176⟩,⟨(R Z2055 u39 39),(R Z6970 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2881 u64 64),(R Z7623 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z506 15),Z4268,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1373 91),(R Z5793 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2241,(R Z7162 u64 64),Z2241,Z2241⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7773 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4637 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6232 u64 64),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2483,Z7296,Z2483,Z2483⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,Z5171,Z1081,Z1081⟩,⟨(R Z1950 u46 46),(R Z6828 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2739 117),(R (R Z7487 u47 47) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3938,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1208 u32 32),Z5390,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2076,(R Z7018 u46 46),Z2076,Z2076⟩,⟨Z2904,(R Z7666 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z566 4),Z4307,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1409,Z5818,Z1409,Z1409⟩,⟨(R (R Z2289 u106 106) u124 124),Z7190,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7794 u47 47),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z875,Z4665,Z875,Z875⟩,⟨(R u114 Z1741 114),(R Z6440 u47 47),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2500,(R Z7352 u64 64),Z2500,Z2500⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,Z5201,Z1121,Z1121⟩,⟨Z1974,(R (R Z6882 u47 47) u64 64),Z1974,Z1974⟩,⟨(R u53 Z2763 53),Z7541,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4178 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5415 u124 124),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u42 Z2138 42),(R Z7050 u47 47),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2928 57),(R (R Z7696 u64 64) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4504 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u29 Z1453 29),(R Z5844 u124 124),(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2336,(R Z7235 u47 47),Z2336,Z2336⟩,⟨Z3243,(R (R Z7831 u47 47) u64 64),Z3243,Z3243⟩⟩,⟨⟨Z930,Z4704,Z930,Z930⟩,⟨(R u103 Z1803 103),(R Z6549 u94 94),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7395 u47 47),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5070 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z6688 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,Z7442,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z186 1),Z3832,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1157,Z5294,Z1157,Z1157⟩,⟨(R u103 Z2027 103),(R Z6931 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7586,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4240,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,Z5692,Z1317,Z1317⟩,⟨Z2223,(R Z7117 u64 64),Z2223,Z2223⟩,⟨(R u121 (R u114 Z2977 114) 121),(R (R Z7753 u64 64) u94 94),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4620,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1637 96),(R Z5989 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2439,(R Z7282 u64 64),Z2439,Z2439⟩,Z3327⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3674,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z5135 u124 124),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u117 Z1914 117),(R Z6789 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),Z7474,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3875,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1180,Z5358,Z1180,Z1180⟩,⟨(R u103 Z2060 103),(R Z6981 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2891,(R (R Z7631 u47 47) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u91 Z535 91),Z4284,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1381 91),Z5798,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u42 Z2246 42),(R (R Z7169 u46 46) u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3072,Z7782,Z3072,Z3072⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4641,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1659,(R Z6292 u64 64),Z1659,Z1659⟩,⟨Z2487,(R Z7303 u46 46),Z2487,Z2487⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z5176,Z1090,Z1090⟩,⟨Z1961,(R (R Z6845 u47 47) u94 94),Z1961,Z1961⟩,⟨(R u117 Z2744 117),(R Z7502 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3970,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),Z5396,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7026 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2908,(R Z7677 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z581 68),Z4478,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u27 27),Z5822,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2293 u124 124),Z7194,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3198,(R Z7808 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R Z890 u50 50),Z4670,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1765,Z6461,Z1765,Z1765⟩,⟨Z2505,(R (R Z7361 u64 64) u94 94),Z2505,Z2505⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1126 u94 94),Z5207,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2007 103),Z6902,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2783 117),(R Z7549 u47 47),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4186,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5673,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u42 Z2158 42) u46 46),Z7068,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u121 Z2933 121),(R Z7717 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4511,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u29 Z1472 29) u61 61),Z5848,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2346,(R Z7248 u94 94),Z2346,Z2346⟩,⟨Z3259,(R (R Z7837 u46 46) u47 47),Z3259,Z3259⟩⟩,⟨⟨(R Z942 u27 27),(R Z4712 u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,(R (R Z6560 u47 47) u94 94),Z1818,Z1818⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7401 u94 94),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z5080,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R (R Z6708 u47 47) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2684,(R (R Z7449 u46 46) u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z208 65),Z3840,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,Z5303,Z1163,Z1163⟩,⟨Z2041,Z6940,Z2041,Z2041⟩,⟨(R u117 Z2845 117),(R Z7602 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u42 Z450 42),Z4246,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1335 u94 94),(R Z5702 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2233,(R Z7128 u94 94),Z2233,Z2233⟩,⟨(R u57 Z3000 57),(R (R Z7759 u46 46) u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4624,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1641 96),(R Z6092 u47 47),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2454,(R Z7286 u64 64),Z2454,Z2454⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3692,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),Z5161,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,Z6801,Z1928,Z1928⟩,⟨(R u53 Z2726 53),(R Z7478 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3879,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1186,Z5362,Z1186,Z1186⟩,⟨(R u103 Z2065 103),(R (R Z6998 u47 47) u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2895,(R Z7642 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z551 4),Z4294,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1387 91),(R Z5808 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u42 Z2254 42),Z7176,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3078 u64 64),(R Z7786 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4645,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z6313,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,(R Z7319 u64 64),Z2491,Z2491⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3739,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1100,Z5186,Z1100,Z1100⟩,⟨Z1965,(R Z6855 u64 64),Z1965,Z1965⟩,⟨(R u117 Z2751 117),Z7513,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4142,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1223 96),Z5402,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2097 57),(R Z7030 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2914 57),(R (R Z7682 u46 46) u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4493,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1422 91),Z5831,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7199 u47 47),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R Z3208 u94 94),(R Z7817 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u114 Z899 114),Z4694,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1788 u39 39),(R Z6496 u94 94),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1132,(R Z5255 u124 124),Z1132,Z1132⟩,⟨(R u103 Z2012 103),Z6911,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2787 117),(R Z7557 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z387,Z4192,Z387,Z387⟩,⟨Z1290,Z5678,Z1290,Z1290⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z7079 u47 47),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 Z2938 121),(R Z7724 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4601,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u29 Z1509 29),Z5852,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z7259,Z2382,Z2382⟩,⟨(R u96 Z3294 96),(R Z7844 u46 46),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u91 Z954 91),Z4716,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),(R (R Z6568 u64 64) u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z7421,Z2634,Z2634⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R Z4724 u124 124),Z970,Z970⟩,⟨(R u4 Z1837 4),(R Z6660 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,(R Z7430 u46 46),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z170 68),Z3823,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1148,Z5283,Z1148,Z1148⟩,⟨(R u103 Z2020 103),Z6917,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2808 53),(R (R Z7565 u47 47) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1300,(R Z5684 u124 124),Z1300,Z1300⟩,⟨(R Z2212 u47 47),(R Z7091 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2946,(R Z7732 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4608,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u29 Z1568 29),(R Z5867 u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u78 Z2394 78),(R Z7269 u47 47),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u96 Z3306 96),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z5086,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6738 u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u114 Z2693 114),(R Z7457 u46 46),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1169,Z5309,Z1169,Z1169⟩,⟨Z2050,(R Z6945 u64 64),Z2050,Z2050⟩,⟨Z2866,(R Z7619 u46 46),Z2866,Z2866⟩⟩,⟨⟨(R Z490 u106 106),Z4265,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1340 u94 94),Z5707,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2238,(R Z7151 u64 64),Z2238,Z2238⟩,⟨(R u57 Z3013 57),(R (R Z7766 u47 47) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4634,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 Z1652 96),(R Z6168 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7291 u47 47) u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3713,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1070 u93 93),Z5168,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1946 u46 46),(R Z6819 u94 94),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2735 53),(R Z7484 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z295 15),Z3884,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1203 u32 32),(R Z5387 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2071,(R Z7006 u47 47),Z2071,Z2071⟩,⟨Z2901,(R Z7656 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z561 4),(R Z4304 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1392 91),(R Z5814 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2267,(R Z7184 u46 46),Z2267,Z2267⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7791 u46 46) u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z859 u113 113),Z4660,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1712,(R Z6361 u94 94),Z1712,Z1712⟩,⟨Z2496,(R Z7340 u47 47),Z2496,Z2496⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3760,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R Z5191 u124 124),Z1114,Z1114⟩,⟨Z1971,(R Z6877 u64 64),Z1971,Z1971⟩,⟨(R u53 Z2757 53),(R (R Z7530 u64 64) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4171,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,(R Z5412 u124 124),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z7036 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z7692 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),Z4499,(R u29 (R u15 Z613 15) 29),(R u29 (R u15 Z613 15) 29)⟩,⟨(R u96 Z1432 96),(R Z5836 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2325,(R Z7224 u47 47),Z2325,Z2325⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7826 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z911,Z4701,Z911,Z911⟩,⟨(R u103 Z1797 103),(R Z6537 u94 94),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u114 Z2602 114),(R Z7391 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z4730,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z6677 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2662 u113 113),(R Z7434 u94 94),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z174 68),Z3829,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1154,(R Z5289 u124 124),Z1154,Z1154⟩,⟨(R u103 Z2024 103),Z6927,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2821 53),Z7576,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4236,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,Z5689,Z1311,Z1311⟩,⟨Z2220,(R Z7106 u64 64),Z2220,Z2220⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7740 u64 64) u94 94),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4614,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5871,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u103 Z2432 103),(R Z7277 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1018,Z5131,Z1018,Z1018⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6774,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u114 Z2704 114),(R Z7467 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R Z249 u14 14),Z3868,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1177,Z5354,Z1177,Z1177⟩,⟨(R u103 Z2057 103),Z6976,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2883 u64 64),(R Z7624 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4278,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1375 91),Z5794,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,(R Z7164 u47 47),Z2242,Z2242⟩,⟨(R u121 Z3039 121),(R Z7775 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4638 u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6253 u94 94),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2484,(R Z7297 u94 94),Z2484,Z2484⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3721,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,Z5173,Z1082,Z1082⟩,⟨Z1954,(R Z6829 u94 94),Z1954,Z1954⟩,⟨(R u117 Z2740 117),(R Z7488 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3954,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1210 96),Z5393,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2082,(R Z7021 u64 64),Z2082,Z2082⟩,⟨Z2905,(R Z7672 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z574 68),Z4310,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1410,Z5819,Z1410,Z1410⟩,⟨(R Z2290 u106 106),Z7191,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7795 u47 47) u64 64),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z885,Z4666,Z885,Z885⟩,⟨(R u114 Z1744 114),(R Z6448 u64 64),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2502,(R Z7353 u94 94),Z2502,Z2502⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),Z5204,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R Z6898 u47 47),Z1975,Z1975⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7542 u46 46),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4182,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5416 u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u42 Z2140 42),(R Z7052 u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7702 u47 47),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4506,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5845,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2342,(R Z7237 u64 64),Z2342,Z2342⟩,⟨Z3245,(R Z7832 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R Z938 u27 27),Z4705,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1805,(R (R Z6553 u46 46) u94 94),Z1805,Z1805⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R Z7396 u47 47) u64 64),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z5071,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R (R Z6692 u46 46) u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,(R Z7443 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z202 65),Z3833,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R Z5295 u124 124),Z1158,Z1158⟩,⟨(R u103 Z2028 103),Z6934,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2836 117),(R Z7587 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4242 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5698,Z1322,Z1322⟩,⟨Z2224,Z7119,Z2224,Z2224⟩,⟨(R u121 Z2979 121),(R (R Z7755 u46 46) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4621,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1638 96),(R Z6020 u47 47),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u103 Z2441 103),(R Z7283 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z5136,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u117 Z1917 117),(R Z6792 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),(R Z7475 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3876,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1181,Z5359,Z1181,Z1181⟩,⟨(R u103 Z2061 103),(R Z6989 u47 47),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2892,(R Z7632 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z541 u79 79),Z4286,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1384 91),(R Z5799 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2248,(R (R Z7171 u47 47) u64 64),Z2248,Z2248⟩,⟨(R Z3073 u64 64),(R Z7783 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4642,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u1 Z1663 1),Z6301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R Z7304 u47 47),Z2488,Z2488⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3735,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1093,Z5177,Z1093,Z1093⟩,⟨Z1962,(R (R Z6847 u64 64) u94 94),Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z7507,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4122,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1217 96),Z5399,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z7027 u46 46),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2909,(R Z7678 u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z586 68),Z4480,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5828,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7196,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3205,(R (R Z7812 u46 46) u47 47),Z3205,Z3205⟩⟩,⟨⟨Z892,Z4671,Z892,Z892⟩,⟨Z1773,(R Z6484 u47 47),Z1773,Z1773⟩,⟨Z2506,Z7365,Z2506,Z2506⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3794,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1127 u94 94),Z5249,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2008 103),Z6905,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7552,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4187,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5675,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R u42 Z2159 42) u46 46),Z7071,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 Z2934 121),(R Z7720 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4512,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5849,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2347,(R Z7252 u94 94),Z2347,Z2347⟩,⟨Z3261,(R (R Z7839 u46 46) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u91 Z945 91),Z4713,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1822 4),(R Z6561 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,(R Z7408 u47 47),Z2613,Z2613⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z5081,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R Z6730 u64 64),Z1871,Z1871⟩,⟨(R Z2689 u50 50),(R (R Z7450 u47 47) u94 94),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z212 65),Z3841,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,Z5305,Z1164,Z1164⟩,⟨Z2042,Z6941,Z2042,Z2042⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7604 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4248,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1336 u94 94),Z5703,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2234,(R Z7132 u94 94),Z2234,Z2234⟩,⟨(R u57 Z3001 57),(R (R Z7760 u47 47) u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4629,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1642 96),(R Z6100 u64 64),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2472,(R (R Z7287 u46 46) u47 47),Z2472,Z2472⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5162 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,(R Z6802 u46 46),Z1931,Z1931⟩,⟨(R u53 Z2728 53),(R Z7479 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3880,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1189,Z5382,Z1189,Z1189⟩,⟨(R u103 Z2066 103),(R (R Z7000 u64 64) u94 94),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2897,(R Z7647 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z554 4),Z4298,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1388 91),Z5809,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u42 Z2255 42),Z7177,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7787 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4647,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6329,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2492,Z7327,Z2492,Z2492⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3741,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1101,(R Z5187 u124 124),Z1101,Z1101⟩,⟨Z1966,(R Z6860 u47 47),Z1966,Z1966⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7521 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4143,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1224,Z5408,Z1224,Z1224⟩,⟨(R u57 Z2100 57),(R (R Z7031 u46 46) u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2917 57),(R (R Z7684 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4494,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1423 91),(R Z5832 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7200,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3209 u94 94),(R Z7819 u46 46),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z901,Z4696,Z901,Z901⟩,⟨Z1789,Z6497,Z1789,Z1789⟩,⟨(R u114 Z2598 114),(R Z7380 u47 47),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,Z5256,Z1134,Z1134⟩,⟨(R u103 Z2013 103),Z6912,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2788 117),(R Z7558 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1291,Z5679,Z1291,Z1291⟩,⟨Z2189,(R Z7081 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2940 121),(R Z7726 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4602,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1518,(R Z5863 u124 124),Z1518,Z1518⟩,⟨(R u78 Z2383 78),Z7260,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3298,(R (R Z7845 u46 46) u64 64),Z3298,Z3298⟩⟩,⟨⟨Z956,Z4718,Z956,Z956⟩,⟨(R u4 Z1831 4),Z6581,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,(R Z7422 u64 64),Z2635,Z2635⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R Z4726 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z6664 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,(R Z7431 u47 47),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z171 68),Z3826,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z5284,Z1151,Z1151⟩,⟨(R u103 Z2021 103),Z6920,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2810 53),Z7567,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,Z5685,Z1302,Z1302⟩,⟨(R Z2215 u47 47),(R Z7092 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2947 57),(R Z7736 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4609 u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5868,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R Z2395 u106 106),(R Z7271 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u96 Z3310 96),(R (R Z7851 u46 46) u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z5087,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R Z6745 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 Z2695 114),(R Z7458 u47 47),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z225,Z3861,Z225,Z225⟩,⟨Z1172,(R Z5310 u124 124),Z1172,Z1172⟩,⟨(R Z2052 u39 39),(R Z6958 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2878,(R Z7620 u47 47),Z2878,Z2878⟩⟩,⟨⟨Z493,Z4266,Z493,Z493⟩,⟨(R u91 Z1370 91),Z5789,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2239,(R Z7155 u47 47),Z2239,Z2239⟩,⟨(R u121 Z3036 121),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z758,Z4635,Z758,Z758⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6193 u94 94),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2481,(R Z7292 u64 64),Z2481,Z2481⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3716,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z5169 u124 124),Z1076,Z1076⟩,⟨(R Z1948 u46 46),Z6824,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7485 u46 46) u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z304 u39 39),Z3885,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1205,Z5388,Z1205,Z1205⟩,⟨Z2072,(R Z7008 u64 64),Z2072,Z2072⟩,⟨Z2902,(R Z7657 u47 47),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z563 4),Z4305,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1393 91),(R Z5815 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2273,(R Z7185 u47 47),Z2273,Z2273⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7792 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z864,(R Z4662 u124 124),Z864,Z864⟩,⟨(R u42 Z1723 42),(R Z6409 u94 94),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2497,(R Z7342 u64 64),Z2497,Z2497⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3761,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,Z5192,Z1115,Z1115⟩,⟨Z1972,(R (R Z6878 u46 46) u47 47),Z1972,Z1972⟩,⟨(R u53 Z2761 53),(R Z7536 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4174,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5413,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u121 Z2128 121),Z7038,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R (R Z7693 u46 46) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z4500,(R u29 (R u15 Z615 15) 29),(R u29 (R u15 Z615 15) 29)⟩,⟨(R u29 Z1448 29),Z5837,(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨Z2330,(R Z7226 u64 64),Z2330,Z2330⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7829 u46 46) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z917,Z4702,Z917,Z917⟩,⟨Z1799,(R Z6541 u94 94),Z1799,Z1799⟩,⟨(R u114 Z2604 114),(R (R Z7392 u46 46) u47 47),(R u114 Z2604 114),(R u114 Z2604 114)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),Z4732,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R Z6680 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2663 u113 113),Z7438,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u1 Z176 1),Z3830,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,Z5290,Z1155,Z1155⟩,⟨(R u103 Z2025 103),(R Z6928 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2833 117),(R Z7577 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4238,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,(R Z5690 u124 124),Z1313,Z1313⟩,⟨Z2221,Z7107,Z2221,Z2221⟩,⟨(R u57 Z2953 57),(R (R Z7744 u46 46) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4615,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1588 96),(R Z5872 u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 Z2435 103),(R Z7279 u46 46),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5133,Z1023,Z1023⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6776 u47 47),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u114 Z2705 114),(R Z7471 u47 47),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R Z250 u14 14),Z3873,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1178,Z5355,Z1178,Z1178⟩,⟨(R u103 Z2058 103),(R Z6978 u46 46),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2884 u64 64),(R Z7626 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u91 Z522 91),Z4282,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1377 91),Z5795,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u42 Z2243 42),(R Z7166 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7779 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4639 u124 124),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1657 96),Z6273,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2485,Z7298,Z2485,Z2485⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3722,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z5174,Z1087,Z1087⟩,⟨Z1957,(R Z6838 u64 64),Z1957,Z1957⟩,⟨(R u117 Z2741 117),(R Z7500 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,⟨Z1212,(R Z5394 u124 124),Z1212,Z1212⟩,⟨Z2083,(R Z7023 u46 46),Z2083,Z2083⟩,⟨Z2906,(R Z7674 u46 46),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z577 68),Z4311,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5820 u124 124),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7192 u94 94),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7796 u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R Z887 u50 50),Z4667,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 Z1750 114),(R Z6453 u94 94),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2503,(R Z7356 u94 94),Z2503,Z2503⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3786,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1124 u94 94),(R Z5205 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R Z6900 u64 64),Z1976,Z1976⟩,⟨(R u117 Z2781 117),(R Z7543 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4184,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5417,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2151 42),(R Z7065 u47 47),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2930 121),(R Z7704 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4508,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5846,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2344,(R Z7245 u47 47),Z2344,Z2344⟩,⟨Z3247,(R Z7833 u46 46),Z3247,Z3247⟩⟩,⟨⟨Z940,Z4708,Z940,Z940⟩,⟨(R u103 Z1808 103),(R (R Z6556 u46 46) u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7397 u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z5076,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R (R Z6697 u46 46) u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2673,(R Z7444 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z206 65),Z3835,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,Z5296,Z1161,Z1161⟩,⟨(R u103 Z2029 103),Z6935,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2843 117),(R (R Z7594 u47 47) u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,(R Z4243 u124 124),Z436,Z436⟩,⟨Z1328,Z5700,Z1328,Z1328⟩,⟨Z2228,Z7123,Z2228,Z2228⟩,⟨(R u121 (R u114 Z2981 114) 121),(R (R Z7756 u47 47) u94 94),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4622,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1639 96),(R Z6028 u64 64),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u103 Z2444 103),(R Z7284 u47 47),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),Z5137,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1924,Z6794,Z1924,Z1924⟩,⟨(R u53 Z2724 53),(R Z7476 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3877,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1182,(R Z5360 u124 124),Z1182,Z1182⟩,⟨(R u103 Z2062 103),(R Z6991 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2893,(R Z7633 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z546,Z4288,Z546,Z546⟩,⟨(R u91 Z1385 91),Z5800,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2249,(R Z7172 u64 64),Z2249,Z2249⟩,⟨(R Z3074 u64 64),(R Z7784 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4643,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1689 65),Z6304,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,(R Z7306 u64 64),Z2489,Z2489⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3737,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1098,Z5183,Z1098,Z1098⟩,⟨Z1963,Z6851,Z1963,Z1963⟩,⟨(R u117 Z2749 117),(R Z7509 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4124,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1219 96),(R Z5400 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z7028 u47 47),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2910,(R Z7679 u47 47),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z587 68),Z4484,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),(R Z5829 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7197,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R Z3206 u94 94),(R (R Z7814 u46 46) u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z895,Z4672,Z895,Z895⟩,⟨Z1779,(R Z6492 u64 64),Z1779,Z1779⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7366 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1128 u94 94),Z5250,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2010 103),Z6906,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7553 u46 46),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4188,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,Z5676,Z1288,Z1288⟩,⟨(R u42 Z2160 42),(R Z7072 u94 94),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2935 121),(R Z7722 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4592,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u29 Z1505 29),(R Z5850 u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2376,(R (R Z7254 u47 47) u94 94),Z2376,Z2376⟩,⟨Z3263,(R (R Z7841 u47 47) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z948 91),Z4714,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1825 4),(R Z6564 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,(R Z7410 u64 64),Z2623,Z2623⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z5083,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z6734,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2690 u50 50),(R (R Z7452 u64 64) u94 94),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u65 Z213 65),Z3854,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,Z5306,Z1165,Z1165⟩,⟨Z2044,(R Z6942 u46 46),Z2044,Z2044⟩,⟨(R u117 Z2847 117),(R Z7609 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z467 78),Z4249,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1337 u94 94),Z5704,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2235,(R (R Z7136 u64 64) u94 94),Z2235,Z2235⟩,⟨(R u57 Z3002 57),(R (R Z7762 u64 64) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4631,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1649 96),(R Z6129 u94 94),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7288 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3707,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),Z5163,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1936,(R Z6803 u47 47),Z1936,Z1936⟩,⟨(R u53 Z2729 53),(R Z7480 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1192,Z5383,Z1192,Z1192⟩,⟨Z2067,Z7003,Z2067,Z2067⟩,⟨Z2898,(R (R Z7649 u47 47) u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z555 4),Z4300,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1389 91),(R Z5811 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u42 Z2256 42),(R Z7178 u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7788 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4648,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z6336 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,(R Z7329 u47 47),Z2493,Z2493⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3756,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1103,Z5188,Z1103,Z1103⟩,⟨Z1968,(R Z6868 u64 64),Z1968,Z1968⟩,⟨Z2753,(R Z7522 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z4158,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1226 96),(R Z5409 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2121 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),(R (R Z7686 u47 47) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z595,Z4496,Z595,Z595⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5833,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z7201 u64 64),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3211,(R Z7823 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u114 Z903 114),(R Z4697 u124 124),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R Z1790 u39 39),(R Z6524 u47 47),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u114 Z2599 114),(R Z7385 u47 47),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3806,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,Z5257,Z1135,Z1135⟩,⟨(R u103 Z2014 103),(R Z6913 u46 46),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2789 117),(R Z7560 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4218,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1294,Z5680,Z1294,Z1294⟩,⟨Z2191,Z7083,Z2191,Z2191⟩,⟨(R u121 Z2941 121),(R (R Z7727 u46 46) u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4604,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5864,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u78 Z2384 78),(R Z7261 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u96 Z3299 96),(R (R Z7847 u47 47) u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u91 Z958 91),Z4719,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),(R Z6592 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z7423,Z2639,Z2639⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32680 ok32680)
