import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29715 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10604306516) (lf 90119) (lf 90119)) (node (lf 12013854883) (lf 98959536537644) (lf 12013854883) (lf 12013854883)) (node (lf 14027382927) (lf 963882477154910284) (lf 14027382927) (lf 14027382927)) (node (lf 8389566517) (lf 936852086116188174) (lf 8389566517) (lf 8389566517))) (node (node (lf 7453250302387237781643) (lf 1135006071070359604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187619) (lf 1144034160575987756) (lf 3557187619) (lf 3557187619)) (node (lf 122609976533143) (lf 1135030259722010720) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061709118619870) (lf 990899680899006496) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10256777027746147745798) (lf 139646903238740) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772813353) (lf 139646433263662) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202833862815) (lf 124807187529760) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 140750643232836) (lf 3227943) (lf 3227943))) (node (node (lf 12684845205) (lf 139648580960302) (lf 12684845205) (lf 12684845205)) (node (lf 4765294659) (lf 1135007169977679926) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 138003608993886) (lf 614443) (lf 614443)) (lf 3440987))) (node (node (node (lf 1597579) (lf 102263641554988) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 1008905279020367916) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712333) (lf 1135019264605732940) (lf 1712333) (lf 1712333)) (node (lf 2023607) (lf 936852086518841364) (lf 2023607) (lf 2023607))) (node (node (lf 1140973581) (lf 1144014369836744758) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1144013269854748718) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 124809334849548) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260675) (lf 140750106165284) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 1144034161180262490) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 7896125296833490157620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287299617) (lf 124807187562532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 8191291221909447508030) (lf 3424567) (lf 3424567))) (node (node (lf 990895282853200020) (lf 1008906382693105718) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 13691822212) (lf 100062404050998) (lf 13691822212) (lf 13691822212)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005)) (lf 3539303))) (node (node (node (lf 319495) (lf 139647037456428) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 963872580610506796) (lf 3154485291) (lf 3154485291)) (node (lf 14698569875) (lf 1144037459110920276) (lf 14698569875) (lf 14698569875)) (node (lf 1153056760913395896) (lf 1153035863883120662) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14026940557) (lf 1135009369739460666) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 102261292744750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350171) (lf 1022431474555158548) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 1153022671488221232) (lf 3326221) (lf 3326221))) (node (node (lf 12416393365) (lf 139647037456484) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 9371909858729212428340) (lf 16980091067) (lf 16980091067)) (node (lf 141302345441489) (lf 1022439172344627238) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522881) (lf 1153040265822011472) (lf 3522881) (lf 3522881))) (node (node (lf 105014032031887) (lf 981896879556739148) (lf 105014032031887) (lf 105014032031887)) (node (lf 6107521091) (lf 102261292957754) (lf 6107521091) (lf 6107521091)) (node (lf 2105521) (lf 140754334449752) (lf 2105521) (lf 2105521)) (lf 3187075))) (node (node (node (lf 1253509) (lf 138547525812270) (lf 1253509) (lf 1253509)) (node (lf 26941189349391) (lf 119852807913516) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232641470487) (lf 1135024762163871830) (lf 52232641470487) (lf 52232641470487)) (node (lf 208915598835820) (lf 990888685782564896) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12013723795) (lf 1135019265344110668) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 139646433132590) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980386013) (lf 1022405086678351898) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 1153043562209460272) (lf 3277079) (lf 3277079))) (node (node (lf 14698111123) (lf 119857371365420) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866527) (lf 7896044233139708969014) (lf 140200551866527) (lf 140200551866527)) (node (lf 13134604257418382426180) (lf 1022421581366280248) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375445)) (node (node (lf 1297089471455625232) (lf 117658348208214) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12249124496039062568972) (lf 9371954898024021098554) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 990899679556829196) (lf 2007267) (lf 2007267)) (lf 98965106622469)))) (node (node (node (node (lf 548875) (lf 10604290148) (lf 548875) (lf 548875)) (node (lf 24741763391523) (lf 117653515911212) (lf 24741763391523) (lf 24741763391523)) (node (lf 122059750981830) (lf 8265123241897275113548) (lf 122059750981830) (lf 122059750981830)) (node (lf 2072821) (lf 1153029266276384782) (lf 2072821) (lf 2072821))) (node (node (lf 9887797105876965343236) (lf 837769595309211702) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691405331) (lf 1144037459110920236) (lf 3691405331) (lf 3691405331)) (node (lf 8191327264458147414166) (lf 139646433280100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249067261) (lf 990910676015448096) (lf 17249067261) (lf 17249067261))) (node (node (lf 118207768879251) (lf 117656804687958) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 8043600170231632674868) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114587355) (lf 1022431475360464928) (lf 17114587355) (lf 17114587355)) (node (lf 3457325) (lf 120960239239248) (lf 3457325) (lf 3457325))) (node (node (lf 10805747853) (lf 963869286907691060) (lf 10805747853) (lf 10805747853)) (node (lf 14161600707) (lf 963870382661222454) (lf 14161600707) (lf 14161600707)) (node (lf 1941707) (lf 1022435875420307518) (lf 1941707) (lf 1941707)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 117656670355500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 837769590141796396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101206733) (lf 1008923970718318676) (lf 15101206733) (lf 15101206733)) (node (lf 2105591) (lf 990899680093700116) (lf 2105591) (lf 2105591))) (node (node (lf 2214731789) (lf 918836583665713159) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741530148) (lf 963870381587218478) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101272279) (lf 1022413881966198798) (lf 15101272279) (lf 15101272279)) (node (lf 3514795) (lf 990888686185218086) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 1135030259721961477) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648939) (lf 9298077846437966217268) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025212113) (lf 1022435873675477028) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277113) (lf 1153040264614051902) (lf 3277113) (lf 3277113))) (node (node (lf 88521357615247) (lf 1144014371514466358) (lf 88521357615247) (lf 88521357615247)) (node (lf 14430036163) (lf 9372080996614564446262) (lf 14430036163) (lf 14430036163)) (node (lf 1941709) (lf 1130522267685158992) (lf 1941709) (lf 1941709)) (lf 3457387))) (node (node (node (lf 1368199) (lf 102263507337262) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 102261426962476) (lf 12550758563) (lf 12550758563)) (node (lf 64327403610133) (lf 138546787434580) (lf 64327403610133) (lf 64327403610133)) (node (lf 1007707) (lf 846766900234190874) (lf 1007707) (lf 1007707))) (node (node (lf 7674638256168252850316) (lf 112159246417996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 112155823800366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675210) (lf 140754333892628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 1153025970023153712) (lf 3260687) (lf 3260687))) (node (node (lf 14564139161) (lf 139647037456486) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 9298140896832749518900) (lf 4228341815) (lf 4228341815)) (node (lf 9445746397716005191888) (lf 124807187660848) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3342661) (lf 999920078051590232) (lf 3342661) (lf 3342661))) (node (node (lf 122606218043535) (lf 1135019266887614540) (lf 122606218043535) (lf 122606218043535)) (node (lf 14698520779) (lf 8043744288718243676218) (lf 14698520779) (lf 14698520779)) (node (lf 974965) (lf 17181925596) (lf 974965) (lf 974965)) (lf 3416479))) (node (node (node (lf 1812045835) (lf 819754097288069172) (lf 1812045835) (lf 1812045835)) (node (lf 61026184060943) (lf 138546787287084) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215151126) (lf 1008926170144309338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513900345000124) (lf 1153022670414479392) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220629) (lf 1144026464598868044) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1135024762163740718) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 124807187480602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 990896383974686776) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 138549069316140) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019321196298398) (lf 837769593094619190) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13208400242012121219110) (lf 124809335210040) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359063)) (node (node (lf 123705863954585) (lf 119857371447386) (lf 123705863954585) (lf 123705863954585)) (node (lf 121510062301325) (lf 1135009369001082938) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 1153002877996924942) (lf 2023651) (lf 2023651)) (lf 10603560967)))) (node (node (node (node (lf 1138821) (lf 138549069389948) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 138546786975788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 122059348295822) (lf 9371927886321861476428) (lf 122059348295822) (lf 122059348295822)) (node (lf 8523800679) (lf 999920073085534222) (lf 8523800679) (lf 8523800679))) (node (node (lf 1171471) (lf 100064618512438) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 138546787434540) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 1022405085738827788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067233) (lf 1153043561135718432) (lf 17249067233) (lf 17249067233))) (node (node (lf 100615985488019) (lf 1144031962157006934) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622745) (lf 9371765743541136310324) (lf 12416622745) (lf 12416622745)) (node (lf 14967038111) (lf 124809335013408) (lf 14967038111) (lf 14967038111)) (node (lf 3440943) (lf 999917877149286488) (lf 3440943) (lf 3440943))) (node (node (lf 14832377997) (lf 98966650535988) (lf 14832377997) (lf 14832377997)) (node (lf 46734412128323) (lf 981884781036519478) (lf 46734412128323) (lf 46734412128323)) (node (lf 2056395) (lf 140754334236734) (lf 2056395) (lf 2056395)) (lf 3514795))) (node (node (node (lf 303109) (lf 123154362794028) (lf 303109) (lf 303109)) (node (lf 12215181446) (lf 981884780365135916) (lf 12215181446) (lf 12215181446)) (node (lf 5839167571) (lf 1008926169741606996) (lf 5839167571) (lf 5839167571)) (node (lf 17248985305) (lf 1153040261795479572) (lf 17248985305) (lf 17248985305))) (node (node (lf 5436088337) (lf 963872583899070522) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 100062403674158) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 140752723230734) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 140750106181670) (lf 3211529) (lf 3211529))) (node (node (lf 3825475609) (lf 1144037459110920197) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 1008905279020630068) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 1022413883576811558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440955) (lf 1153030369411907652) (lf 3440955) (lf 3440955))) (node (node (lf 105014166282391) (lf 981886983952089146) (lf 105014166282391) (lf 105014166282391)) (node (lf 5973286983) (lf 8265060181606887161914) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 1130525566220091472) (lf 8523735087) (lf 8523735087)) (lf 3359091))) (node (node (node (lf 204817) (lf 117656670355502) (lf 204817) (lf 204817)) (node (lf 24741897609229) (lf 963882476215304236) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 981902373222563926) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 140750106083354) (lf 2056411) (lf 2056411))) (node (node (lf 3422724115) (lf 981896878013235276) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 112156897542190) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 124807187447830) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 1153030368069730352) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707979) (lf 1144052852877934716) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341879) (lf 9298167918430513791028) (lf 8523341879) (lf 8523341879)) (node (lf 9445746396616225063072) (lf 1022431476434206768) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375437)) (node (node (lf 8191075032088930599054) (lf 123155906297940) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663115) (lf 8265123232001670463546) (lf 1663115) (lf 1663115)) (node (lf 974931) (lf 6493893502061884063756) (lf 974931) (lf 974931)) (lf 3539325))) (node (node (node (lf 5033385995) (lf 98961684070407) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 117654455762988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748119) (lf 1135026961187111002) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826438225983) (lf 120958896832544) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182981044251920580612) (lf 119855827861588) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 119853613269038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321435) (lf 1022435873004388378) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 990910677626060856) (lf 3211553) (lf 3211553))) (node (node (lf 120409073901723) (lf 102265185058862) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228325409) (lf 8265060179407863906358) (lf 4228325409) (lf 4228325409)) (node (lf 893003) (lf 124807321976894) (lf 893003) (lf 893003)) (lf 3490135)) (node (node (lf 1335331) (lf 123155906330720) (lf 1335331) (lf 1335331)) (node (lf 8117504253868195217548) (lf 981896874993287244) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 1153009475066789902) (lf 2056403) (lf 2056403)) (lf 98966650789940)))) (node (node (node (node (lf 1204359) (lf 8925855788) (lf 1204359) (lf 1204359)) (node (lf 98967120789636) (lf 918833285130780716) (lf 98967120789636) (lf 98967120789636)) (node (lf 1513254010118275088) (lf 9371954907919625748556) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986798647) (lf 8191075026037589147668) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671497359) (lf 100064484442166) (lf 10671497359) (lf 10671497359)) (node (lf 12282388643) (lf 918833285130780718) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 124807187365900) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105569) (lf 1153022670682914852) (lf 2105569) (lf 2105569))) (node (node (lf 6715326495144419672198) (lf 1135026961791287386) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 8264979113515059462196) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 140754333990944) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 140752388063326) (lf 3424565) (lf 3424565))) (node (node (lf 14832607381) (lf 918834390145531958) (lf 14832607381) (lf 14832607381)) (node (lf 55531042086981) (lf 1008906378800791606) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 124809335308356) (lf 1941613) (lf 1941613)) (lf 3506533))) (node (node (node (lf 1351813) (lf 138546786959365) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 1135007169977434156) (lf 3288670245) (lf 3288670245)) (node (lf 14698602707) (lf 1144034160575987796) (lf 14698602707) (lf 14698602707)) (node (lf 2105561) (lf 1153018271696814102) (lf 2105561) (lf 2105561))) (node (node (lf 11879456911) (lf 102263507697722) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 102260219002926) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844702937114) (lf 1022418280415428628) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178765) (lf 990910676418101286) (lf 3178765) (lf 3178765))) (node (node (lf 10805780631) (lf 138546787418117) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 8265105214304626065460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890961617) (lf 1130507971215212582) (lf 123709890961617) (lf 123709890961617)) (node (lf 3350935) (lf 1153043563551637572) (lf 3350935) (lf 3350935))) (node (node (lf 122608365609119) (lf 1135009371282964538) (lf 122608365609119) (lf 122608365609119)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 17248919761) (lf 138003475005528) (lf 17248919761) (lf 17248919761)) (lf 3506547))) (node (node (node (lf 1106053) (lf 123154362794030) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 112157031759916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 65427317923927) (lf 9298167937122211463254) (lf 65427317923927) (lf 65427317923927)) (node (lf 1711436586065756268) (lf 140752253567002) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403094675) (lf 112159112347724) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 119852807913518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853197) (lf 1022435872735952918) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 990910677089189936) (lf 3326229) (lf 3326229))) (node (node (lf 10671579275) (lf 102265185058860) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705583) (lf 1135006070466199604) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 140752723509296) (lf 811043) (lf 811043)) (lf 3211601)) (node (node (lf 8191210140077751713934) (lf 139648580960340) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 42336231399437) (lf 9371927876426256826426) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 990879888347234316) (lf 679987) (lf 679987)) (lf 3441023))) (node (node (node (lf 13624254603) (lf 98964972798004) (lf 13624254603) (lf 13624254603)) (node (lf 1450128) (lf 1008926169741606956) (lf 1450128) (lf 1450128)) (node (lf 119311441649815) (lf 9372081016405773746266) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544365527102) (lf 7969849211738563002400) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12147957909) (lf 9060532308) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 123152148201518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862871) (lf 1022407286104293408) (lf 140202833862871) (lf 140202833862871)) (node (lf 3359011) (lf 972881985733853246) (lf 3359011) (lf 3359011))) (node (node (lf 10805797005) (lf 119857371365422) (lf 10805797005) (lf 10805797005)) (node (lf 175926021652512) (lf 9371864823832450269238) (lf 175926021652512) (lf 175926021652512)) (node (lf 909387) (lf 124809066807384) (lf 909387) (lf 909387)) (lf 3277145)) (node (node (lf 87650737709102135901454371) (lf 138549069316196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8707854109071898083468) (lf 1135019264605585484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 1153012773601722382) (lf 1728691) (lf 1728691)) (lf 102265185689658))))) (node (node (node (node (node (lf 155655) (lf 117658348478550) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 100059182383148) (lf 12013887651) (lf 12013887651)) (node (lf 14966988943) (lf 963882477289128012) (lf 14966988943) (lf 14966988943)) (node (lf 7852564565) (lf 120958896685070) (lf 7852564565) (lf 7852564565))) (node (node (lf 1155085) (lf 1135006071204577332) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 123152013983788) (lf 3557187603) (lf 3557187603)) (node (lf 135804653068439) (lf 1144037459110969440) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153061709118619838) (lf 1153029267484344352) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 84023517546404981246148614) (lf 139647037456468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655849) (lf 138546787434542) (lf 3825655849) (lf 3825655849)) (node (lf 14967070935) (lf 1022421579755667488) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 120959568150598) (lf 3309863) (lf 3309863))) (node (node (lf 14832328853) (lf 837768497341087796) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 1144014369366638646) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133264657432618) (lf 17181728956) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755))) (node (node (node (lf 1335443) (lf 112159112134700) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 98962757812268) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432081) (lf 1144026463994691660) (lf 14027432081) (lf 14027432081)) (node (lf 17114783959) (lf 972880883537870868) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731791) (lf 1144014369970962486) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579221) (lf 837769590141796398) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691760790363645214744) (lf 140752723214348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293443) (lf 990896382632509476) (lf 3293443) (lf 3293443))) (node (node (lf 1677910037) (lf 123152013983749) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 8043699249423435006004) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457315920) (lf 138001327095844) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473719) (lf 1153035866567475262) (lf 3473719) (lf 3473719))) (node (node (lf 990895282853200012) (lf 100066162147382) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1630279) (lf 1135007169977810998) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 124809335324742) (lf 8389500973) (lf 8389500973)) (lf 3359083))) (node (node (node (lf 581639) (lf 98964972404782) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 981886979388424236) (lf 3959791659) (lf 3959791659)) (node (lf 981902380672499858) (lf 6845923412) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056315) (lf 1153040261929697302) (lf 2056315) (lf 2056315))) (node (node (lf 11879587985) (lf 1144016568860000314) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 102261426962478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439131) (lf 1022435872601735188) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162383) (lf 120958896963632) (lf 3162383) (lf 3162383))) (node (node (lf 14563877013) (lf 138547391594598) (lf 14563877013) (lf 14563877013)) (node (lf 16980091061) (lf 8265123228703135580212) (lf 16980091061) (lf 16980091061)) (node (lf 123709622460577) (lf 140752723427366) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 999920077514719312) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076303) (lf 1008918477321011276) (lf 122606218076303) (lf 122606218076303)) (node (lf 6107521035) (lf 102261427175482) (lf 6107521035) (lf 6107521035)) (node (lf 1712305) (lf 124809469722718) (lf 1712305) (lf 1712305)) (lf 3219847))) (node (node (node (lf 1253521) (lf 139646903238702) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 123151745450028) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232641372183) (lf 1144031961552830550) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224522429) (lf 1153018272367902752) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161207443) (lf 1144026463994478597) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 981902372551442478) (lf 135802505339063) (lf 135802505339063)) (node (lf 16980353229) (lf 1022408385213284378) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 936852088934760504) (lf 3326231) (lf 3326231))) (node (node (lf 12550627467) (lf 123155906297900) (lf 12550627467) (lf 12550627467)) (node (lf 140200551833759) (lf 8043618185729653817398) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134604257418382426148) (lf 1022424879901212728) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424597)) (node (node (lf 10805829785) (lf 1135024764445753430) (lf 10805829785) (lf 10805829785)) (node (lf 114912724082885) (lf 102261427306554) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 990906276626694156) (lf 2007251) (lf 2007251)) (lf 100064618266629)))) (node (node (node (node (lf 286739) (lf 10604306532) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 119852807602220) (lf 29140078338083) (lf 29140078338083)) (node (lf 114362766901390) (lf 981896875664425036) (lf 114362766901390) (lf 114362766901390)) (node (lf 2007221) (lf 1153030365788028942) (lf 2007221) (lf 2007221))) (node (node (lf 13758472331) (lf 918834388467810358) (lf 13758472331) (lf 13758472331)) (node (lf 3959840803) (lf 6845923372) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571222) (lf 1144052852273938532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249067261) (lf 1153040262600785952) (lf 17249067261) (lf 17249067261))) (node (node (lf 100615985504407) (lf 117656804704342) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 8264961099116549947444) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967070879) (lf 1130517866417356832) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 999913479102775376) (lf 3522861) (lf 3522861))) (node (node (lf 12684894357) (lf 981883685417205812) (lf 12684894357) (lf 12684894357)) (node (lf 14161633475) (lf 9298122883533751631926) (lf 14161633475) (lf 14161633475)) (node (lf 1941675) (lf 138003474792510) (lf 1941675) (lf 1941675)) (lf 3375457))) (node (node (node (lf 1089541) (lf 117656804573228) (lf 1089541) (lf 1089541)) (node (lf 100066766635142) (lf 918834384642424876) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027432081) (lf 117654455763028) (lf 14027432081) (lf 14027432081)) (node (lf 2023641) (lf 1153029266679037972) (lf 2023641) (lf 2023641))) (node (node (lf 3288473613) (lf 918836587625283642) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 981884780365135918) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384921) (lf 1022421578547707918) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 1153018272770555942) (lf 3547567) (lf 3547567))) (node (node (lf 2214797333) (lf 1135030260326170720) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 9371864822732938641460) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345490653) (lf 124809335046180) (lf 141302345490653) (lf 141302345490653)) (node (lf 3309881) (lf 999920076306759742) (lf 3309881) (lf 3309881))) (node (node (lf 105014166282395) (lf 918836589168787514) (lf 105014166282395) (lf 105014166282395)) (node (lf 117661100425350) (lf 918836584202731578) (lf 117661100425350) (lf 117661100425350)) (node (lf 16980484301) (lf 124809335406672) (lf 16980484301) (lf 16980484301)) (lf 3539307))) (node (node (node (lf 1630343) (lf 102263641554990) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1135009369000722476) (lf 12550758539) (lf 12550758539)) (node (lf 12544308436063486623812) (lf 139646433280084) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 7969741122048971030554) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 963882479369502796) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 963882476215304238) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675162) (lf 1022405086409916438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 7969876242132420296752) (lf 3293455) (lf 3293455))) (node (node (lf 7969822190145161576596) (lf 1144052852273938437) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 9371927873127721943092) (lf 4228341807) (lf 4228341807)) (node (lf 8302034753247350751392) (lf 1022421580829409328) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162439) (lf 140752254074968) (lf 3162439) (lf 3162439))) (node (node (lf 122608365592727) (lf 1144026466142371916) (lf 122608365592727) (lf 122608365592727)) (node (lf 13758980235) (lf 8265105217603160948794) (lf 13758980235) (lf 13758980235)) (node (lf 958547) (lf 140752723886174) (lf 958547) (lf 958547)) (lf 3441021))) (node (node (node (lf 2885787659) (lf 837768495663366196) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 139646433132588) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038389123694614) (lf 9298167939321234718810) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513899808129212) (lf 855787294031331360) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 46732801122323) (lf 117656670355540) (lf 46732801122323) (lf 46732801122323)) (node (lf 100617327796375) (lf 1144031961552699438) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 1022421579353014298) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 1153025970560024632) (lf 3277083) (lf 3277083))) (node (node (lf 120407194820755) (lf 139648580960300) (lf 120407194820755) (lf 120407194820755)) (node (lf 139650796044446) (lf 9297996782744185028662) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563297027211302) (lf 138003474743352) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408215)) (node (node (lf 15100813465) (lf 119857371463770) (lf 15100813465) (lf 15100813465)) (node (lf 130306960629957) (lf 1144016568390041658) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023635) (lf 1153003977508569102) (lf 2023635) (lf 2023635)) (lf 10604306476)))) (node (node (node (node (lf 1204357) (lf 138549069406332) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 139646432821292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1712209) (lf 1008918473428697164) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 140752253468686) (lf 8523800663) (lf 8523800663))) (node (node (lf 1215980696489771014) (lf 981884783385329718) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12148170915) (lf 139646433280044) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1022407284762116108) (lf 1777753) (lf 1777753)) (node (lf 2105597) (lf 1153012775078117412) (lf 2105597) (lf 2105597))) (node (node (lf 118208171532435) (lf 1008926172358901850) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717040857240) (lf 7527109350565335220276) (lf 101717040857240) (lf 101717040857240)) (node (lf 140202699579551) (lf 1022439171941974048) (lf 140202699579551) (lf 140202699579551)) (node (lf 3457327) (lf 140751985410136) (lf 3457327) (lf 3457327))) (node (node (lf 14832607393) (lf 1135006072748081204) (lf 14832607393) (lf 14832607393)) (node (lf 55531042021443) (lf 981884781170737206) (lf 55531042021443) (lf 55531042021443)) (node (lf 2056363) (lf 1022425980218163268) (lf 2056363) (lf 2056363)) (lf 3375461))) (node (node (node (lf 565253) (lf 8926298156) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 1008906378532012076) (lf 2751782949) (lf 2751782949)) (node (lf 6107603027) (lf 119853479051348) (lf 6107603027) (lf 6107603027)) (node (lf 2007257) (lf 140752253517844) (lf 2007257) (lf 2007257))) (node (node (lf 5436219409) (lf 981886982408585274) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 1135007169977434158) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909840411) (lf 140754333843470) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 990896382766727206) (lf 3227913) (lf 3227913))) (node (node (lf 5972959257) (lf 1144037459110920199) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 98962758074420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345490641) (lf 1022418281623388198) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473723) (lf 1153040265016705092) (lf 3473723) (lf 3473723))) (node (node (lf 122606352326807) (lf 1008908581716361274) (lf 122606352326807) (lf 122606352326807)) (node (lf 5436416069) (lf 918836585276473402) (lf 5436416069) (lf 5436416069)) (node (lf 2105581) (lf 140752723771472) (lf 2105581) (lf 2105581)) (lf 3391859))) (node (node (node (lf 598033) (lf 117656804573230) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 981896874993221676) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721043) (lf 9298140915524447191126) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056379) (lf 1153029267081691162) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 1008918475643289676) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1135019264605519918) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977997) (lf 1022424877619511318) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227925) (lf 990906279042613296) (lf 3227925) (lf 3227925))) (node (node (lf 1270046982567772170) (lf 10603577388) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8523341871) (lf 9371954894725486215220) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 1022435874480783408) (lf 1859683) (lf 1859683)) (lf 3457357)) (node (node (lf 8191210140627843104918) (lf 10604019796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14698504387) (lf 981886980059775034) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 1152999579327774732) (lf 974899) (lf 974899)) (lf 3359103))) (node (node (node (lf 9597722763) (lf 963869285229969460) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 117654589980716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610110881991) (lf 1144034160576069722) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529118) (lf 999902482107449376) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83418980840614172431630340) (lf 123154362794068) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 1135026961187029038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862875) (lf 124809334964250) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 999920075904106552) (lf 3244321) (lf 3244321))) (node (node (lf 120409073868939) (lf 112160789856302) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228259873) (lf 918834386253217846) (lf 4228259873) (lf 4228259873)) (node (lf 892971) (lf 124807724630084) (lf 892971) (lf 892971)) (lf 3178841)) (node (node (lf 2617548835) (lf 123155906347104) (lf 2617548835) (lf 2617548835)) (node (lf 8707800064226900869260) (lf 1008918473160163404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 846766899428884494) (lf 2056371) (lf 2056371)) (lf 98966650806324)))) (node (node (node (node (lf 1335431) (lf 9060073516) (lf 1335431) (lf 1335431)) (node (lf 12080947332) (lf 98961684070444) (lf 12080947332) (lf 12080947332)) (node (lf 1513262256791027728) (lf 112157031956556) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986667575) (lf 1153009475469443092) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671480971) (lf 100064618659894) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 98961684070446) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 1022424876948422668) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 882808892064038948) (lf 3162371) (lf 3162371))) (node (node (lf 7895918115861830975622) (lf 1135026961925505114) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909034) (lf 837768493582991412) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018385) (lf 1022408385884373028) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 990900782423916606) (lf 3473717) (lf 3473717))) (node (node (lf 14832607373) (lf 100066162016310) (lf 14832607373) (lf 14832607373)) (node (lf 97926090784102505085681668) (lf 1008906378935009334) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389501029) (lf 1022439174357893188) (lf 8389501029) (lf 8389501029)) (lf 3539301))) (node (node (node (lf 1613957) (lf 138547391594540) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 1144014369366392876) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 123152013983828) (lf 14430134467) (lf 14430134467)) (node (lf 2105529) (lf 120958896750614) (lf 2105529) (lf 2105529))) (node (node (lf 14026940559) (lf 102263641915450) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 963872580610506798) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 124807187431444) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 999920074696146982) (lf 3195149) (lf 3195149))) (node (node (lf 12416393367) (lf 138547391594596) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 963869283015376948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961569) (lf 1022424878693253158) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375425) (lf 1153040265150922822) (lf 3375425) (lf 3375425))) (node (node (lf 87421577519247) (lf 1144016570537721914) (lf 87421577519247) (lf 87421577519247)) (node (lf 5167996995) (lf 963872580610719802) (lf 5167996995) (lf 5167996995)) (node (lf 17248919729) (lf 1022439175700070488) (lf 17248919729) (lf 17248919729)) (lf 3539315))) (node (node (node (lf 1187975) (lf 8926298158) (lf 1187975) (lf 1187975)) (node (lf 90673421184014633310388236) (lf 1135019264605519916) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232775720983) (lf 9371954913417183887446) (lf 52232775720983) (lf 52232775720983)) (node (lf 208915598884980) (lf 846766900636844064) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12013707411) (lf 1135019264605519877) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 123151745450030) (lf 105015777091763) (lf 105015777091763)) (node (lf 16980353243) (lf 124809334931478) (lf 16980353243) (lf 16980353243)) (node (lf 3162391) (lf 1153040263674527792) (lf 3162391) (lf 3162391))) (node (node (lf 12550660251) (lf 112160789856300) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672815) (lf 1144013269855158324) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 140749300523056) (lf 1859779) (lf 1859779)) (lf 3244369)) (node (node (lf 1318945) (lf 981902377114878038) (lf 1318945) (lf 1318945)) (node (lf 59928820162629) (lf 1008908577824047162) (lf 59928820162629) (lf 59928820162629)) (node (lf 111830139851395718072385586) (lf 1153018271025725452) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3473791))) (node (node (node (lf 10403045515) (lf 98965107015732) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 119853479051308) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 123152148234336) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457101795695841518534718) (lf 990896382364074016) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 810731505810817156) (lf 138547391594580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 1135030259721961518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162911) (lf 1022408385615937568) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506467) (lf 120959031279678) (lf 3506467) (lf 3506467))) (node (node (lf 12684894363) (lf 123155906297902) (lf 12684894363) (lf 12684894363)) (node (lf 175926021586976) (lf 981884780365381686) (lf 175926021586976) (lf 175926021586976)) (node (lf 909355) (lf 138003206340696) (lf 909355) (lf 909355)) (lf 3342681)) (node (node (lf 11208532131) (lf 139648580960356) (lf 11208532131) (lf 11208532131)) (node (lf 14966989003) (lf 1144026463994544204) (lf 14966989003) (lf 14966989003)) (node (lf 9224480056518695862450) (lf 990888684574605326) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112160789856261))))) (node (node (node (node (node (lf 548871) (lf 119857371734106) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 102258474074156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729743) (lf 9298122895628379537484) (lf 13624729743) (lf 13624729743)) (node (lf 7852564533) (lf 140750105985038) (lf 7852564533) (lf 7852564533))) (node (node (lf 42334217707533) (lf 1144013270325116980) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959873587) (lf 123152148201516) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 9372081019704308629600) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 990906277968871456) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777044238889312262) (lf 981902375571374166) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825639465) (lf 1144052852273938478) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 1022424878290599968) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375405) (lf 140750777450566) (lf 3375405) (lf 3375405))) (node (node (lf 14832328845) (lf 918833290633904180) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 8265105215404137693238) (lf 13624713411) (lf 13624713411)) (node (lf 1941731) (lf 17181925564) (lf 1941731) (lf 1941731)) (lf 3490139))) (node (node (node (lf 1597587) (lf 8926167084) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1135006070465789996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1843409) (lf 9372081008709192351820) (lf 1843409) (lf 1843409)) (node (lf 17114783927) (lf 140750106034196) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473615) (lf 918836583665713157) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 918834384642424878) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438467608) (lf 140754333827084) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3416479) (lf 1153029267752779812) (lf 3416479) (lf 3416479))) (node (node (lf 2214797335) (lf 123154362826848) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559979) (lf 8265060178308352278580) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457315872) (lf 1022424878559035428) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522871) (lf 990910678028714046) (lf 3522871) (lf 3522871))) (node (node (lf 990895282853150860) (lf 100066162163766) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 56630687883331) (lf 1144014369366769718) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315497005) (lf 140754334302278) (lf 7315497005) (lf 7315497005)) (lf 3391851))) (node (node (node (lf 1171591) (lf 100064484048942) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 1008908577555300396) (lf 3959808043) (lf 3959808043)) (node (lf 48933972369429) (lf 138546787418196) (lf 48933972369429) (lf 48933972369429)) (node (lf 1024123) (lf 999920073622405142) (lf 1024123) (lf 1024123))) (node (node (lf 14027071633) (lf 1144016568994218042) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 1135009369000722478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733373595) (lf 124809334915092) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 140750106263600) (lf 3211535) (lf 3211535))) (node (node (lf 12416458905) (lf 138547525812326) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198964) (lf 981883681524891700) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345441441) (lf 140754334040102) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227973) (lf 140752254009424) (lf 3227973) (lf 3227973))) (node (node (lf 122608365592731) (lf 112160790052940) (lf 122608365592731) (lf 122608365592731)) (node (lf 1679563) (lf 1135009369000935482) (lf 1679563) (lf 1679563)) (node (lf 17248690353) (lf 138003609256030) (lf 17248690353) (lf 17248690353)) (lf 3375485))) (node (node (node (lf 83572548485252) (lf 139647037456430) (lf 83572548485252) (lf 83572548485252)) (node (lf 26941189316623) (lf 6711574572) (lf 26941189316623) (lf 26941189316623)) (node (lf 65427317907479) (lf 9372081014206750490710) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445872513900345131228) (lf 846777895753285664) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013756563) (lf 1144026464464650316) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1008923970718318638) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520908) (lf 1022413882771505178) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162395) (lf 972880885953790008) (lf 3162395) (lf 3162395))) (node (node (lf 14698111115) (lf 10604019756) (lf 14698111115) (lf 14698111115)) (node (lf 105015844192414) (lf 8264979114614571089974) (lf 105015844192414) (lf 105015844192414)) (node (lf 107598678076771388835266596) (lf 1022431476971077688) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473749)) (node (node (lf 10805829777) (lf 1144031963700510806) (lf 10805829777) (lf 10805829777)) (node (lf 121510062301381) (lf 1135009369001066554) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 990910674673270796) (lf 2007219) (lf 2007219)) (lf 10603560965)))) (node (node (node (node (lf 548883) (lf 10604290150) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 123151745138732) (lf 29140078370853) (lf 29140078370853)) (node (lf 122059750981774) (lf 981896875798642764) (lf 122059750981774) (lf 122059750981774)) (node (lf 16980549813) (lf 1153035863346249742) (lf 16980549813) (lf 16980549813))) (node (node (lf 13758505101) (lf 918834388602028086) (lf 13758505101) (lf 13758505101)) (node (lf 3959840787) (lf 138546787418156) (lf 3959840787) (lf 3959840787)) (node (lf 9076770979996205891734) (lf 1144052852273938534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105599) (lf 999920074293493792) (lf 2105599) (lf 2105599))) (node (node (lf 118208171548823) (lf 1135024762163740679) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 819754094939258932) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612319) (lf 1022435873407041568) (lf 140202699612319) (lf 140202699612319)) (node (lf 3359023) (lf 140751448539216) (lf 3359023) (lf 3359023))) (node (node (lf 14832378005) (lf 1008905283181477940) (lf 14832378005) (lf 14832378005)) (node (lf 8338874188302428700867) (lf 9371909859828724056118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 1022439173955239998) (lf 1859787) (lf 1859787)) (lf 3408225))) (node (node (node (lf 106501) (lf 119855693643820) (lf 106501) (lf 106501)) (node (lf 11208507526) (lf 100061195714604) (lf 11208507526) (lf 11208507526)) (node (lf 15101206673) (lf 1135024762163740756) (lf 15101206673) (lf 15101206673)) (node (lf 2023609) (lf 1153035863748902932) (lf 2023609) (lf 2023609))) (node (node (lf 5435957261) (lf 102263507550266) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 1008906378532012078) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272217) (lf 1022424877082640398) (lf 15101272217) (lf 15101272217)) (node (lf 3383707) (lf 7010591501604692099110) (lf 3383707) (lf 3383707))) (node (node (lf 3825410069) (lf 1135030259721961479) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276715) (lf 963869282075836468) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025212065) (lf 140752723410980) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 140752253861950) (lf 3359035) (lf 3359035))) (node (node (lf 122606352326811) (lf 102265185271866) (lf 122606352326811) (lf 122606352326811)) (node (lf 4899528773) (lf 7896125300132025040954) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 138003474939984) (lf 8523735143) (lf 8523735143)) (lf 3285391))) (node (node (node (lf 204807) (lf 112159112134702) (lf 204807) (lf 204807)) (node (lf 102266058326154) (lf 1144016568389681196) (lf 102266058326154) (lf 102266058326154)) (node (lf 12544308436063486623764) (lf 1144052852273938516) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072827) (lf 1153018271965249562) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 963882479503720524) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 981896874993221678) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1022408384944848918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 990899681972748336) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 1144052852743716988) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 1008905279289163828) (lf 8523341883) (lf 8523341883)) (node (lf 9445746397716005126304) (lf 1022424879364341808) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260743) (lf 1153043564893814872) (lf 3260743) (lf 3260743))) (node (node (lf 122608365592719) (lf 117658348077140) (lf 122608365592719) (lf 122608365592719)) (node (lf 1663171) (lf 963872581684478010) (lf 1663171) (lf 1663171)) (node (lf 958515) (lf 140754334498910) (lf 958515) (lf 958515)) (lf 3473789))) (node (node (node (lf 5033271307) (lf 918833288956182580) (lf 5033271307) (lf 5033271307)) (node (lf 91276186993368266130636814) (lf 981902372551442476) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122610110882003) (lf 9371954915616207143002) (lf 122610110882003) (lf 122610110882003)) (node (lf 9335178535360133824700) (lf 936852087324147744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46732801155093) (lf 117656804573268) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 1008926169741606958) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 1022424877887946778) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 990899682509619256) (lf 3293467) (lf 3293467))) (node (node (lf 102815008776331) (lf 98966650126382) (lf 102815008776331) (lf 102815008776331)) (node (lf 139650796011678) (lf 9371783759039157452854) (lf 139650796011678) (lf 139650796011678)) (node (lf 909421) (lf 140752723574840) (lf 909421) (lf 909421)) (lf 3424599)) (node (node (lf 15100813457) (lf 1135026963469008986) (lf 15100813457) (lf 15100813457)) (node (lf 121509793800333) (lf 9372080998813587701818) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 1153006176531857422) (lf 2023603) (lf 2023603)) (lf 10604290094)))) (node (node (node (node (lf 1335429) (lf 139648581017726) (lf 1335429) (lf 1335429)) (node (lf 11074289796) (lf 819754091852234796) (lf 11074289796) (lf 11074289796)) (node (lf 53331750395921) (lf 1008918473562914892) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800631) (lf 1153043559927758862) (lf 8523800631) (lf 8523800631))) (node (node (lf 9961448974183116652550) (lf 1008906381149601846) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 1144052852273938476) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1022413881831981068) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249050849) (lf 846773497975144484) (lf 17249050849) (lf 17249050849))) (node (node (lf 118209782145171) (lf 119855693725786) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 837768492375031860) (lf 1531963) (lf 1531963)) (node (lf 17114587295) (lf 1130525562998865952) (lf 17114587295) (lf 17114587295)) (node (lf 3375413) (lf 122060556173406) (lf 3375413) (lf 3375413))) (node (node (lf 12684796045) (lf 1144013272002838580) (lf 12684796045) (lf 12684796045)) (node (lf 46734412161093) (lf 9298140897932261146678) (lf 46734412161093) (lf 46734412161093)) (node (lf 1663147) (lf 1022431477776384068) (lf 1663147) (lf 1663147)) (lf 3424613))) (node (node (node (lf 1155205) (lf 9060515884) (lf 1155205) (lf 1155205)) (node (lf 3288670247) (lf 100062269456428) (lf 3288670247) (lf 3288670247)) (node (lf 6107619411) (lf 119853613269076) (lf 6107619411) (lf 6107619411)) (node (lf 2007225) (lf 1153009475603660822) (lf 2007225) (lf 2007225))) (node (node (lf 9731956877) (lf 1008908580172857402) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 1144014369366392878) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844703002698) (lf 1022405086275698708) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 1153025969352065062) (lf 3260681) (lf 3260681))) (node (node (lf 5973155865) (lf 1144037459715145824) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 1144013269855010868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025113761) (lf 124807187578918) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506491) (lf 999920076709412932) (lf 3506491) (lf 3506491))) (node (node (lf 105014166282383) (lf 102265185402938) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973286981) (lf 918836585410691130) (lf 5973286981) (lf 5973286981)) (node (lf 1941713) (lf 140754334384208) (lf 1941713) (lf 1941713)) (lf 3424627))) (node (node (node (lf 598057) (lf 119855693643822) (lf 598057) (lf 598057)) (node (lf 59926672416781) (lf 1008918473160097836) (lf 59926672416781) (lf 59926672416781)) (node (lf 48934106587159) (lf 9371927891819419615318) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 990910675612794906) (lf 2072701) (lf 2072701))) (node (node (lf 3422773267) (lf 1008918475777507404) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 1144026463994478638) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 1022425977131155478) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 8191291214212866113584) (lf 3277077) (lf 3277077))) (node (node (lf 1270064574753816586) (lf 98966650126380) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 34638576148527) (lf 1135006070466183220) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 124809335144496) (lf 827491) (lf 827491)) (lf 3490125)) (node (node (lf 8191210140627843104910) (lf 10604036180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14698504331) (lf 981886980193992762) (lf 14698504331) (lf 14698504331)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091)) (lf 3383707))) (node (node (node (lf 10403029131) (lf 981883683873701940) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 1135024762163740716) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 1135026961187127386) (lf 135804653084887) (lf 135804653084887)) (node (lf 14093884496544902529086) (lf 140750106132512) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981059645284720644) (lf 8926298196) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361651925142) (lf 1144034160575987758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 140752723329050) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 140752253812792) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 10603888686) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825606689) (lf 918834386387435574) (lf 3825606689) (lf 3825606689)) (node (lf 909411) (lf 124808529936464) (lf 909411) (lf 909411)) (lf 3211609)) (node (node (lf 2886000675) (lf 1135030262003892320) (lf 2886000675) (lf 2886000675)) (node (lf 8707854109071898132620) (lf 112156897607756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 1153011674090078222) (lf 1859795) (lf 1859795)) (lf 100066162434102)))) (node (node (node (node (lf 1597575) (lf 98964972404780) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 963869282075574316) (lf 1368103) (lf 1368103)) (node (lf 12396644407632368042000) (lf 1135019264605716556) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2089207) (lf 846773496901402644) (lf 2089207) (lf 2089207))) (node (node (lf 711647915559436422) (lf 1135007170581987382) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550824099) (lf 98962892029998) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 1022431474018287628) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 936852087592583204) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 1144034160575987717) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104751532957909018) (lf 9371783757939645825076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018337) (lf 1022413883442593828) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 7969930293024530235454) (lf 3522869) (lf 3522869))) (node (node (lf 846764701211852940) (lf 963870386419318838) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13222035588) (lf 9298167919530025418806) (lf 13222035588) (lf 13222035588)) (node (lf 7315693645) (lf 140752723673156) (lf 7315693645) (lf 7315693645)) (lf 3424615))) (node (node (node (lf 122887) (lf 138547525812268) (lf 122887) (lf 122887)) (node (lf 3825606697) (lf 918836583665713196) (lf 3825606697) (lf 3825606697)) (node (lf 14430134419) (lf 123152148201556) (lf 14430134419) (lf 14430134419)) (node (lf 17248755897) (lf 140750106050582) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805715085) (lf 1135009369000722437) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025301) (lf 981886979388424238) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350227) (lf 1022421578950361108) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244301) (lf 846777896827027504) (lf 3244301) (lf 3244301))) (node (node (lf 14563877015) (lf 138547525812324) (lf 14563877015) (lf 14563877015)) (node (lf 12685107381) (lf 963869283149594676) (lf 12685107381) (lf 12685107381)) (node (lf 123709890896033) (lf 1022425978204897318) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408193) (lf 140752253927494) (lf 3408193) (lf 3408193))) (node (node (lf 105014032031895) (lf 112160789921868) (lf 105014032031895) (lf 105014032031895)) (node (lf 6107537483) (lf 981886979388637242) (lf 6107537483) (lf 6107537483)) (node (lf 15906513073) (lf 1130525566756962392) (lf 15906513073) (lf 15906513073)) (lf 3252619))) (node (node (node (lf 1253511) (lf 8926314542) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786292748) (lf 1144026463994478636) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 65426915254343) (lf 1135024762163855446) (lf 65426915254343) (lf 65426915254343)) (node (lf 208915598884972) (lf 7969732118148251156512) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14161191059) (lf 1135019265209892940) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 6711574574) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218701) (lf 140752723296278) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211543) (lf 999920075367235632) (lf 3211543) (lf 3211543))) (node (node (lf 14698143899) (lf 10603888684) (lf 14698143899) (lf 14698143899)) (node (lf 105015911309471) (lf 9372080995515052818484) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859747) (lf 140754334122032) (lf 1859747) (lf 1859747)) (lf 3260753)) (node (node (lf 6509830169) (lf 1008923974879150166) (lf 6509830169) (lf 6509830169)) (node (lf 44535388872717) (lf 1008908577958264890) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 140750105968652) (lf 2023669) (lf 2023669)) (lf 3506559))) (node (node (node (lf 11476787339) (lf 98964972814388) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 119853613269036) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 1135030259721994336) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304358756543) (lf 8191210140623480274976) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1237015) (lf 138546787287047) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1144037459110920238) (lf 1515577) (lf 1515577)) (node (lf 17114603743) (lf 1022413883174158368) (lf 17114603743) (lf 17114603743)) (node (lf 3227941) (lf 999903583498125374) (lf 3227941) (lf 3227941))) (node (node (lf 14832378011) (lf 10604036142) (lf 14832378011) (lf 14832378011)) (node (lf 175925618933792) (lf 1008906378532257846) (lf 175925618933792) (lf 175925618933792)) (node (lf 811083) (lf 15235514556) (lf 811083) (lf 811083)) (lf 3359067)) (node (node (lf 11476967587) (lf 138549069316198) (lf 11476967587) (lf 11476967587)) (node (lf 14027415695) (lf 8043744298613848326220) (lf 14027415695) (lf 14027415695)) (node (lf 8389566565) (lf 1153018271159943182) (lf 8389566565) (lf 8389566565)) (lf 112160789856263))))) (node (node (node (node (node (lf 155659) (lf 123155906617440) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 5637521452) (lf 1351717) (lf 1351717)) (node (lf 14966907023) (lf 9371909871923351961676) (lf 14966907023) (lf 14966907023)) (node (lf 7852433461) (lf 990896381156114446) (lf 7852433461) (lf 7852433461))) (node (node (lf 9887652990688889487364) (lf 1144013270459334708) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405347) (lf 1135030259721961516) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571270) (lf 138546787434596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1148555360443547838) (lf 1153035864554209312) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10256777044238822162438) (lf 117656670470230) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3825639449) (lf 819754093865517108) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 1022425977802244128) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440941) (lf 972891881338503248) (lf 3440941) (lf 3440941))) (node (node (lf 14832607387) (lf 98966650388532) (lf 14832607387) (lf 14832607387)) (node (lf 14161584323) (lf 963870382527004726) (lf 14161584323) (lf 14161584323)) (node (lf 2056429) (lf 1022431477373730878) (lf 2056429) (lf 2056429)) (lf 3539291))) (node (node (node (lf 1597603) (lf 9060384812) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1144013269854748716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712273) (lf 981902372551442516) (lf 1712273) (lf 1712273)) (node (lf 16577650871) (lf 990896381558767636) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957263) (lf 918836587491065914) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 100061195714606) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210304249880) (lf 1022408384407977998) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3482023) (lf 140752253648932) (lf 3482023) (lf 3482023))) (node (node (lf 3825410071) (lf 123154362843232) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 918833286875807796) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212121) (lf 1022431475628900388) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178809) (lf 8191327250706466537534) (lf 3178809) (lf 3178809))) (node (node (lf 88521357615255) (lf 1135007172259708982) (lf 88521357615255) (lf 88521357615255)) (node (lf 12027664485213765386246) (lf 1135007169977827382) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2072813) (lf 1022435876628267088) (lf 2072813) (lf 2072813)) (lf 3441003))) (node (node (node (lf 1237127) (lf 100064618266670) (lf 1237127) (lf 1237127)) (node (lf 3959775267) (lf 102261292744748) (lf 3959775267) (lf 3959775267)) (node (lf 48933972254741) (lf 139646433263700) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 140752253534230) (lf 1040507) (lf 1040507))) (node (node (lf 14027202705) (lf 112159112200268) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1144016568389681198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 140752723279892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 990896383437815856) (lf 3244303) (lf 3244303))) (node (node (lf 14563942553) (lf 139646903238758) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 981883681659109428) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 1022418282294476848) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260741) (lf 1153043564356943952) (lf 3260741) (lf 3260741))) (node (node (lf 105014031999119) (lf 112160790069324) (lf 105014031999119) (lf 105014031999119)) (node (lf 13758980291) (lf 1144016568389894202) (lf 13758980291) (lf 13758980291)) (node (lf 140753327751344) (lf 17181728988) (lf 140753327751344) (lf 140753327751344)) (lf 3391869))) (node (node (node (lf 1006739467) (lf 819754097153851444) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 6845792300) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151174) (lf 1008926170010091610) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345131196) (lf 990893083829141536) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7748434236364146507923) (lf 1144026463994478599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 117654589980718) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1022418280818081818) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 140750106329144) (lf 3195163) (lf 3195163))) (node (node (lf 14698373275) (lf 10604036140) (lf 14698373275) (lf 14698373275)) (node (lf 139650796044470) (lf 837769592960401462) (lf 139650796044470) (lf 139650796044470)) (node (lf 13208400242012121219142) (lf 1022435875017654328) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490133)) (node (node (lf 15100813471) (lf 1008926173902405722) (lf 15100813471) (lf 15100813471)) (node (lf 114912724033677) (lf 1144016568390025274) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 140752253452300) (lf 2056439) (lf 2056439)) (lf 10604290092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10604306534) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 6711263276) (lf 55528894341157) (lf 55528894341157)) (node (lf 122059750949006) (lf 9298140910026889052236) (lf 122059750949006) (lf 122059750949006)) (node (lf 2023543) (lf 1153040261392826382) (lf 2023543) (lf 2023543))) (node (node (lf 918813498284261508) (lf 100064484294710) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 139646433263660) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 124805710831654) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249067233) (lf 140752253616160) (lf 17249067233) (lf 17249067233))) (node (node (lf 118209782161559) (lf 1135024762902249558) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 819754095073476660) (lf 12416639129) (lf 12416639129)) (node (lf 17114587351) (lf 1130522264463933472) (lf 17114587351) (lf 17114587351)) (node (lf 3408175) (lf 120960776110168) (lf 3408175) (lf 3408175))) (node (node (lf 12684894349) (lf 98966650519604) (lf 12684894349) (lf 12684894349)) (node (lf 1613893) (lf 8265123229802647207990) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 140752723623998) (lf 1859755) (lf 1859755)) (lf 3490145))) (node (node (node (lf 172037) (lf 119855827861548) (lf 172037) (lf 172037)) (node (lf 100066766635142) (lf 963870381587218476) (lf 100066766635142) (lf 100066766635142)) (node (lf 1728595) (lf 1144031961552699476) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 990910675210141716) (lf 2105589) (lf 2105589))) (node (node (lf 3288604689) (lf 102263641767994) (lf 3288604689) (lf 3288604689)) (node (lf 11363716797751741415444) (lf 100062269456430) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123159866687640) (lf 1022431474152505358) (lf 123159866687640) (lf 123159866687640)) (node (lf 3178761) (lf 1153022670817132582) (lf 3178761) (lf 3178761))) (node (node (lf 5972893717) (lf 1135030260460388448) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 981883680853753908) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179345) (lf 140754334023716) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 1153043563148984382) (lf 3391803) (lf 3391803))) (node (node (lf 88521357582479) (lf 963872585442574394) (lf 88521357582479) (lf 88521357582479)) (node (lf 5436416071) (lf 8043699252721969889338) (lf 5436416071) (lf 5436416071)) (node (lf 7449927727) (lf 1022439175163199568) (lf 7449927727) (lf 7449927727)) (lf 3482023))) (node (node (node (lf 598023) (lf 8926167086) (lf 598023) (lf 598023)) (node (lf 26941055131661) (lf 112155823800364) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308434414017740820) (lf 8265123247394833252438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089211) (lf 120958896783386) (lf 2089211) (lf 2089211))) (node (node (lf 1812111379) (lf 981896877879017548) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 1008918473160097838) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 1022413882503069718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 1153029268558086192) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707987) (lf 1144052852273938439) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228309039) (lf 1008905279423381556) (lf 4228309039) (lf 4228309039)) (node (lf 9445746397715736690848) (lf 1022425978875985968) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3342663) (lf 140752388325470) (lf 3342663) (lf 3342663))) (node (node (lf 7010483411371519295630) (lf 119857371365460) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1794251) (lf 9298122885732774887482) (lf 1794251) (lf 1794251)) (node (lf 974947) (lf 5903597691702104670220) (lf 974947) (lf 974947)) (lf 3506557))) (node (node (node (lf 1812062219) (lf 98964972666932) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1008923970718318636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441748167) (lf 119853613351002) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089087) (lf 972880884343177248) (lf 2089087) (lf 2089087))) (node (node (lf 10182836929063844724740) (lf 119855693643860) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 119853479051310) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 1022431474957811738) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 8191291218610912624696) (lf 3178785) (lf 3178785))) (node (node (lf 120407194820747) (lf 100066161770542) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228325425) (lf 7896125297933001785398) (lf 4228325425) (lf 4228325425)) (node (lf 893027) (lf 140754334187576) (lf 893027) (lf 893027)) (lf 3473751)) (node (node (lf 1008894837821472912) (lf 1144034162723766362) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8707854109071898132676) (lf 963882476215369804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419)) (lf 10604306478)))) (node (node (node (node (lf 1138823) (lf 139648581034110) (lf 1138823) (lf 1138823)) (node (lf 98967120789636) (lf 837768490630152236) (lf 98967120789636) (lf 98967120789636)) (node (lf 12396644407632368042000) (lf 9298167931624653324364) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986798679) (lf 846764700808249364) (lf 7986798679) (lf 7986798679))) (node (node (lf 1215997189231337478) (lf 100064484425782) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12550856883) (lf 819754091852234798) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 1022418279878557708) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249050849) (lf 1153018272636338212) (lf 17249050849) (lf 17249050849))) (node (node (lf 118209782210711) (lf 119855827959898) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576115739) (lf 8043618184630142189620) (lf 34638576115739) (lf 34638576115739)) (node (lf 9371954918371161194654) (lf 140752723378208) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3391797) (lf 17181671612) (lf 3391797) (lf 3391797))) (node (node (lf 14832279693) (lf 837769596852715574) (lf 14832279693) (lf 14832279693)) (node (lf 55531042054213) (lf 9371927874227233570870) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126029664382959786) (lf 1022435875822960708) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3457381))) (node (node (node (lf 1220741) (lf 8926314540) (lf 1220741) (lf 1220741)) (node (lf 3825541159) (lf 100062403674156) (lf 3825541159) (lf 3825541159)) (node (lf 6107586627) (lf 1135026961187029076) (lf 6107586627) (lf 6107586627)) (node (lf 16443449529) (lf 846766899965755414) (lf 16443449529) (lf 16443449529))) (node (node (lf 10805715087) (lf 102263507681338) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 918836583665713198) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696389844703002650) (lf 1022413882368851988) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326217) (lf 1153029267886997542) (lf 3326217) (lf 3326217))) (node (node (lf 10268893333) (lf 8926314596) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 8043744285419708792884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345490593) (lf 1022421580158320678) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522875) (lf 140752253911108) (lf 3522875) (lf 3522875))) (node (node (lf 122606352326799) (lf 102265185419322) (lf 122606352326799) (lf 122606352326799)) (node (lf 5973352521) (lf 9298077849736501100602) (lf 5973352521) (lf 5973352521)) (node (lf 1941681) (lf 124809335472216) (lf 1941681) (lf 1941681)) (lf 3473779))) (node (node (node (lf 79791760605869320014184452) (lf 119855827861550) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 59926403915789) (lf 112156897542188) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232775721031) (lf 1008923970986836054) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711436586065756268) (lf 1153040262198132762) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10134659219) (lf 112159112331340) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 117653516222510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766861) (lf 1022431474689376278) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293461) (lf 1153035865627951152) (lf 3293461) (lf 3293461))) (node (node (lf 10671579283) (lf 100066161770540) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 1144013269855141940) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 140749300326448) (lf 843875) (lf 843875)) (lf 3178833)) (node (node (lf 8191210140627843072142) (lf 138549069316180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1679437) (lf 9298140900131284402234) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 6493974566855176880140) (lf 811059) (lf 811059)) (lf 3408255))) (node (node (node (lf 11476770955) (lf 1008905281637974068) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 1144031961552699436) (lf 3288719405) (lf 3288719405)) (node (lf 122610110881943) (lf 1144034160576086106) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902398014) (lf 7674701306558673305632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12147925139) (lf 8926314580) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 123152013983790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321431) (lf 140754333941786) (lf 15101321431) (lf 15101321431)) (node (lf 3326241) (lf 1153043562746331192) (lf 3326241) (lf 3326241))) (node (node (lf 10805797013) (lf 117658348077102) (lf 10805797013) (lf 10805797013)) (node (lf 175926021652528) (lf 9298077847537477845046) (lf 175926021652528) (lf 175926021652528)) (node (lf 1007727) (lf 138002669469776) (lf 1007727) (lf 1007727)) (lf 3227993)) (node (node (lf 3422871587) (lf 1144037461258649696) (lf 3422871587) (lf 3422871587)) (node (lf 8707854107422429315212) (lf 112157031825484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 990883187016384526) (lf 1859763) (lf 1859763)) (lf 102265185673274)))) (node (node (node (node (lf 1204363) (lf 102263507337260) (lf 1204363) (lf 1204363)) (node (lf 30239321546787) (lf 981883680853491756) (lf 30239321546787) (lf 30239321546787)) (node (lf 15101206733) (lf 1144026463994675276) (lf 15101206733) (lf 15101206733)) (node (lf 2023639) (lf 1153018271562596372) (lf 2023639) (lf 2023639))) (node (node (lf 1187857) (lf 1135007170716205110) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1135006070465789998) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 1022435872064864268) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 972880884611612708) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900678) (lf 1144034160575987719) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11585104751532957843482) (lf 918833285667848244) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332689952801) (lf 1022418281489170468) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 990906279982137406) (lf 3408183) (lf 3408183))) (node (node (lf 990879889287708812) (lf 981884784928833590) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 112163408068740) (lf 9371954895824997842998) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315693613) (lf 140754334285892) (lf 7315693613) (lf 7315693613)) (lf 3457383))) (node (node (node (lf 188423) (lf 139646903238700) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 102260219002924) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1135030259721961556) (lf 14698569923) (lf 14698569923)) (node (lf 1777849) (lf 990896381692985366) (lf 1777849) (lf 1777849))) (node (node (lf 11879456909) (lf 1135009369605242938) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 1008908577555300398) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350219) (lf 1022424877485293588) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 990893084902883376) (lf 3260685) (lf 3260685))) (node (node (lf 10805780629) (lf 139646903238756) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021045) (lf 9298122882434240004148) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474209) (lf 1022431475763118118) (lf 141302345474209) (lf 141302345474209)) (node (lf 3473729) (lf 990910679236673616) (lf 3473729) (lf 3473729))) (node (node (lf 122606218076311) (lf 963882481047224396) (lf 122606218076311) (lf 122606218076311)) (node (lf 5167996939) (lf 1008908577555513402) (lf 5167996939) (lf 5167996939)) (node (lf 2105553) (lf 140752723837016) (lf 2105553) (lf 2105553)) (lf 3449251))) (node (node (node (lf 1187973) (lf 138547391594542) (lf 1187973) (lf 1187973)) (node (lf 11068532857727317475340) (lf 117653516222508) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 1144031961552814166) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756268) (lf 1153011675298037792) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403111059) (lf 1135019264605519879) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 138546787287086) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 140754333909014) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 140752253747248) (lf 3227927) (lf 3227927))) (node (node (lf 12550627475) (lf 117658348077100) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 7527109351664846848054) (lf 140200551866551) (lf 140200551866551)) (node (lf 64328208785445) (lf 124807187726392) (lf 64328208785445) (lf 64328208785445)) (lf 3342673)) (node (node (lf 6509830161) (lf 117658348191830) (lf 6509830161) (lf 6509830161)) (node (lf 12249124497688531386436) (lf 9298167921729048674362) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056437) (lf 990896381021896716) (lf 2056437) (lf 2056437)) (lf 3539327))) (node (node (node (lf 13624270987) (lf 98965107032116) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 1135026961187029036) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 1144037459110953056) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310257855) (lf 1153025968949411872) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256632912558071889926) (lf 138547525812308) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825655861) (lf 138546787418158) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 1022418281220735008) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 140750240579646) (lf 3309861) (lf 3309861))) (node (node (lf 10403094669) (lf 138549069316142) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 100062269702198) (lf 1597507) (lf 1597507)) (node (lf 811051) (lf 16846127292) (lf 811051) (lf 811051)) (lf 3391835)) (node (node (lf 11476983971) (lf 1144052854421438588) (lf 11476983971) (lf 11476983971)) (node (lf 14966988999) (lf 8265105227498765598796) (lf 14966988999) (lf 14966988999)) (node (lf 8389566549) (lf 1153022669206519822) (lf 8389566549) (lf 8389566549)) (lf 112160790339660))))))
set_option maxRecDepth 524288 in
private def p29715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194c1b382311a710df6329837d068a0c3415b8d2f04663e946a2437d8c7e19e41be872f20bf34640c98dc88e5f171c6e0872f1b92066466484471b3e00ec1f283a08e5f357432786430ca62f046238c4306e61cbc80246b58d6a03c43d686d49f9f015c7e7877886fb0df40cd8dc886fb170c82d863f1b8236d41db827505fa19e43218591194a00b4056905f07420f5c1fa90670bfe0e7432d83830f8e36943e480430e7a0df40998521083b015c20e9063a0c61aca833c3d720ce064c68c5067876e04cc29084a7083a41963bb90638f7a1d6a82fcca51b6a193c2c8865307e6367c1ee8c1b1766307c1a690612009416e6da8591007600d41f98d9f194a0f7446b46fd8f7a1bf260ec93f1282019233cc67913f124f605d80648cf3416c321864f19161944638865317ca0d342f385df0cf219046438c1d0b8e18442d6893d127617cc2c8905f00ca02e42068aff06ce2a3427381cb0d4e087417b505f927a1944638864f1916164425684ab18fa13ac6e68dc9039a066c272840b07e60e0c1d54c1d8c2216b449e893b084a10842138c7d183a019427583bd095619ec62e87d71fee40ea33cc93d127619e42e3905f084e019282fd05b0c9e194c18783668cf309d42e182fd0c9e322c3298be5069a1944638863f190e16b482f8c7d0cf241867ad8376a0bf079c82ec4ff0a9d416e3278c8b0ca62f9482cc34d1b21415e0a480648f0b184c2778435096e1e143c887350fba0c7c2bd867aa0ab090c18f46579ec617fc2b88656a0a70a7c14e83caa0a3192c1ab878e8cf319242758678a09f030c0f75027a04e1a0a826c7bf0ed9412e0638064a0931d0c39b47238e46411e3d7879e8e27160c38987329fb7192c1ab8fdaa08b09dc1384679869a19e2821c7d30e5a410632386750ba60c6a81fcf970f8940f632583491fb540ee21a84e9096940e63e4878ca06f18442d68672a06b16342fa84cea0671084205503184ee0dea817c3c507dd40b63298f5306723d5414e829f1fe91b963e086e4a0573f3c02b4f538ca61654124824b1ea51cae3c4872aa05310d423446ad8d5a1c12813c5ed066540963d48582a047188c34050218c8a184c33b4ff38ca617e414e829f1fe61342352c6a50f8d3fa632483bd0b423fa280fc5fd1f4540760ad90128efb1f543be501b8c8e19e20b9c653049605cc19c4f898ca63e2280cc6450b4609dc32e837b202f1f1c3e4873c8f1f185433b477f8c8a1f4c3eb86ad0d4a1f143bf90168d531aa43c75017897212dc2b885cb0cad405624a8468a027194c14b835d0669400e2d190030ce5404632983610d0d1c367eb870ca01f026413c500d8c4e045c17d448f8e0a0972244c48f0bd61222805c5b10c8e18541ad8674a0130f441e68028a00f191c32b8fe1200b191c30885ad0ce915ae2ab856a8cc316842ff8660a0073f8432e50018d161a0a3d1c6ad0f46160a3d2c58304de1e943e4870e9fff197c7fec5830f8a1f543d14ffb8aba08b27fcc6a90f093fae3298fea9fef1f243bf4ff587aa3fce1e9802887970f2c1e380289f2719cc7c9877e9fbb3f743ec4ff18ab615740144fef8872141c26847538f5e1d4a7f6c16902da00a234ec69d0d86024a7f5c3410cd93fa63eb86a50efe1f4c35687c50cae172c25a4fe78c8e19d27f2c09108153f8e313811705e93f867eb87d29fbf17e424846a78c8e1a9a7eec7bf0f391dbe3cf87af0edd1a9e12083530d4d1c4e3d787a88d4f19ec3ed86a70e2609dc1374fdb850a0c6a339c6470ce53f663be8fd78faa1f127eac7af0e253f4e38987af0fb53f4606b80fa9f9f1eb435a4fcd807207ec10b42cb85c20c4a160c2c10bca0b2a7e5c04904553f263688fc78f861bc27e2c4390995036e06e80db0bf53f0e14883329f830464313811a9f7f0a3c17a45378a6e14d42e3447588da11d42fd4fbd806e05040324fbb83f608527dcc60b058908be024822e9f6f01240324fb58792165a117c22f004e0eaa7d9c04b00c9386670d867d1c313ec61898faf8c160b227d6c17702f60b227d5c2b706253ea60a281ee9f4f01240fd822e9f4b0124118474b8f821d2a7d1c6ad0f8a197a7d0cfa10cbe1f14356872d0f620c6c2bf85da9f4315bc2b98f9f8bb60c6c7cec7b50f7e1cc27cdc063095d3e66218849508cd3e5e3ea872c8643191c142861506423de433a4f959f0a148a7c9c6a50fad110622084d09f230ea4014472f8fa61f5c35686a50f8a1cbc32d85cd1f053dc62aa86050b3e3dc27c7c29105913e363be843307321ab43b0844a9f1712542914f89866a0cdc2f2858b0cd93e1e36f87bd0d8d3da631385fa8e8319447b446ab8d561d027c2cf590f153e0e32e857306353e0632884390a060f3c2644f7f8ca210e428183cf09a13df630085a30cb13dee3238f7a9eeb191c7ba86ad0f8a3dbc39786a50fae3dee33b86790b9215b432c4f6f863a17347b74f798fae3dde3e4872e9eeb191c39687d3063a174c33b4f7384fe0c6a7b8c20f0ac93dbe18f85730cb13db6323877d0efe1ab435287c50fae195c2b686729ed71b0c3e087569ed30f3c21c84d09ecf191c2d882410cea3d962c187d70f921e927b1c6491ec310cc25a4f5f87060e727aec2770b620d4c1bb86751eb71cec7acc7d50fa53d5e2d1865c9eab133c2fc83389ea7133c220c43f088200a27a8c6250d0d) (ReplayFast.packedGroup 6 0x904137437d80be09e2118c37d0462190c3b68035007616441f986c311b9190e118803500760df432786430b22194c2cd85fd0eee0fcc37b86c311b2229c1a690068def17f42cd855511ca1bdc480477786fa08c43b6c4210aaa194432786430ca61f242ce876d1232253445f894310760ef412185ad0b061ea43d78783084a0ef449584eb1ec223ea3b6c59d0aaa194432786430ca617f43b6877690a71ebc3cb47c991ca236446e8823119e18442d687c9084a234a3e4c4eb20051dde4568825118e240447b88ef048616b41de8ffe8edb17f42cd85550c861bde1cc87770ac11b0e6da8d9f07ba329234ec03d0d39159e2d685668d671ef435980568d771d7c0f087390ded17ce83180568463177c2f388530b8e0df411887c920b6190c2f98d190d7618fc361806502861db445ec5fd0b36155416382070ac61dde32c87578f2a1efc3e546c39ade04c46da80b100c602fc05c8ca51966019c01e80930d861f0437788bd03c11aee6da85df0bce416c68c80b10c8237041db81330a42106c3ad87570eb21ef43e087c30eee1b0c35d84a7094a114466f83ab0706367c0198399088e33246e48fbd032e02e46528cb300ce022266fcda50086117c66f813b00ca02fc05c8ca51966019c049506d82760192834d06f0949416e82f8d450c811b6e3e086daa0b312b40324d45828a416a3e4c5911a711ece3e487b30bb5214e83485e70bbe416432085c31aba214c0328145061e351468c46b58d6a015a6c8c1e120da1b7a6a2c64f0ca60d9c1b98d9090a737046ae85f10bce011c02280490096337c6598d451b4a1234132845f10a541fe83f80f121071dd4368c7c30da141a62169068a0ff0ed4253507180ae021c835ccf70d6141662e1863f20b203146b7906b1ab9416631f85c31ade357482c8065028e41ae1ba8d18a0b3011402480470bce17cc17b8d6f1aba337c6598d4505a20994423472f819a0402118c37d0ca2193c32185f30bce177c11885c70e5e1904838905920d541a6215865120d141ae83f906aa10304f408c506b8ca241aa7e3cfc70d7541fe256842d00c941662aa80470092246c4a8894505ee10942d6861110c2227c497822309d641642b4472f8e5e41c6327865320e22fb41a98ac4a0e30d34838507d86922ea283dc2d91a5f1f64390c7bf0e411cbe1be907b0e5e34ba83dc2311f6f109c2e34d2f8c7e1554328864f0c8617c42f3865300ca3ecc7db8047123625444608945091a16b4308890f1a5e13bc21a830d0cf6220c3ec827f20f318143dac7bf0f6a176a38bc7c90e2d1cbe187872ea0ef1ef43bb50758dde41ce3e086c2a0df1ddc836c7bd0de51cbe327865320d908c61be872f046141b61b38d9096d70d341a88b6a8ed318442d6848d0ed2122a82ccfdd0cf51da627383a30cf63f742b342318bce177c32087690ca61db41868fa51a5e41645f48ac516d60d4c11850598c9e194c1b390589a5f193c3298367128a218444f83531a5d348e82387328edb194c1a28d848ed3193c3298a950eda0c343b4476d8c9e194c5f68b05069632344a8823117511da61a2821b16ba083c691472f8b861cbc32789510eda3214837849304ea0df4836806509561da23b7c61708ce1dbc2b347698c9e323463286170ca2145c63c8c4d0866139c4a8865317da16446e484e520e6102c1d183ab0706119c1f9876901061f5454a87050486167c12e50738c9e194c5f681cd1b2241c61a58b04a0db1cbc327876d12a2194c5f6863f0b8619442f985e70b22018c05f84af160a37241a584e51b220fcc836839d004e08b2837c64f0ca231e42c88dcd09d23194204840d095602e47d9476d8c9e1cbc4a885c30b2212b483780648e5f170c32885910e5e12b4254876d1b9a149c6e44cf78f861aea3b6c4e719ee13bc487876c99ef139c48d876d80ca02e4206472f8b8619442c886530e5e31ac5eb891b20e2139c2768c53081a12ac05c80648e5f18fc2e1837d0aaa193c32185f30bce1644329872f17be32042d686110eda12ac09e8c59187e13bc21a8603069a19ec3ed87d90f5e1efc3cf87b50ad2176c10e828505ee2e723b6c92f00ca02e43b684e708191db65ef834d15f62a1c30885ad09261a9c33d821d04461f645ce87bf05ee0bcc3b680fd20da40a462c48bd99ee3612397c65309d616442e18d3920e222f482f8db51a323724058872f1b0941c682c85c31b9a41c4328864f0b2208b40139073095601941ce80bf07e641a2839c5170756073420550718c7e194432785f30bce194c1a68d9120da145c0e582f706cd41b625584af06ce0dac833c11705ed417e0a3905b8186019269cc0450096102a697c2231a71248e062806486fb361482f85df0bce0df43208d6f20ce41b42e38db520b602c467b90710952248c6975071a0b61644257907100ca3ecc022840aa0e31644837c0b91b92149c2064cf79b6a02c46b781310bbe179c32085190a3e37246e6865109ca12bc1eb819b0332061c2288477194a332467b8cdf005a01a4067803f0112040435d87c30db941b62e183751ab931462758c50a0cf177c2f3837d0c82194403084ad02863324017906720d71084834c4e51b91419e6da80b11a5f3724397cdb50ca21644272818707ae066c67b8ca507e601a41ce808907061aec6d287c3075e1d6420c4679871e112a118c2230c9e)) (q (ReplayFast.packedGroup 6 0x27d427589ec9ec319243238c789def012c2444eb78aaa155c6434e939dee0dd47484e5f8c22184c6304dc1861e01926d2c30f021e0bda6cfc61f0916178c3204d238b6216b45814cdfa0b21542495c3d101360202480c13d0276190244bc3c50819085e00d821690cf011c02482fa90a310842e347d38c420c3c08582f48e6f1cdc3a189008f8f191466f479f8aae16bc30c879e8f2f0d643cb47a1a0721f1a3cfc2230ad11e5e2d8872d8c8a3692356c6ad0e591c962f184710c811c4e3ea87d320091c262aa87930ac51b0e2fe859b0cb3191432c465f8c3a1a0a2afc71b0aa71ebc384453786a23e72115cea11c4a0a9c77340598abe08c411580590a6e17a42a9865f0d06348c42a8d8e8cbf17a41b383650a2a1a022a9c8cf1b821c4a29bc0590abe08c429b90631fad14de2af860100b208ac2f482310a6e216c42e859b1b3e218c34183630fd914de115805905420d1402f8037007635cc65d86c304f2352431f82771af2111c4124059845617a42af82310a6e154c02c90871085016602c8ffb10ce197c6a18223067a21f232fcd350f3e088c43e4553919e3a4c43c884310fa22142cd85fd1ec114de115855f046214dc72f8eb70bd2018415083130e4a1a0c1b080591ff6154c32f8897125624da32fc59b0c02191432f87cd0f5e1e5c2b1820f0fcd1b0e01b80390ceb32ec69082a71abd14de2af8601045617a42c785f704623a4c29b8675068e0d4c19d885b10ba166c42846758c02363c1ae88090f42203229bc93f10c6017c01c8279107e083c13b8d1c8457157c118853720fe1b0c3378059002a21546e088cf04560d9c75a90890b62191448c8615044619d449b87d30b36407a6e0c8550c8a21e4421886b0b3617f42d88dc0a10f0cf43cf46c3a0fe421c361835106a62112361c059002a08ac361908990b6421442e46c38c8a00dc01c86c310fa226430582910c2a0b1c17e8f5d106d1e7e01b80390c163e3a361d0050fb61ebc3cf86110b62246411186c31d620cf443c4919912e17f448c5087919e21f483f88cf10860d4c43c90858bfa1e8283fd08520fe3f5e7eb8d229f43186c7d04d239142218c49f8947118615542d786190446091481e8d230ad14216843861d0d0600dc01c908506c21fc2433c037007242144335087806e00e444290858c1623ea83fc621119e1c4e442868306c61fc229bc55f0e26397c29b506f884a103a835cf5b06f1418e337806105420c4c1b3860110aa246417f8eea9cbf018415083131cbd410e37281529cbf016400a822b0c02397c42d884510ba166c7ffc351200d397e300864506a6246430a82ff1eba3abc11188369233225c44c87a18b36401a29bc71300c2017c11889190e4a187429b47259142218c49f8947069e09f417f85550b5e186411182d70e4a15a43a187a09233016400a87130456018415083130462397c7eb88a106ce218c4a3834f12313f5e30e86810d063e8e28a83649ee7091481e465b8c8a196a756c2451ee5397e02f823104f2397c30e86810d063ab42e34eb790b6211447b88189d5b3adc1928eac9d6f00dc01a819d06623ab61fd85969cbf3adc49f47138e26397c2af86011d5a3f5c42d4f9d8b46401a756c59b1f3a083c01c8ea103263a9a389c2310c42397c7568713127d3ab6030805f0a6f1a0434181b904f214dc0f747138542157c01c82310aaa166c75683450e253ab6310805f00723a4c43182791d59397e310855f0c0208c472f885b1f4624fc7ebc3531066168c80389369f471a0c1b188089cbf18842af82a10462397c1a2859b0aaa00e4389c713041e3a82389c01500220934322881f103220dc122827f069616bc2cb831b07721c4a72fc05f04f2166c3008e931d6e3e741078e5e9f3f10942e34e5f8072397c74b827706e6401c42e4f9d8c02206441b8f6186a6401a75bc05f04f200e44318ead907e09dc1078e969d270d7c3414dc9886a13bc25b4dc1848a369632c8fd72085367e803885586a60d344244851852e016400a822d0c8a18442d690070cb20d4c3e287ed0faa40340b887d310a221546b7c4ef0ce5337e7d1872c99931f443558376994b111c83f446f88de17ea47bc20f11ed1dde10787769257088c17f8d32919f182c467491984460bfc75649018fbe4012391c7230f5123ee148833d059123de2cf85550c0a09f417f856311df0aa446ec7970f5e1c6a3cec2432079157e2af8059002a08b442f894300721e74440860b119e22741118e928f3b24ec42f855f10761dde30285550b3e09dc120856304b21c463ca87bf0e0d157e4a1885f0b5e24ec2aa82310eee157c44e8619044615a43ce87bf0e2220ec321c2770c851ea613e82ff05ad1db613b883a8abf1ea42af876c90233f54399455f9276157c42f8059002a08b44a185dd0bca182c31a88fb11020e6446e8811113a088c17f8eae90232204118885f0eee016400a822d128600ec49d8555006a0bcc21083f307922464219881106ba23bc12288be91df0d741b188bf129a192c13f86111f3d23667ce85da8f531ea402c8015045a217c4a1803b1d6e088c44e876d919e1db2469c4f70a9d233e01b8039051e233a3bbc3530eee18744a648cf861a0b1a463c20f1a411f2683580568f53182c3b6c8810eda24ea3bbc34706a61a0c4a6476d841e20ea37bc5130d011b0e2aa85688c87) (ReplayFast.packedGroup 6 0xd41f951658c2a447a8b1cfe10cb94586218844ca2bf04e408f515d81de456e36886dca2b316c433d515784fa44428aac5ff215944a62ce9128a2a71afc36a515184fe0c728a7c6030f690f861de83e0a29b40ac3bc84a2a2631884898514b8b4219728a4c0df0235451e2e8857909690b6617f827d05b145161869138a2871f743e78f7aa283172432c513f852e17ea898c60b226144f610786050ac544ee2d8901aa2730a3c7dc51378bfe196a881c60d0ccd1ee688187b90ccd44d63048640a2670a641165131861a1902897c28f061a0b0a896c20f055144ae21984b6a2530e642b2512786da443a892c33d1f85443e19e910ea2470a448478fc2a24340242cb511f8cb23f8433b511da11e0ce288dc57d0969446630e8684a22f04dc08c5115844609ba889cfdd0f3d44462ab86190f69443e1488334a21b092c19b510b8c02196a884c2231d6940562189014a20f0a1418e5105827a047a38ec71d0bb51ee62c587b8a207177434151018aea19ca87fc27706ed43f614882c4a1f704e408c50f987e20ea41ce50f78bfe42547ec88bca1eb15c432c50f382ce40b2878c43108953e167c28524a1df0f2426c84cea1db0a442fd50eb8bfe125432d87a10a4917ce2f98418a1d33fe43ee8676a1cf1a9432c50e589c619b2868c43321a1438e0a28064a1c317fc309849521ae149286fc6011ed943761c3839e9edb3db425a85710af2436e32c8fe10ce5436630387b4a1a317fc32b8f6d096a1f5c86850d78f1a1e2c3528f5921ab19642b68672a1a73d6425a90d18af219ca867cff9096d43367f08658a1971d9c3e750c9a07e0c72852c4dd2149431e2708664a18b3fdc25a50c387361ce402b50c180fe102a85fc7b30fad42f67fc87a6a1770e647c150b980f6027285bc33f06c942d63049024a1670cf419c4e939d263b827abc59d1ead3e0e7c188bca163107c26e854ca15f1f5c7fb88bca15b168c32c46579fee1a9432b50ab873212542188603089542a608186db0d41429e2708668a14b16ac33250a38b121992850c41f078a102284fc3bd0f2942762b0909b889642663b38798a12f136c33250958b42196226bc5ab09ae199282ac5a120063f6432c503b8b56199a813c4e30b5619aa812c5ab09c61992801c43520030ef425a4fbb89fa1a027c1c44b1edf1d8c3c04f5d8b42401a7abc3990ac13d5630e86809d5b41342334dc987060eaa6d2cff9096922f61de8f628e13181438447698c8e1da23eac64511791f0e32290028f8319147c1407f808a01fa3b7c5570edd1e1632587848caf191432b44418ca211023dfc0391f751ef63228f6e8f77191c7ae47b98c9e409a353c5b10d4d1ede3298f5486430d5c19045698aae15a23d8c61f1b491c962f587248f5f192c756472f807e1cba2b3c5570acd1bde32786f68f5b191c6e447ab8c9641523cac64920751e463228f56859704ec165478f8c9e40023aec6470f1d0c7e325831e8ac315542b040ef805e03ba108c0310421084e0188212873700cc1cd4087805a021a044c02d0111040e01f8102820300fc0804107807e041a082c03f020903fe01f80fe81e700bc0794095807a0252049c03d0125025e01e8096844f01041134229808208a2112c041044903d601780f481e300bc07843a780860e9a33bc6470ced1be63ea86f88d631f54358400f8f5a003a3a3c7ad0e8d1afe3d686be8d931eb4364474d8f5a1d723a2c7ad0e991a7e3de869e8e871ef43a247018f7a1c0236fc7bd0dbd1b4e3de86d28e3b1d0c38e470b8e861c2a3b8c7910ee11d9e3c887668eab1e443aa47898f5e409238cc7bf0e311d8e3df87628e931efc3ca47398e721d223bdc7390ef51d7e39c875e8e9f1ce43a747038f121c0a37fc7890dfd1b9e3e186e68d371f0434d45db8f76176a3d3c7b90bb51bee3db85da8df31ec42ed45838f56160a35bc7a70b0507e637d81f88d631be40fc40578d6e015a357c6b100ad1a863578056801f1a8400746a38d46003a34fc69f001d0c6e325831a863b192c18e465d8c8a197233dc6470cf512e632484b8896b192425a44b78c9212da25dc6490975158e2aa85628acb15542b25081808e420232fc64f0cbd225e210889690a316a442842318c9a08c2811c64f20453f060238fc09fa300dc7e84fef8ca23fba7e2c6511f893f0e3298fc2845b012411643ab80960eaa342c64f0d091a0e32786828d03193c34046878c9e1a1a7a8c64f1ea1085601c8214899b194426644cb8ca2132a19dc6530675134632884d08993194426444cf8ca2133a334c64d0cd108162ae8204871b156c1c6411b808e046a08ec0470239047e023811e813b011404e408f806a023a07dc03701f504660238118843700e410d4219807208621cfc03b073d0e7601d839c874300ec1d043338ca60cca19ac65306690cde32983368673194c19c4f7d8c8a3df2336c64d0cd919ae326866a8ccf193433346658c9a19927b0c6451ec1085e01c8216a06b194481a4ffb80923fea7afc03b1ebd1a6e34d800e80ff027403e807f0b2d424e1d5855b071217ea848c5fb01ce422a847c58f049609242fd843d887610f4014508d9cea3c342908f12a117163c8454ca5825e00cc652508b8b1a02047f8508985e6072c17b507f9cea418e77383751d8915a62d68568a073167c1078258a03f0a5c1ae900c9faf))) (q (q (ReplayFast.packedGroup 6 0x188c2878686a5070ebc1d34d91824a3644080524f828e02dc0f751a582464694927528185ca0c4a93fc589082149f60d39148a4eb019c05080928cbf473c08d42e38d1a197a16dc2e305b617ea40ac817102a019215ec60b052211d2009c01300320192008c011002e01920dfc1bf24e90ac607d82b1057a17ea03cc12b234d01de03b80790b2d49d623b9274a4f704f423b84ae85db0bb47e546b5805e1ad293cc02f025e0edc35a5277838242e293ac13d22910ff61fe8596a4e70d2c3d75271869a090c820526f8a1e408a830c61506a20bfc8308fe6880b10142cb526d837e4522935c45f020149a606782a701dd499e09280d31b2203fa841c0f121061282932c47d01c6046a109c23303e6084a37fc1230dfd3f260f08fc901e102560378094a4c735241ba8d5e993b32742908c9ea4c3117c8c5c0a3231533be678852119dd497e186922aa4b7011c0249196a4b3496492d525d973e0d245f0525b93760d244d45259869a0d444cb5257869a0d445b25255814632ba929ccb5025e3432928c123249f033407f4cc3826604ac661524d8daa03c2039c0b500e60272925c0a900d2021a924cd750a4235e2923c0a901623272922c6d101e9490e3638092a4830aec9154dbb808200f46534d139b763434689851b1a1136ee6dd8da70a3a36ba6ddc5210a3e36ea91fccc30a42330291ec0cf194948ee0548069010e3f1e7e381e0a47335946b183dd192d48de092810099ab010c01f8cd4a46b17a42fa848d07fe122a919c099081948c6688922f9b5614846db522d87323672915c55d043142762ce8399213948a66ce84471b7d489e68284471a1948962749223886a12da90ec55b07393f3e2ad847307551c8e30c834f0f3e088c3914f519b7e36cc2908d1682df34446b483751aa905ae0b7816b1fe132ce68b8d6d06ea35625e4c68b0d0105860b281610051248e28a8f5090e313bc2758bca85df2f242768bd0800700fc0018dea85d73f3c250404f827a11e408e400385d6182c17580030c66383a001cfd11bd201046fc800305ca37fc1778447009e3822177c0411bf221c41538fcd1be9013e0218f5f1c15000e0218e0b00063d7c7044003996637a40218e0b05de11e4707848105d601046fc8447000621c47e68df5054e18d46ff404d8272248a001c4471c2a11440028003009a013c150860d01e61b5436c87470ef60e6c25083d70a3214747098df109ca05f43a04cb385d6182c7e842ef808237e4021822f1c150bae0208df90086382c659921d027a11e4175811d004b00941d542eb808e0bbc1759092a43b010c7058cb31962488c90e847f090a17ea911c0411bf20bac100c2011f954886378921f8da203ba90ec0411bf2010c705822f05de0b943204fd1826e3f4290dc29d04920cca90cc0bf018e0fca816c16709b240b290bc0b721714856023804503b148460b88ff32421484e907833889a70f2426984cca42305c4907833a9fe717e47f9520f8b2a09241258440a41b0e648f6520b867207141b651038b4e0cfc88152098c2610d47b6471d841e1c72903c1390235131e2fc84bd098e3d4c19d52059fb212ea901c27d0c361be27f9c4d107aa3fca6b7c6131add4806263902ca27f188489f51ff871e158289fc653227d47f682487df1fcd47ee0b89190a3f31a2c33351f786a23f9a8fac28f0c4e0bd28f9cfe70af60c6a37dc7890df51c768c7827d0e3947c686e839f0706121a8f7c8530f0547b62b083df23d71d543cc44f389e61a028f4c34d048646528f3cff90f9e19728f2c64f0c4a478e14785faa3c3090c18d51df883e40ba8eec14723b703140f751d99eb23f9a8ebc29501ee0b128eac621061a3efa891c167087243ba174c65322450386070813d0236420423882e922dd474e02c806481c30384071916f8c6618ac2fd41098046007c084916ea3a304748e7c0e301c217ea8e6c3a707f31d3c36643f187f216241f85173816245ca8e5c29d04920ce28ddc3ad070203c48dd839aa393162c2ca83f4a38f16d42cb51c5857603ea8e1c44707020e6a8e0c35306960d3c5b651bf8a423d3239cc39b0e721b028dec0ff001608928ddc7390db146e6037869ca36f180432c51b5851e46327efc627022e3f7c80651b38c1a19b217cc23b006200fc093902a85e30be42f682f0a36311cc2575185816a46128d7c0cd01e146b629c84aea3570b9c16e85faa3530f941cf51a7819e03c28d2c6dd23471b4407846ff819a03c436786db0e5d1b5e37f86d6a337019c8cd51a199ee1b128adc0ef22b604028cfc0670129466e049919b0d894676069815502021b7c374519b99ee0222820cf591f2e41028ccc73d0e763ddc7ac9040a32f17dc2f482f68baf173c2eb91959fce464e7bc831aa3230f3c28584d09f2310f48b7848702263e428c7c27d05fe0aa28c6c62105e5462e092917901a6462636386df0201461e01d8064a30b01cc0474f118872122a571c4eb15c53c1e21a8431186d39be7888f070a3e39ba8c1c4ed09de319a8c0c56d1fcd45fe3ab8560a2fb174c18d4d819b02146c6bb517b81a603fa8bcc06f01253b2e1db83b31d9545de05f8278a2eb0b8408f51738d7610628b8c06301393b4e7308ed90a423b4a8b7c43d09153f7630890051fba159a8b6c24504e145ae3008b4498a3317c6288c56a2d302e413c51678076) (ReplayFast.packedGroup 6 0x139c45e878310a63d5a9dacff911794ece7198f4b088e3cda9d8d27315f94ebe1a8835315594eb63da8ff72235175e32385d6a7574b4c97653a9868240729d3c4ef21a143a627790e90f5947ce2d88fe68bb716c48ec87c48baf175c2ed87b520921f648f945d78afe175a9cfd39f17c20d4c55f53a585fa1eea96cd2d90f5d4e8e7898f01088e38929d0c5a321994a9e0ad92a6a73f0d341a58afca73b028c933539ba55e21429ccc167221d4e5e28486808d0b144c3425395867a40b29c9c1671ea54e46312868286c718941b18682a023188c2899010a71f0d2c4bd538d8a1a4b560ae92d48a1f145428789dc96e32dc41cc8b98a71710849c4c3c507e53c961cc8bda9db33c941b98ed8a68303340919340a70f051c0f75385851e03e418582c4a707104c20753818e6240f29bfc36126e542ee21990baa6fb016c01453338b4642b413b824126661f32833c62720cd43fe1a790fea6f717c42fa92bca6f317a414b835d260605b443381691fe14dde313908ea6eb09dc57a537382b6443a9b8ca5d04ee2b527d0c64506920a147d0536f8b1a17ea984c35d26114cc60b893308a97107c2a5536d8c3e182c148908f21653fd61498ff4a6d7135427852bfa57e17ea9b4c60b051e0c348ea82c701f24bf29b3c5ff0c8a4d96218932ca6c70d2c4c053618d361ae29afc4f509aa05749a94f118c3e3c429aec4590f693afe7308ebea6b70edc8b9535996f24d5e1a78ad4a6ab2e5c1a78af4a1670a448595353879e13329a8c17126051d3e1da874ea1f305e487c534f808200f4139534da07e42b29a5c2ff05554d2636e86e702a539867308ec6a68f07ec17b52eb867a4baa9a2c09320eb41d40f04fc780d202a47e3534386de0dd473d5341a2ba03fa99fc0cf01dd4886067812b24414cb62ab932c8d471c0c35144f1879e13c42665099a132159299ec64b050a1e7430d88d8a25f182c8974e6186e2398299dc34b048a0c7a085c10b02950fc62cf88530aa6158412e838f01060fc28f5d19b04b915862cf856087c347ac1f047a788961d9c3d35339887217ea99bc29b00514cd625d8581063d4ace2d592b2a667154c12e44d389ea0574269533189ea4b52997d185033d4cb630b87b4a6571ccc7cb8fd50e7609bc1bb8749843a0bf417946b78e921ada045c08d01160272994c73d06ed4c9e1e283f49f6b16a47da532580c609e2991c0bf011d4a7606f929ca643483c7f98338a63f132c26685f90b2a0ce298ec5570c32088c38f531b88660ef425d53198df21e4a8efcf5f23bd4c5e3c188bc870b0e141cf531586da0cd238bc7170e794c4e0a180faa183163c2ca90c0a62310cc25d530f808e01140eb530d8716110a985c15b26054c260b884f5260f483c7f9833aa60b2ea41a78b04a6070a5c1ae833aa18b35bc21a84ef218a1f5a980c13b02354bfe04c840ea42705c490952fd81ae046a97dc6151eb23e5c7f3857b20794be62cd85fd0ac53fd62fc82951fea134297bc3d500514bd621f83d309914bce8e58214a5e309dc1209038a5df0914361903f20794bb632c87c51f2e0d3430a903d0af6433296bc7c50af64b5a975c4d521e54ba681c92e78e161f42866d0cd1fcd4b968db903f0f5d4b8e13f91e09f2314447c8511d8ca644723b4c5570ed13d963238f64894704bc25142b182820ac27e4c12b1f91423e329908ea127012c84951fd8c2a47f2878c5ff21e10af632982bc9b23034c6c84871824a0782177c87105dd04260308108a40312f490045d78aea175a7c1c4331f0542ee30190baa5b70a1496d404d808e0132934c12d24d14b860539178a5bf029c049526b825249aa96ec1252475470e09580f0a33702848cd45598762470a0fcc55903f11ac62ac86b0a5a304f496852b386864aca93dc52f24f547160a091c4a36b0c348da519f8142467a8bac13b22e915a630885688e5f048c39745678c22159a37bc6230ded429634a90a4800700f4001492386c6248a118c587046147f61ab91fd1fb54b6e121835706353d962ab8f6520094afe14a92bea0a70f2c829815f0671420e0979082a5b341243e8865aa56f187495b41e383ca078c03252d79f2e0c6a96ac3c909b2133261dca630b3e30ea969c56d0ae64652010c39f0042023a968c47b02391c7e3d9871f05ad4b3e01f81290d654b362888488a59704d4359474380661d0c359800507354b2605c90b89ed70284033851f01263dac20b52c78b2a1042962ccf725354b0e01d80c107ce019400e839ea583187c24852bf852600a295ec3c50b52165a95dc5a1077a0f7a95cc6230d054ade3468680a1db194c87652b585260a5480452b389c646ca958c16302be3fc2957c5a9112e4ab605c807ea14b182485252ab8bc617ac32047258912187c3928486a51745e4069928aa55341cc36d8093000e03fa953c35d221d4a963ef901aa54716a42e1918707dd0c861228320a543055437286cea34b03348d251af824646ba94fc48102354a7609d82e102311b06360875f082d4a6e03380a101114a661c09282a52f07cc112529580660ecc81552938a420782948c3d7250d3f1e7e380888e9f40ac3bc84a480af1d3c02b528fa0561bd637a81e0a51b1af404483d7073d4a2e7c380fea347008c11644a38946468c3ba5221a44207821c1c383073d4a2605683dd01114a1e0348088a50b)) (q (ReplayFast.packedGroup 6 0x2c6e82186ce936f0d347f38fe1226d134e5f290bb176d132e30490c6879322f48f7912883b326dc5e184d307922f740ec90a5176907661e48bdd09a607645e683d70d2a132c5ea8b1b17c60e645f48beb09de0e8479c4be9a85a134a58dc3c909fe2f72265c3c917ba132c26943c983b22f341e48be90a2a142c58d8bea97d3134c1e481d9179a50b45f58be916372c6c5ea4be989a62da62d386930c12425a58dc3bd284e4312561c68909af14547aa43c987923d643be84d3176a07645e686090d26135c5ea87950af235bc2808bea87930f245da4a4987820f0ca1043c983b22f345e1849508621e2c3b084d30b562924225838f09c60f245ea84e90a46104c81743c989a6138c2d581d9179a4e341e48beb07de13b4a014a4989a6181c9598b1a89a72fa426987c51491134e5f484d317ba14045f581d9179a184c2768f59284e19ca491c15d2321140628a92b689a71a642698beb0a023d5245dc4631e79144e28092b689a707645e686131786134c9d38bd489a72f0c2698bb50cc21f147ac81d9179a184ca1941d983b24d245ea44dd89d643420f4c27d0c0e1eca0eccbc303b21444a15892303d242bc5ee8b690cde0d44275900d17d20d9c2718f2a83d307645b485111586144c5f581e917d2402ca1787d683d3225c04c841f078a22ec26e8f850d2e07a49514923976a2f0c4918bdd0a22079c45c492383b22da4288942b124642be95b8bea9247185414dc4eb1f250766a15892317d607641a3829b17ba42c45da8bc326922f5427590af20354d260ae8f7ea163248c5f581d905362f741a38117059a1444a15845121623e045ea84eb20361f5c7fb8bc3086644ac72284b501a60f0c9a48106a1632f0ca1b892317d6076414d8bdd068e50ac80684d917a940362758fdfa036195c3eb4f858d2a42c214dc29b0a2222e621286990952153a14dc1d9068e248c5f581170c4e1444a1581ab036a3dfc5ea829b091622e40f38bdc917310bc275901b0fae3fdc851889717690a6e0ec81ab1efe2f540ed834712462faca15849303ce2f742758f852035076608b8511117222eca148fdf201a0ea414d82990052026c0ac81d8a85308b414c9428a86f138c5f454298c4e045c17a88bb11721444a1481d701323702a14c627022e0bd40a29428a86b051c03251f78c2a47daa19d3c3158550c6352865ca85f1a9452445138c46144c34c8680a85b1a247aa4a498f222922a15cac30b622fac28992b6a853079403254278b622b0a8dec6df0e0246f2a12c11f0232187c8e754238c121992741cedb1c3e111c7674e1b9d063a2c2238e1a9dd70dcc77540f38daa03ca1f0cf5707320f82a07c493088e503a9c9c3c508420fba85ec649213e10d485e466d8cda136c9c95421801e1bac0a9541fa5f21d5c361534da69a1e729c5c3bd0f114de621a8fa08a1f13f42874fb58ca23ed2904c4eb2411042602e8108a253180c894456b8c2215aa342c6230d0944f62d4938aa237163c9bc4f578c063d5a3dbc59f227919b626d834102ce0ce42f2866d0f6d23be7d98065008a103a27ac59f227a083c47742d7850a0b5c7b944cb89c2057427a84ca8adf10cc88d86590ade15c43da87811ec550762149326a2db466c8b652a38b524a8c2e3541b88421022a0cc34309c21832a0bcff70f295056219843118a9504e356831a8cdb162433644f98d2213e2a08c39d07e5503e1ef84130a9d152e27b854aa2b7048c8ad540d82ba074227cc4f92045456e066915aa817091418d50c9a192196a335c4e10cd5502626d8fc4a80f026406451ffa3fe0fbaa02c10d0295500e20985228c1b18343345051850a192c275843320a1500621284ff0a994ffe857867aa7fb461499183d108194fee7c38094a14713ac80044cd87ba3f1a265c4cb099a178c85153ab850a0d5c9d547a78aaa0e643d343218b620c829fcc1570226074a9fbc13702394fd696990cca7e710cc8c053f1848a1f1a9f7c2450b361f1a60acc7b073230529f6c01927d91f1e3e3831aa30346042b7857521994fb602e80faa1cb16ac87253eb87520e329f4c047008a073a02bc05725054f9e12191fc85af088c398872105ad446e3e587c50f6a1df488d53e582ba4c7a828d051275a1f642ba87b4a7c7090c8aa903f0635133e1a084ce8f730d043dc53e1a6323d5a8c0c6450f661ed43eb87cb2301094612882570f114eb632486730fb24eb43eb53df8f7e0bda9eec71120710ab6107913d11ba0ab29edcf5f07dd4f6627381d4a32b0d642d88245232946ce1a191b2a7af1ed49eac78109693dbe2268f6f09694f4e32385570b5a1bea9e8cf970f254f3e30683430ccd4f36956840aa22b44548aa4ead9d5a1f6297bcf8102fa3dfa97ac5f9266e0f4c2685181a3021962264d2f525ee13220b2c16507aa13422b5c5ad0ad51e5e12185a30f2d4c4627789dca1eb3fdc35290f526214cde14c93369f8b05747e253cb869a3dd298fc3cf0a1613327e2c5071f89445681f87aaa0d713240c384d09f13090413b91148cfb41ac80244cf82ce136c7c4931f0cfa19a42f185e502ce136c19c8595099d4f260b38f7e859300e401b82c8a78f405c87f53c59f2e4b8a97ec13725f94f0e1a991f2a78316b47b253bfa15e19da9dec5b121994eee2d88f928f4b155c2d782230f493e4e7c988bca77309dc57e53b79792) (ReplayFast.packedGroup 6 0x161467385c31a7133e608a85851082339a5f4c34507eb18ec6c1417b822a163c2fb817b19f2017c02d911b24be40d4958833906760b841fa94850c7604521fac05b00be17a42c685f50bee17bc2c285e10172031c848819907ea18ec0ed863f0aa248bc4fd8c85183231042cf8be899f340d408a830f19f2218c432806499f304541878c1d022a0c342c28777110e339e187863b23a505ee81a858f0bee05ec19c8d0102be058c64b81150bee178467c925f1f59325e2ae855b00be4df20bdd035022a163c2fb833d19ce05ec19d930305c233e402f805b192d33e60a285850c76474c60e88870eee2192673c1150c76345a64bc5e90bea17dc2f785850bc2062c84880b71f5209e431d8f9e82c33394673837519c104560b0811524c6325c0cd816e992f51fc2fb85e102c20454a4982c724c60d1481a8c9719f233f468e8cb706e20a9c681835d132940d641f911b12d533e61ba944719f1045681a947f24b617dc2f08115068a50fc163818101ee06548b4908a822b0df48cb925b0b1a156ca52827922d202fc063908b022a0eac20554a5a4b60df495850358b82360a0b0d47724b652940b0855d0d3208b492d85e90b1e17dc17982f7027206c481a805f292e0daa0b0cffb294e496c2f4858d0bee156c17982f7027206c434c81ef00be031405b80bd02f6064c0b0908b022a0eac28b8408a94f496ca52c5e90bc252940a38640a94b16142e380c523a5325e6a38d1f04a6325aa51c23b047a3472a50c5e90bc216fc3205493a926498aa4fcaa12666289aa4ec55b08f20eaaa4dccc90d85526685692e725e1525e9588338a92b062ca49c19902dd465e2ae822d232d49269248d00a92309cc54a548f8c2e42f20b0c55d0ab60582863c5850bc2431aa46c27f0551522e13f86f8a91332dc2238d4ca90f06441f754859a5a35641298ca2a06b06c40f7416182c240d2a41c4e918e552061a081d8a4c7498c6805413848609fc1ba8371282640e2a3fc55d042951f613f86050486083c81c855f0551470e00391c29a0735846a583751a050b2630582c905d151ee125816d260551de0618278a8d73a3c7a2851f1e9d407e1ae901f02b651aaa39ce8f1e9614847a253839dbe4e0c796546ba3b208b29c1c3731d1d075e31b84748133026497f80c503ad005600a822d203d2fa62ff8be8a4ff0ae41894f69a66e3da245dc8bb270622d4a35804b008a1a54304840f0a7249fc33248bb808a012ca359383116a22ec20f840e917723049c188b528d6012c02288ab28e6231420785410a723d3c9c188b5008a51ac025840f0a8614e42a08047117622cc2778e131c8e3a3c8c58bc3115d22ee02580471f0222c445d8e46a8e74e0c45a946b0096011420785411ea94e0ea3594730a320174257946b092651dc45984eb27061e2ca3ccf5928e14e0e02580452706148aa3bd46b2583012c0238439258151d61e78410a8e74adc4625471a06e0762a37c05d095d40ce0258045078a40caa35d46b00ba12bc28887f8a8db1a94361546b89fe1fe2a34c2410b460d4c2d88647077a1e443e687c50f123d642e791f2a08b090482254678c2a0d443d45465808e012c248518184fa4602a31c15d1fdd51860b3936a97ab18045ea4e778a3639da9a2c0672689517e1b98efea22f035c88b47a78c061e9aa2ec13b24d9516e3eb8f770d5b0d349714273a4e61ab4978426d84e615ec136471f84fa181c17f871e902316bc408545984860d649b7c5b10e593d962d682430b4a3d923e3c27f0c021f1a95fc5cd0cb10f5630586510b1a0f5495f44d18ca24dbc26845d78862184c2eb54578c2219ea306c3430c190b5e30c82d6a1b310cc86c4ffd8aaa166c7fe86c2a84f509c3e254558cc21d5c89454538f9a514642987b6a5db17f4976544f84860d34396c72d289e17348c9544f9fce1724396544d8b4e4f3aa25cff90fba1e1c824938c90230d547b98223102209ba8ecc29d04920cea5eac2ff17a91cee2d89031202e1cec2e491d88f4b090413b87a4a8931df47ac84b7897212dc2bc85d10cf5511e1298c90a88b10d427786131ed9510e03a8028a88316c41a9867aa673194499c53f58bb217442e592d7869a4b4c9fa92d70cb150fe3058039006e0b1aa1ec15b21653e3e30580f7042a3e3aa1dc9b109d226ba78ec51f1e3950e62d28258a86f174c3e3541b878a506a814c0fd205150ce198920ea02f42b480b9030a2ff166c8bf86c2a85f0fbc0cd83f2a85350a47ab542da78625e2a15c3990cc2432c87854298eae1982a13cf592015503e1d18408a807097c0558258a78f08ec97c50d38efa434a9d5c3a908114e9e1a8875ca71b0d3485852bb8b620d4c80d52a381fa074a8b0c49522c147be1ac901aa3bf0f1421485a90812137c8ef519186a245f680281d8a2bb3d8c8a1cff9228543be30993c2a163406c33b857b22f942be36187cb0ec61f343a98433073243dc95d851b089513ce34884f2811710841e288970812022c7af913c9fb710c47ed50a582ba43ba84bc4330732113a828c0cd024645727edc49508953e2e45e878310a63d5a46cc647050a23647ed4f858c2a41425f1cbe308952fae30993a68f431e847c54be99eae1d5c32c4be383ce503a340c5150d012f7630a93aa97ab4f1c8564bcd8f42196a5e1d31b1fb219825dac5b70b2d15ae02180410ad5)))) (q (q (q (ReplayFast.packedGroup 6 0xb1466980cd193603bc4728a929937323c6b1855d0542352a549c0cd007e36546478d63025a00bc2ad86cf0daa1b6c81583af1b260eac2288103059a0b4469942c5991e358c54986d5058a34949348d3b19d92a8e2ae855b006a510a162cc8f1ac604b454986d501d217dc2f0922b05420b1407780cf19f633b2549c94711ca00bc4a38d951526323c6b1812d205600f465680431b261d34a4e84071b2e366c28d841a95270edc1d78a931b2d251e64780e90bee17844a3947f058d251e6478d63128e34dc6824947954648ac6928d3119da033c6478d63025a358407786d50d7e35344a38c9b04a635c603480ab010d35866478d630aba352e15382191a4934c66a58d311a09352e6478d631a6f0dd469b4d418b3a47b269dccfb1ae534de2e18d4c9a6740d469d4d3182fa3662463c0cf118d340e2c6858503360fbc8c24cfb830e3662472cd95014e02b40588cad193623946824cf9859a4942671c52f095d32ae228872e994f51fc6924c8f8c7636725adc097237a1b1a551c5c11b392a4ea4e8d92928f063c6b948e58b1a1614a439184918f04ac077415982b23fc2391c35115450cce30286011519098605180af1951045608a8261069e09841a388e51301045608a8ab5022a22844518261068e163c2fb91c1067633e44d442618666360c199811504c22e94a3f8d8f1a5a1c8c1b34333822a09845d286931752231c36187cd10a64be410383330bee178451d85c10f6e2c44a4a82c6918f04541308ba5066617dc2ae85e11476085416188c716211c8e19e8a3b041e2c42193d43f110909a6a2986c284c309841348723067a284c58083330aba08641938aa08e4709843918b05160217f4563934d14251c8e13483430e460ccc3498d6c8e471c8c2c285e10d261992391c2690cc60bfc5ab84e3243a2cac9168b3484d335c4134811506cd09a61998d5f128e045413482ff110a1c8a134c5f70b1e0ce46af89470bc250fc16182c519f23e9c1344947808e012488d4269a22e446a130c11504c20d9c6b8855d022a3f2c13083671a6e088c1998d6105fe2d6c1348343191909a608a855d1f9609841b38d370446322497790c684c309a4a3f8261044632242fb858f06720ccc19e8b5b15260c9e17f820f1a3d09862fb858f04d20ce413082750aba04547e583331a660bfc1a0833d144e2d6c5ab8b5d048216bc137946d0e1d09a62ae81151f9609a469b83271a6909a608a8fad0446251c9584261866604541308fad0446251c1348cf906da340c6a5921704ca32aa134c223022a0ccc2c785f706760db41348d4705fe50f45ad4269844609dc54942618aba04547e58d371a620db469a83270aba04547e58ce3191e0ccc69985e90bea17dc2f0837504ee350c67d81b50372329c6a084d104c209a45478a810d2612cc7fe8a94a23733441688d34a18f07641118ac6a0b713ec88b50358aba3f2a7dec55b0a060eaa7d6c8a31292088c4324d39a44e32d267cc16902da3fc2673d4891aa53396663923d19e92fa691e8ce48e47163c2fb9496866733e42e183330b1a34e2199c63b022a15747e58d4317d20ccc31d863f0ab60e74673433399f2170c391863b0c7e04542f4858f0bee178401b814120b649fc2a79035156a0ccc56383491ae12fa667c85c30e4618ec31f81150b1e17dc7de80630186153c5f4927f206a0ccc7d650358b1e17dc905836697d318fc31d81150ab60e745f490c69f7b04547de9035218f312c1118b82a06b18ec31f8fed8ab60e745f44cf98e4618ec2c28f9e98c706d47d448e5822a163c2fb855d0ab6218c55a886506922b1c7f6833a8e47318c391886515c22bf443188e50c7618fc08a836d19f240d45754c6391ca18ec31f8115173e228c4508b8306da33e481a8b8c8e47239431d863f022a15747e5836706da1c8c6a182231292251c6258cf918c640d624a8dbe99f318ec31f858519f23d4491a813b0b863edc0324cf98bd217d40dc81b109151c8e08a858f287a1c8a472c8e519f218ec08a858f224a3eb68e08d8e99f3239431d81150b1e2ad48928ac70692363a649c63b0bd2178482d8fac91cb156c1ce863b0c7e04542ae8fcb0bd217841898901028a05043918f51246a350c64988e519cf2fa45704c938c7e18ec2ad839d022a2fa45c148e58446312c631834f092a3622391cb5319062bf43918b9e82f71edc9e892e2822b157408a85e10d2608542f4858d1926339c92d91970c8204f4a4e921d0b8605ec03280b9081505ee2c685f70b0a00d4a1f893f107e22148b3820f02f62392673cc9319ce0c3417e82750bc204542c286930cce19942e1863f218e064c1a08f5117c231fca3e8b5299cf178408a86930bd220fc42085c30c7e416c7a890c71511324e2ae81150bc21a4c10a85850cca199c90e8c930332064c659863f290a2fa45354c938b0a1784333819b0cc905ee6938c9307ba349208ac11502f6339c31d830d028203ec0ca8013017e33e2673cce702f6045418792c322ee3eb62c2863b0b8d339e0bd8035022a1614673911b0c7e18ec81a8fad0b8d40d618780bf10293eb608a817b006a03046e08be91205339e6738115061a0d12673c11502f618ec67c80bf19cd33e608a817b006a16142e380c11a92370467c827710c9347664c8d7307ba35d25f4d229198d05ee08a817b061a2fa2673c1150b1a) (ReplayFast.packedGroup 6 0x20fa01bc01510c600e4461834b006e00ec15082571a7e0c9a12bc03700720054461886325de228201cd087007500de01d860b006e00e447d876d04ae22fc3f6889d10be09bc4a1476d84ae1db442f47ed919e00ea37ec59507e516de0c38ede80b318743478fba8077095c37e88810c8a210c00a888500761a3443c805910fa17f42d485b70b5e21b440e824104ee4ccc7fe83d91d9d1f9e1a592e48dfb095c00a86fd129a217c49d82e30c0a20ec13992f1041e22fc383835f0e32463c44e46fd802a018402f87e710c6307437e883e8fcf4adc27387e70fda23d487b89150a1a20223f6c7e70fda20a442747ed8d1a4adc27382e30c3a1fb441290f7272e20b23f6c60104e64bc41078d65115a1c1c1af8719231e223a3f3c2570d1a01642d482e30c02208c42688d704e64bc410788a70e0e0d7c38c918f04ae0054450888b0d1a353a384d2e3041e1c2237ec6012931095e419834304ad09be122881084af0d0412b868904de0d8c3f887f70fda1f9c139880889971814896426f84ae09bc1bec36505c509be5618257802a24fc41f826f04ae083c424888484df005441f893f10c60d0c1a0888504e6230a12bc01510c620fc13b837d00723a52109c6950b4e132a07ac6090d2a429a01ad06903c100ae13f9194802b005440c884506a6207c12085b104ee21549e187db1faa09bc42d934f208a0df401b8035005600e401d86931d2e387c7678ddb1aae1eec11d82570142019c0968f6707b2022435e86d30dfa1acc07a83970425216e44088cf1286088c44e48558c221854422887d119e2262422c81f103209dc00a88450c22250c1be80390d263a5c1078936908b206440f8353002a4f0c3ed87d70aa63ddc97887af116e24ec41bc3411065207e40f8015107620ce2d386091089207e00a883b0686207440c8353106e40143eb8f770f5e0d0440f4819802a217c40c88331093169c30588458d26199a419c01510be0d0c40cc01510be216c01d8819109e1a4c7808399204e213240cc01510be0d04421885b1032083c2cf88490d5a1c267cb87088e5b0d6439647978c2620ca360c61309da436a00ac0150d822092396c24526dd0056360801511ea17f4427827706a61e5ca4d88ad05fa0a44a1f40158b461b04427886f0b620904300827706a61cb48569061219a22b43e2888f0c263d6400a88ea906713b433946c190661b04422835312311b0636088cf226e1f343e285531f2e215442e884910864b8c40c485d90aa16c442e82452081217645b886b25e2207a360c0350076233c89b87c51eb21b0442d8843227a2134414cd6510311b0646786c12786005430988728d8300549e186130d82241c4658d651051005600a880d8c224f0a00ac015101920ce41985ff10ba16b430a835127422062419d00b0fae1a942ff88330cb136561119466904716a44114d8784fa32a26b2c3990ead353e2d480589a7f0bf4a4d4d318d265132583c5a7160d340e275944b21451d5e7be87571ee1335e27393a691b3185446c4ccf854a113a660c3bd218932be01f90a89953155483c4c958b4250c2631c1871efd0c9e442828f064d20ce2cd85a310652d86301909c960f1a4ca114737a7ba1eda360c035007644f2343c6270c160a3c99c454587323dc216ac73725c504fe02480470bf217ac17d409f8d824a6a042c59d241901460288261010a027c0cd8d00813f0984688408580a206440c78d7c80a3098402882c5071e32540558ca9013e48d4472813f1a9e33f46678d5308be35540c68cb719ce03348dd808514bd06a622391a4827f170c04fcca90a8a325405080ad04c2027c16285f70bc2342466b8caf1b4e3fec69f82d51aca465c16881a9027e3304a3f82c7088e349c1538b068353369c66b85e90bea163c2fb81ef036e06d40d48daf09161a1c5b08d8685ab3fec69f8da719ae17a42fa858f0bee051463181ef1b0e0bec0db81a905aa36bc245868716c30cec22d8b61069a0452654c545192a02ac05080ad04c2027c6548d09195e35440a3900f03dd32a62a28c950156028404f8d030b8632a420081470bd217d40f781b7092212ba681cc95015609846ca4545992a098468185450a8614e46884545815a098468485451b65340e2f485f51a0613dc2454d03992a340c05582611a6236562e18cfc9a63151c29e8dc69a07239464a80ad04c216346848dab0a5a102264acca104c232440c98c9884c3098464a85c3248d325664a80b11a620b141c78d031ae932562e1826087030e041d34261815e02c41308c951b2a35426cbc19701cd36566aa83e92309364e67b86d1238602226c7d153250d35ce1d7902a9ac702e493b4cd59a7a341466a4d61819e1ad2156c60505590b1690e82c49a9b0dd46b34c95815e02a464a4cd98266049466c4d3d8086010469e4d4b803e044404e4cfb99f6368a69dc1311acd34de0f091b90ddd34ce83a80949a6302c492a4703839a10220acc5f50bee06bc0d480e682af055c0ac46cb8e061b2a692c3b125953416172903499f736dc22f8cda99db10c42274cd39b86368c2318cda997f17f48bf4cad827249f2043d1a1010d329e08086e30ef6129264dc0a91b21323e2f485f51527011c025848c928f034c08042c5858a3662472c55b07550b161628cbf033235ca162c2c5191e358c11d8ca6858b251c6478d63025a)) (q (ReplayFast.packedGroup 6 0x44a41e4909b0f32146c3aa83dea1370e6484d912891170d4430a828511164b4c3e2865ca153181c13f85d6a14321542e3505f85fa0b1a814c5a123ce427a80bc5ad1c51329e13f8ca8967b13b42778c6a961f0d347f38f7922a129ce15b821893c3094c925497d82520ec422f84a48f4704a46534739815a4a1a307c68924dd152e2bc857527ad12ee94483dd0e7109b60698154841b059c814420b8c261844105901f041a4ea46304229a0f213ac867420d8c22184c105901f06ba2cf414b860f0b9229cc85687cd0f8a1f447ea8f590d56083457385b1202e09dc80d81db04da4f62106c15b041718442a589fd097625f42d8861313c2203c59e86150b9e17243238fad12ce2c3c2d190ad0482405c13b93330f9a1f143d180a900da154c7ea82590c864114106820b04521c04921454b8c2212ec30989e1101e0a5c30786090682370a25dc611167a059c4f589d5097627f41a090a8897718444ea814d0c2627842e485d120be23d44e387d70cb6428c3e289f30efa512425484df0976139c1dc841f0a9643e485050a98c1203d487289f3138e429e83c84eb27692cf63098611167a407c1a98ae6967b18441a9897c961f2c3c59e8990a14713ac83c867720363fe48a34b3da03e2cf284ec28f05852d6e11a8b5aa12f050c257509183664bf2847c36703a5422e1ac9158a10f185483c8ff909d6191c21984b50af215f433d81e90fad41e683c908709d61f74836873521625202843c83320f10c762ec831ca0f313ac3ee901b0fba1f3c275856d1a46450433b507586821392836c5ad28ad41a60419332a0bf0ef49029094a0b30a3c186834305ee1efc1615057a676412403287d10b96196a043d27500ce021a829c0f9058d412e21392329f0f3e1c93a407780ee023a351c0410d46235a81ac605041e504ca3e948d06e64f1438a46cb812a1b2c112502d878a486405c8dc908150bce271808d239109b6048837704da0bf410e82f7038e0bca1e3c64927150e361e3838c9c530d347f387d71eee1f06352865b0b9a1f02279c61d09e537861a8900481b7036c9894d718e9a106a156c27f05591f260168033005e37840ca8e28859f04ec0d882ce82af02ac11a87c91ae1005600a8156927b005449e4c93802a324a1eac01507a9078e00a81e29ed300547b45029802a4c1a813c01521e5403e00a9432a01300549754ffd802a50d2336c0150cd923be00a88ee9feb00548904ff3802a48427f8c01526413fae00a9336899300542644fbb802a4bd27d9c01526ed3eb600a936c9f4700549ca4f91802a4c227c7c0151fe93db600a9212809b00540264f53802a414a778c01525693bae00a90569d6700548164e69802a483a0b5c01502d5398600a8ff29bf700549004df7802a3e426e1c015223910f600a843c9b8300548474daf802a42426cec0152115337e00a8cde9b3700546e04d99802a41626a2c0151a89364e00a8f529ae7005480443cb802a0f2a6a7c0151fe1110600a84409a7f00547d94029802a00a2699cacb04ee2942692d14506d925366ee82531d411ece2aa860504fa1eca4a1c603215d15be322856e927f180c9db4879808621e249dc64921b124de0548d929233010c69242c985220b2248ac6451ff9241e0118f8e855b167c156489d8b26227247dc59b25d91d06283874087c3180c84b43558b3a0f8216bc35505ad23d62ff90f491d713b48704037824600da1c0c3ad0701235e1199296812b028c04a443b88764faa284c50928e9233e30593849197182c87e48c38c1643b245fc60b23ad177e30591e48587182c16145dd8bbe17842f185dd056122de2d491fe915b16a4a0e48a78bfe4fca450c61127a522762c590c08fab182c3ea48998c024b62447d3431cc1222e1a892fa910b13ac7b64881802a417a3a1d2df0a3e41d201bc0cd01dd00061ee87430d7a02240008009006d21f61c3839c90f302c46b9487387ba1fda437ce7506e23b9a2b9c6a51eee09fc8db85730635218ea139094898f184c96b42e9802a059c263930682370054310860b061a0cf49b9938523ae4754174811a8aff16042bf8649086643649ea4817808a012c20788170a2e012c02283cf0815205e40b80450096103c2738f8110c61ffc402887310de204a439c655109d21be7f49037101d21b642d819e90d718247f548638096011442fc3c50815217687b890290b7016c00b808e90ab1624205484f960e204a426c5dd0bc61232424c3530fdd211602580470872210e30f848c907f017402d81ee90771f2c3b18fda858f182c163482d814646e4367482988ee441208fc13b24ca46ac08c811f0906473a412c4932051208e2318d90903f028c699481d8d921d140498009074d20661d98033016204c4357449fa722145a02bc043093e125402b4811802a438c955480985e244cc17a47f781524a1a3f8c26704ca3aca131cdfb1bee098c7034737988e09cc57044f58c0a090c39b84f506de05ea3f6c7ed1cfe0dbc73447ed86ea3baa3b6c129024e3bc2193c9f713420d5c4d942cf85c20b2c305942484df06f494e425782520402032c73520923fe43e884bb00c315c432e405f802a0192027c015209500ee00a804720d9009623c8025009d00e61679250806f00cc1ee83b32185005600a80390076233c1718fa3256d005600a886300c2017c60e803704ee) (ReplayFast.packedGroup 6 0x431e2c6840ca1731444207426d80de09b285bd0b50689410e1b78f2c9b1f02b46c74a8b9516431c5444fcf86a60d3455b4c5198a2460ca418c7e9307056c0b3851692db26544aa8993130644844b64fb3817642e27c8c6090ccd3ba605380b31bf93b8e31f907e9a3302a404446a38d46346274ac6ef1d2a0d12197c67f065d3afe0a484ae9d7b028c0548dd2870f0e1c2214e95862a410a6d7c2ff0da6231a2b7c5ff0add29c62f085f70bea36ba351c0af14e102960f986a2801b029400646698c1219a2700c0bf00bd1fc6304834301b50cfe19f90b71d29098e3f882631c023b1a754c3cf078a1392047c075011d1bf62c586fc9d2b0d94732d0af051e4f7a710c4c109c9387651183449c2f16142c683ee8daf16142c683f685830b047dc4169a43605a47d942c18dae0b02700c26b1d5137362fb85f51b9937be06b93f69baf3afc44783731dd11fc63f8826282eb3f3c882401383fa0862008c013002205d26eace951d7a0a9c70e4a35946a385a6e8cee31c420a9c74e4dcf805e00c40168dd4865f0cbc2fd4dcd81ce353a37ac0b1007e049494a86f49b8b103420783cd075536f60588e00946b39941538e5a906b20d451a4d61816235826dcc0451f2136c67268ddb10e63b3a6d6c011011d36a616883089b033bc42054d199a3237bc0508dd69af7011405a805e9ac3028c7064d198152028c6e84d0f83d607b402f4d0b9d82398c1b88ec894e302940558dce8207033408148198da220621cdc5a92725001609580791ac21b5400287470735179e53885e71a32342c28f851d0c7236a2685ca710bce34646d885210c7236f2538c5e71a32342c31c8d0e94cb29c45324d77827a12ba655c6db195612ba2f3c5e71aee14646c0851b21da36e40c98d7a9b03179c28c90ed1b7a36046e245e78b2217c42f39465081a02dc02f85f10bce04e40a3848a9b03064c6c04d779aee064c6d64b639b9a2d8c1ad8abc9b9b0d5c1ac8aaa9b6b2f641a48b969a3336d468c851f1b9934562c2858d07e5343e68a851b1a1d0fe697083f907011a8605686a120e649d215ac60b056a17ea757ceaf046a3b027d9d10d00512d6e14b8fb2897726641ad897284cb10cc114400d84ca2d6a003cca5088e001c00684baa16f0c3485b51679e8a379c1ee8f36a2b308ec11e8e9680030ecc000494d929a3b128a9c54b275938060518e00a23313f488c51478486168c95f831a91a712a446951418c023d72899c145018a017a896c25d04e3466c13851218b465162889d113201544762768676927b011449e511b81a60edc3d151058b1a102a87ec4e508864c340cb838707e543e606f9300a1eb033491b50f388be033425150ed828e12ba263c27f0c02131a388c20f20721c4489450e389de22f2870c98d1366258c86cc17b13e12a2e33790c7151629e2867cae509de2bb2863d0c709d613b453650c7950213a453b500d8b4a1c225c4c6150c22184c5c448efa5fe23ba716c5211c593e4605c805e948f218c52389f69f1b1e2c2924f8588e20bda7a3cf551e83139c7c54a8f8c063e12546c6031f1a4c6a545c4ef14dd2a0e2c48a7b808a012c2084a7194e213ac2768b3694e32d0c2778b3894cb2d4c5a584e91681295e301860716ad291e98889e6946b46fc7a349db8c3642f246ec4cb11ba3dc24b2c20f07911cde59a8a6b0e6e2f1a431c86313de13a44f2486389da13ac4ed48358a3e14747a043d5a4ae497208dc60504fe16747ab83990f2647b47cb8581063503d64318a8307aa291c08d8a8d068203d208dc11b14f620d4273896514c9283e2b885cb096925961ea8a4721c22a3c2ff90d11516185451a4835a1c22a3c08d8a7b10c62a0c1ea8a4714ca17fc5458a3523be436208dc3d5148e20d45078a6512ca17fc4318a8307aa291c08d90e1151e0d7499890d91469218e53290e1151e046c1a3886314f6429c52b83d5148e10cc27590791ff212d42bc900d151a21ae2d584e310d5218e1ea8a4721c22a3c4318a5721da2a348918a7090c70f54523883510c6283e3368a8c90c70f5452390e1151e17fc8638a3510c6283a5eec60117b92a2e87090cf151d0f561ea8a8b1519288e8da820d8f7e42ba08dc3d5151a046c5458a4682370f5454690e1151e083441a811b14460ccc7c84a8ba1c22a3c1a690e3151543b626d93e512c94366507886314ad1b5e1498214841b28d486c8a2307aa2a3419990e1151e2f7452390d914460d4441a86d714f6083427390e30eb91b5e13e82ff21c22a3c1a88615114e2a2c3ec87190e420aac8c7946705b207cc119821184221b5c8d74a8ba1c22a3c8028a8a87ab20dc1ea8a46a1b343649b98964a1b343845478a4707aa2a3486c8bdca1c34adc28a89648e3f10cc38f431f848a0d6418f4a7194e24384871c7d70d4a44dc53250e189da184ca208a0e8d0309fc18d43d5960e0f542708a8287ab1a4c5b48a7b12ca0f545478b0709d6512c2718a65117a295a1eac3630d0228d21e9c3d307a91a0630e82cd0d0643843408364a1c30d844b250d98bfe29927c8d0c715063e4453d90cfa88a29c480f89649f2320d47c88964a18f20d44b2901f06ba29c49048a7b2187142c7f9435f86be0b8a81dc6090d1240ea860c0270046110a857c28f061a0b1a27ac27f09e905a614f816906691d5610382fd05850f2621983bd0732))) (q (q (ReplayFast.packedGroup 6 0x271a384c8130a06271a33cc709092619e4546806118392a3689b87cb0ec617fc4d88433151a2f3422585a90826318a33cc9d7137227b454685a90cf1448e60a912313b2187c1a2860b267209ec4ff91370f8a3e5c4dd92131301448e24989d9068a27fc4dd836b13de44dc3e28f970f961d8c2ff8433089a25ac074879d144626a27f0d12115b13ede7f090a298c70e3c8e94c1586320d1460a85c50a22179c305861f0a223bc42558db8982b08c4a3b84ab1b7230546318d0b80b609e2631c4ab0c1636e422891c31c0251ac23b84750566342a60ac199030e47b41b3910486330c645c7c68d24dd177e2ef8682938f10e41a283d320d5266e2ff934c91f7448c631480d935a275c269c99b11f6274a18cc31916d2134a283c34d06a625c2269c319244e318a18cc4d30632141c4068341139e274427589d7244e275460a89bc901b0c641a084d30632141c40689ed226e1f147ac89eb0c2250b2406c4d30632141c4068433092627d42ff9137244e1f2c4e1876308960e644f8480d89d6489c40684dd21ee18444e3480d93fa465c4e4450793b20d04283431989a612ac4068319171e169c4008fb6971f2744384c9cf135a01844eb4319901a134c25583190b4e1c244038fb68e13134c406831909561c242d388051f6d1c2640684d3063213ac21986930b4e124c5b893cf171e0d34a258d03096a26144ad89c50ae21c225c7c9ab217626d218ccb8f0632279a64ac5ad18d10c663238493244e0c625c7cb8f183b27b4389c9b1226e0d343e2871313d52e3e9138a8d89d610cc546806121ee26aa546c9b91a062722406c4d313b2134c255880d0b4e30745c78a8c983b24847db4b8f8b4e1a4c2498b71279e25964b289cb217627ea4b2ca57221a26544b5896513f52dc62718b06901b134c283c9f713de27fc91389fb1286272a269c4d30ca6203421c850702e24b04730916e901b134c60e880d0682407c5b88c3f18762df48b1923296e3407c5b88c3716f6489c92a8bf1192a1f5a5b8c511244e13945c74a0f8cba283c32d480d89a60d0460e84d30926489c406920b0bfe196c3e587c50ec63d645b8844b0ba210cc9e18aec96e3407c5b8923386a2402c8028af8a417191c80f8b9d18d6305c1de8c8115f62a1c2d287a4901b134c60e922709ca407c90591370f8a3d64923923324aa2e4c40690c6a4ab0d44805900515e1491e2888b8ea417407c2888d23171e2e5463a8af306a240143ed8fd51f1229fa5c7c49309d63b747a7863d241514de6358a79171e31a42ff8536a46744dc3e28f59206e4e9c5c94c1d89a6307461c923306823132919c649203e2e0c9138c4b15c22fec1de85a1245f1e945354c1d89a60d0460e522d86523fd2914cc7918222a045a58d6518e542fe3238611217e40da908c6071f05465e2d6919698130d0c39b4a8d926a3eda269c4d3160e1a4c2d38187032648424b2c5a512c9134e269920d151a30245df8c3f1e4b30ec779c72d15b530266048ef300c2489c5f88ad90b421cb2030d3f5069a13ac851944b0fae12d435280609de72ef4275922703b22eac60acfe9206d30262498bc5186e0d342758511244e41e427286a91de52a3661c8c4d178e489c6258bfb0aae16848a587cd14d6090c1e385af15c1134e9068f61092630742699227063230246358bd10b4217fc1a6900718d10c6621983190bfe44dc3e587c50ec63d642258a8d069a401460a4a8d9e4a2ec218ccc1717be32042ab85ad0c2231f421986030732167454687a708960c641e3876489a7124c91384e509a648a42ff91370f961f143b18f59245a0d349fa9005089630341cc8c6ea45b076430893c3157948a627284d30956246c28892290b12412c02f522992363ede31c8fb700bd134e27584d30cae43dc3eb8fcf2145134e275849309a60d3483c86a90a223bce2928f4f1dba18f41ba8ef28cf313ac219834d289641e485184b50d521d9c3eb85810772148c7bb8413063650bc2e68678a44f18e442852198b52017c215808d264d307631c8c1ca42f3e5c909c34b2815307625588510a22307482585891f6d307660e895100bd484625585111f6e171c02f893d008e07423c5d0d30f1547b630f811723d9483e7bc90a2a41b10e430f815d0a0e3fbc96083d30689482e779837506de481629286a920f148061a89086a3ff1f5c85151ed861a39928f3cf79211547962cd80f4a3bf3064a148c7e983b017c60e942911d1134e5eb84eb09a62f5a631cc631f012f3627591df179a1e2c2e585c921a52f365e691df89d6148a8ebd323033d474e1e2942ea39f051c82751c99efe1392835c43920d5470e255804ea37f031c022805ea37b50bc27245878b0e16441f9441d876610728ddc51f03c12076397881d0dc1318e63184e4a3730fb41c14fbb81a648da0b2c1651f7546967eb89fea18f2aac2758ab4800302b4000474381621d0a04fc3af013d241e09591a48e770d4c39d443b867a241a0bac175218d040e0918102879b0f3421d409f815a027a8d2c0a926891e961a787a49ea716547a951a18c224342778c40f08de10340258ef0a32f18447c95183a27e50928bfc34f0696265a2efc3450bbe0d92886c9c1139613ac4e150dd8a22103c23c81d0892343741c18490a20b073c23b81d49a17379c7198e131c8e3e1c39747ed8fda342a237c40f08de) (ReplayFast.packedGroup 6 0x147428f8f3e8bbf3a24746851b1d0916260fe82148a6f14846f145059e8614847a4446f9d1e3d2c28e8f4e85df0bbc23785751e1e14dc78b8e710266194c4c181a30a0a46147848dbd0b1114de78a8537148d16261db86bb083515d67878e710a423c242df8f168a6f056c0d181a1202637bc8c281d08a0b16e4060807688e716c4660446f87ae11bc7878e71026610849ad8f0888df3c3c738852108423c22215d09f1ff241e2177c2ef1e2e3c3c73885210a3a3c2478a85c50a2e0ffc2018ec31e06380c1b98efb038a072c72792611c750bbe7878e7102660bbc62c8bdf18d63214277834d1e2a3bec3c28517039a380c1eac0a31a6d0bbe1ea8bcb17c22f44177861321a22efa1eac42b1ce20f5462d8c6d086a31042ff8fa1173e233c90c91de87ab0f546278613192a38a21eac34d11163c5c6bf860b07aa139c52384ef170a188414788cf0b7e424c477442b88562f2c5f08bdf16322f441778613086a437a215ce71085631645a88c850c2600ac57d442b88562d4c300865b0f8a3e5c9d8442b869a222c1ea8a651132433a1eacefb1e2a3dd428b81cb039a38ec9ce8e0285df0bbc5f043d18a3e3caa1bdc5890b8d0cae21093cd10a10c9e21580c886470a9c1298a188547223c6eb8e6682eb13ac2199152818f187c06385f502ea519428182a3160e187c06385f502ea519427382a30926138c19187ff100a200485d880a8647031c0ba861f0bea1444a32431991e624941cc88d482eb0a8c58381930546198c06384ab02ea18fc65942a38c72031c6e381871efe0a8a0bacdb9238605d215ed037271a0762151c0c7243a13940cd913c83af140c83540c783ae2da40eb82a311f6031a151c505256d031e06382a313a2187c06383450c16075c343933904f60af4151832313660c64237432397c22a2418cc32727c50af606389f50547075c90681711efd075e1918341018e075c4e881d7018e0c8c15192b706be0af44b189a113e223dc4c642a3818e075c4f38493018e075c4fb83190646194c21982a30bfe44dc3e587c50ec63d6422589f313e240dc1cc84e7255e270a151c0c713ea075e19180c7063209d480f9011067a075c6208c3b187e2cc45be860106a20bfc664865883af0c8c063901f07a214dc255831907a20c8c063833d203e0c4c8088f6104ea187c249843307aa17fc89b87cb0fa21d8c355844d0436144423782a30c6217140eb90750656076c1bd873b06a22ab2237c0f514662a141a89084854717fc2d182a3169e3ffc58542a3886611b45cd8b990c22083c65482a31d3111b630a835104fa229a1eac43306320f4419180c7067a40447b0901f04ea2e745a8861506a20bfc83083770aea07a439e43d18646404480f80c7190a2e7c54485ff22aa1f2c38c8c7f067a2d4c107918e867f457432b85790fae406a191c0c706320c8c23b83d108de1a4c1ea861f0d261a0c1a3864d0fe2031c19f90e087ab11b42398477100e187c384836b0c7e20241ea446f87a20c8c236861f08de1a342ef446f87a2031c4e880c70646139c1e889f713660d342378c6b14f231a42ff8f9c8e13182c255861f0462470c6dc8d810bf511be4fa91a113e50f462888322879b41249524323818e187c95b831909560c8c32686090d260d0c8128db907421c2440391c3081a11bc1e683d11fd60f561ea90e08e130c8c58381870632064c2558db9256e074408b87088cf33bcc61f45bb808a012c20743238c720c6406392b7064624bc49a88bb124e0ca63089016864708c4255861f068a182c6dc91c31de1031e06383410cf1031e33c88fb171e031a17ac4331edd031e18c83230cf2473c32980c70c6217142dd82f5102e0ca4195c61f03ae0cf432980db27fa067c195916908dd0ca623a829d053e48b217ac679018e18c430f907503af194c95e903306523702063c319064619e48e786530c3e271c14b8a8d20ea0bd443381d7101a51ac0638eea85eb0bd433c8323151a41d419e89c7052e194c1a38c09179a11b48b74c0993a6275484289d6979b3d3c8d284eb221a25964f4898b1aca258217ac679067a0c8c546849313b2259491441d788ee075c17a4a8d8ca64e6c2368bcc938f0c641918679239e0cf42558313151a11b44e38bcd8ca64af4194916e951b19e419e84ab06320c4c19191cf0ca64abc4e3d07506da20367478ef50b7b0dc47964323864651dc18c43238cf2056c30f83190ca616f431885bb0646476488293e90a22026c9fc843d1fea0ca42fd432382b6194c255861f064617ec23a84711b7207422dec679067a16f418c8fd1033212ac0ad851103a246fca3545bd8cf2056c18c84ab0b7a36e488245bd8cf20c940ad8653063220340cf80bf0a224af49fe85bd00ed203633c83250ca64af483a4679971e19e458384db138e19e44068693068642d45468bcd069a273c851898728b625725e6ca8d069a2f344e089e912c240344c54bcd869a429c851895b28b62612546c1d90b5a18444d689ab053626c24e3c679101a124c3498343181242d44dd896518e62a0457a82731695265e1de8f64901b0c6433c8b07032612ac6dc8279030e031c86e470986322c1c0c984ab1b720d9c0c391048cf3305489183450cf21a1c406861f182a448c1a2860b0cf24ce413d86870e1244dc3e292591eb2265c9f1888b12ad265e45d899719ae)) (q (ReplayFast.packedGroup 6 0x65c6e340078c76371c31d8007030e360a003c0070c76371a003c0811066020400385e90682136c08a858d04c22f242138a7b0076366c91a908f10c60d9c92c8d8c84c3020400386630aba29cc0cd8403000e17a42e18d5904c2331c66185ef084e0ffc01d874f14e2012416280331a3636ec35786d11fda46bc66e408187ea001c2e1863b010109861308cfd01563242040c8510bd21784003947f1ab2331c0cd8cc300ea16342fa858f0bee13942688fbd080633543a780810d4620441628033008e34146708d9d1a360d1406586af0542487a408c5f51b9a248c7f68800822b3e84408819d022a198c6724aa397d20b12341ccb50589045631d8811033a001c03a85c310a217a42f082c50bea17dc2f7831909ca13442018a7119c20d1418681150d0614341b2400780ea0b141c78cbd000e385c9188cb7011f3fcc16283191546032c0478db6996f3e84003ccb700ea001c7a88d1309824924162838f0b1a16147f54007996e33c40c2800699e3061c65bccb70c763d42670c58f0bee0cf4165833a993b32746484cb78c7634e465b4ccd84c234240598cfc92fb072c8ba490999f623b203ac69900e923b616288cd11da0e64484407580ea16144be4ccb85724fb2652c1d1100525f62e18f9e9023066c65b474f90220b1203ac5e10bd201d43208cf10b82498a03ac0750e9e060c31d85508e9f1a646788d1f00ea490428c855d0a9e34ec1868fcb19c2014666c8ccd194a014465e82c50066156c815874f0ef211441d5928f1a1a332c4be8d069a773f44680ccd9058a0e3c6808d1d19323f1c6744d1f99e201d40cb8d7c99c3416c6f74ca59a5a08cc6a14c979a0204cc6bc407599e2146403a8007997a0b146bc8d751932001c65d407599c20b141c78cf10a32061470b8074811f3294662407580ea023c64b80cb1a3d33866788519196d32d66868cb5247a338268fc2c51af2329465d4ce5858a33946df4cb7858a35e465d923d19d12fa66a98be9196d33fe6a394a30472347a3a7ccbd058a00cc3a74cd999b23f4a64fccff1a7634323a7c74f193e343265ec2c507660ed46d34115822a0d9c3918cbc99e31a646c44cc39986494a64fc2c500661abc3a78cf71b4e33c44398c9e9fe70b146db8dab198a001c6504d898aa206642a885191a73066c1628dbf076a0b146df8db3198e001c6514ceb858a0e3c69c4cbd858a362465e923d19d53fae33191bc99ff04d40998cfe9a8f528c6a34fd39a1a04a46654ccd808200fc6664d1b847208d468d4f65814e3d927d4c5a723f13e460e592fc9e473f3c56a834b17713abe241847d1185368679185211e5108f611e8eae90230eb41da8da089170f74191416d8c3e1224245804b102105a60b4816d00513cc630f84a922693b1e30f86091f22031c3204ea39d463b1c1298dde9ce7162c2e34e6f87620ed47984e6d9cde39b473940e7853e039a7d0c2c5198a33cc91e8db69f3b045c08683129f1f0edc20b90651d3d12ae255805e9dcb0d4430a907b23ed388e7118ee48e470d343914f8d8a42446a74fc3b7094939b628e851b1cd9388e71182a71d3d3dd61b082e288a7114c9ae4f6f82e24d427b6c20f0b3e097a54bc35306a22a5a701c50b079e47ec7018a7b0bea403c2cb4f5b9eb63bc2785d0d31f1939ce78585211ce507e67fc81f8879b0d641e6940a9ecb0ebc2f94e6986ba380a0b8c1711cd13a1e5ec8e87172d3d262858e609e872bd463b8223172d3cfe1a991f31fa6190a79ec5570b5e0f1a787c35306a22aaa6c3c61b1b0d3c0e1a785af1f113bee13b824104b13bce30a91809de30d4c8184e6182e239847b646658b4e1a5c3324eef8aae42fa76ac34d21513b0e5b5907c9d33182c74c4ebd851e0b1a74cc6310c813a4609d91d08e470d4c3914e8ba0ee12923dec21d236901969fa834d00ca1ef47ec831c9d0f3dcc57a431d863a4cd2742c3c128410c7e1ac831e9ccf17b43204e4f85fe1eea17dc22d05f538ee27383471c0705c490a8ff29bc73c4c71e845b1e3111ae07e846a9bb318042fe8b4c9baf073c20181d29ba30bfc13e834f263936f630d82850f6936061ac91e70f5d35fe4378efe82d717d42f4816a863f47cc7bc831e853b092414e820482d717dc0b584d091cb23942084d159dde0dd476a423d846e08f47554cd79d7a02846f84ca78246469c908933e98c70b141c78d1492df45fc4b8834912dd28d651a85211ba120d6653883518c5329e41a8e8a992b03147d44c698c42271a316c6350c5a17ea631ce910a363a1a60ed45f1d89305606792a1118d30267c78fb8979b115c1d884a4970b26cc4fb89f512c644844bd4b339e96391c22f8f3c959f034c9354a8d8c5e18a42fd48098c0217fc59a45378c422022036c5371bb101ae036806b0f11271e30591e29307111c87948fb8bfe17f43008b3291ef168c8f248ef942228e48898a9085df35f417748d58c2618545c248a7861a44bc3df9088911f1554325827f26323dc2406c64b194d1fc6147830d225e18849ef42ef90660bba2bacf5f11390bbe17790270aea4f9417747858b5a168ca27473b959e448452a45758aea26cc39d857505de258c4fb89f5069a4d4c0a6911513a11cee2ba89b309ce15d44fa896313ee27741a68709a0421f5c35dcf770d4a451a318c31100bd177e7878e710a423c22282c5df0a0a) (ReplayFast.packedGroup 6 0x242425d89fe9213001c27089090976275a484c00709c212ec4d384e1000e12ec1a8861509be1a6448484250a9e139c4e493ff0b5a3e2c64349098976001c26a84e113d923b66b993ab005123961a88353154d230e55a8349158d001e00384bb8d321afa003c0070d3211ce212854e800f001c273869909aa137c1b68fa508e612ec2ff8f0f1186168c2d08a529187447c80388c289774d547a18eb488e730e45bd8ad9186a3c3c884400789ce13542708f6109be13dc00390f713962e24868400788e62fec25d800688e725d42d083bd11ca11cc40848e5970648bc62548c38c2a2e4a447c5b1048a47f240ccad921de309a408cbef14be51a456b4289851250823dec33d11951d3e30089868daf187c21e855c8d7f109482e46a39936376a350c20f00e91a1e303835104fa10cc07b93fe8d0713f42a74675926e1dd2000c0011d5d199e00091c68cc700045da465f80023a42316c0010c590ad600082b48c6b000463445fb80022a32195c001065517de00089c68beb00048c145ef8002197a2f4c00123a10b3e00082ce80ef000403b40db8002036a2f0c0012355165e00086868b1f00047b4458d80024ab22c2c0011f6915de00092bc8abb000446143fd80020ff2202c00108090b6e00082da85630004158455b800244fa070c00101c101fe000807e88eb000423a454b8002165a268c0010bf5133630f8e988917168c2d08a5c884716b44db43f78f8a3d643e6904707eb40142b483470f790f8e1a88a02865f0004327832e879b222c8c843c9a78647dc5594169a43605a21c2c9e309de27b2191c28f05ed0b162f28e66823f000431a811e84c316c41e642178b623cfa0d4c605111d063e1a78f8882cb17e40b241898ca6380a0b5c16b1d8d05be0418cd6810f0284043408f824e023a0b5c6951e6105862a191dc82b30f8c1c24157807a1a8202bc3af00ad037606e90fc806b04cc01a4115884640b207bc5770a95031e30183c8814b188482c408f846e36a203ac603213500ce01880a4800f2fd48428bf68003000403a8d7c800300cc0038001002a023c2a1946e811f00cc00a8075000e012c0238001058a0e3c70b90ed11da14c46694075806618e40638d828067001c025804700020b143a7803300ea06246db8da319b6260c662407580660b141c780070b1a16141fb80f6806700cc03a94a0806700040c985f7032206340198007011e3ee42e0821702ad023e31d8033800e0004162838f0bd21784320808f01ee1b5c0c78189006503de023804b191e2422047c5e90bc2190403ac00103260634019c5f7000e157410a805d008e0b147d882cd1af232ec0d48cd0800f045400386390066360a003c0752942001a03ac03300ea0004003853d192a05f40c68191011d001e08a80330002001c0a385e10a7605f40c6819118c6056482780f702d620cc000853b09c905660008191031a17dc2ae80751f7208640ab4007806635f400385e10bd219042e080330bee001c000818d1f72064491581578bee3ee463182c5071e352465d8d21193234741918d5e822b00cc6be403b90661392019c0010066051c00a803b0a8612ba07bc5e90bde045201dc033000218e4440803a811f17a42c6858f0aba24ac6a78dcd1bee05640d988e4806700040199133294100ce04785e10bd203dc0194115836e06cc53840f7811e3514000408f8002062c04780070bee51fc16340c783260002047c007000248ac0c9818b011e0b141c78e171aaa35a46958dab1942122c662408f831e0002003cc930003000431c8006810314e48e440758c7a360a028c0bf1b5900ee2c285c6800f360c00086391b8e066400340158952031a003c0070b860052003d47f030e001c00086390ab6014406383ab00760b1468b8db31a5a331c67a8d6d047620649344051802a000431c84ad0a4e36e40cd82c51a2e36cc6e58cb119460ecc1ee8f6a802b001c00086391965001e31f8001800e014400a8181000100560038051002a00040038187294248c200ac001000e01d42fb80811f7248ac33a8877002a2632040c001000e01d40c394a1058a0e3c65e8e17011d000600380810b8600040b740818bc217a400386410b82001c9318081000248c40038c9f01ed02060009231032a3e8201dcffb1a79000601d8001000e498a000c1990002001c028d2630077001c2f085e9006717043204001800e52842f085e9000e19040cd947f0b82001c64f82c5199a33fc01d8c9d00663424675800080670b141c78033247e33bc040923907ba49a46a886d50d7e278201dc0070d062a8c6668cbd058a0e3c0b083751972359c91c8447000900ce67f8cbd058a0e3c91f8cef000a111c6a68ce6800f001c01981811afa001c0c180338c76371c003803b032e49040cc85c31ff60b140198d7919d2325c64c8d211a9234d41da82530082055a01dc007007606046be8007030600ee003803b00a248c40d182b91fa2336407bc2c51a2236ac67984cd19410146003805103324922028c0510d2601d401d8007033217dc162838f0b1a16141f985e90bea178469d830d01ee139418c84d11b3a0984680405180ea00ec7a881150bee16142f08667000e49042f482c5071e16341f985f50aba139418c8d3b09a20c3407b8fcb1b3a0144130c1c9222d04560cc8006807718ec01d40819a521484693403b800e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45ca230ce1f019a298c73180b11dbe14646ad8d57151a3b6c2938ee114e621c491086ef1b22499c7e4907308c2119413e86070df21d8422586f506023b040a48d7b13a129ce5398ede951b298c73184131dbe1464249854f12ca29ce0c28e4c92cb02c443886ef1b2241cc22f89651da1298e76f8a5183263b124e8d1791bf9259620389651bf9271e15d894c938332ac37749bf8162028c76b893d1bf9260e1eb83dd07423b3a176c4071da107ee760823d22b207ec17645dd9aba04cc098812502563b6c7608e391c3e0b7688b80d725fa0b9c16e85dd08e2134217cc1851dbd030683f826f1839008606083e7004103ce06682f9054e03ca4b2cee922f122e67168e30915b169c34593ce8e93184c35387490f75114e456845300b22652456c4530d32144c443896488a722b4229851308521a6445c88e912c922e628985ff0d32168487b86610f9a1f2c3a988b9128225960f380c9280122e63b184e7077a10cc1cc8be307c1114e02c84528977186c25d44538852272c45684530cc21f343e588530ec627ec89482a507c1114e456880b21ee19843e587630bfe19144fd89e50aaa0e6422990f0915b01642ff8645101610a462a941518222d2c2d086590f9a1f2c429876318ee4cb46398399199e44a23b4c42f0ed12116626906d1891202e27b84a91a1e22e2254c4a90852199442284e709f61ffc40088051f16202a214c4df115a10a434c85512066343a456c8ad206602346cc48ad89be22b249bc05303c123ce2fb828f1f091ee66fc82d11bd519ee48085ee8cd3168c85692e704b119960238ef68abf2b0c0c784cf1366157c2c1c343131a258c9c790d88abf1a2485a89c30cd2136c4f88f4713cd133e344855f099e42d44f389c31e8e27c22afc3610f710d6e978855f0995063e0c78c410b062efc171836113a1063e0c78c3f14c623cc6ec8adb0b620d4c9d086650c2630a20c7c18f15b627444798583177e4ea45be835b0b62185433d87d90e422cc46ca8c3c91e7063c4e88adb0b062efc9538b7d14c618543538223187919b6a3491ea831f139c3368c3109de30a44e88583177e407c5be8adb0b62402c3ed8fd5187a063c531466595b627442c18bbf203e2df480587d70d4a056c4798fad18761992336c9d115b616c42c18bbf187623cc3368f6f1cc230fc5be88e5067a185433ccdd9219919966ec86588b07160c620868d13a2160c26b8c40841b050c10645839e4a160c5988d31187d160e33c864b187624dc33285a71882298c35682432092508c61e85570b5a42d426d858317e60ef461846799876259462086930cf125964e88ac3126f09fc61d8c3f236e1f147cb921315b5199656189d08873066416343d388720f4c7f74071906e01c46988665126e24243098b0709c2136c5938b1f164a2c8c2d69005143241e49f387d704861d9c3b88f770d06173418d4665926e2424854861300562b22038c909156e01c46988b1280e318240388bb109c21992038c61309da51043ec87d7209a3fdc58384ed114a22a4309864709b62eac5d784310c0e40548958175096a01c406982811d0924de337835106a63c8c1a08973203a2a92484c909180a233434a8acb12123014466893714a21ddc6004937a8322c82484c909137d1cf617f860120c20ddc2b690e70e7924264848655138d24264668059180e24245b792a7126e2c82484c8cd00b2301c1a88615159629442d88965274123364df8983180e23344848d311809242632a8acb138e0d4ca1e8291067a08fc5288d330b461c8c48449658bfe2fba466c9c1119a271c4668c05164229447be87c51eb224dc5b7900b159524de5288f7d0f8a3d64565820b278523365908bff137e233449b8bac919b233433693a917fa2dbc5658965069e301c8438bee94e310cc4f0c4eb1e1524de18a89c715960d2c4198965180e24dc9398343164125963498964938f2eb45658c051802166c39689c1980e260e28089be92cb135c4df4937a0921f7c8028c02921344dc5f748c386ba430a3aac28f226217d63e984ae891b17d424647238fa21aac3e6855304b21d541bb4107820e3912341c4e9086a405424a9341089914de8e085368ab7184c6b784ef086a3ab229bc72311850af61a9895281930af406484ad0a4e14e4254868288e737744838e2481930af429b84730a721a64739930b0d320af429c84ad08e614dc02f863f0caa03242ad907e8193188432a907f03320d140cd828f058e03243df81c705ed14de23982bd0a4e12b4254869909aa14da408c6210c1617bc3f8455b8332387229bc621046218cc31f85ef0a6e0a5c2ad82f7218208b229bc621046218cc2f7863f256e0dac29b4473857a149c25684a90a721a0c239469195aa2cac60f92f114b91a0e6dc8dc488e70af429384ad0a721a641bd805f20960af434c863f0a4e4adc1b687ec857b1a0c003869908e6139c26a84df226223ec15e869110222fec82a8c2f09f62762408c4df11f6511427b88108d2330e461a8bf10b5a18442d090da857b44c447d84e709be1a4415e890921ee4dc452e8b2b15aa307c12092e922a92426273820b21a10af627382bd21ee2cac5dc8ad5183e09fc79193ee857b196c3e28f591f2e139c15e4691a262135426f86bf12111a0e34884250d0524264b289c0800f016400344bb84fa15ba003c4e1000e) (ReplayFast.packedGroup 6 0xf676b80b1252500e60058dfd0072298c731803d1dae147c0f4403d94c6002c6fe893d0286052476087ed1c3e002c6fe81cd1dc210040438e391da2118c8ad82a1054e086c74b4039810e38e40058dfd007a3b5c49e81430292387c760822500723b24200872f039a3b442318ee0844b298c73186db0dde3b1411280a903aa376a112c0871c72298c4388e62807b021c71c803d1c3e298c73180b1001637f411281c11d920dc47608149024a01ec4e081e0844b021c71c803d1c3e298c73180b100f6393491092671b22114475f82ff1d8107a677081cd1d920dc4561403d801637f45318e6303d239340e0803c83d3050c5318e63010e38e403d81e91bb6326c228909683d3002c6bd8dfc810f002c6fe8a63038e021c70f8edf0d46398a043c00b1bfa07247708a631cc601ec0748087016202a476b8ddb004207a476d8e830a3a063a0f4ca631cc604f44df4087810e002c6fe8a631cc604ac0e48ee1038e07843f6851f027624f476b408794c6398c09580e9001637f40e48ee10376393437886f30da241dc03c80871db63a0c28e8edf179a3b441c183d707da3f1c6ed408780f604f4136808683ab066c76f408794c6398c00589831bf9002e0058e4d0b6e3b1201ec181183900c63978e1e8017075453180871c72398c092800b014600f40f481e1231645e494586c7044e3b0483f8303057e00c474b41e980de298c73180a3044907565318e63010e38e411e81250016028c01e918b22f24a2c36390730dbe1bbc0f081d51d8207a41818eab00623e9c74b423d824a028c166928a810f002c06b8edf0332065c6ed823d238a2534043423d80163b7c0cc8a6320fd025615984d08017298c731882d012a38e470f8a631cc604ac00580a300f64cfc1509179047a41cc0e582cb0dde3b8483f81e10a3a3b6c09e826d802a12ba11eca631d921fb4135813b25023aaa04aca631cc601bc0518095044b1a7437740959c3e298c731812b00de028c0f0924314c6398c70f812b00f61b4c36f8079267e3eec565849505fe114476d8ebf1d81002e0a68a631cc602446ad8d57012a1b1c36286d30dbe1b9c005821d044a38e40e781251f762b2c1a3861b047a387c03c933f0e3e09b211ec23d1d82298c731809500163b1415491591d2e089471c86c70dbe3eec09280a3007a00c440f42a9857e3f32018c45100f600c43598499212e3b6a11eca631cc6025436386df044a38e456582cd03aa089e15c8ec4844b07dc0058a631cc6025436386d31c3e04ac99f82a1044a1fb409d9280844b298c73180951c3e04ac36386d3267e0a8400582cb1d8249a47e68e9683eb0ec401a41e985a22b2a005ca631cc601bc04a800b1d5607d474b86c70e0208cc0f982270c3207a40fbc8d31d8907a636286e70d8e1b4c5318e631ab6355c70f812b019e01e499f926902a6055421981e906924ca20faca631cc6025436286e70d8e1b4c037820703ea387c09580cf00f24cfc0a9827f0c0e0bfc1a483770e2e0aa20fac1f5057e3b120fac2cd1fa238e41688ec103ab0504189400b9d56298c73180950d8e1c0436f88d71d2e2b2c71c81f703aa002c06782251c3e07d411e41f794c6398c04a86c70dbe2b2c71c870111ae3a5c09581311c3e3b040fac2bb1fa107565318e63012a1b14373806f0d8e1c0475588d71d2e05540a986df159638e467b86d3029a02440fa834703aa139c3f68371183a0c5c15b8fd11c3e01e499f84330c0e3b7c154819b0e2a376c3be90010fed07d65318e63012a1b1c36f8acb1c721c0475588d71d2e3b24567823d0d9607d40fb8ec514c6398c04a86c50dce33dc03781531dbe0c6c0cd87331bb6154c3fb943924952b3e09d82e11f563b12565c12522f52b0e31f8ec09547116c28d911a951b16dc83f4a73802a3b12002c3d707d20fb40cb8ed71d9e3a0c70f80b11d960012528c17f1c99241e2008ed091a7066476f47259ebe1c9237acf0f26a9119623882b080f73b7c03d83b394a2398a03dc5190dea39340c281831bb6387c03d89071bf901ee23286f51c9a076c1d98e3900f645c48a48fb311a51bd637a8e1f138f066476246f589be271c23285dd09c2146437a9220938f02a40518ddb230a37f237ac6f51bb6066c76246f583c21bbc37280cf054203a40a681db010601a4539819c88cb13841d98e390a3211940dd8e4d0dea387c09580cf138e066c6ed80a900d248840f082a11d2929ce0a983150689271e1d98e3908ca260e0e38c1c8deb0ecc71c8465038e1a8e0cc8c1c88cb076c1d98e391bfa119472686a303321bd476b85290a72075400382e120fd1bd60cb8ddb076638e47e8819900de1bd42938ee10e8604c404389c71d811bd66ed85191db604cc4c18fc68d4737f42328e4d0146146470f812b1a6d11961d98e39030e06f460e43b394c63b7c1d98ed70a723b6c2948ee108b6398c092851908c2387c06690f50db61bbc0f080530f4511860c181970d4639321d9c3b31dbe065c6ed83b314c6398c05881251dbe14640f086ef0de21b6c67b84652512022476783d707063b4437a8ee11046118237acedf0306149c7268acf1db5119676f806908c3060c72643b394c6398c0588edf024a14646ad8d571c3e03342308ddb03c23f2437786f10db61b4491b9251006e10c4166861b04fa181c37c8761000e124c22583b307ba)) (q (ReplayFast.packedGroup 6 0x3de3138a930b1d03066d08e7e815f02bc4d980c10b0620ca060c0c10d1a02bc4d9897b018227cc07b8103131a0386305861d0c9e0b8c95b8365061a0a3c89880e108ea0bdc10684ae820727d40c7827f0f5e1cc49b3850f256d03de4bd80af069626ca060c0af170902f613b82410cd102be0c780af099e27d44f8859b12f60d7c4d085ff13e6258c781870d0cb102be0c7883713ea030405780f71386168433087cd0aa6040c14b8335067225ec1a3823f12c602f413b87228207449c05e40f793ee20dc06089f5100e25ec2d88eb313ce063c2ff864701ee0d4c4b191371fbe4e8413b824126661f3425985cf04a219a207bc837018227d44038eb313ce0f5c0c789f712f616c42ff835312c623d413b824126661c3c13840af93ee063c0b389e7029a2f0c4e18beb13ba058c0af8653100e44dc3e2877d084215dc057824909ce23b2060c9f5031e0cf44b191550f9a154c05ec963131a27c4978897a815f05340b3912b13cd025e06f90fa811f149c8d840878c7e154203dc0d7023a4b4423240739c0a01cc0c98e1280e7381403d8dff1be2023c0398ccb1bd101ce0238deb019a00bc0928073059a4d0407f82a1010e1b82039c07b1bfe012c70580471bd6017418982a122b6117c039408f815e342c0024087809237e400d80870466025a043c04b1c16011c6f5812300f637fc001902b076201ca03dc049008e37ac3dc808f017a01ec0438de880f703046e9802d0096382c00e80f702de01ec1d6839d1c1101ee0478049008e37e46f5812700f6034c6f681811c0903de0c68e1281830654702408f811e02f6150801b27da37a41538097843237d2047c097017a011c6f580491bf2025c0608729011d03060258e0b1c1a0ebc02480470f721f8c6f584631c2a117c7078df9046e049c0018879205637c42988895082a217c44640bd9c1a012c705804700920bf41788deb08c6385422f8e0f1bf208dc0938621011e0bdc394828f0fc221e46f88531037220fa04bc04b1c16011c6f5845f1c1e0174228846319c63852043d051020501ee11b82d1195d01ce31f8e0e80a700547cd40059dbe00141d94021817a4e1a002cec5000a16dc726400b8642025a002cec503aa07dc00580051db601ec0438ebe80173b0470f80cf1bb601a400585dd00e600b407b8e390042030476781c3250e0e540f486e902aa1b1c1cc814d1b623b5c03d808713e2277c02984e91dc107a601f80cf0da61b7c35988c7060203fa0e1c6bd03861b7c56540f7829a001476d81db00f604f407b40c19bb605340028edb03b6002c03d8d5d018238e409e803d01ef12bc00a819c8183034c0028edb071e01cc010800b0bba01ec0438ebf212e3b0470f8371018203dc07f81c3250e0f5c1d041c39b5e1af207bc0d300d21b7436d8cf70da21b9c377928702aa07842748ca68183034c0348101233a456c36e84330c0e33dc373844b2496054c9e28760810f00145398eda80e7002c039402180160084039c0a90146376c0398dfc80433b7c4e38020807b050c97e911701ae3f447e084710bed00860028edb0016387c06780791f921b3c37280211dc220b428f8dfd1dae011405d80731bb601a40aa84e90dfe017c09e8e388043076c70f80cf00f21b3c83986db0dca3b7c36a802f000a3b6c0298ed7004200f4034806f1bb637f405a804503363bac83f403d800a3b6c00585dd00f6055425880931bfa101c7688879007a2b2c71c8829093e45d40fd403d86062b0a010c0051db6114423b86ff1c71001676281d51bb602a42db8e4d000a3b7c0cc8e1f0042148476b803d00f21b3c83980538806274201ec4931d06125424e83e50706100c7688dfd073e0dfc018d1cd22f1008670f80cf00d202a400284e70926002c2ee8d5b1aae3f2491081e11f8e48ec01e8449088a1bbc37985a51da21b9483b83b102a60554252824304fe0ef422e80f70df50016005800508a23b8422d8e3925fa115c768851d0926076c0108ddb007a393487c8a8c80433b8428e800b0bba001422884571da200840f086f10da2116c71c92fd1c3e124c17c8e4d00f23a0c8dc8ede804302c40518ed7080237f2002cee10a3a002c2ee80051da20ec401a84a5016202a43b98ed71bb61d2c01083811d9d0016770851d00163b7c2ee81db007200c471c80051c9a061c0604005938e387c24980cf007a376c00280530162420c76b80211d05001624989c7007a376c70f80cf006a3f2402a8e83000a0e0a01ece1f019e002c2ee80a91f8e3f241eb83831d0500c6230803080731b8c36d877b0dde24dc252400b801637f40f48ed7080200e476d80871c72002c6fe82251c9a070c770845b14c6398c28e803d1bb602a40fa8ed0844b002c6fe81e91dae298c731803d1bb600e476d80871c721004768845f193614742018ee083d300e476d80871c72002c6fe8a631cc608947268f8d154607a2112c0391db60edc5318e630a4200f46ed80a9010e38e40058dfd03863b8422d8034807b00e476d8a631cc600f476b8521044900f60058dfd007a00e476d80871c72117c4834225807a002c6fe80391db6021c71c845b1dc2070c7268a6312ca398a01ec0391db6298c73180871c72049411286db0dde00f40058dfd044a1b843a2802108023b3c1c08ed0844b021c71c8a631cc61cbc7dd8a511c3d07a622f82ed1dc1) (ReplayFast.packedGroup 6 0x84617f827d0c021f643eb87190e421a948c782ab05b21ea47be91370d860842112c3510e7a0bfc13e86150c0216b4802908527423b943ec87d70e321c84352918f05561ea489b8211847207cc108418790ee22544938859246634bc6ca4049801a007402486010fea18541a8880f0b5a4e843f5404980961fca006c621044a0a6c00e866f00920a9c006818720090a9e1ae82ba8093007431082250536184400e8049008e1fe414b82f70fde0bf43dd87ea8537076415d835d101d0896025800b003a0894126829b124e131c030890b0e82245a14dc01d0096093413f860103f50936194887e844b012c00e87f30c0209fc40781fb8c224b5a0f7c353108d012e0fd804a835708f4721404b8356012c00e81ef11822224425900b030f1f5c0c3882083df07bc30a8285232a222c43041ef913e225442380610e5a224c2d08585111906ae0258017003609320c3c6a50f21012e00590b3030e0cf400e866f0522012c02292c70a1607ec98a4187801642cc19e801d0096011496384e7030e20f44308813257640743ed889f1faa3c0c4a241878016443c1a3801d030e206c42b88590b463edc32e4187803a012c00590b3008a4b1c27392bb044a1f5a07bc2270c1a16e48d94065950646ca008c04b008e21341a3835101ee1fd2005c01102b6057400584e7029a00740b7806511664f2c48d406589ce0194460829b03b101961a6806505961444487416f960e061c41940738c9a005c00d85ab00b709342a540118016139c0a6801d00ba016c0398011100a203c81b87d70efe3fdc40984b9068218241de90e50ffd01ce273814d003a13040b387f92796213a005c22700ba016c02580470016076c0bb817d00e605bc0d5816103de12242a382b7100505be0258045008e05bc7138f2b1c7e3c6c70380670142033409184632312024a039c01d1092056c337800d86a60a9a005c01d00162124005801d0cde0034402816705660dac03942b3898a29ea039c04b008e3cac71f8f1b08c63e04401400d8016053400e82b3015e0994400400b829a0074113804b008e4c3c0ae815b068e002c45d88b3091222c421a8229084a22d2005d30f02ba0534005818710660d1c00e82270096011c00682d10a72122416582be801b0d1c48d8857063e17242e990c880174c3c1a3801d001641243ef800d05b60b4403942db80960114837400d801a1a540fa400da0921f7c00e800d00e7401448b400da0921f7c00684eb200a249a006d0490fbe1cd47fc84b680174c3c1a3801d044e0124022804700e6002c168910705b60bb475d8e451c223a34092800d0b8a3b72176c01d09d62a0c8a891b310ed0b6e883801d044e183416d84eb22a221da16dc049008a011c75d8e451c223a34092800d0b863b72168c34700ca24bc13288fe80e71eac417400b8a320b4400e8045008e01cc7478e47014604940f086ef20e6002c95442d1803a089c02580470a82122416587ab10550b2e30990e8857f0194487401d803a16fc113401d8566007215cceb105a23b9a159c425044d07ee31081fa83eb2a0ca11401d85660ae4113805d0096006400e804524de142421084e528de110c2d393cf0c9e18240fa82e305b60c4a15cc2b924de135c40142b988a251bc15bc04b008e2cca159c903126a0acc49082b712a225044a1903311d10ade1598921044e104c15b84e311d2240c1de85a7279e250452b8084856f006c30688410432221c4a0820f1d4d0ace113805d00320074159850308420adc4a885a709b64f3c1cf890328de03ec9d942b7844e108447482b30a06244427389350826240c3d0866085670f3c53d42a990c22514111889e854f21941a6884a83f7012402381fa84e3090479e4227844e01140258d0b2141089e2dd84e70d32089c32a868d054e0d1c159903304e2071415b804b008a102c85c83b90b2a0ae448b88d105524504859887485730ae48a184b48573174421a86771fd2233215bc4e71242217447442258d4a08943c88826844b1a942ff865704490ace02580450a16205c25f840a854f16ec34c82270d1a1954153805d00b607bc0d684e7056e0acc15c82bf226e240a15fc7cd0f8a154c7cb82bf10822314024879d068a46d445142bfa6e6221c420894125e2219215cc2b90f8a3d647cb9037271a4e9c44d81d90c420aee14b886685731b0c3c880f4856f16ec34c82270d1a0a9c02e805b0a1607ba159c4e700960114819840b2172165419b82b31292245c493806103b10ace1548935124223a48148910855318442d690371c5222cc7f488aa854f139c153805d00b6205440790370fae1a943c887ea854f139c9f4814d02ba056c153894927960762153c14d09ce0a6c49088c520ae219214dd3cb206e1dfc459427189ca205a128c903119223e44578827132e23c209fca351c4503de00b801d027e03da119c27f04c1089e34c85bb0d261a3447f8951128a24bc113890f206625142d6861111c20a6c281891a844f16b4025804508160ee41e790c512350896856882e841b01c447041fb861a0c8a0fbd0f7185d07d630e8689226907068c281b5038206720f4c5ff226e1f2c3b19161209a4d0480a41d588720b0a0e1c60726c906061e7815d0a1611020bcc50b25a905be73d81791bbd057e1a0866a824f1ccc3ed90b08207182c8598b5b067a233c95386531021))) (q (q (ReplayFast.packedGroup 6 0x112a262c6c316b912fe59a8b2b098a3d0425f44c5965613062198b60897f2cac59a8b5314ae0e641de84bf0a36350225fcb3507422cac1cc84b11e6a13943498f388973090c13f83990a8a1c4446e879306de4f1225bc6151c9d08a61a38228895313ac057449f8a5a127a168c42705a1127e2938006891343dc4d642839572127c55d84a9157e25c42448ac7096e2b14a048693157a13ac14144b792e2127c55d84a9157e122456381d90c2213749a48abc893f12dc3498ac5157212a455f8489158e127c27694790f8912de50284a9157e122456384ed05062b142548abf09122b1c27686130f8612ae2d681d88507122456390b5160e513426d81d915722af42d68282895312a41098ac4895312a44058aba89531224563897103ce03242548abd17d62ae2254c15d09e1127e2ff90ad140912265c78ac10d1a122455e8059157e2aec2748ab9092a42ec55b849b8b520456428811504f112264b8850d256d119605e909f185d118e3019099089511860388c1885bf0b7c84e445d9b4a41e2141c4330aae184481b8f930fb21f5c45288a9162624ec7fb8281050644ac52484b485cf0a3c30592fd0bde0b9c7dc445b8c4e17da224c13923b511160ae83188883110428089bc88832b245fd8441088a2fda159c33d056511162d7861106a62fe47f387d70d4a1e44527444195922fec5fb86110d26169c220890902d60bf43dd8a4e88831144038443d8c160a440c3943c87a7090c33443b38192500205ec3b307a602f461c443986c6038205ecc3714c202f47f08bbc876702f45de83d318720d341d98343165e298497190490fbe401461a43b3876602f45de8a6107a63f8461c43d38a02273a1d9c833186d02f61d9883314c230dc05e83d315b209dc14885a304820ecc61c8353082b1c8c3c840bd965e105461b8601017a2b6220ac20f18650f4e9bf89ce87672b641e98c390b620d0419e8c37165e298413b906116f60ecc4e743d385c60d844e743d18b9a17248f443cba08e1e7a1d9cf7d0f8a3d647cb86ad177a407c40c407f817601fa1cac5b123dd0cde8cd857104b90ca6142831a864709dc89643218a5a03220c0d19b2089002e00581808207002c081431980160f4a18bc00b11850c4e00588ec8607002c36b40c9801603220b4c00b02d10be60058c0885e3002c26642ef80163a62176c00b22650ba600584aa82e3002c0b842db8016398216cc00b1e910b4600586308597002c17742c9801648620b2c00b02c90afe0058e008577002c86142b780160ba20f1c00b03c50ace00590268557002c80742a980164022153c00b1ff90a6e0058ff084a3002c264424d80163eb2113c00b1f4508960058f528423002c759404f8016013a106c00b059107ee0058dfa83eb002c8c341ef8016370a0d4c00b0879061e0058dc081ef002c66f40738016366a032c00b1101017e0058d9280bb002c6b9405b80160f2a025c00b088100a60058028808f002c02f40459db23a22000c68d0001007600e8f270a423c8200ec51d1e39006e78f83d11cf5000619e800b0522182c150864f10a2006c22884f90dee408c95c86230002370c2738475264a413c2e19219030602bc023801d22b60112023c8b91c31011671a85211c810076718915b1c85006e148860b0b520b8c1b083c50c9e18743469093065500663009055086a191432d87cb0f8a1df47cb87950b020b8c1a389c50d02361c4d5835f1331005e24d81dd0a490046275800d8f16148a005c011001a002c00b80190036079c401401b808a011c6524019801a004400b84ff1005005e254800c8023005c008800d0016007411380190a7a138400d4019801a089c20f80170016017400c804b00ca03ec436800d044e151c0fa404b801a089c00b8011003a002c00d85430a8e0ada00dc045008e0744409880117d6201200bc00d044e14cc2978529056d0046006800b26d50036008800d003a19bc00b84e309b6006c025831506ae0944025801d0022003400b84e309b6006c30a805b122620cc219883106860c6449281a910ed016e00e8011001a005c27184db0036012c1ab85a70caa0174419869306860c4c0b5820d214e21d48548904809700340258837115d012e00e8011001a005c27184db00360d4402588b51156429c459404b906e003200dc8951122223444981ef214d005e583800c8023005c057800b001a005c02e822723b6012c00e805b0c2216b4209801110022014275801b0926125433288028023002c006801700ba089c8ed804b003a016c326866f0826139c28b90370fba1aa403984e30a46124c40088050ffe00448534073801a005c005805d044e476c1fd801901ee03ec0d0819f068201cc42d405b80ba006426d80f701f6067c819885a8097005c407401b9f2a19ca00bc04b001a4ea40058045008e07442d3864d044e005c00d83fb00b5012e0068049960e064c419400d80960034024894503f6061c00e41fb801a204a0c3c611110621849e187d71eee49cc4608621054d0126006801d113e0d440258883128a40143ec87210552519a006c04b003a0034024824d0c022f7413f81fb11350126025800d003a012443f886906a2421443d4049803a012c0068049030e1804108889b003a089c210888d108e0d4c7ae4211803a18541a8873d044a08449d384e709d6245c0ec8a830311) (ReplayFast.packedGroup 6 0x3b9c789809f027206cc9328d85027e246435e808907ae04ec1f592fd06de445a09dc11f1dce3c4c09a83b1005a010c09f902b0daa02e4728809f0366469c71292fd08a204ea09fc11f05d504ee78983b1008600b47738135229904de0c88f16823f027c0d98d85023d0466135860b233e1b1c38088d704363a8205cc1df013f39d404f80b90232423409b897d1dfe04ec1cb41379dce39d405c8447023304f405c8519013e12ba05cc09f1cea0e3405c8f050232517472884071c0a34dc0958e25027e37ba08cc0b91e0a101c05c8f05026e3c4c16f8e75013e0e3400181191f2235fa09bce751dce04c405c8f05071a06fc72881e10dde41cc20391791c0902e61838ee7026e06fc72883051c4a39d4095813d071a0784377907324f63c34970804706ea381405c8ec4860f18fc09b4305813e3e4477f863f10dd04de04f8e751e2604cc182813725fa3e446f7926d03923bfc7288e05103e09ac75882e510dd0c1678983b11cea010c04f838d1c4a0464a2e8e51019e3f249d18f1707da067208cc11905d73b9c11d830682333c4c712802f1cea04cc947409f9cea0e34228847709023c4c782813300860ec408c8e25005e0ea4773832d0832377422c83751d8a3c5c04f83eb05d612843ba830524890fae1d093a2860f0c1c750409f9c4a3c4c1d88d8507ae116c9d183e507d63c3404f858d1c09116e099867509411166846844b8b8641fa20cc3a91dce046423b84811e0a39d420c8447a11a0dd42e18ec48833389478983b108a23c5c20c93a307db0fb41d0432d87520cb220cd083019e061472843e1830a3c5a1d4cd850a22047a1cbc373009e3b1208cc48308fa361406b82b102310e3605880a31e1a100c7024119826e035c23e8d85065a04641b7c45b1fa10cb60e58d7e85bf0edc0dac3ff1e19008e1168fa50f7e008c16f931280ff36141768ee7036a16d403f41b5836a3bfc2e1836f00090cae0518e05230a02c478683e91e2d03fe01b8e3d1cea3b9c09882ff01fd0c1e773823705e71efc75842e18086000c2038f0483eb08ec94740659e1a37740a280c30e8e34fc0fa80651e0a3c0478983dd0ab23894151c18d1e2d096e93a8e0483d339440efc17d1e2d073e6c791a6828f051c0628046835301bc34d4169816246ea09fc2e105ca46d47e84097834e025a076c0ed188d039e18381dd06f102367f38e3b0ce500960428429010a004c21080250c9a138c2bb839b05e615d2012c4b1010a004c01280ed14ae27fc2cd86590f8a3e5c4ca898124e626ea012c421078a16a432985770116092c124851703520094195889d00c618e430f862f091900963298577049609240d484210b523d7c1d48481205e44f40148197030a039a009c085084203b42d48b7103d20f840099389071e10cc52b8025011a112c09f8495190a1d5c544413f98ca1d5c53b408d8eca1d8c42987cb1ee21b0c54a402594ae2d4c262883b1681004e04283c50842023400983ed1ebe506c20581b7039a106413c863b0545004e042808d010607a41f086530aee08fc00985a9078a056c0768b710842295c1eb902f285e06440cb901d04b6139c0128335039a072c22384330c9204fc54a8a77097628ea09fc20f1d3638dc74e8e5b1c9237cc7b68397024a45cc0ef918b0e0e361c945402583d2021421083c50b5250bc80e83e10ca615dc009815b01da2dc452b85e50bda17e414f832d02d20e3420381cf0bd2009432f89010b82111c09f8dd527722a22223d49f16b9096e0f4808508420f142d4942f203a194c2bb815b16e2506c223832d03a6009412d8b53190a09a45444447810a506c0f483e1088e0e241d5444783d2021420c86530bf5106613c885087c3194c2bb82490496056c21085a90a2206a4a0d83131ebe0a7c089902f1b2e44f20f4c08516e207a45a98c8517c2166c3f38afc83d302141e281e90a22412c174825a83d302140768b7114ae07a41f08bed0506166c32c87cd0aa64bc452643e187c2524458243e18b361f9c57584e921d640d450941e994ae12c45ae8b1d15422d04532859b26f209141a5943703d1096e21083c50b521034a0d85e7080a3d7c37e902f285e064473640ed84b603b45e38b350c0a166c13f8ae106964fc2076c0ed16690ab603494208503003c926425b81d631320afc75f083503b65358837189a3df43e6855325e22b82042c4bf010a03b4626826914d503b604280eb906e1cda042c0eb010a12fc25880ed08a63092076c5a70d2e057c12d40eb810a12fc07580ed088e32fc612883704b7297427a8bb881db12fc1f0883714ba0ab45dc40eb810a116460c84bf11c6239c219860514ba167c10787b708c61e4c3cc879b072e0e4c3be86a90ece1c2c25a844d0b020f0c07680eb0a4a148c05884190be61d6c3ac869f19ee0a043589289046a096a22ccc19097e13a460383a108b20f8452e820f106e131c81a8bb8898f20cc02480150436397222ccc19092614741aa83e1984a507c1078a5c86ab1a4c58388330092066470d4085886612fc30285550c920ef41aa8f8b1eae2d8404287930f320edc28d877d0ece4c6c1f084c700d203ac26487790dd6129422c948b02a513260568d70897f2cac59a83bd14ae10cc25f851906aa3d5c5b08085015a1e4c3cc83b70efa1d9c98d83e1098e4cfc6b886d4898f10cc1cc83e1025e)) (q (ReplayFast.packedGroup 6 0xf2010c021005900ee31f8ee680730644032402d800638f40048e25005a43b4228863f22b60a84004821b045500b678b802d1ca2000c71e80091c4a03340c28ddd0c7e21bc83f8eff1ac6381493a86c70da61b7c07f402d801205340ce80091c4a00b478680031c7a0334091803908a2040437086c925c2381405a82e880733e6c75f827920fd00b60018e3d00123894091802d1ca23c5c01c81db033a0fa48c28e05014645e48c5928b0d8e114436988c705fe3afc7734039828e39d2016c02d08a200e401d83e11bb900ee1eb80031c7a002471280cd0246040437087450dba33dc94d8e051e2e0f94780840107023c1201cc02d08a2000c71e80091c4a033409181010dc21d14364883307c2377493a8e05080610048118f0507023c5c78084e50922059c0ae862724b20d9477f402d9e2e05f475f844a80130a8c01c80031c7a39d40048e51005a146401a9267059a127c78b402d9cea00e4273804d0012394478b81971bba00b4789908d000638f401d845f07fe3c1201dc069000638f40928fbb233a1b742588cf70fee0f5c01d402d80d202a401680031c7a034c7898125007e063c7e392dd1936499c0f08455092e01bc377928f1e021b941ec839102aa054c34d84b504860a1410f820903f101be78980031c7a114422f8dc91e09013601c804d0a4e3c5a026cf17028612bc73a80031c7a060c72880390286023c78284511f761b74370819719ee1d146ee87f707ae0e841c08f00807339d40018e3d1e3200e428c851f0a3a3c3478b8f130306050c2578e5108a23eec0cb86dd1bba33dc3fb83d71066020201cce751e3200e478b80031c7a060c72881971bba02a464d882324ce1144782803d859a000c71e863f045e0ae201cc0031bc63c4c73a80031c7a049401c8fbb1ca200260c18f1680070224001803d00120134037854f031d01be2128009007a063a026c63f000639d4773813106ea3b1409e80031cea022478c804f1b720afc7868e051bba019c3a140098012000c73a8089009a3c6201ec009000639d40448f19007a013628f851d1e1a3c5c789813d235900f6004803d1e2604f4257803d1e26000c73a8035027a18fc773813106ea078476286ef1b720afc839825b1bb900d605880351e1900f60018e750266124c00480891e3200f49d18f171b923c141d88457179a1dcc3bc874b0e9a0e9c1bf91a900f63c3201ecdef22623f42004cd8500de0024782848508fe013401e93a31fa2035c30582b10c8100f60448f19000639d40378f130a3a00f40c7404d80123c1423f848501123c640018e7500de3c4c28e84511b0a01341eb80971e1a0f9c1f281a3034a037c1588724812f04cc0588f8e809b0134004c0031cea01bc789813301123c6428e8451076212943b987750e9633dc1c083a71e020dfc00480971e1a0e7c73a83d707ce34646ee409788a201bc78983b1000639d409980891e32147425287790e9a01ee058841a80df000c73a80891e3201bc03d851f1e1a04f40018e750c7e013c831409381520cac6ee406f800639d46c28131025601bc7738e25022e0b7203dc07b1e1a04f40018e75012639441ea893d1c09024e01e80af000639d40dd8e051e2e060c0c2847280f7114423c807b1e0900f60018e75007a38940958089084a153c23c8f051e1a1464228807b875e000c73a80891e3205a48b986ef07ae1d2c94c92831e020dfc1cf403d884a3c3404480030a9e11e478283af008611c423d8e750162153428c8d8501ae00f41588fd1032e045c77382b51bba01bc750802d03e901be09e80031cea3614098812b1dce01ec71240358152028c6ee8e05083e4612018c5391e2d007e05883b70069000e151801f0062022400181e91e26389409784511e1a0edc78c851b094a1dd467b80cf1e2e420c0c893a31bba187c39c83d723e100c600f8f13011201bc7288f17006206bc0c68e25013a04bc06780f10da6024c08f403180621122049c1af012e3812037c031034e1122001c09f000600c629e8f168007027c00f8f1300624bf4712812f005e457c166920701c632b472880891b0a3c342a483b70196000c702806f014e024c36386b3032202e46ee82cf0bc20b9477f81191d61032e01892070196457a04fc031003e3c4c0448f19013e3c3428d80ae813f1124018ccad1ca2007c78980891e3206bc70282a31e2e00c4786809d1c4a033c789812f01e21b4c09b80971bb902769d1815907ca0e0c20840978d8e49d2026c3831e0900c628d83b7014e45e40af86cc803f007c010c53b1e2d007e0268021012e394404f84791e0a114478683af003e06bc70280a725c20fe401886c51e020dfc67b8f1703223774948839e803f022404f84790042420400f840f016e027208fc1911bb9027604e840e8043027c08b8021013e045c09a809f08e211e478281171bba047c71283af1b0a04b431b85e0825b00b477382eb025a055c9278e04826b0584786411f813e045c6c2803c819702dc6a5409f827212ba044c09f011214c423b90ec81733b9c11b91a31d61022604f81b3011202e46ee80ad1e1a14d422440898112377405cc137013d022608f8ee71e2604d404f813903660224782848105be4a7c84880cb1c4a02e417082eb0d6902e60168ee71e2604d49d182e1080e0bac1c18e050d5e0f5c962408981723944034802d023e) (ReplayFast.packedGroup 6 0x2dfa037c0a7174a01ec5c3880b00de2e6203dc087174601ec053806f1749029e28089a2810f2e8430b8557160e1a4c2d3807b279e136c271883716fe2c345c88b7316ce181c13f90bc80f72e6403d8b911346021c2898ba4810f021c1098ba2810f2fac5bf407b97324d7c4d1406f80de2d9c0438b9102ce0f3c03d8f7f170e2dfc2768613092a02d486b8523209a104c7cc83a30812142c4d1408789d6268c0438347067e2dfa043c06f16ce13ac9b980f5161a3df43e28f59010d01be0538b7300f601ba053c9a302f201845c8406f934642543e28f5900de2e442758087a06e2e8203dc5ff16fd01be0ae90950f8a3d647bf8b8709da0e5455740578b66152a01ec5a51ecd008e0118ee3019a008c2e385a9052239cc19c9103011e056c0b384e500ad008e03780230522440c0668653007a0ce48e5858b0b2a092c13c80bf0b120b0c31f862d011e03cc0d1403d80de008c066829102b603e40c1817f00f600f43f8836d1f86486c2c482c30c7e021c053403d82b601bc011816701b2033430586531eaa0b8c964832f0662110c1c5854b07122152011d26f0c3e0834305829103de194c0ad80ff06da008c186803c82030a440b9860b0ca60cd419c91cb05361654025867f09a103ce02580dc80df03cc0808f55000245dc88181a500de3882080c2911f5e162419c40f381e645dc0ce40f385223ebc07985891f8503fe898836c81e7056c69240f1849600a2066c0cd01c70c4407c88ca81bf16fc898409f813e13b457140cd884e011a065c30b008d031e30e868d272d02e63088884816f1a2485a40b58f961f6486a40b18ec21d8c7ac87cb21a902b69b189ba8153056c0d140a78306058c18182ca8147130c272401d803a39e473b8e7c81430e144ff409f95ea13a45754085810a307a04ec097028a02660f68046812f1a64212808e8127084c29d80c90a4e4adc2498429012e13540498c79189a309485d8c8a8127202c2148699092612b429385390a76032404b84d5013a027c95b84931e0e184c04980bd088240043c08ff9209a1f74234846701fa0e8c42283470132011a049c4931e0e37140498db90b5a1dbc1bd940e813f314c4848c2d2176317204ec0970a76032424984291392275c4f690bb13f1025e04b853b0192124c214880b09aa02746298c5d12121304616409d892613bc78380bd181e2d8463840978a76032429392b7092610a44058c4d184a31942188b611915024e63a8c8721763082047c55100de153a044c613086a434c3e2865d0ada15c48624081892a184c2758f990ab61dac2bc941680ff09fc0e1406f89fa01ba03dd2fd22920672037c32100de13842958527093e135403bd131005d01be19084d500de02f4323849f0a4e138426f852b09ce303c03b8c531e0e184c57994410fb61f64429876322622d24638860519520e6489482a519d901de03784d509c213ec4f6406f8a5a138427b80c91cbe13dc296852b0a4e1afc06484e113c601bc273843520023fe43ee94410a5a14ac29386bf019213844bf406f8a5a14ac29386bf0192138426f89c880cb0d14001404b897a012a02bd4730aa202ba02ace6f1e660eb479d404d91ee176c32e403f8c9636f201ec62711e500ee18a8ec28073162c03b40378b3a031a01ac621114d00c63248174805f322c0128c78805b2ca45db8d8115a5008601289fa8013187c00a86408007000c00480931ce900260018f170322377405680a11e1a01fc702400380423c4c0018e3d00123894066802d006a381401b908d1e2e00bc24a81911bba3e1c12b402f800638f40048e25019a048c07880211e26000c71e80371e1a0edc0048e25024600bc01f86d5205600c477380f3046e0bcc7504031800638f401f80091c4a00bc09180211e2600dc78683b70daa40ac36786db0062117c7828451005a3c5c8468039000a08d47588cf9045d00de01a8e0500423c4c0018e3d0012389401b803b1e0a117c40e403b806a00840018e3d001238941ff8de31e2e027437f4037805a008478980091c4a000c01b8e3c806b0084789802d006a3c6428d8f0d0176147473a80031bc638f40048e25019a048c017803f04ae1b7437086d1007a00ec815403d80423c4c0018e3d001238940668123093a03c201ac02d00423c4c0048e25000638f401a80378932127437f4035805a00842038f0508063c348468f1702fa02dc72881911bba00d401680211e26002471280031c7a00ec0668123005e00fc03486b5006e0dfc02b403b85d605140234037805e4b3c94640358042000c71e80091c4a048c78093a307ba073a016c0211e2600d478283b10012389401680031c7a03343d1403580423c4c004802d00623c5c9d1838307ae0f9478683b7006a1d6c20b403580423c4c0018e3d001238940918e8a8063000c71e80090dfe3892016c0211e26000c71e80091c4a033401f8de308be3c14016803124f206d2018c0031c7a002471280cd024600b407886d90ef600847898055094d00b60108f13000638f422f8f0508a200246e493a28043000c71e80091c4a048c0168519004239d401a803103c21bbc37886db0da2494401b8301007500c601680211cea00d428c80031c7a00247128123005e00fc947803d00623c3201ec02d004239d401a8519000638f40048e2502460ebc78281e10dde1b6c397925108a2)))) (q (q (q (ReplayFast.packedGroup 6 0x4acc435895512b208cc4a94049806e2da46988086806f34c401b804901d600dc00688370c1e2eec17188ad18560d1c0bd8b2c809300dc0248b69017a13ac69880a516d202f41a6920f069a090c5b480bd063617645838d0309c61102052c837162a07645e08157206d01fe121834d1a06428c2ec9192809300dc109818e806f2dc401b800d106e1a4c5b485a7279e2c1c1d08833033205bc0248b23162e262c5a38b37168a16941cc82430dee00545a5834d27820d547298e2b077e3052024c04909ea2da40af8c7301fe31ba024cb69175e2f4c1cc820f04363a9201bc83700fe029405b80370c12012469880a5001a047c4198b070d260084004801503260c3c02384270a2220d208fc02518bd02de09190a6814b003403f80370092084c05b80a5023e2c645ed85450f361c2c0d2411f842604b405740a584260ef42198649015e045c05281e9069a090c2d28213023e2d345a785551eae16b435b411f8486181c0bd827f114231ea05bc21318b62f2c349944d18ae04940f64049806e01fc00686251a6224fc0fa80b6806f34c4024803700fe429c08f84eb1f15047e1a8806e806f01fc0068037041202de30e8689127e2cec37b898e806f01fc02480370c0e10cc3248135106e01bc5f38c890f3a455c39840499a6207840f4807f1a62078408f800d016e20cc1a08127009205bc03782130c2a02bc34384e702b2423a093c2131699047e01288370aaa10cc3248213023e2c645b28615037d047e30185550972090c46c8b0a816f084c59c8837179612e462b407f842601fc05b8d31164902de41b807f0866047c05b84eb1a622c4c121834d2896049c25a85531faa15c42bc8323153104b608b80a4823f0034109860f119902de03f8d31165502160a6822880ff20dc30382a1001a084c466843300fe09fc05b812d010a047c0928c1a825b188c3c783470419047e2758eee816f084c60984f500ff2ecc3bb8282801b01fc006811f0c9210d40f781c304561a2c05b883705c60d1c09681df02f605845af83631355058684f821f0f0504b641b807f001a047c0f781c3045602dc302812d0882299c0b08a3e825b01fc00681ef04560b8c1a38837023e070c05b843509d23e2c52c8a3d0c2e09fc406812c8457070c1508025023d070e0e181f516e2307a0e1c1c301e9058613f8160838704d40e1421f8b4a076413882828387047c324909f0f02322441b8be704fe070c62341df8aaa077a0fac13501e907be69881f516e201fc006811f03de08260128b5683df082424a84e9217607ba0fac00d03ea34c459a41f58c1207d41a18fa8841314044c241f58a02261a0f7c501131d047e5b481ef2566047c05b8b4a823f2da443590b50d122a04639811f17b107be34981f503de2da4a268501131507be0fa8b69106e0b8c1a380bd03de2ebc529817b181507be218849503de192c13f8209041b05ec09a4209886212545b480f514fa185c3d341f596d251345a58b6918222da454082a118e620dc5ec84b90e6d01c621a861309da181c86987611fb5003641b800d00fe184c038813b1a621f5c7fb84ed08a22da40fa8b1680e3003403f861309da11441a686770fae3fdc03881f5886a40040fa40718c2613b41a686770fb21d8c304845116d2169c3499025279e01c45a290ab0179003603f800d041220dc5b480bd09da10d48008ff9024641e2104c45103e907e63b5904d1fee1f643ca85790f2d0036228800d03eb2dc4038400d9daa10c424a861309da07bc30390bb14e23e0c9df8f93001a434c07a837307b60f742bd848e83df20dc5b48a430d422f4a03fc45116d2084c304818f1a6207843498837204a11840f6807f14f2319c25c8bd080ff1144109818f1a6207840f488370c121a4c812846103da191c27790e31f161e045ed807f18f507b65b4821316862d345328f8a83d32da41098c6d004a31fa0f0c2130abd077e30d81be839f169413841bf8c0a1c720ddc7b700dd06d61198a08834b4bc41414035851e00d20d1c5031e2106767948f2f0a3a39fa0c2c13d0bd105fe2188603007d03c68ec80f1067505ce1a38685022e05cc9b9853682eb2d8c6da41738226043407d416b9eee1a9490985cd0cb505a62d1834b048a1e4480c87cd0f8a1f440ee85531f2e1aac12e82592676484c3ce837700d20a3411d815506121cac37641638c42194430585970cf647520b0c557291d04d60af80b7026a18745e48b0709ce2ecc0ec85a50506136c2ab85af04822f045e983c7262d04d6344813482bf1a24150831502be42dc81d415f84861a2430e8b0717920b8c27383470d02136c39a8ff902be0d8c03782ff02c20b5c60d8c43117a31ba0b0cad115ba22f4577415f93d2271445e89d282b31a4c2d38f9d02d5055ea2887da828f0d5c96d8f790eb905162ab85ad078d04fe3238f5922021be209dd3c3050504de80e89ee826b0d04001412d8afe1cc43404125869a05ea091c34d06a60a0a08fc27315e90466a1e836c81ff0d3416a40f38d32023a072c28f03a903662fc829901ca094205fc4d51f0102b630f8318812b182c04a40a78a0e02b2043c0f5004a2a0203dc59705cd01d62188074806f083c01b406f80de2e8c03d8b87010e2e9434586f71345021e4d1807b170e021c4058b98810f01bc5d1807b170e50245c884eb0d2642d45d08b73232e) (ReplayFast.packedGroup 6 0x3fdc3528a0e821b09e47394023867a008a07dc68f2231035685682771991030e4d581132692035408980c301f62ee206ac0d501862ee4086861103b1035606a8228821b08a40618bb9021a19cc3eb86a50cb503ee48484ed01f5044e0618bb9175e044c277890909d6202c5d84113975e110411480c317723f3c19f410d818612ac5dc40fba6be2ec206ac5ff0881030e28089aa80d3044c34c8c6d057203ec5a580bd0bfe44dc3e587c50ec63e5c08c8b97051e0c34034834713de3f8c62a916101d2288a034cc73021a2f6415c80bd01f62d2c54093e30516176489b87c51f2e1eac06a82430f9a04645cb830d051e1f2c3b1855310a617fc48e891f00d2081c85781d501d2113c1cc80c3182101a62d185ff04be500ca2a856500d24a1c1c99360823304341668e86822704345ec8113172e0a140ba82b915024f8c05e411395024dd407d8b4b051e0ae40018005061a31cc2fe86c30faa1f340cc80bd10a604345ec82430b863d5c1f88c10821b043407d8b4b067a04da086c6f501f62d2c19e8af505222a0413b82b90b46046411f872322aa02f207dca81021a1f342a980fb150104367be82b881f72bd49788c72818b09f49a540c3857231cc743828f061a0b2407c87d48177005400f8f4a8167362c1b88d6a803f007c0ed851108dd007e747801f01fa02cc061851102d902ce00f812908a2001405d82ed1e8a146c0598f4f036e06b40dc8e131cb23cb413393fb128d02ee00f80fd1b3e3bd40dc9042803f007c0628e47021a044c74780bb1dea03ec2de8e4708a2072c0de8725076902ee00f8f9d1c8d007e062861f1c8e04347a58e8f0266007c177804f01760014709812f1cb20dcc79681cb08de0f52097ce47018a187c3058641003e043402780051d1e09bc1b98f2c803f3a3c7a5845128e6007c7a240c59c8e044c08681b3034e06c40d780c508a23d2c7a78e591e5a384c7a2851b25c21b1c0b990771c6604bc74f40c58c3e114406282ef01f60f942f184871ebe0ed67a58e591c66033c79b93b3076a128a1f2c2ed0c810f8e0678b1b267d046608c912481471574148818726f6028a14dc33d0535028688591371535003600680a0814700340514077801a01da017c00d005d00b6006802c87c3003475443c9801a0f221eec00d260900ee006803a87b7003447743c7801a25b206ec00d01b90efe0068b3c8667003419943b7801a3f5a1d8c00d1d6d0ebe0068d22875b00347b043a9801a2daa1d3c00d18f90e7e006894e872f00346454395801a252a1c8c00d11bd0e3600688fc871700345d34389801a2e521c2c00d17150e0e0068af287030034581437b801a2a7a1b7c00d13c50db60068ae886c700344864357801a25fa1aac00d134d0d160068c6a868700344964341801a24a219cc00d179d0cd600689ec866300345eb432f801a314a196c00d18e90cae0068c4c865300344eb4323801a2b7a190c00d17390c660068b50861f0034640430b801a3212183c00d15650c160068ba8860700345ef4301801a3162179c00d13710bae00689fc85d3003460b42e7801a2bea172c00d16090b860068c6085bf003463242dd801a2fb216bc00d19190b560068c24859f003454a42bf801a20e215cc00d18f10ad60068344856300345ae42a3801a264a14cc00d167d09c60068b4884d70034512425b801a2d6212bc00d09c909460068ad2847700344e44235801a303a117c00d16ed08ae0068b28845300345db421f801a3082109c00d11b508360068a5a83eb003450841ef801a29fa0f6c00d14e907a6006896883c3003454341c3801a292a0dac00d152106960068c7082f700344fc416f801a2bfa0b0c00d16a9057e0068be482b3003449c4157801a321a09ac00d170104b60068c44824f00346244125801a30b208fc00d14d1046e0068bc4815702ac83840eb86d63efa05fc299268d02de8988064816b013c2a640a5814a28cc05a880b145d02d605a8a3b140616c405b8a31014a28cc6608429145502de00680b5147602945198a39017e28bc3098e2928c228a2052c0b512ae029451780b7269228c205bca2d001a28ec2758a3921a2184451b40a5801a28ec51c8613016e255c0528a3a816f28c426e8a2c816b14044ab40a5801a28e4276861302ba142c0bc8a2d145617fc47580b50b42076c826911f202a0d1c9514065801a0192024c00d13fd00de7ac917c801b01243078037001a2da453680490d16297c30e90b501ea24fc4844049814a00dc0068d31143a01241098b69151620cc1a081b514810296024803716d2084c30480a514f22c1c41b88330d26138c5218343002a002453e8a53017a0d3450f80f507420bf433e83991e66148408d40a5809200dc0528d310426063c21986471442181c583883709c6291454280f514aa09fc2ab861127c1029602480b709d6029401b8d3101d621ac51f8a1b04fe098450340eb8882187c01b88371066056400a8a67147e340c1a68768816f029402480371a6202dc80f8123203e10cc2759079214e428c7fc87d7096a3ddc2c08b71147a1a0450c40b7886613ac01b80b7069a41e48518ff90fae12d47bb85810d020ca450a40b7806e02dc85380eb10d628a49008a1681d728ac9008a18816f00dc1a983e2814b00dc4ae803716d225840248037042602bc052895b057a429a052c2130952)) (q (ReplayFast.packedGroup 6 0x28245038beb0362142c5054041816a056c14b835d23b24c2c2ca86210fa6407402082c90336108489e8f5f0816506c0e482fa808302d4008815b052e0d74a3d91d90312010418b8256808302d41ae815b052e476431082fb022203c41bf8fd10022168ca3d930b031202843e68553047e1f4c80f901d062a0104067819f00a60112067c1e5008d010613a81dd26460864116825d04b23ae47178e551b9e07cc02080cf05590626310869903ce10a406482fb27063f448eb411d9eea00445508a1315c23df43e687cb0aa61d8c08e8afd26be114a08ecf7515422b8480f8aeb14264c2c11f835d1602009481c90ab00d24dc415b90a4816b02d4046810d821a28040468a0d011a04740c484eb141506267ba80111416058c0f8411d802218047ba811d031202940b1859922c9047627693c9141104367ba8a12811b00447ba808d15422ad43008f7d0f961c64086918e811b00442d1808d152e2a741399006811b00442d18f751efa1f2c3e287631eb204749d78351156216b43089037011a431a08ec0110c02401c57c80110c02428c57891fb02f24f242178ef3155a2a9c5528aa9215601ba086cb01041e2a8205ac699011f079c003940080e339cc0479303067604f408e403fa87a008c0f2810c802307d4008937306c20b941a38011067a50f4066859507023f741d18172802300447ba82e480230a041b686130c8e0dec008838323f60c5c2178307037e05ba008c28106da0dec14d82e709da184c21a81f921a61c143b0829f0fae3fdc3d687950b0215f41e1832302de181c0388495016a40542268f6d002200fc439429f875e1e5a14dc69903ce1afc04994008503407c808830705ca09e40ad837b10160b9c140874107050a0617f827d09d64e9c3ec8719099605ba13cc61f087909ce2ff8a9a80db01b46f2425f931627a417f825e84df095ca39404b8986012a0b2c1670535038e19e80e281b303640b240398b2600e201ec3bd0b62406c3eb8ff7096a17542e8803c84cf13b43a4404380863d920dfc555037d097e13e84ca8303060499942478ada447a11cc28f0c4218d4186842f08d60bda08ec29f023907de82a81f683db0a441614079847201e20efc37321d5004e1d68069005e03b42198013041223ec5d28b011ba232220b9c7030815001e0f3800682930e5c167820f056103ee21a81de81ef0db416f83850c2a16c41e487db1faa07b478182e0816b10cc309849513c1012608c804880b301640f440078126001a028c5a307a63bec2e692170e09013e04c86990006097c0278173048d013e21486990006097c0288441226e1f4435587c51eb209d402782fd013a05241bb80b5068e139c07d89732576272a027c4290d32000c12f8051088244dc3e688531d1e1ff43fd85191dea04c407b804f1b720e844e28f451ac23cdc9e3841c81ef1a6403180f684bf064c06440518d3205cc123805100c607ac07bc5c301ed014634c8173048e10a402780510742459a123c6991dea00141ba8e8f013307ac04c4229809208ec1b78357066a003430993ba82e718fc04e4119848e046411482f302e605ec151835704e607a2123c37d0453091c11482a3000208ec19480c7066a3e2c0bd424789ce4ada114c35f02f60d5c1aa82ff04fa0d6c0f4411989e60cd495b8429065205ec2738f8b0475031617f8119018906f6308842280c3202c0308229044a1f147ac8247037a082ca164253a57625e20dec0af00c208943e2877d1eb2091c27581f1257606f41058672848f02bc11482250f8a3d6412382250f8a3d642759037274e2692123c9eb1bc2267a114d3c900c1089689b879112b9018605782250fae1a941149137135a018405e859709a5089605782250a0e40144ea91370f8a3e5c7bf814d03b20f348a889a50b2e2642114c6a5226e26b44c3834d0ae50896112871301790896275811300c21f5ca3841f1822647fa0eecf9b04f106f62bc86711ec625d20dcc5011515014e329930b00a600e20dbc0590367079c34c83b2836339a450540cb81960bda0d6c33d000505fe3e887df1ef503be3c387d1141d01664ae81b312be06c44b5817f0bfe23dc32c87c50efa1f3c35487cb0ec603d42aa84350fd21f943228059015e1e542749161244a005c1e083c301de255490180a5035a0d7c4ac41ad81ea155432281b112d605fc0d9895f086a17fc47b86590f8a1f943f4877d00b202bc3e5876322c2489427487cf0d52005c3ca83c1078603bc4aa9203014a0c540d640ef819e03a415080ef07c61b3c9bc869b014a07c410a90ae836706c45c7896a8363259c30885ad12ba44dc3e28f59057a3f9a0d7c167224d05fe063817e8203059c159833d020106b6346817300c9069e2ff818e82ff14044b041738d1a0d7c21c40dd8b52033407186530c6a0c348a288bf02e6472c126822501ba0e1c1f7417383060b220b1c0a5069e0d4450941559316261487b898682a7165c3aa816282570d1c05385370b2e1d5203dc651119e01ea069c365250902ae0b3825680f3094c055403f82561af436988c700f2181c06986bd0d721b7c37289471596054c0aa861b086a09f401f857f270105b67ad92ba826f15540bf408989de0222058c5ff01621132099c5b1025238a43e285c90cb504be27584ed065d04a612283590b62410208cc68106f2091c0ee82808227) (ReplayFast.packedGroup 6 0x18ec212800100b2056c0e8809b043610047d2829d00160104329850105fa02a40cf832501d20ff42cc805f259a3d3c5458a6518a2181410782af0e3602062a98efa80c30eb407b81e106420d1407d83a680bf05041364059800214041b34053867a0332027c1d30001012628a84ff059500f60ad800080430b3c0f0811f03de429c106401ba7ce0c8200cd0cb22c100360dd80a48003006c03080190002008402989ae80030064030800d009e02bc0008987131244dc21884950c2613b43e587c5016241347ac8469274e4d02010c01900c200840008049001a013c057805f001a08943e28f590f961d8c3e6855300b223dc01e86c10c2613b4810857b0b6225d4218916103be04fc152825880bf059c32884d900be15da00cc061004200640008049001a013c057801b137627644f29137092a1f2c3b18fdb071e27eca1589cb0b52084403dc42123a5018600c800d000201844ca89d9226e1f342a9898113f64bc402c40218042003402780af044a1f147ac8019000201240308a47257625dc904825280430064000802100d10066000868d00ca031c00c403d812a003200cc00d0d1a000c171832506be4adc273864f009e02bc11287cb0e3200f403d80590102006493780959212277c6b289cc8103000412f899e80f7193c346800305c60c942bb403d800200342bb81548003006c000803d137600340298061135d014e02987c51eb2006c309813a80a7003400d9137135900f6000803d01010006006804f067a000c346833d019a000c05780530522194c000860b00f6177c04a8f151e12147c738409588ea145a03dc33d052201ec081931480f705dc31d87bc80a70acc000c05300f60004305861f0146093203dc001012a034c03d40958002014c03d801b001a165c1128257135a1f341eb85ff1faa4a141a381d905060164041c5af030101ee00d800d00c226ea029c00100a6006c006806109f226ea00bc69900050006006807b0106000426f8017067a000c29f80c8802f006c00689b10912030a000c08300f60a8400d800d015e00044d789b102261e3400b8225135a1f2c3e285ff0ec61df48b092230f2a0f0c1f14001867a000c12b80010a2e033406e9127030605f43de863d1cd9020e26a84d9015e020c08080ab020606ba041c00d044a1f2c3b1801b135e030c04189ac80f7139c04a807b032605f40c68003016618ec17c40b3812a01ec0c980030a7e095a04ac01b09b2137c0578a47000250ea03dc4e70036003402c87910f961d8c03d816509aa26bc06189ad015e020e85589b480f70034064825680a3184c2768247136d012600685ff0e9d006e02c807b001a00f405783150036496435d87d700a2018402485ff27c64d342e9911d1339014600689d9133626a2024c00d13b227341a684ed0e11006e03d800d007a02bc18a80a7003601244ec912112e9012600686bb0fae090c2d18315226e1f143e38f97078e01244c0897709da4e32024c00d226e1f2c3b185ff0b461cb402489e501d2458200dc31500f60dac053800d007a02bc12185a300c2189c4ec89810bfe44dc9f187c7203209dc028933301aa09ec4ca81db040e020c17e872323ea01240ea8ea30166025423e8f2d0b8a006a03dc07b007a0c54040c68d01c101ee18a868d00c90126121827700a2081c3e886ab0f8a3e5c18d837704f6417a01ec04f001b020418a8049056a00f40068597016a46d43df93688093020418a803d001a188408c804905460c3403d80ea8093020402483570056184417540b581020c5408c836a81030bcc0bd800d007a028404082a28143059c081408183d21ddc1ab403d86ae07a4040880b015e01241a983b7257616c43ed8fd5208a154c19a90791ff200f41208277065210cc19b84b4813f075445b408180920cd41b781190652027c057851701020e8ca0d8228813f10a4194811904510116121859f278100f60248335076e00f2006c04906aa185408c835102f615541948603016a0dbc04f823b008a0cd400693be808b02e40bd832906aa011405a836f0862028415482a281730d54022817b0aaa0ca430180b506de027c11d8431014202e4151409f8862012430a8647013e1f6c3ec9047209a1ed421480af092a13b423482d30ad20baa05ac0450ca602d4305829101e2187c0c3857681e3202c11d8045016a0ca41aa80b980920d4408c80af214e06bc19a40b5865205ec02283550546028421993c90669028602486150c8e1ecc3eb809f80920d4430a91f306ad01161aa82f3050a012430a919506ad01060088f75008201140298afd26e60d1c57c908515ed014e34c81ac808b0104050804104f23dd4022804115ea004450987910f8a1df49538ab50f96413404f8aeb0c361e5481483b915aa10849b9817307463e645704045802202d402284eb0226022402987d7203e40dc57340b58082028619e82d8808b004402092a70089014e2758113011a1f5c05040459556282c3c887c51eb24952020c0410926014c022408d89d607c2029c69903ce1afa022c04500a60232050c8e50bfe13ac21980b9274e2ac2029c053002202843e28f5900823dd480f811d016a033e572818f17d62bb205ac09f206e2b9c24a80890179014e02283170119011602281b700210116020810d0022407c0db8a0d140e12545044041802202d480f811d0082))) (q (q (ReplayFast.packedGroup 6 0x9dc0e785af2259020e7ea81cf010502fe836830e8137452c7ec9000801718fc03980db0002038428592d5124605742fc85eb095e43b40a1813d03a6503404d81c1001602fc7348171287a086c7d28204817f423c15a80bf1d79038607080db00c2095c003803f1f3601cc31f8021074203ac1cc8eed1d9a0dd41538e808043070c010834d059d03ae1d3839702be01fc0d240e183ba036e0498699000202d60f39400813b00b40004081859e09dc172403f800200fc329815b00e24dcc02086390936027404785e50bda08040ee80db04ae098c876932e807f18e401f406183ba489a01fc0010936001c01f8f7500c201041ae8071068e02d4026c081000e0134052806f041e03bc584404d800e0104078827d01d603d41998555009a03844ed81f114ed0136034804d03dd03c6003804101de01a4138804d8c2a0132077c0e103e240a45a040eb80820bfc10780d501c2069206ac60101a9038607b842b0291020600380410102038406e87050aa61df439f87cd01d60bfc87f40eb800e1e4407b909f04e1038600380f501c203ac513826b143e022450e40eb8666463a070c7150e321df43e586c301ee427c0f740dd8b4a3bea040c0a50b4a02043c180dd00d2400c5c640dd8fb644ea05ac1b914ca3144107860525e21c1c2a987190f9a463c8a580b480e31a64038406180e2023c038803f008201846ec88f701c2235406e40e1875a01a463f8b9f18b62a2407d8b52813b01c4047815b0676077404e40dda75e4ef2030c0610631035e47b867881a72d4c18c8b3901122d0a04ec15b0ca639cc315863303c606146eb408f86ba0a5c2fa4071807e056c21481e7011e0d74a3d8621052e476417d8fd1013a024c21291d700e1027604e822d23190336a0f8c6e81930f3c0eb40c786321a0418140c39eae001a00dc01b03c102e6097836d04660a62029c43309d6117201ec1b7151100d6578872d03b100b6016812280570104141401785be001c195849508622d841cb400f82ee177a003c001001e001c28082d4801f01cc003802b001e030c00b816700e6001c19e8291273242cc52e848b26e20d1c11f8414802f00d4000800f018601cc003801716f24a9c015c02b0f9a154c3484017807a005c00780c300e6001c19e8b2b14ba180417f80d515a900f6039800726ad00d60398007006a1f342a9803d0002014c9ac403d80e6001c01a87cd0aa600f45bc800100a701cc003800f01864a9c348403d80e6001c01a87d10d56014c484803d16560bfc1bb8073000e4dc201ec00f018600f4126405380e6001c60c8c11001e238c47387c50efa48943ca83c10786014c02ec2870511014e30d8073000e306460884e90ade1102007c00f00e6001c0298c19062a3c8c56a805d182213a401a816b01de1f1438790490efa484c3ca8a5d26e217342bc916d26650176003807300a6306456a83151e4612c444c8a5d26e205a2007c00f006a1f147cb890900a6000418a800700e63c8c56a933b1132053459580ad04ad003e0398007088244dc3e28f97001e2de47b98ad4801f2424000800700e611047e28c11226e1f143be85111f2e0c5447188e7059a045c6118f2315aa0c741229213113216bc0a8814f05162cac60f830d122a0f04259800f1e2a391437080150eda0412029c1b30001014681f91e0800f001c000402ba2161e4450c400780561f5c3528035000d00fe029803e806b44dc220402b805601042d8835323ee4f0c80286131212407c5ba402d86a60102015c02b00ba00ac05580c3000e11045f58133159900ae061834d0056030c003817f20924e343e087d6805700ac484802d09d6000422080352692303201ac007037a030a016c0c30e76001a015c0c3000e00ac276873a8057001c22085ff0186184c33b87d70d76014452a4007841a00ac117800701864f9c2d6821e800f00b400382e9005608bc01a93a709ce13ac0b28234806b1f6c7ea8251005608bc781821e805b08ac128802b045e0d4430a91f30fb21c846ca821e8057000400382e90056242401680c3052e0d7410682510c42099a016c02b121200b41158ed5088100ae0158611043d00ae80f80c3005a08ac0158250805b001c14782e90c420c34106802d0b2e028448480c3088213b4309834d0cee1f64826901501fa0bdc10e86a704a100b6106800705420ba411a84eb005a0cf4061944b046a001c174834d20f21dc43b3800109d60b341c882130882095c2198265214612d40a8814f0fae15e41e08f7707a247842e9828b0d06003c48486e1022e1444083402d800e0ba411a84eb04ae000401a8f14800f0834055823504a202e4061880b121213bc3098007045e422c353802d0fb20874826828f0c420c3434c82f7104a44c205cc80b1212184c003822f052e0004055835d046a094410684ef0d4e08749d2918c800f001c02ec80b1211001e00080ab046a13bc9d387d71eee1f6c7ea8351041a1e7406182510b62411425b809104560cf40ad81e709fe07448e5901d000e02e40d080d700b902e6212840c816b0c1427683848167085489740b1858a0b1c2c48662815f16542c593db113902ae9af8000815344dc05e40a387320f7a04ac15d000101ce280800080bf109c039805900a600040f18421000201640ad81d1230a1084212800100b2056c0e8809b04363e9414e800b04ae) (ReplayFast.packedGroup 6 0x104c28284e70136172c09d4029803600f400b8029077a168487b80a3020d00f600b87510ea61df43e686610245006632883cf0002078c491850b02ba178c2fc85eb212610242df92ab1202017c0e9401380c61084009817909b202bc2c240138036005c034801301d203e409e80ed004a44dc00c808880274c94428863b00ba00f41e284210b52006c0a5810b0026038c02c8111003a07242058dc900f60b0202ec1e3007b0384045403783c60002017c01700d2043487b8029a05200da00bc02f018e03f42aa801701b200a417e803d017e01d4069843500ba034499e860301b5017619e81ed0002056c979403d800200a417e802f018e03f400b80d90156057400d80ad01a600f4068879d0e6204dc06d403d867a07b411380db040e00f2014c02f01fa031c2cf8555002e036403a80d301b6180c218933d01a210ec19e8029026605940fd89228053005c068833d01a610c406c810101f6041405f803f0002056ca1e80712396035c089824b00363f2c014849506fe033c3d28223263a0f0c02e8e4a80eb187c01780fd018e036c301807501a210f4000407581b6187c00b80d90c961e741428731000201d422280be80eb005c06c84332222033a01ec007092a01d2017c0fd0142005c06c827d018e0bfc1ad80d6802f036c01780ab003601dc00b803d005d0206491800080ef00bc0bc8000805f00bc03b80d31016006c313830d0002045c0048081028200542e080df1cca078c0cc8ed28283045c3f840b38a22000203bc451001602cc00d869900ed02ce059860301f902ce228800b017e13a424a80b3000e42ec07e40b38b5202cc210902f018e0e3c7ed876510a6158407e40b38002078c0598199033600bc186810b0c4201dc2e08047144639940e38326816702fc01784e9092a0c342d4913901d2065c17a80b301be0ee40139410827f0e3424a836280e7142c000403b875200ec068402180e60082075c07301d502060398080809b01cc026413d80e6202200bc073002d04ee03981f6826701cc0d740f780e603da009c073002504ae039812a80d301cc034413180e60822053c073014d04a60398174810f01cc043407780e601da017c073005d03b603980ec804b01cc012412380e6119208ec07313b104660398162822701cc1ee403b80e600ea088c0730a6d04360398862820f01cc628410580e60eb2081c07314990406039839e81fb01cc1cb40fb80e60e52078c073162103be039836881cb01cc1b540e180e6145a06ec07316d9036e039832a81b301cc18240d780e60b92069c07305bd034603982dc819f01cc16b40c780e60b3a05fc0730571028603982b0812301cc5f3408980e6317a035c073160101060398c88806f01cc617402d84ae3d3a00dc01b005a00dc0398c83008207648908a8480830104542807319060d4c2d881a7274101060398c830c2a082c5cd403795f200b60008073005a2bf400d802b0f0a2832016c02d006e00f69a48000806f01cc0168037068e4e7c15d8000806f01cc2d7855700361914016800102f2248c0c78007085e17fc2d08661200e1f343e589331262316c01e85531faa1d8c996824104ee037412e90450c861e240f9806b24ea0f641dd86c719da034434f401b80e60c2c1738353005a006c181830f200a1f6c7ea855303c2090413b8f03064202840708318803701cc173824506160d4c2d8802d03c2006c094919904ee1c141bb82fd006e136400380dd040e0e9c97880e5063100de039830b05ce0d4c12285b12332078413b83771de204c48fe801b06820d0c0168651006e174c146827f23e60c7c10b83190fb61f640a6821d046e165c7ea904d06120c04020828b047241141878727074a06a2020c4e726a500de039802d06160b9c18a85b1003600dc31081e107a209dc0c7824506a6175c909830126563f141b5403784f603642738260805b01cc0168315273e0104000803706160b9c044888f06410226039830b061e18441738245062a4e7c80287d71eee031c186828f20ce087410b81e08013045c305830d00121fc201bc073006e31b40c7807315fa320c2ff91370f9a020c5444037826600dc2d68af8806f04cc0c789b70c222be2016c073005a2f849cf8303031e44dc01b87c4805b01cc02080010c3e10f480f802d1512078453c8a21014a11b40c7402d80e60104000861f087a407c0158277005a0c2c18c83210b624182016c0730082000430f843d203e00ac0168b5317aa2e7a016c277048216c401680d71bb21854334806f041e2c2a020c0010082024405f81e114de022453c409180e600040208315273e024409980ce81230d1418083bf05ce184c84585b1048a36043ed87d706323f547bb903d06360c8413d8621061a07843539045043a0244844830f039e225c00340bf808200ac2d8802d017e0d1462785a30c26069c86640bf808200ac01680db00e6034c07780bf1ef903be13b824106020efc30994410fb6154c070d039074d036e020802d0056063c02080bf22aa0c041df83030c264a9ca2083210fb60f2c18740bf8b621f343e285531faa3d6482280db06020efc05f40db84ee09042d1866c808301cc1858c6d031e00f42d1915501b62f84020824104ee31fc012937305220cf41a3872281b701cc18a939f00e6063c185803d18da455464182430f9a3f542a985a315fa)) (q (ReplayFast.packedGroup 6 0x4400b800f0036001403486c30f8a1df400080070026007e4a18122802f00140378349050a23dc07a80510cb9004604880050d861f347ea80dd020607647818282801300040028003067a0c540158009002223dc32e87cd0aa6005c08c834f04ee0904037903901e1005e03483150056000c19e8025010e04c403782ff01a9004600483150056006c00283530b62023405487c51eb247dc8028b9280130c540158003067a0d7480f800906a6023c00d80031e5a064c12b84210181002680f800500d2126c012800701da041c87b40058012008400b801b000200440028013025e00b2009c4930036095c00f40058026109c02381210462170c1fd866708060ffc00081e30a22004400484930042006c12b813f074201243e4858900723a9c7098055000a379c0338078802700040f180110012124c010826f0035004600080090926003e2d4800b01660452005c01b0842078c41a400980020024007800b203e0192005c00f00160024010801b002e008c27582710712019400b80130021008e0138f4c801f002c017800f0012008400b801b025e0a641978f2f00460e1490081248047005c1ae8030801700bc0078021002e006c2738511065e03dc092800b240a008c794403181720ce2017c451005e126c003402f8042005c00d84ed0c26003c21586770fb241340179015017900be010801b002e003c215800904e200bc1988ed5017900be010801b002e003c215800909da184c33b87db1faa0f5c228815b002200fc0f78e570b6205b4822823d0099008e0e281cd0396395c0d58e0e8013000401b801b001214440118027802a000a011c2f1084e20d2004c009000200dc0118021002e006c0978027226200bc1688059018100be8988023003600bc0238059084e0302017c0f9029600bc3f681cb1d2500be118801b0162170c1f09472804f005c00d800b00c202f408d811f00fe001a004c001006e008c1a3803b00121d52010c01b002e0f3c00094631246142c2f5904b0032019400e802100763cbc276812500160bba010c001003201940a9801d8032248c2fc815d263e016400e830d03a900761e7850b2096248c2f585f9003a071c3df80ca803b0f3ca31850b124617ac2fc85e30ca2424c20840199246142c0ae931f079e0b6c15d831702ca0aac0cd892b0436012c7d2829c802712dc0f7400f813a005a006c00f001a005c34c801b0026507c1038639197e0e3c36187c50efa1f3442985fd0b3616fc00081e30032001c12b94290246144428240198c7616fc2d9802f05260a5402d88b7285e00cc1f94013801e003403480410002005c47b865d0f8a3e5c3e68fd501ea004c953809100d6484c1a585cd0105004e0378f0300d5003e006869900d218e42e085bf004a004c023800101ea005c09e81e3280e41a4035400d801a1a6400d863b0c7216fc00c801d03de008419887bd067a003a010c32d0b5a06942cf93e707a249c41c48793051e158c103802f018602f200ec0bd226e1f147ac8f9700420cf400e828f07ee31bc0ec87d5271a062c0cc84e70a09008605e91370f8a3d641608021003a003e0f692f30306003a00ec3cd0039008684e83f7040e033200ec129172642140374019803a085400c8699003600a4006863b0b7e0414010802f04f60a3c01380a5038603d4547811e804f0ec42758027069a090c0a3831b071604d403787310c2210cc8a7402fa0a60754164402789d607640af811b0c22167c21986030062434c13d8793078a027a010c01b09d6001c010807f01d63e2c08d401d80321a6400d8029001a18ec31c85c10b7e0a4c00e9053058e0754161818b032a0b24769806d000e00840178255049e01fc3c1814503b1007600c8699003600a400687bf003a0d1c8da803a803b07f40068293004e006434c801b005218ec2df85b320f23fe400e85fb0b220e740178587285e0fbc019c197058100be00d84eb000e008403f88bd0235007634c801b003217c402b83b900a6046c093811f008a04b200cc00d0d32006c314863b05220cf42ae82c3085e085497980852435003634c801b0c5218ec2e085bf003213ac01483b1003a16b430890370fb63f5482385670ad20e8c0178033007a13ac81b87db10a61edc0ac90470ad208742b387df0d563f542d6809d02de41140739113044205b40e78043001a345414b9089000100f6014821d07b60a5c8c6835d000100ce27590370fb6411c2b4856b0fbe1aac3eb8f7710a61f6430885ad007a1edc0198d81038500f60af80ff01e900ce38c86050f6e070c15f834d04fe2c3c406893b25a605440a784370ac60314019402f84d605842cf809d06f63d9c82283b91fc90076014825b003a00a604e808c803b06d40ab87770701006600c88f7013a00745a38c6f04d229f200ec6110b5a4334842916a803309c40d281ef0eee0e0a009c01b0026006497b83cf0a06068ca3193c90192043c4b780ef1dfa39ac28e8ef88033004c00c8007003a04e40148f5f10fa210a014c39b032244f200ec0130036006400380b3084216a430f941b112e179c084840500fa0c4c12481ff04061ec402c81110039006600d83d704ae00dc00c84e708de16fc2824019802600dc00c80ed062203e4a02811c803301a487b80168027006c0098007003200a40f1802e8053004c00c8257000e006c00b80690052) (q (ReplayFast.packedGroup 3 0x40f580970003000c00680012692000c006808100060f3c2df8073081210fc1d540038002001400c80650256001400c8065003a001c00581930005002e00283cf28c6142c0ae801b033a35dc0274009814e03947964007800a0254002931f0001001600d80050012003c00880b70016018400385a122961f343e290471eb201941fa80290069002e000801b0006005428880bb0016095a008c00f003600140148005001e00245b180bd226e1f147ac9005079a2e4a007c00900ca003c0089130801f003c008c01b000a000c00a806900c2001c81480890d861f143be801e801f0024007805902223ca2007c0090002) (ReplayFast.packedGroup 1 0x40558001101600040018699000a00fc04980b5001100160008005085a011a002c001013203ca001c001095a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29715 : (runProg 6 (evenMask 217) (s29715,get4 s29715 0) p29715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h86 h87 h96 h103 h106 h116 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u120 (R u116 Z2697 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2703 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2709 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2710 116) 120) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29715 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4084 u15 15) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z851 65),(R (R Z5057 u86 86) u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2010 103),(R Z5674 u114 114),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2953 57),(R Z6995 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z225,Z4306,Z225,Z225⟩,⟨(R u57 Z1244 57),(R Z5171 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2233,(R Z5845 u115 115),Z2233,Z2233⟩,⟨(R Z3258 u119 119),(R Z7464 u46 46),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4586 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1396,(R (R Z5302 u87 87) u114 114),Z1396,Z1396⟩,⟨Z2437,(R Z6310 u30 30),Z2437,Z2437⟩,⟨Z3501,(R (R Z7747 u30 30) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4936 u15 15) u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1663 1),(R Z5471 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),(R Z6560 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4136 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R Z5081 u86 86),Z924,Z924⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5700 u115 115),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7131 u30 30),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4366,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R Z5207 u87 87),Z1288,Z1288⟩,⟨Z2264,(R Z6014 u46 46),Z2264,Z2264⟩,⟨Z3323,(R (R Z7530 u30 30) u64 64),Z3323,Z3323⟩⟩,⟨⟨Z546,Z4648,Z546,Z546⟩,⟨Z1473,Z5354,Z1473,Z1473⟩,⟨Z2472,(R Z6362 u30 30),Z2472,Z2472⟩,⟨Z3575,Z7784,Z3575,Z3575⟩⟩,⟨⟨(R u78 Z701 78),(R Z4959 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R Z5494 u114 114) u115 115),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4188 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5106 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2128 121),(R Z5773 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3101 124),(R Z7282 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4416,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,(R (R Z5229 u87 87) u114 114),Z1335,Z1335⟩,⟨Z2325,Z6146,Z2325,Z2325⟩,⟨Z3380,(R Z7642 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z586 68),(R Z4692 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1536 78),Z5389,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2497,Z6438,Z2497,Z2497⟩,⟨Z3619,(R Z7836 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z745,(R Z4994 u15 15),Z745,Z745⟩,⟨(R u53 Z1888 53),(R (R Z5545 u106 106) u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u116 Z2903 116) 120),(R Z6688 u64 64),(R u120 (R u116 Z2903 116) 120),(R u120 (R u116 Z2903 116) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4248 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1132,(R (R Z5149 u86 86) u106 106),Z1132,Z1132⟩,⟨Z2202,(R Z5809 u115 115),Z2202,Z2202⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7430 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4508,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z5276 u87 87) u106 106),Z1373,Z1373⟩,⟨(R u78 Z2390 78),Z6234,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3427,(R Z7686 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4913 u15 15) u86 86),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1595,Z5422,Z1595,Z1595⟩,⟨(R Z2581 u52 52),Z6498,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3707⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5024 u15 15) u115 115),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1949 u46 46),Z5571,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6859 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4098 u15 15) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z865,(R (R Z5064 u86 86) u87 87),Z865,Z865⟩,⟨(R (R u103 Z2024 103) u119 119),Z5680,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7015 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z250 u14 14),Z4316,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1251 57),(R Z5177 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2237,(R (R Z5856 u114 114) u115 115),Z2237,Z2237⟩,⟨(R u124 Z3291 124),(R Z7479 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z523,(R Z4600 u114 114),Z523,Z523⟩,⟨(R Z1418 u60 60),Z5319,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u103 Z2441 103),Z6326,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3531,(R (R Z7755 u30 30) u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z689 78),(R Z4943 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),(R Z5476 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2740 117),Z6582,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4154 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R Z5088 u86 86),Z941,Z941⟩,⟨(R u120 Z2070 120),(R Z5754 u106 106),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 (R u116 Z3083 116) 124),(R Z7148 u46 46),(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4375,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1310 u30 30),(R Z5213 u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2274 124),Z6054,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3337,(R Z7574 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z555 4),Z4665,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1478,Z5361,Z1478,Z1478⟩,⟨Z2482,Z6382,Z2482,Z2482⟩,⟨Z3585,(R Z7790 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z733,(R Z4965 u15 15),Z733,Z733⟩,⟨(R u103 Z1802 103),Z5508,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6656,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4198 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5110 u86 86) u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2152,(R (R Z5781 u106 106) u115 115),Z2152,Z2152⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7310 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z384,(R Z4476 u106 106),Z384,Z384⟩,⟨Z1339,(R (R Z5248 u87 87) u106 106),Z1339,Z1339⟩,⟨Z2342,(R Z6168 u64 64),Z2342,Z2342⟩,⟨Z3386,(R Z7659 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z592 68),(R Z4708 u115 115),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1554 32),Z5395,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2501,(R Z6454 u30 30),Z2501,Z2501⟩,⟨Z3641,(R Z7843 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z749,(R Z5000 u15 15),Z749,Z749⟩,⟨(R u117 Z1905 117),Z5551,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2914 57),(R (R Z6700 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4256,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1139,(R (R Z5155 u86 86) u106 106),Z1139,Z1139⟩,⟨Z2212,(R Z5818 u115 115),Z2212,Z2212⟩,⟨Z3207,(R Z7443 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z440,Z4512,Z440,Z440⟩,⟨Z1379,(R Z5283 u87 87),Z1379,Z1379⟩,⟨Z2402,(R Z6254 u30 30),Z2402,Z2402⟩,⟨Z3445,(R Z7701 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z637,(R (R Z4919 u15 15) u86 86),Z637,Z637⟩,⟨(R Z1602 u96 96),(R Z5426 u115 115),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2635 u52 52),(R Z6518 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3716⟩,⟨⟨Z791,(R (R Z5030 u15 15) u114 114),Z791,Z791⟩,⟨Z1965,(R Z5579 u115 115),Z1965,Z1965⟩,⟨(R u121 Z2936 121),(R Z6900 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4051 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4114 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,(R (R Z5071 u86 86) u87 87),Z887,Z887⟩,⟨(R (R u103 Z2029 103) u119 119),Z5686,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u57 Z3010 57),(R Z7031 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z281,(R Z4332 u106 106),Z281,Z281⟩,⟨(R u121 Z1268 121),(R (R Z5185 u86 86) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z5970,Z2241,Z2241⟩,⟨(R u120 Z3298 120),(R Z7487 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z531,Z4620,Z531,Z531⟩,⟨(R u124 Z1436 124),Z5326,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u103 Z2445 103),(R Z6334 u46 46),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3539,(R Z7760 u30 30),Z3539,Z3539⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4947 u15 15) u115 115),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1717,(R Z5482 u114 114),Z1717,Z1717⟩,⟨(R u117 Z2749 117),(R Z6600 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4164 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z5094 u86 86),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R u57 Z2086 57),(R Z5761 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3090 124),(R Z7166 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z352 4),Z4388,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,(R (R Z5217 u87 87) u115 115),Z1317,Z1317⟩,⟨Z2295,(R Z6098 u64 64),Z2295,Z2295⟩,⟨Z3352,(R (R Z7596 u30 30) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z563 4),Z4669,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,(R Z5375 u106 106),Z1487,Z1487⟩,⟨Z2487,Z6402,Z2487,Z2487⟩,⟨Z3593,(R Z7802 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z737,(R Z4971 u15 15),Z737,Z737⟩,⟨(R u4 Z1827 4),Z5525,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),Z6664,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4218 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1082,(R Z5129 u86 86),Z1082,Z1082⟩,⟨Z2189,(R Z5790 u114 114),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7361 u30 30) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4484,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1349,(R (R Z5252 u87 87) u114 114),Z1349,Z1349⟩,⟨Z2347,(R Z6194 u30 30),Z2347,Z2347⟩,⟨Z3413,(R Z7672 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z619,Z4732,Z619,Z619⟩,⟨(R u32 Z1560 32),Z5401,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2506,Z6470,Z2506,Z2506⟩,Z3671⟩,⟨⟨Z753,(R (R Z5014 u15 15) u106 106),Z753,Z753⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5559,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2921 57),Z6719,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4275 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1153,(R (R Z5159 u86 86) u114 114),Z1153,Z1153⟩,⟨Z2219,(R Z5826 u114 114),Z2219,Z2219⟩,⟨Z3231,(R (R Z7449 u30 30) u46 46),Z3231,Z3231⟩⟩,⟨⟨(R Z462 u14 14),(R Z4560 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1388,(R (R Z5287 u87 87) u115 115),Z1388,Z1388⟩,⟨(R u103 Z2429 103),Z6274,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3470,(R Z7723 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z641,(R (R Z4923 u15 15) u87 87),Z641,Z641⟩,⟨(R u32 Z1612 32),Z5447,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2724 53),(R Z6534 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3722⟩,⟨⟨Z811,(R (R Z5036 u15 15) u114 114),Z811,Z811⟩,⟨Z1972,(R Z5664 u106 106),Z1972,Z1972⟩,⟨(R u121 Z2940 121),(R Z6945 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4058 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4122 u86 86) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z5076 u86 86),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5692,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z3014 57),Z7079,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4350 u115 115),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u121 Z1276 121),(R Z5196 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z5990 u30 30),Z2247,Z2247⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7521 u64 64),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z540,Z4642,Z540,Z540⟩,⟨Z1464,Z5333,Z1464,Z1464⟩,⟨Z2454,(R Z6348 u64 64),Z2454,Z2454⟩,⟨Z3566,(R (R Z7767 u30 30) u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z697 78),(R Z4954 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1729,(R Z5488 u114 114),Z1729,Z1729⟩,⟨Z2753,(R Z6614 u46 46),Z2753,Z2753⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4181 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R Z5100 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2121 121),(R Z5767 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u116 Z3095 116) 124),(R Z7237 u64 64),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4402 u115 115),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R (R Z5225 u87 87) u106 106),Z1326,Z1326⟩,⟨(R Z2319 u46 46),Z6126,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3372,(R Z7623 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z577 68),(R Z4685 u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,Z5383,Z1498,Z1498⟩,⟨Z2491,Z6416,Z2491,Z2491⟩,⟨Z3613,(R Z7816 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z741,(R Z4977 u15 15),Z741,Z741⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u120 Z2899 120),(R Z6676 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4228 u87 87),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1098 u30 30),(R (R Z5133 u86 86) u115 115),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2195,Z5800,Z2195,Z2195⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7394 u46 46) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4494 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R (R Z5269 u87 87) u106 106),Z1364,Z1364⟩,⟨(R u78 Z2383 78),Z6214,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3420,(R Z7678 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4907 u15 15) u86 86),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1568,(R Z5410 u115 115),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3690⟩,⟨⟨Z757,(R (R Z5020 u15 15) u106 106),Z757,Z757⟩,⟨Z1931,Z5565,Z1931,Z1931⟩,⟨(R u57 Z2928 57),(R Z6789 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4290 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R (R Z1229 u84 84) u86 86) u87 87) u96 96),(R Z5165 u86 86),(R (R (R (R Z1229 u84 84) u86 86) u87 87) u96 96),(R (R (R (R Z1229 u84 84) u86 86) u87 87) u96 96)⟩,⟨Z2224,Z5837,Z2224,Z2224⟩,⟨(R Z3235 u64 64),Z7456,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4572 u106 106) u115 115),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1392,(R (R Z5293 u87 87) u115 115),Z1392,Z1392⟩,⟨Z2433,Z6294,Z2433,Z2433⟩,⟨Z3477,(R Z7736 u30 30),Z3477,Z3477⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4929 u15 15) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5453,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2728 53),(R Z6550 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3729⟩,⟨⟨Z833,(R (R Z5045 u15 15) u114 114),Z833,Z833⟩,⟨Z1976,(R Z5670 u106 106),Z1976,Z1976⟩,⟨(R u121 Z2944 121),(R Z6970 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4068 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4088 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R Z5058 u86 86) u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z2012 103),(R Z5675 u115 115),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2954 57),(R (R Z6997 u30 30) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z228,Z4308,Z228,Z228⟩,⟨(R u57 Z1245 57),(R (R Z5172 u86 86) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2234,(R Z5846 u115 115),Z2234,Z2234⟩,⟨(R Z3259 u119 119),(R Z7467 u64 64),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z517,(R Z4588 u106 106),Z517,Z517⟩,⟨(R u32 Z1399 32),(R (R Z5305 u87 87) u115 115),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u103 Z2438 103),Z6314,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3505,(R (R Z7750 u30 30) u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z685 78),(R Z4938 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),(R Z5472 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2736 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z5082 u86 86) u114 114),Z935,Z935⟩,⟨(R u103 Z2060 103),(R Z5701 u115 115),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z3037 121),(R Z7132 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4368,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1291,(R Z5208 u87 87),Z1291,Z1291⟩,⟨(R Z2266 u60 60),(R Z6026 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3325,(R Z7535 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z548 4),(R Z4649 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,Z5355,Z1474,Z1474⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6364 u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3577,(R Z7786 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4960 u15 15) u114 114),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1765,(R Z5497 u114 114),Z1765,Z1765⟩,⟨(R u53 Z2762 53),(R Z6638 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4190 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5107 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2131 u106 106),(R (R (R Z5774 u106 106) u114 114) u115 115),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3105,(R Z7286 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z377 68),Z4418,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R (R Z5230 u87 87) u115 115),Z1336,Z1336⟩,⟨Z2328,Z6150,Z2328,Z2328⟩,⟨Z3382,(R (R Z7648 u30 30) u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z587 68),(R Z4702 u115 115),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1545 78),Z5390,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2498,(R Z6446 u64 64),Z2498,Z2498⟩,⟨Z3620,(R Z7837 u46 46),Z3620,Z3620⟩⟩,⟨⟨Z746,(R Z4995 u15 15),Z746,Z746⟩,⟨(R u53 Z1891 53),(R (R Z5546 u106 106) u115 115),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u116 Z2904 116) 120),(R Z6690 u46 46),(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4250 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R (R Z5150 u86 86) u106 106),Z1134,Z1134⟩,⟨Z2207,(R Z5810 u115 115),Z2207,Z2207⟩,⟨Z3200,(R Z7433 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z428 65),Z4509,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R Z5277 u87 87),Z1374,Z1374⟩,⟨(R u78 Z2394 78),Z6242,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3430,(R Z7691 u30 30),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4914 u15 15) u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1598,Z5423,Z1598,Z1598⟩,⟨(R Z2582 u52 52),Z6502,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3710⟩,⟨⟨(R u78 Z785 78),(R Z5027 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1951,(R (R Z5572 u114 114) u115 115),Z1951,Z1951⟩,⟨(R u121 Z2933 121),(R Z6870 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4100 u15 15) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R (R Z5065 u86 86) u87 87),Z869,Z869⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z5681 u114 114),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7021 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z263 78),Z4322,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1253 57),(R (R (R Z5178 u86 86) u114 114) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2238,(R Z5862 u114 114),Z2238,Z2238⟩,⟨(R u120 Z3292 120),(R Z7482 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z525,(R Z4604 u115 115),Z525,Z525⟩,⟨Z1423,Z5320,Z1423,Z1423⟩,⟨(R u103 Z2442 103),Z6328,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3534,(R Z7756 u30 30),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z690 78),(R Z4944 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1703 65),Z5479,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2741 117),(R Z6588 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3758⟩⟩,⟨⟨⟨Z35,(R Z4156 u86 86),Z35,Z35⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5090 u86 86),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u120 Z2072 120),(R (R Z5755 u106 106) u114 114),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 (R u116 Z3086 116) 124),(R Z7151 u64 64),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4376,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),(R Z5214 u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2278 124),Z6066,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3339,(R Z7577 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z557 4),Z4666,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,Z5362,Z1479,Z1479⟩,⟨Z2483,(R Z6386 u46 46),Z2483,Z2483⟩,⟨Z3586,(R Z7791 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z734,(R Z4967 u15 15),Z734,Z734⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5522 u106 106),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u117 Z2787 117),(R Z6658 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4200 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5113 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2157 u46 46),(R (R Z5782 u106 106) u115 115),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7327,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z387,Z4478,Z387,Z387⟩,⟨Z1340,(R Z5249 u87 87),Z1340,Z1340⟩,⟨Z2344,Z6174,Z2344,Z2344⟩,⟨Z3388,Z7662,Z3388,Z3388⟩⟩,⟨⟨Z595,Z4729,Z595,Z595⟩,⟨(R u32 Z1555 32),Z5396,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2502,Z6458,Z2502,Z2502⟩,⟨Z3642,(R (R Z7845 u46 46) u64 64),Z3642,Z3642⟩⟩,⟨⟨Z750,(R Z5001 u15 15),Z750,Z750⟩,⟨(R u117 Z1907 117),Z5552,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2917 57),(R Z6706 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4258,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1146,(R (R Z5156 u86 86) u106 106),Z1146,Z1146⟩,⟨Z2215,Z5821,Z2215,Z2215⟩,⟨Z3208,(R Z7444 u30 30),Z3208,Z3208⟩⟩,⟨⟨Z450,(R Z4554 u106 106),Z450,Z450⟩,⟨Z1381,(R Z5284 u87 87),Z1381,Z1381⟩,⟨Z2404,Z6258,Z2404,Z2404⟩,⟨Z3446,(R Z7704 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z638,(R (R Z4920 u15 15) u86 86),Z638,Z638⟩,⟨(R (R Z1603 u87 87) u96 96),Z5429,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2639,(R Z6520 u46 46),Z2639,Z2639⟩,Z3718⟩,⟨⟨(R u78 Z797 78),(R (R Z5031 u15 15) u115 115),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1967,(R Z5580 u115 115),Z1967,Z1967⟩,⟨(R u121 Z2937 121),(R Z6916 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4116 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z888,(R (R Z5072 u86 86) u87 87),Z888,Z888⟩,⟨Z2030,(R Z5687 u114 114),Z2030,Z2030⟩,⟨(R u57 Z3011 57),(R (R Z7033 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4340,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1270 121),(R (R Z5186 u86 86) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z5974,Z2242,Z2242⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7500 u64 64),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z532,Z4624,Z532,Z532⟩,⟨(R (R Z1441 u84 84) u96 96),Z5328,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2446,Z6338,Z2446,Z2446⟩,⟨Z3540,(R (R Z7762 u30 30) u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u78 Z694 78),(R Z4950 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1720,(R Z5483 u115 115),Z1720,Z1720⟩,⟨(R u117 Z2750 117),Z6602,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4166 u86 86) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z5095 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2089 57),(R (R Z5762 u106 106) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u116 Z3092 116) 124),(R (R Z7169 u46 46) u64 64),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R u4 Z353 4),Z4392,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,(R Z5220 u87 87),Z1320,Z1320⟩,⟨Z2310,(R Z6100 u64 64),Z2310,Z2310⟩,⟨Z3353,(R Z7601 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z564 4),Z4671,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,(R (R Z5376 u106 106) u114 114),Z1495,Z1495⟩,⟨Z2488,Z6406,Z2488,Z2488⟩,⟨Z3594,(R Z7811 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z738,(R Z4972 u15 15),Z738,Z738⟩,⟨(R u4 Z1831 4),(R Z5526 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u116 Z2896 116) 120),(R Z6670 u64 64),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4220 u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,(R Z5130 u86 86),Z1088,Z1088⟩,⟨Z2190,Z5794,Z2190,Z2190⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7376 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4486,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z5256 u87 87),Z1355,Z1355⟩,⟨Z2376,Z6202,Z2376,Z2376⟩,⟨Z3415,(R Z7674 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4904 u15 15) u86 86) u87 87),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1562 32),Z5402,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2507,Z6474,Z2507,Z2507⟩,Z3675⟩,⟨⟨Z754,(R (R (R Z5015 u15 15) u106 106) u114 114),Z754,Z754⟩,⟨(R u117 Z1914 117),(R Z5560 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2922 57),(R Z6730 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4278,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1154,(R (R Z5160 u86 86) u115 115),Z1154,Z1154⟩,⟨Z2220,(R Z5827 u114 114),Z2220,Z2220⟩,⟨(R Z3232 u64 64),(R Z7450 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z464,(R Z4564 u106 106),Z464,Z464⟩,⟨Z1389,(R Z5290 u87 87),Z1389,Z1389⟩,⟨Z2430,(R Z6278 u46 46),Z2430,Z2430⟩,⟨Z3471,(R Z7727 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z645,(R (R Z4925 u15 15) u87 87),Z645,Z645⟩,⟨(R u32 Z1614 32),(R Z5448 u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2725 53),(R Z6538 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3725⟩,⟨⟨(R u1 Z814 1),(R (R Z5037 u15 15) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1973,(R Z5665 u106 106),Z1973,Z1973⟩,⟨(R u121 Z2941 121),(R Z6949 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4060 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4124 u86 86) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u114 114),(R (R Z5078 u86 86) u106 106),(R (R (R Z916 u84 84) u86 86) u114 114),(R (R (R Z916 u84 84) u86 86) u114 114)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5693 u114 114) u115 115),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u57 Z3015 57),(R Z7081 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4352 u115 115),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u121 Z1277 121),(R (R Z5198 u87 87) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,Z5998,Z2249,Z2249⟩,⟨Z3317,(R Z7523 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z541,Z4644,Z541,Z541⟩,⟨(R Z1469 u30 30),(R Z5335 u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2459,Z6350,Z2459,Z2459⟩,⟨Z3568,(R Z7778 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4956 u15 15) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1734,(R Z5489 u115 115),Z1734,Z1734⟩,⟨(R u53 Z2758 53),Z6618,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4182 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R Z5101 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),(R (R Z5768 u106 106) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u116 Z3096 116) 124),(R (R Z7253 u30 30) u46 46),(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4404 u115 115),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,(R Z5226 u87 87),Z1328,Z1328⟩,⟨(R Z2320 u46 46),(R Z6130 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,(R Z7627 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z580 68),(R Z4686 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R Z5384 u114 114),Z1499,Z1499⟩,⟨Z2493,Z6418,Z2493,Z2493⟩,⟨Z3614,(R Z7826 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z742,(R Z4978 u15 15),Z742,Z742⟩,⟨(R u53 Z1877 53),(R Z5542 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2900 120),Z6678,(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4230 u87 87) u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1099,(R Z5136 u86 86),Z1099,Z1099⟩,⟨Z2196,Z5801,Z2196,Z2196⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7401 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4505,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R (R Z5270 u87 87) u106 106),Z1368,Z1368⟩,⟨(R u78 Z2384 78),(R Z6218 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3422,(R Z7681 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4909 u15 15) u86 86),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1571,(R Z5411 u115 115),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6491 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3691⟩,⟨⟨Z758,(R Z5021 u15 15),Z758,Z758⟩,⟨Z1936,(R Z5566 u114 114),Z1936,Z1936⟩,⟨(R u57 Z2929 57),(R Z6828 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4292 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R (R Z5166 u86 86) u114 114),Z1235,Z1235⟩,⟨Z2225,(R (R Z5838 u114 114) u115 115),Z2225,Z2225⟩,⟨Z3237,(R Z7457 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R Z490 u106 106),(R Z4582 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1393,(R Z5296 u87 87),Z1393,Z1393⟩,⟨Z2434,Z6298,Z2434,Z2434⟩,⟨Z3485,(R (R Z7737 u30 30) u46 46),Z3485,Z3485⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4930 u15 15) u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5465 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2729 53),(R Z6552 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩,⟨⟨(R u65 Z840 65),(R (R Z5046 u15 15) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2005 103),(R Z5671 u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u121 Z2945 121),(R Z6978 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4073 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4092 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,(R (R Z5059 u86 86) u87 87),Z859,Z859⟩,⟨(R u103 Z2016 103),Z5678,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2955 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z244,Z4310,Z244,Z244⟩,⟨(R u57 Z1248 57),(R (R Z5173 u86 86) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z5852,Z2235,Z2235⟩,⟨Z3260,(R Z7475 u46 46),Z3260,Z3260⟩⟩,⟨⟨(R Z518 u15 15),Z4592,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1405 32),(R Z5312 u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2439,Z6318,Z2439,Z2439⟩,⟨Z3527,(R (R Z7753 u30 30) u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z687 78),(R Z4940 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),Z5474,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2738 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4150 u86 86) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5086 u86 86),Z938,Z938⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5707,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u121 Z3038 121),(R (R Z7136 u30 30) u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4373,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1296,(R Z5210 u87 87),Z1296,Z1296⟩,⟨(R Z2267 u60 60),(R Z6028 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3331,(R Z7545 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z551 4),(R Z4652 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1475,Z5356,Z1475,Z1475⟩,⟨(R (R Z2477 u46 46) u64 64),Z6370,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3579,(R Z7787 u46 46),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4961 u15 15) u115 115),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1779,(R Z5498 u114 114),Z1779,Z1779⟩,⟨(R u53 Z2763 53),(R Z6652 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4194 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5108 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2140,(R (R Z5777 u106 106) u114 114),Z2140,Z2140⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7287 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4420,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,(R Z5233 u87 87),Z1337,Z1337⟩,⟨Z2330,(R Z6154 u46 46),Z2330,Z2330⟩,⟨Z3384,(R (R Z7651 u30 30) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z589 68),(R Z4704 u115 115),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5391 u114 114),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2499,(R Z6448 u64 64),Z2499,Z2499⟩,⟨Z3635,(R (R Z7839 u46 46) u64 64),Z3635,Z3635⟩⟩,⟨⟨Z747,(R (R Z4996 u15 15) u114 114),Z747,Z747⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5549 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u120 Z2905 120),(R Z6692 u46 46),(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u84 84) u100 100),(R Z4252 u87 87),(R (R (R u68 Z174 68) u84 84) u100 100),(R (R (R u68 Z174 68) u84 84) u100 100)⟩,⟨Z1135,(R (R (R Z5151 u86 86) u106 106) u114 114),Z1135,Z1135⟩,⟨Z2208,Z5816,Z2208,Z2208⟩,⟨Z3205,(R Z7434 u30 30),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z430 65),Z4510,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R Z5278 u87 87),Z1375,Z1375⟩,⟨(R Z2395 u106 106),Z6246,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3441,(R Z7692 u30 30),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4915 u15 15) u86 86) u114 114),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5424,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2585,Z6510,Z2585,Z2585⟩,Z3712⟩,⟨⟨(R u78 Z786 78),(R Z5028 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1961,(R Z5575 u114 114),Z1961,Z1961⟩,⟨(R u121 Z2934 121),(R Z6874 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4049 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4102 u15 15) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,(R (R Z5066 u86 86) u87 87),Z875,Z875⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z5682 u115 115),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u121 Z2979 121),(R Z7026 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4324,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1254 57),(R (R Z5181 u86 86) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2239,(R Z5868 u115 115),Z2239,Z2239⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7483 u46 46),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z526,Z4615,Z526,Z526⟩,⟨(R u124 Z1424 124),(R Z5321 u114 114),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2443,Z6330,Z2443,Z2443⟩,⟨Z3536,(R (R Z7758 u30 30) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u78 Z691 78),(R Z4945 u15 15),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1706,Z5480,Z1706,Z1706⟩,⟨(R u117 Z2747 117),Z6590,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4158 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R (R Z5092 u86 86) u106 106),(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R u120 Z2076 120),(R Z5759 u106 106),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 (R u116 Z3087 116) 124),(R Z7162 u64 64),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4382 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1313 u30 30),(R Z5215 u87 87),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2287 124),Z6070,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3341,Z7579,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z560 4),Z4667,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1484,(R Z5373 u106 106),Z1484,Z1484⟩,⟨Z2484,(R Z6398 u64 64),Z2484,Z2484⟩,⟨Z3589,(R (R Z7793 u46 46) u64 64),Z3589,Z3589⟩⟩,⟨⟨Z735,(R (R Z4969 u15 15) u106 106),Z735,Z735⟩,⟨(R u4 Z1822 4),Z5523,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),(R Z6660 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4206 u87 87),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5114 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2159 u46 46),(R Z5788 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4480,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5250 u87 87),Z1341,Z1341⟩,⟨Z2345,Z6182,Z2345,Z2345⟩,⟨Z3390,(R Z7663 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z599,Z4730,Z599,Z599⟩,⟨(R u32 Z1557 32),(R Z5397 u114 114),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2504,Z6462,Z2504,Z2504⟩,⟨Z3647,(R Z7847 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z751,(R (R Z5012 u15 15) u106 106),Z751,Z751⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5554 u115 115),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 Z2918 57),(R Z6708 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4266,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1150,(R Z5157 u86 86),Z1150,Z1150⟩,⟨Z2216,Z5822,Z2216,Z2216⟩,⟨Z3209,(R Z7447 u30 30),Z3209,Z3209⟩⟩,⟨⟨Z456,(R Z4556 u106 106),Z456,Z456⟩,⟨Z1384,(R Z5285 u87 87),Z1384,Z1384⟩,⟨Z2407,Z6262,Z2407,Z2407⟩,⟨Z3447,(R Z7708 u46 46),Z3447,Z3447⟩⟩,⟨⟨Z639,(R (R Z4921 u15 15) u87 87),Z639,Z639⟩,⟨(R (R Z1604 u87 87) u96 96),Z5430,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u53 Z2721 53),(R Z6530 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩,⟨⟨(R u78 Z799 78),(R Z5034 u15 15),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1968,Z5586,Z1968,Z1968⟩,⟨(R u121 Z2938 121),(R Z6931 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4054 u15 15) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z5073 u86 86),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z2045,(R Z5688 u115 115),Z2045,Z2045⟩,⟨(R u57 Z3012 57),(R Z7035 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4344,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1271 121),(R Z5192 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z5982,Z2243,Z2243⟩,⟨(R u124 Z3302 124),(R Z7502 u30 30),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z535,(R Z4626 u114 114),Z535,Z535⟩,⟨Z1447,(R Z5330 u106 106),Z1447,Z1447⟩,⟨(R u103 Z2447 103),Z6340,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3563,(R (R Z7763 u30 30) u46 46),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z695 78),(R Z4951 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1723,Z5486,Z1723,Z1723⟩,⟨(R u117 Z2751 117),Z6606,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4168 u86 86) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5096 u86 86) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2095 57),(R (R Z5763 u106 106) u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7201 u64 64),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4396,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,(R Z5221 u87 87),Z1322,Z1322⟩,⟨(R Z2316 u46 46),Z6110,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3355,(R Z7604 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z566 4),Z4672,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1496,(R Z5381 u106 106),Z1496,Z1496⟩,⟨Z2489,(R Z6410 u30 30),Z2489,Z2489⟩,⟨Z3595,(R Z7812 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z739,(R (R Z4973 u15 15) u114 114),Z739,Z739⟩,⟨(R u4 Z1833 4),(R Z5527 u115 115),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u116 Z2897 116) 120),(R Z6672 u64 64),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4222 u87 87),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1092,(R Z5131 u86 86),Z1092,Z1092⟩,⟨Z2193,Z5795,Z2193,Z2193⟩,⟨Z3158,(R Z7388 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z404 1),Z4488,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,(R Z5257 u87 87),Z1358,Z1358⟩,⟨(R u78 Z2378 78),Z6206,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3417,Z7675,Z3417,Z3417⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4905 u15 15) u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1564,(R Z5406 u114 114),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6478 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3677⟩,⟨⟨Z755,(R (R (R Z5016 u15 15) u106 106) u115 115),Z755,Z755⟩,⟨(R u117 Z1917 117),(R Z5561 u115 115),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2926 57),Z6734,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4284,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R Z5163 u86 86),Z1182,Z1182⟩,⟨Z2221,(R Z5830 u115 115),Z2221,Z2221⟩,⟨(R Z3233 u64 64),(R (R Z7452 u30 30) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4566 u106 106) u114 114),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1390,(R Z5291 u87 87),Z1390,Z1390⟩,⟨Z2431,(R Z6290 u64 64),Z2431,Z2431⟩,⟨Z3472,(R (R Z7729 u46 46) u64 64),Z3472,Z3472⟩⟩,⟨⟨Z651,(R (R (R Z4927 u15 15) u87 87) u106 106),Z651,Z651⟩,⟨(R u32 Z1623 32),(R Z5449 u115 115),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2726 53),(R Z6546 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3726⟩,⟨⟨(R u1 Z823 1),(R Z5040 u15 15),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1974,(R (R Z5666 u106 106) u114 114),Z1974,Z1974⟩,⟨(R u121 Z2942 121),(R Z6958 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4064 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4126 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5079 u86 86),Z917,Z917⟩,⟨(R Z2056 u56 56),(R Z5696 u114 114),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7108 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z328 u87 87),Z4362,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1279 121),(R (R Z5203 u87 87) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨Z3318,(R Z7525 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z543,Z4645,Z543,Z543⟩,⟨(R Z1470 u30 30),Z5339,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2461,Z6354,Z2461,Z2461⟩,⟨Z3570,Z7782,Z3570,Z3570⟩⟩,⟨⟨(R u78 Z699 78),(R Z4957 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5492,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u53 Z2759 53),(R Z6626 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4184 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z5103 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2125 121),(R (R Z5769 u106 106) u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3097 124),(R (R Z7256 u30 30) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4413,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1330,(R Z5227 u87 87),Z1330,Z1330⟩,⟨Z2322,Z6134,Z2322,Z2322⟩,⟨Z3375,(R Z7633 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z581 68),(R Z4688 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1532 78),(R Z5385 u115 115),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2495,Z6422,Z2495,Z2495⟩,⟨Z3615,(R (R Z7829 u46 46) u64 64),Z3615,Z3615⟩⟩,⟨⟨Z743,(R (R Z4992 u15 15) u106 106),Z743,Z743⟩,⟨(R u53 Z1879 53),(R Z5543 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2901 120),Z6680,(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4234 u87 87) u115 115),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1100 u30 30),(R Z5137 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2197,(R Z5805 u114 114),Z2197,Z2197⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7406,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4506,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R (R (R Z5271 u87 87) u106 106) u114 114),Z1370,Z1370⟩,⟨Z2388,(R Z6230 u64 64),Z2388,Z2388⟩,⟨Z3424,(R Z7682 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1591,Z5417,Z1591,Z1591⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3692⟩,⟨⟨(R u32 Z777 32),(R Z5022 u15 15),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1937,(R Z5567 u115 115),Z1937,Z1937⟩,⟨(R u121 Z2930 121),(R (R Z6847 u30 30) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4294 u115 115),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),(R (R Z5167 u86 86) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R Z5841 u114 114),Z2228,Z2228⟩,⟨Z3247,Z7458,Z3247,Z3247⟩⟩,⟨⟨Z493,(R Z4583 u106 106),Z493,Z493⟩,⟨Z1394,(R Z5297 u87 87),Z1394,Z1394⟩,⟨(R u103 Z2435 103),Z6302,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3491,(R Z7738 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z682 78),(R (R (R Z4932 u15 15) u87 87) u115 115),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5466 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2731 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩,⟨⟨(R u65 Z843 65),(R (R Z5049 u15 15) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2007 103),Z5672,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2951 57),(R Z6981 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4075 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4096 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z5063 u86 86) u87 87) u106 106),Z864,Z864⟩,⟨(R u103 Z2021 103),Z5679,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2956 57),(R Z7005 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4312,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1250 57),(R Z5176 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2236,(R (R Z5855 u114 114) u115 115),Z2236,Z2236⟩,⟨(R Z3263 u119 119),(R Z7478 u64 64),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4598 u114 114),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u32 Z1406 32),(R Z5317 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2440,Z6322,Z2440,Z2440⟩,⟨Z3530,(R Z7754 u30 30),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4942 u15 15) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1694 65),(R Z5475 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2739 117),Z6578,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4152 u86 86) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5087 u86 86),Z940,Z940⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z5753 u106 106),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u121 Z3041 121),(R Z7141 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4374,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,(R (R Z5212 u87 87) u106 106),Z1302,Z1302⟩,⟨(R Z2268 u60 60),Z6050,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3335,(R (R Z7563 u46 46) u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z554 4),(R Z4656 u115 115),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,(R Z5358 u115 115),Z1476,Z1476⟩,⟨Z2481,Z6378,Z2481,Z2481⟩,⟨Z3581,Z7788,Z3581,Z3581⟩⟩,⟨⟨Z732,(R Z4964 u15 15),Z732,Z732⟩,⟨(R Z1787 u39 39),(R Z5501 u115 115),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6654,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4196 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5109 u86 86) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2151,(R (R Z5778 u106 106) u114 114),Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7289 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4474 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R Z5234 u87 87),Z1338,Z1338⟩,⟨Z2334,(R Z6166 u64 64),Z2334,Z2334⟩,⟨Z3385,(R Z7656 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z590 68),(R Z4706 u115 115),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R Z5392 u115 115),Z1553,Z1553⟩,⟨Z2500,Z6450,Z2500,Z2500⟩,⟨Z3637,(R Z7841 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z748,(R (R Z4997 u15 15) u115 115),Z748,Z748⟩,⟨(R u117 Z1903 117),(R Z5550 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R Z2909 u119 119) 120),(R (R Z6698 u46 46) u64 64),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4254,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R (R (R Z5152 u86 86) u106 106) u115 115),Z1137,Z1137⟩,⟨Z2210,(R Z5817 u114 114),Z2210,Z2210⟩,⟨Z3206,(R Z7440 u46 46),Z3206,Z3206⟩⟩,⟨⟨Z436,Z4511,Z436,Z436⟩,⟨Z1377,(R (R Z5280 u87 87) u115 115),Z1377,Z1377⟩,⟨Z2401,Z6250,Z2401,Z2401⟩,⟨Z3443,(R (R Z7696 u30 30) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4916 u15 15) u86 86) u115 115),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5425 u114 114),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2634 u52 52),Z6514,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3713⟩,⟨⟨(R u78 Z788 78),(R Z5029 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1963,(R Z5576 u114 114),Z1963,Z1963⟩,⟨(R u121 Z2935 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4050 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4104 u15 15) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R (R (R Z5067 u86 86) u87 87) u114 114),Z882,Z882⟩,⟨(R (R u103 Z2028 103) u119 119),Z5685,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨Z2999,(R Z7030 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z277 u86 86),(R Z4330 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1265 121),(R (R Z5182 u86 86) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2240,Z5903,Z2240,Z2240⟩,⟨(R u124 Z3296 124),(R (R Z7485 u46 46) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z529,Z4616,Z529,Z529⟩,⟨(R u124 Z1430 124),(R Z5322 u115 115),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u103 Z2444 103),Z6332,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3538,(R (R Z7759 u30 30) u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4946 u15 15) u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1712,Z5481,Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R Z6598 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4160 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5093 u86 86),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2083,(R Z5760 u106 106),Z2083,Z2083⟩,⟨(R u124 (R u116 Z3089 116) 124),(R Z7163 u46 46),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4384 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1314 u30 30),(R (R Z5216 u87 87) u114 114),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6078,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3351,(R Z7587 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z561 4),Z4668,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,(R Z5374 u106 106),Z1485,Z1485⟩,⟨Z2485,(R Z6400 u64 64),Z2485,Z2485⟩,⟨Z3591,(R Z7795 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z736,(R Z4970 u15 15),Z736,Z736⟩,⟨(R u4 Z1825 4),Z5524,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2819 53),Z6662,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4214 u87 87) u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1079,(R (R Z5128 u86 86) u106 106),Z1079,Z1079⟩,⟨(R Z2161 u46 46),Z5789,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7358 u30 30) u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4482,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R Z5251 u87 87),Z1347,Z1347⟩,⟨Z2346,Z6186,Z2346,Z2346⟩,⟨Z3412,(R Z7666 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z618,Z4731,Z618,Z618⟩,⟨(R u32 Z1558 32),(R Z5398 u115 115),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2505,Z6466,Z2505,Z2505⟩,⟨Z3651,(R (R Z7850 u46 46) u64 64),Z3651,Z3651⟩⟩,⟨⟨Z752,(R (R Z5013 u15 15) u106 106),Z752,Z752⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5557,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u57 Z2920 57),Z6716,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4274 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R Z5158 u86 86),Z1151,Z1151⟩,⟨Z2217,(R (R Z5823 u114 114) u115 115),Z2217,Z2217⟩,⟨Z3211,(R Z7448 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R Z461 u14 14),(R Z4558 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1387,(R (R Z5286 u87 87) u114 114),Z1387,Z1387⟩,⟨Z2413,Z6270,Z2413,Z2413⟩,⟨Z3469,Z7720,Z3469,Z3469⟩⟩,⟨⟨Z640,(R (R Z4922 u15 15) u87 87),Z640,Z640⟩,⟨(R u32 Z1611 32),Z5445,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2722 53),(R Z6532 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3721⟩,⟨⟨(R Z809 u96 96),(R Z5035 u15 15),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1971,(R Z5663 u106 106),Z1971,Z1971⟩,⟨(R u121 Z2939 121),Z6934,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4056 u15 15) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4120 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5074 u86 86),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R Z2052 u39 39),Z5691,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z3013 57),(R Z7072 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4346 u114 114),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1274 121),(R Z5193 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z5986,Z2244,Z2244⟩,⟨(R u120 Z3304 120),(R Z7511 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z538,(R Z4632 u115 115),Z538,Z538⟩,⟨Z1459,Z5332,Z1459,Z1459⟩,⟨Z2450,(R Z6346 u64 64),Z2450,Z2450⟩,⟨Z3564,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z696 78),(R Z4952 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1726,Z5487,Z1726,Z1726⟩,⟨(R (R u117 Z2752 117) u119 119),Z6610,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4170 u86 86) u115 115),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5097 u86 86) u115 115),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2100 57),(R Z5766 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3094 124),(R Z7205 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4398 u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,(R Z5223 u87 87),Z1325,Z1325⟩,⟨(R Z2318 u46 46),Z6122,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3359,(R Z7611 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4674 u114 114) u115 115),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,Z5382,Z1497,Z1497⟩,⟨Z2490,Z6414,Z2490,Z2490⟩,⟨Z3596,(R (R Z7814 u46 46) u64 64),Z3596,Z3596⟩⟩,⟨⟨Z740,(R (R Z4974 u15 15) u115 115),Z740,Z740⟩,⟨(R u4 Z1836 4),Z5530,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u116 Z2898 116) 120),(R Z6674 u46 46),(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4224 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1095,(R (R Z5132 u86 86) u114 114),Z1095,Z1095⟩,⟨Z2194,(R Z5796 u114 114),Z2194,Z2194⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7391 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4490 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,(R (R Z5268 u87 87) u106 106),Z1363,Z1363⟩,⟨Z2382,Z6210,Z2382,Z2382⟩,⟨Z3418,(R Z7677 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4906 u15 15) u86 86),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1566,(R Z5407 u114 114),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6489 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3689⟩,⟨⟨Z756,(R (R Z5019 u15 15) u106 106),Z756,Z756⟩,⟨Z1924,Z5564,Z1924,Z1924⟩,⟨(R u57 Z2927 57),Z6781,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4288,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1184 32),(R Z5164 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2222,(R Z5831 u115 115),Z2222,Z2222⟩,⟨(R Z3234 u64 64),Z7455,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4570 u106 106) u115 115),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1391,(R (R Z5292 u87 87) u114 114),Z1391,Z1391⟩,⟨(R u103 Z2432 103),(R Z6292 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3475,(R Z7731 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4928 u15 15) u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5452,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2727 53),(R Z6548 u30 30),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3727⟩,⟨⟨(R u1 Z825 1),(R Z5041 u15 15),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1975,(R (R Z5667 u106 106) u115 115),Z1975,Z1975⟩,⟨(R u121 Z2943 121),(R Z6967 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4066 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4134 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z919,(R Z5080 u86 86),Z919,Z919⟩,⟨(R u103 Z2058 103),(R Z5697 u114 114),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7117 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z334,Z4364,Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5206 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z6010,Z2255,Z2255⟩,⟨Z3321,(R Z7526 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z544,Z4647,Z544,Z544⟩,⟨(R Z1471 u30 30),(R Z5353 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2463,Z6358,Z2463,Z2463⟩,⟨Z3574,(R Z7783 u46 46),Z3574,Z3574⟩⟩,⟨⟨(R u78 Z700 78),(R Z4958 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5493,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2760 53),(R Z6628 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4186 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R Z5105 u86 86) u106 106),Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R Z5772 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7261 u46 46),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4414,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,(R Z5228 u87 87),Z1331,Z1331⟩,⟨Z2323,Z6138,Z2323,Z2323⟩,⟨Z3376,(R Z7639 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z583 68),(R Z4690 u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1533,Z5388,Z1533,Z1533⟩,⟨Z2496,Z6426,Z2496,Z2496⟩,⟨Z3617,(R Z7833 u46 46),Z3617,Z3617⟩⟩,⟨⟨Z744,(R Z4993 u15 15),Z744,Z744⟩,⟨(R u53 Z1881 53),(R Z5544 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u116 Z2902 116) 120),(R Z6686 u64 64),(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4246 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1101 u30 30),(R (R Z5148 u86 86) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R Z5806 u114 114),Z2198,Z2198⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7410 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z424 65),Z4507,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z5275 u87 87) u106 106),Z1372,Z1372⟩,⟨(R u78 Z2389 78),(R Z6232 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3425,(R (R Z7684 u46 46) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4912 u15 15) u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1592,Z5419,Z1592,Z1592⟩,⟨Z2580,(R Z6494 u30 30),Z2580,Z2580⟩,Z3696⟩,⟨⟨(R u32 Z778 32),(R (R Z5023 u15 15) u114 114),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1945 u46 46),Z5570,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2931 121),(R Z6852 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4296 u115 115),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),(R Z5170 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z5842 u114 114),Z2230,Z2230⟩,⟨Z3256,(R Z7460 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R Z514 u15 15),(R Z4584 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1395 32),(R (R Z5301 u87 87) u114 114),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u103 Z2436 103),Z6306,(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨Z3495,(R (R Z7740 u30 30) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4935 u15 15) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1659,(R (R Z5467 u106 106) u114 114),Z1659,Z1659⟩,⟨(R u53 Z2732 53),(R (R Z6556 u30 30) u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩,⟨⟨(R u65 Z849 65),(R Z5056 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2008 103),Z5673,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2952 57),(R Z6991 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4076 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29715 ok29715)
