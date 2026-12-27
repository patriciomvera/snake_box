import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31294 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656804573189) (lf 140748494716964) (lf 90117)) (node (lf 127005338427555) (lf 126454441230436) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 9372081008709192351820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507191877809) (lf 5903624713299868942348) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1384593) (lf 14362386518) (lf 846777889176649784) (lf 1384593)) (node (lf 34637904994347) (lf 100067235512366) (lf 34637904994347) (lf 34637904994347)) (node (lf 135804250415303) (lf 1022435872064864268) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 7305658328797149446158) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220755) (lf 8926462030) (lf 1153043563551637572) (lf 1220755)) (node (lf 9076626847213796245654) (lf 131953878499386) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376104025) (lf 124808529707040) (lf 6376104025) (lf 6376104025)) (node (lf 3195157) (lf 1153024868632461332) (lf 3195157) (lf 3195157))) (node (node (lf 1810593) (lf 837765198806204462) (lf 1810593) (lf 1810593)) (node (lf 11953940561512800755716) (lf 8855419040162426601526) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909355) (lf 1022424880169648188) (lf 909355) (lf 909355)) (node (lf 3490127) (lf 1153043560464629782) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1204359) (lf 119857371734106) (lf 8560118003799113007142) (lf 1204359)) (node (lf 3825606697) (lf 7527055302971760164908) (lf 3825606697) (lf 3825606697)) (node (lf 1080978823225868432) (lf 1144040757645852750) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958563) (lf 7231862344203410636812) (lf 958563) (lf 958563))) (node (node (lf 1663115) (lf 17046683655) (lf 972880879511126076) (lf 1663115)) (node (lf 1071953480082866342) (lf 819750797746552878) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8120901705) (lf 1022424877082640398) (lf 8120901705) (lf 8120901705)) (node (lf 14020088513050138345532) (lf 114358739255310) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 84023517546404981246148614) (lf 119853479051269) (lf 1044956073788506204) (lf 84023517546404981246148614)) (node (lf 11585104751532957909034) (lf 16107044942) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280644) (lf 1022435873675477028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 1153049057888632852) (lf 3195173) (lf 3195173))) (node (node (lf 990895282853150860) (lf 16107421808) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1035937878814244998) (lf 918836585276473402) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056363) (lf 124807857881150) (lf 2056363) (lf 2056363)) (node (lf 3490145) (lf 1153018272367902752) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1351813) (lf 94564711235589) (lf 1153040263003439142) (lf 1351813)) (node (lf 3959791659) (lf 11543707692) (lf 3959791659) (lf 3959791659)) (node (lf 14564352149) (lf 1144034160576069722) (lf 14564352149) (lf 14564352149)) (node (lf 2023651) (lf 1153024868095590412) (lf 2023651) (lf 2023651))) (node (node (lf 9961593089371192508422) (lf 102263641899066) (lf 1044949475376562236) (lf 9961593089371192508422)) (node (lf 11879702673) (lf 1135002771931119662) (lf 11879702673) (lf 11879702673)) (node (lf 8389369947) (lf 1022424877485293588) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118619870) (lf 1153049057485979662) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 2214797333) (lf 131950455947364) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 16107044964) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076843046387410583718) (lf 1022438072832983078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260721) (lf 1153012774138593302) (lf 3260721) (lf 3260721))) (node (node (lf 1319065) (lf 981886983952089146) (lf 1319065) (lf 1319065)) (node (lf 14564270277) (lf 8486484160886587736122) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 1022435875957178438) (lf 16175177901) (lf 16175177901)) (node (lf 3457387) (lf 1044923081460006944) (lf 3457387) (lf 3457387)))) (node (node (node (lf 204817) (lf 981880385204600878) (lf 936856486444302384) (lf 204817)) (node (lf 26941055082509) (lf 9298077842039919706156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269451923604) (lf 9372081023002843512934) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523817079) (lf 1153002877996924942) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 112159112495180) (lf 122059750096958) (lf 3288604689)) (node (lf 1499191) (lf 1144009971320422446) (lf 1499191) (lf 1499191)) (node (lf 6376054863) (lf 138002669158422) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 7231862348601457147924) (lf 3227913) (lf 3227913))) (node (node (lf 7969822190145161576596) (lf 138547525812344) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140750106263712) (lf 837769594302578742) (lf 140750106263712) (lf 140750106263712)) (node (lf 108807751456828358694338600) (lf 140749300523056) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 114359276126230) (lf 3195205) (lf 3195205))) (node (node (lf 92370051022980) (lf 131951999451214) (lf 92370051022980) (lf 92370051022980)) (node (lf 1679437) (lf 9372080998813587701818) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 17181728976) (lf 16175194343) (lf 16175194343)) (node (lf 3187075) (lf 8560036937906308562980) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548871) (lf 94568604295212) (lf 140751448342564) (lf 548871)) (node (lf 8486285992611741450374) (lf 139648580960356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854107422429315212) (lf 1144031961552699470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 936830095748923404) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1646761) (lf 1106020) (lf 140749836894264) (lf 1646761)) (node (lf 34637904994319) (lf 117659421818926) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804653068487) (lf 1044959917515800588) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 1153012773601722382) (lf 1040507) (lf 1040507))) (node (node (lf 1466515) (lf 139647037456462) (lf 1044949476047650886) (lf 1466515)) (node (lf 66524279136297) (lf 13690847308) (lf 66524279136297) (lf 66524279136297)) (node (lf 193520355475544) (lf 1022439171941974048) (lf 193520355475544) (lf 193520355475544)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229))) (node (node (lf 1548429) (lf 1035923582410866734) (lf 1548429) (lf 1548429)) (node (lf 918844288368394372) (lf 100063612010550) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958125) (lf 972880880249536572) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 936838893184253984) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 131951999639664) (lf 1153024869840420902) (lf 1335435)) (node (lf 11879653543) (lf 783720901215895596) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 1144052852273938510) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 1153011673955860492) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 981884783385329718) (lf 936856487249608764) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 8486340039101441851438) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564384921) (lf 1022435872199081998) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 1153029266276384782) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171532435) (lf 1035947769988956250) (lf 140753059315816) (lf 118208171532435)) (node (lf 68723570860077) (lf 119861129461846) (lf 68723570860077) (lf 68723570860077)) (node (lf 65427854647335) (lf 1044959919126413348) (lf 65427854647335) (lf 65427854647335)) (node (lf 3326245) (lf 936836693489877014) (lf 3326245) (lf 3326245))) (node (node (lf 88521357582479) (lf 837769596852715574) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 981886979388588090) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 17181728830) (lf 7584194661) (lf 7584194661)) (node (lf 3424613) (lf 8560118000500578123808) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 1035922479140667399) (lf 936849889374437424) (lf 188423)) (node (lf 12550774955) (lf 8043600165833586163756) (lf 12550774955) (lf 12550774955)) (node (lf 14832836757) (lf 9298239996915272777818) (lf 14832836757) (lf 14832836757)) (node (lf 2056403) (lf 990906276626792460) (lf 2056403) (lf 2056403))) (node (node (lf 96217938911371) (lf 1080966174210916410) (lf 1153040264479834172) (lf 96217938911371)) (node (lf 16174686381) (lf 8855419035764380090414) (lf 16174686381) (lf 16174686381)) (node (lf 16980353243) (lf 1022438071625023508) (lf 16980353243) (lf 16980353243)) (node (lf 17249067261) (lf 675621312126959636) (lf 17249067261) (lf 17249067261))) (node (node (lf 5972959257) (lf 139647037456484) (lf 5972959257) (lf 5972959257)) (node (lf 12685090977) (lf 131956831289446) (lf 12685090977) (lf 12685090977)) (node (lf 66527500755045) (lf 1022418282294476848) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227961) (lf 1153018271696814102) (lf 3227961) (lf 3227961))) (node (node (lf 11208532131) (lf 1135009371282964538) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 9371927876426256826426) (lf 15638143177) (lf 15638143177)) (node (lf 1135039063399170220) (lf 140752723689542) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3408241) (lf 972891879459455008) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598041) (lf 1080959577141149742) (lf 972891880533196848) (lf 598041)) (node (lf 97318390292621) (lf 9298122878036193493036) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 1022399588180606988) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 936831195394785294) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940559) (lf 117656670355534) (lf 999917870841004094) (lf 14026940559)) (node (lf 34638441930775) (lf 117659958689846) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364451415) (lf 1130525562327777302) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 747678906165018644) (lf 3178765) (lf 3178765))) (node (node (lf 1794207) (lf 819749700785061932) (lf 1794207) (lf 1794207)) (node (lf 4765294659) (lf 8855355989767643299894) (lf 4765294659) (lf 4765294659)) (node (lf 131957033582792) (lf 124806918291512) (lf 131957033582792) (lf 131957033582792)) (node (lf 3342661) (lf 8191237156723686408214) (lf 3342661) (lf 3342661))) (node (node (lf 30239724216359) (lf 981902377114878038) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285601153036) (lf 981896875664425036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911023) (lf 1044959922616074328) (lf 16040911023) (lf 16040911023)) (node (lf 3416479) (lf 8560081973902582349860) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 100066162434102) (lf 6789194543922755797030) (lf 286739)) (node (lf 1384489) (lf 1144040759793533030) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339946054) (lf 119854821228622) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 141303419117745) (lf 8559964867118130970636) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9597722763) (lf 16107217008) (lf 999913478834339896) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 131953073193006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191327264458147414166) (lf 1022405085873045518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 1153018271159943182) (lf 2089211) (lf 2089211))) (node (node (lf 151734014066692) (lf 1035945571099918422) (lf 8191345269503022563398) (lf 151734014066692)) (node (lf 12416639145) (lf 131955086458956) (lf 12416639145) (lf 12416639145)) (node (lf 827491) (lf 1022413883442593828) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 1153030366190682132) (lf 3277079) (lf 3277079))) (node (node (lf 12684894357) (lf 12215107638) (lf 12684894357) (lf 12684894357)) (node (lf 98530627489893313900199942) (lf 9298194941127789690934) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 1022439173821022268) (lf 1941675) (lf 1941675)) (node (lf 3440987) (lf 936839992695898144) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 138549069406332) (lf 1044926379994890278) (lf 1597603)) (node (lf 12416524453) (lf 102266124582956) (lf 12416524453) (lf 12416524453)) (node (lf 1794259) (lf 1035945568885309526) (lf 1794259) (lf 1794259)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987))) (node (node (lf 11610988683) (lf 1135007170716205110) (lf 936857586761252924) (lf 11610988683)) (node (lf 62125695672337) (lf 8043699246124900122670) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765696389844770185290) (lf 140754333843470) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 14093884496544902529086) (lf 972891878251495438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7896026202252887867526) (lf 119855693889626) (lf 8560289170271767347292) (lf 7896026202252887867526)) (node (lf 12685107373) (lf 139652339056726) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563297027211302) (lf 846767996055027750) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260711) (lf 8191093041535610290198) (lf 3260711) (lf 3260711))) (node (node (lf 14966579343) (lf 981884784928833590) (lf 14966579343) (lf 14966579343)) (node (lf 5973286981) (lf 1135009369000886330) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 1022435875822960708) (lf 8389501029) (lf 8389501029)) (node (lf 3457383) (lf 8117414157129253093408) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 1144008871808172039) (lf 7969840213335401267248) (lf 1237127)) (node (lf 11745452171) (lf 8043618180232095678508) (lf 11745452171) (lf 11745452171)) (node (lf 16443482309) (lf 9372081016405773746266) (lf 16443482309) (lf 16443482309)) (node (lf 1728691) (lf 8117540246923703418892) (lf 1728691) (lf 1728691))) (node (node (lf 783713206245908614) (lf 1144016568994218042) (lf 1153043563014766652) (lf 783713206245908614)) (node (lf 1466419) (lf 95665565499438) (lf 1466419) (lf 1466419)) (node (lf 16980353229) (lf 1022405086409916438) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 8559964871516177481748) (lf 3162371) (lf 3162371))) (node (node (lf 12416393367) (lf 1135033558861054054) (lf 12416393367) (lf 12416393367)) (node (lf 17248526497) (lf 16107110512) (lf 17248526497) (lf 17248526497)) (node (lf 66528037642341) (lf 1022424879364341808) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391803) (lf 1153022669743390742) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 112160790052940) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 1144016568390025274) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 138003474939996) (lf 7584211023) (lf 7584211023)) (node (lf 3424627) (lf 140751448309792) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1253511) (lf 1144009971924451374) (lf 140751448440880) (lf 1253511)) (node (lf 130304812884109) (lf 9298140892434703007788) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038939215151174) (lf 1022413881831981068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 6125039686479826386958) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 8926298190) (lf 1044957166320730174) (lf 11879587985)) (node (lf 101717107957911) (lf 12214796342) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245099679) (lf 1022408385615937568) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293453) (lf 1153018271562596372) (lf 3293453) (lf 3293453))) (node (node (lf 1794187) (lf 94568604008492) (lf 1794187) (lf 1794187)) (node (lf 13624729795) (lf 1035927976699084854) (lf 13624729795) (lf 13624729795)) (node (lf 1080992019110232232) (lf 1022435875017654328) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293511) (lf 990906277297881110) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120682653817520134) (lf 1135024764445753430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301381) (lf 9371927886321861476428) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992432) (lf 1044959923018727518) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3359103) (lf 8117396144929766834212) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 10604290126) (lf 1153018272770555942) (lf 1204357)) (node (lf 7046766631) (lf 1144052854421438588) (lf 7046766631) (lf 7046766631)) (node (lf 132505178579145) (lf 8053882958) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107209818288) (lf 936836692818788364) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1171595) (lf 16912523388) (lf 8560280143281303289912) (lf 1171595)) (node (lf 131403519221903) (lf 819750794927980590) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798001593970114710) (lf 1022418280012775438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 7969840194643703595022) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1253525) (lf 117656804851798) (lf 999917878491463768) (lf 1253525)) (node (lf 94905178124558541550665770) (lf 14362001486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892579) (lf 124805576114212) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 140751448211476) (lf 3211553) (lf 3211553))) (node (node (lf 12684796045) (lf 14362591318) (lf 12684796045) (lf 12684796045)) (node (lf 118210990497987) (lf 1144014369366933558) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958059) (lf 140750105632828) (lf 1958059) (lf 1958059)) (node (lf 3375457) (lf 7969786161343779700768) (lf 3375457) (lf 3375457)))) (node (node (node (lf 303109) (lf 11543814188) (lf 990906278371622950) (lf 303109)) (node (lf 15637881001) (lf 119858310889516) (lf 15637881001) (lf 15637881001)) (node (lf 14430134467) (lf 9372081014206750490710) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 936852085981806604) (lf 2007267) (lf 2007267))) (node (node (lf 13758734477) (lf 102259816349703) (lf 1153030368875036732) (lf 13758734477)) (node (lf 11216124826914660876304) (lf 981880382318821422) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14967070923) (lf 1022408384810631188) (lf 14967070923) (lf 14967070923)) (node (lf 141304358953183) (lf 140751448162318) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1677910037) (lf 1144034161180262490) (lf 1677910037) (lf 1677910037)) (node (lf 2072765) (lf 14630715482) (lf 2072765) (lf 2072765)) (node (lf 135805189808295) (lf 1022425978204897318) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457327) (lf 7305658333195195957270) (lf 3457327) (lf 3457327))) (node (node (lf 158331889188880) (lf 1135007172259708982) (lf 158331889188880) (lf 158331889188880)) (node (lf 14027399367) (lf 963872582892437562) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 1044959921273897028) (lf 8389500973) (lf 8389500973)) (node (lf 3309929) (lf 114359947214880) (lf 3309929) (lf 3309929)))) (node (node (node (lf 139271) (lf 837765197262700590) (lf 114361020956720) (lf 139271)) (node (lf 1417261) (lf 9371783753541599313964) (lf 1417261) (lf 1417261)) (node (lf 1098999269854691524) (lf 138546787582052) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121131109) (lf 1153042460281896972) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214731791) (lf 112159112331340) (lf 114362497417278) (lf 2214731791)) (node (lf 12282388627) (lf 1035923579860729902) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 846759199962005526) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 936836693355659284) (lf 3514795) (lf 3514795))) (node (node (lf 14563877013) (lf 1135039056553410672) (lf 14563877013) (lf 14563877013)) (node (lf 17248428193) (lf 17046683768) (lf 17248428193) (lf 17248428193)) (node (lf 66527500738601) (lf 1022438073504071728) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162431) (lf 7969840199041750106134) (lf 3162431) (lf 3162431))) (node (node (lf 10773096719422698307588) (lf 1135019266887614540) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758980235) (lf 9371981919621785370682) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 127558584238184) (lf 7449927727) (lf 7449927727)) (node (lf 3408249) (lf 1153043561135718432) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253509) (lf 12483338298) (lf 8191345257408394657840) (lf 1253509)) (node (lf 8707709976289488486540) (lf 9371981911925203976236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311441748119) (lf 1022424876948422668) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 8560009904213916385294) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 126452897726542) (lf 999913479639646276) (lf 1204243)) (node (lf 135801968320663) (lf 12482887738) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610177982622) (lf 1022420480244023328) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244303) (lf 8560117993903508357140) (lf 3244303) (lf 3244303))) (node (node (lf 981886983952547978) (lf 1135001674701570092) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 11953832472922519257092) (lf 8855401025763917086774) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892971) (lf 140752723574840) (lf 892971) (lf 892971)) (node (lf 3359055) (lf 1153040261929697302) (lf 3359055) (lf 3359055))) (node (node (lf 100617059377319) (lf 1080983767940464730) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510062301325) (lf 1135019264605716556) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419363561) (lf 5903597691702104670220) (lf 141303419363561) (lf 141303419363561)) (node (lf 3473791) (lf 8191201135623248773156) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 90119) (lf 131950321729543) (lf 936856485638996004) (lf 90119)) (node (lf 127005875298467) (lf 131951999451236) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 981902372551442510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856721) (lf 6051198665889813790732) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1646737) (lf 14630821978) (lf 936852088934596664) (lf 1646737)) (node (lf 26941189349391) (lf 102266258800686) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441649815) (lf 1022438071088152588) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 936839991487938574) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237139) (lf 9060679758) (lf 972891882009591878) (lf 1237139)) (node (lf 1107986675685179542) (lf 12483231802) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6376103969) (lf 138002669240352) (lf 6376103969) (lf 6376103969)) (node (lf 3227925) (lf 114359141908500) (lf 3227925) (lf 3227925))) (node (node (lf 1220749) (lf 918829992099020846) (lf 1220749) (lf 1220749)) (node (lf 13490495683) (lf 981884782378696758) (lf 13490495683) (lf 13490495683)) (node (lf 811083) (lf 891816086956720188) (lf 811083) (lf 811083)) (node (lf 3424599) (lf 1153049058022850582) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335431) (lf 10604290148) (lf 1153022670817132582) (lf 1335431)) (node (lf 7046832169) (lf 783720898397323308) (lf 7046832169) (lf 7046832169)) (node (lf 131955422757008) (lf 1135039055815114830) (lf 131955422757008) (lf 131955422757008)) (node (lf 958547) (lf 936838891842076684) (lf 958547) (lf 958547))) (node (node (lf 1155085) (lf 17046757502) (lf 990895278289043516) (lf 1155085)) (node (lf 8781442908838841073806) (lf 9297978763947629002798) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8120901657) (lf 1022425976594284558) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345131228) (lf 990869989521604622) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10256777044238889312262) (lf 119855693725786) (lf 140752254009436) (lf 10256777044238889312262)) (node (lf 12550824107) (lf 983118) (lf 12550824107) (lf 12550824107)) (node (lf 107598678076773038304280612) (lf 1022438072698765348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 6125039690877872898070) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 1294456) (lf 10805829783) (lf 10805829783)) (node (lf 8486466154191170060422) (lf 8486421110491804434490) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 15235416126) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 828750296527601696) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1613957) (lf 94566926286892) (lf 1153042462026727462) (lf 1613957)) (node (lf 3959808043) (lf 138550008840236) (lf 3959808043) (lf 3959808043)) (node (lf 14161584277) (lf 8855473103149164445786) (lf 14161584277) (lf 14161584277)) (node (lf 2023635) (lf 999876089398935564) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723237347941498886) (lf 1035930175722176517) (lf 140751448539196) (lf 81605370723237347941498886)) (node (lf 16174686383) (lf 1144009971320078382) (lf 16174686383) (lf 16174686383)) (node (lf 68725718605901) (lf 1022425976996937748) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153061709118554334) (lf 5903633724897170210836) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 3825410069) (lf 8926462052) (lf 3825410069) (lf 3825410069)) (node (lf 69823216672815) (lf 983140) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 1022439172344627238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 936845489583030294) (lf 3309873) (lf 3309873))) (node (node (lf 1319057) (lf 1035930179480633402) (lf 1319057) (lf 1319057)) (node (lf 15638012101) (lf 8855419042361449857082) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 1022438074980466758) (lf 16980484301) (lf 16980484301)) (node (lf 3506539) (lf 140748226281504) (lf 3506539) (lf 3506539)))) (node (node (node (lf 335889) (lf 981880385338818606) (lf 1153029268558086192) (lf 335889)) (node (lf 33538393350157) (lf 1080958476085739564) (lf 33538393350157) (lf 33538393350157)) (node (lf 1098999269854576788) (lf 138001326563388) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121147495) (lf 5903633721598635327502) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956877) (lf 112159246712908) (lf 127557308317758) (lf 9731956877)) (node (lf 31339772796967) (lf 9372080992216517935150) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604055) (lf 1022435872735952918) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 936838892378947604) (lf 3260681) (lf 3260681))) (node (node (lf 1302675) (lf 139647037456504) (lf 1302675) (lf 1302675)) (node (lf 140749837828256) (lf 9297996782744185028662) (lf 140749837828256) (lf 140749837828256)) (node (lf 108807751488355205487591464) (lf 140754334122032) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227973) (lf 999881586957074454) (lf 3227973) (lf 3227973))) (node (node (lf 94569074278532) (lf 10604183630) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1035940071326990412) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734831) (lf 17181925584) (lf 17114734831) (lf 17114734831)) (node (lf 3219847) (lf 936845490522554404) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 95668115193861) (lf 8560280132286187012132) (lf 155659)) (node (lf 8486322021408760414342) (lf 1080990365010231398) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898083468) (lf 119853479051342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419314385) (lf 5903633720499123699724) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7379454317793767374980) (lf 15436128358) (lf 936856486981173304) (lf 7379454317793767374980)) (node (lf 25841409253391) (lf 119858445107246) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609976533143) (lf 140752723214348) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 936845489046159374) (lf 1007707) (lf 1007707))) (node (node (lf 1728659) (lf 981902375571374166) (lf 140751448621126) (lf 1728659)) (node (lf 66524279136281) (lf 117661435084876) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585318752055656480) (lf 1044959918857977888) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3162391) (lf 1153029266679037972) (lf 3162391) (lf 3162391))) (node (node (lf 1810573) (lf 95668115800110) (lf 1810573) (lf 1810573)) (node (lf 1630279) (lf 1135007169977810998) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 990895278759051324) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 8560027928508030550048) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597579) (lf 10604290168) (lf 114360349868070) (lf 1597579)) (node (lf 12416524455) (lf 9297942734051098345516) (lf 12416524455) (lf 12416524455)) (node (lf 6107619411) (lf 981902373222563926) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 936845488911941644) (lf 974899) (lf 974899))) (node (node (lf 9887797121270128132100) (lf 1080963973643681799) (lf 7969876248729490063420) (lf 9887797121270128132100)) (node (lf 1450033) (lf 837765196256067630) (lf 1450033) (lf 1450033)) (node (lf 119311374549144) (lf 1022438071222370318) (lf 119311374549144) (lf 119311374549144)) (node (lf 9335178535360133824700) (lf 8117459183229922230286) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782210711) (lf 1035947770123173978) (lf 8191345279398627213400) (lf 118209782210711)) (node (lf 12685107373) (lf 131955757547606) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798918) (lf 140752723410980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 7969714098252183502870) (lf 3162407) (lf 3162407))) (node (node (lf 122606352326799) (lf 918834390145531958) (lf 122606352326799) (lf 122606352326799)) (node (lf 4899528773) (lf 1035930175722340410) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 1022425980218163268) (lf 8389533805) (lf 8389533805)) (node (lf 3457381) (lf 1153022670414479392) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 1035922481355735084) (lf 8560118009296671146032) (lf 319495)) (node (lf 11611234443) (lf 9371765739143089799212) (lf 11611234443) (lf 11611234443)) (node (lf 16443449541) (lf 9372026973210245202010) (lf 16443449541) (lf 16443449541)) (node (lf 2056371) (lf 999913475881549836) (lf 2056371) (lf 2056371))) (node (node (lf 6420178585566483398790) (lf 102263642062906) (lf 8191345264005464424508) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 9298140893534214635566) (lf 16174686377) (lf 16174686377)) (node (lf 1810651) (lf 1022439171136667668) (lf 1810651) (lf 1810651)) (node (lf 17249067249) (lf 7305586274501646270484) (lf 17249067249) (lf 17249067249))) (node (node (lf 5973155865) (lf 1080990361923141639) (lf 5973155865) (lf 5973155865)) (node (lf 17248526521) (lf 15436021862) (lf 17248526521) (lf 17248526521)) (node (lf 66528037642343) (lf 846773493613166640) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277113) (lf 6936804516513626652694) (lf 3277113) (lf 3277113))) (node (node (lf 11476967587) (lf 1144016570537721914) (lf 11476967587) (lf 11476967587)) (node (lf 8560262142083443769540) (lf 1035930175722520634) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 124809066971224) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 990906277968969760) (lf 3441009) (lf 3441009)))) (node (node (node (lf 598057) (lf 95666572296238) (lf 990906279042711600) (lf 598057)) (node (lf 97318390243469) (lf 9371909854331165917228) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 1022405085738827788) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 8191029986742780477454) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715085) (lf 117656804573262) (lf 140751984590910) (lf 10805715085)) (node (lf 31339772698647) (lf 119858981978166) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451407) (lf 1044959918186889238) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 936839991890591764) (lf 3195149) (lf 3195149))) (node (node (lf 1532051) (lf 837764099294576684) (lf 1532051) (lf 1532051)) (node (lf 5033746499) (lf 918834387595395126) (lf 5033746499) (lf 5033746499)) (node (lf 131957033582760) (lf 1022424879901212728) (lf 131957033582760) (lf 131957033582760)) (node (lf 3162439) (lf 936857584211116054) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 1035945572643422294) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 8486484170782192386124) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 140752723837016) (lf 17114718383) (lf 17114718383)) (node (lf 3441021) (lf 1153018272636338212) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548883) (lf 102265185689658) (lf 8117360117232259432486) (lf 548883)) (node (lf 2751782949) (lf 1135039058096914544) (lf 2751782949) (lf 2751782949)) (node (lf 12322848423038629232654) (lf 1135026961187029070) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9445818464107210014928) (lf 1153003977374351372) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1155211) (lf 1089656) (lf 1044949475108126776) (lf 1155211)) (node (lf 97318524510375) (lf 11677925422) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061571222) (lf 1022407284896333838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 936849887092736014) (lf 2056411) (lf 2056411))) (node (node (lf 151734215417860) (lf 1080981567239487574) (lf 1153042464174211142) (lf 151734215417860)) (node (lf 12416639129) (lf 13691191372) (lf 12416639129) (lf 12416639129)) (node (lf 843875) (lf 1022418281489170468) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 990906277163663380) (lf 3293463) (lf 3293463))) (node (node (lf 14832378005) (lf 12483543098) (lf 14832378005) (lf 14832378005)) (node (lf 98531217785703672605851654) (lf 9371981917422762115126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 1130525564877914172) (lf 1958115) (lf 1958115)) (node (lf 3473755) (lf 8560036935707285307424) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 139648581017726) (lf 140748628934694) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 112161729380396) (lf 15637749925) (lf 15637749925)) (node (lf 1728707) (lf 117655798054998) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 1153018271025725452) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13758472331) (lf 1144014369970962486) (lf 7969885255928744820796) (lf 13758472331)) (node (lf 11215841098488869093392) (lf 8855355985369596788782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765696388745191374922) (lf 1022399588717477908) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14093884496544902398014) (lf 990906276761010190) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7896026205551489900678) (lf 119855828107354) (lf 1153043565162250332) (lf 7896026205551489900678)) (node (lf 16980091067) (lf 14630551642) (lf 16980091067) (lf 16980091067)) (node (lf 131407277777095) (lf 1022420480646676518) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309863) (lf 8560027923010472411158) (lf 3309863) (lf 3309863))) (node (node (lf 122606218043535) (lf 1035927980457377846) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047028805) (lf 8043744288718243676218) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 1022438074846249028) (lf 7315693645) (lf 7315693645)) (node (lf 3178857) (lf 8191201133424225517600) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1368199) (lf 11678031918) (lf 8191201142220318539824) (lf 1368199)) (node (lf 12550758563) (lf 8855274919476792344620) (lf 12550758563) (lf 12550758563)) (node (lf 14832672917) (lf 126451891093604) (lf 14832672917) (lf 14832672917)) (node (lf 9224480056518695862450) (lf 8191327223218675843084) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 783713206178758790) (lf 112159112151116) (lf 1153049060572987452) (lf 783713206178758790)) (node (lf 3959873587) (lf 1135002771931299886) (lf 3959873587) (lf 3959873587)) (node (lf 1810637) (lf 1022407285433204758) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 1153003977911222292) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 1135033558995271782) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 138554572243056) (lf 12416589985) (lf 12416589985)) (node (lf 62129454227529) (lf 124808529838128) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473723) (lf 846759197478977558) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 1035940075085283404) (lf 12013887651) (lf 12013887651)) (node (lf 6107553867) (lf 8855473085556978401338) (lf 6107553867) (lf 6107553867)) (node (lf 7584210991) (lf 122059750137950) (lf 7584210991) (lf 7584210991)) (node (lf 3506547) (lf 1153040262600785952) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1384583) (lf 12214255621) (lf 8117540266714912718896) (lf 1384583)) (node (lf 6936768500368374268044) (lf 9371927868729675431980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215151126) (lf 1022418279878557708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 6493974567954688507918) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 9060515918) (lf 140752387293246) (lf 14027071633)) (node (lf 101717107859607) (lf 138550679928886) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202699612319) (lf 1022413883174158368) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326221) (lf 828743699457835028) (lf 3326221) (lf 3326221))) (node (node (lf 1794235) (lf 1035922482899238956) (lf 1794235) (lf 1794235)) (node (lf 14161600707) (lf 1080963973643878454) (lf 14161600707) (lf 14161600707)) (node (lf 131957033337000) (lf 1022438074040942648) (lf 131957033337000) (lf 131957033337000)) (node (lf 3342663) (lf 999913476552638486) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120685952419553286) (lf 1144031963700510806) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 1035940071327170636) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662171696) (lf 1130531064717836382) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3383707) (lf 1153022670682914852) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 10604306510) (lf 6936804525309719674918) (lf 1335429)) (node (lf 3288670245) (lf 95669054717996) (lf 3288670245) (lf 3288670245)) (node (lf 132505178579089) (lf 1080990361923141710) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464106941382832) (lf 8117288045344570212364) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11476787339) (lf 16912539772) (lf 1153043562746331192) (lf 11476787339)) (node (lf 96218744414351) (lf 7896026214343152943150) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 846754801915494414) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 8117414147233648443406) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 1135024762768031830) (lf 1044953874765250648) (lf 1237015)) (node (lf 11585104751533025091634) (lf 14630469710) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1859779) (lf 1022424878559035428) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 8191345242015231868948) (lf 3244321) (lf 3244321))) (node (node (lf 14832279693) (lf 14631026778) (lf 14832279693) (lf 14832279693)) (node (lf 127008023060679) (lf 9372080996614564446262) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859787) (lf 140752723607612) (lf 1859787) (lf 1859787)) (node (lf 3408225) (lf 8117360113933724549152) (lf 3408225) (lf 3408225)))) (node (node (node (lf 565253) (lf 11543085063) (lf 999913477626380326) (lf 565253)) (node (lf 8560118009301034123428) (lf 11543543852) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698569923) (lf 1035947767908565082) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 7969840193544191967244) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 102263641718842) (lf 972891881338503228) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 1035923578652573742) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029675210) (lf 1022413882368851988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358887647) (lf 1153040261392826382) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214797335) (lf 126452763508836) (lf 2214797335) (lf 2214797335)) (node (lf 16980091053) (lf 138553095848026) (lf 16980091053) (lf 16980091053)) (node (lf 9076870068535266394310) (lf 124808529756198) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178801) (lf 936839992024809494) (lf 3178801) (lf 3178801))) (node (node (lf 1319071) (lf 1144014371514466358) (lf 1319071) (lf 1319071)) (node (lf 14564270279) (lf 9298122885732774887482) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 140752723673156) (lf 7315497005) (lf 7315497005)) (node (lf 3342697) (lf 972865486348337184) (lf 3342697) (lf 3342697)))) (node (node (node (lf 204807) (lf 95666437734446) (lf 990888681219276848) (lf 204807)) (node (lf 26941055131661) (lf 8043699245025388494892) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679371776148) (lf 139646433427556) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389566565) (lf 1153049057351761932) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 112159246549068) (lf 140750776483902) (lf 3288473615)) (node (lf 12550824099) (lf 9298194936729743179822) (lf 12550824099) (lf 12550824099)) (node (lf 6376087639) (lf 1022424877619511318) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 1144046255204073479) (lf 12416458905) (lf 12416458905)) (node (lf 103366442483872) (lf 139654889193596) (lf 103366442483872) (lf 103366442483872)) (node (lf 66528037642313) (lf 1022439173015715888) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 8191201127926667378710) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 117658348077134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504387) (lf 9298239979323086733370) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 127557308473448) (lf 8523735119) (lf 8523735119)) (node (lf 3424633) (lf 1153049058693939232) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384581) (lf 13691297868) (lf 1153042462697816112) (lf 1384581)) (node (lf 8707709974640019669132) (lf 9298239971626505338924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610110881991) (lf 1022425976460066828) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 1153009475066789902) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 131950321729614) (lf 1044949475913433156) (lf 1543675923)) (node (lf 828762948696850582) (lf 117660227125306) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1144036915530088606) (lf 124805307678752) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260687) (lf 1153022669609173012) (lf 3260687) (lf 3260687))) (node (node (lf 1319061) (lf 1144008873956327468) (lf 1319061) (lf 1319061)) (node (lf 97926681079912863791333380) (lf 963870383869182006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 103360737296444) (lf 909411) (lf 909411)) (node (lf 3408207) (lf 8191345243114743496726) (lf 3408207) (lf 3408207))) (node (node (lf 127005338443943) (lf 119857371611226) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306155323533) (lf 1035940072535146572) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074417) (lf 6493893502061884063756) (lf 132507192074417) (lf 132507192074417)) (node (lf 3506559) (lf 1153024869706203172) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155655) (lf 139646903238663) (lf 8117450188125295378468) (lf 155655)) (node (lf 127005875364007) (lf 10604183652) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707800064226900869260) (lf 1080981565829988430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856689) (lf 6936642381429482881036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1384601) (lf 1089636) (lf 1153024871048380472) (lf 1384601)) (node (lf 34637904994343) (lf 112161863598126) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804250415255) (lf 1022439170599796748) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466033208) (lf 8117315068041846112270) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013723795) (lf 138547391594574) (lf 990906280519106630) (lf 12013723795)) (node (lf 1107986125593821334) (lf 138550948364346) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376071201) (lf 1022435873407041568) (lf 6376071201) (lf 6376071201)) (node (lf 3277077) (lf 140747420975124) (lf 3277077) (lf 3277077))) (node (node (lf 1548437) (lf 95668115456046) (lf 1548437) (lf 1548437)) (node (lf 13758931139) (lf 9298140897932261146678) (lf 13758931139) (lf 13758931139)) (node (lf 614443) (lf 114361826566204) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 6125057710773940551712) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597575) (lf 126454441500774) (lf 846767993571999782) (lf 1597575)) (node (lf 7046897705) (lf 8486285994806401679404) (lf 7046897705) (lf 7046897705)) (node (lf 131955422724240) (lf 138546787582030) (lf 131955422724240) (lf 131955422724240)) (node (lf 958515) (lf 7969732107153134878732) (lf 958515) (lf 958515))) (node (node (lf 9887652990688889487364) (lf 837769595309211702) (lf 999902477678002236) (lf 9887652990688889487364)) (node (lf 1071953480082866318) (lf 9371765740242601426990) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12691900403601495359512) (lf 124808529559566) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445872513900345131196) (lf 999877188910563342) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985504407) (lf 119853479051271) (lf 1044957173300133982) (lf 100615985504407)) (node (lf 1126003273486450858) (lf 16912449614) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1892455) (lf 1022439172210409508) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 6789122477532624715798) (lf 3260709) (lf 3260709))) (node (node (lf 10805829775) (lf 16912728188) (lf 10805829775) (lf 10805829775)) (node (lf 1035945575462789254) (lf 8855355991966666555450) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023323630321834) (lf 124809065988158) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375461) (lf 936849888300695584) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 94564711235591) (lf 1153043561538371622) (lf 1105927)) (node (lf 11745468587) (lf 139649520484396) (lf 11745468587) (lf 11745468587)) (node (lf 14832836805) (lf 1035947769116541018) (lf 14832836805) (lf 14832836805)) (node (lf 2023603) (lf 140746884104204) (lf 2023603) (lf 2023603))) (node (node (lf 96216999387275) (lf 1035930175722176519) (lf 8117540273311982485564) (lf 96216999387275)) (node (lf 11879686313) (lf 8043744282121173909550) (lf 11879686313) (lf 11879686313)) (node (lf 8389369933) (lf 124808529608724) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443678942) (lf 6124994653782087483412) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5972893717) (lf 138546787418117) (lf 5972893717) (lf 5972893717)) (node (lf 1432213954964668462) (lf 16912449636) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1908841) (lf 1044959919260631078) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 8191147084731138834454) (lf 3178809) (lf 3178809))) (node (node (lf 1335331) (lf 1080966175754420282) (lf 1335331) (lf 1335331)) (node (lf 14564335817) (lf 981886981401952314) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 1022439174492110918) (lf 16980484269) (lf 16980484269)) (node (lf 3285391) (lf 936856485370560544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598033) (lf 95666437914670) (lf 936857585955946544) (lf 598033)) (node (lf 33538124849165) (lf 1135001672419491884) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 1022395190134030348) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 6124994650483552600078) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715087) (lf 1135019265344110668) (lf 17181573182) (lf 10805715087)) (node (lf 31339772796951) (lf 102266795671606) (lf 31339772796951) (lf 31339772796951)) (node (lf 8523604047) (lf 1022438071759241238) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 8560027921910960783380) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 1144052852877934716) (lf 1302667) (lf 1302667)) (node (lf 1153024871049330848) (lf 8043699250522946633782) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 132506789404873) (lf 846777891659677752) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260741) (lf 1044917583901868054) (lf 3260741) (lf 3260741))) (node (node (lf 94569275629700) (lf 138549069316174) (lf 94569275629700) (lf 94569275629700)) (node (lf 51132458639373) (lf 963882478497087564) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 1022438076188426328) (lf 16175194287) (lf 16175194287)) (node (lf 3375485) (lf 7969786163542802956324) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286731) (lf 1294469) (lf 1153043561404153892) (lf 286731)) (node (lf 8486322024707362447494) (lf 126454441377894) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 43435743043599) (lf 1035947767908483150) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419314353) (lf 936831195260567564) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1138699) (lf 15436144742) (lf 972891881070067768) (lf 1138699)) (node (lf 34637770743823) (lf 11677761582) (lf 34637770743823) (lf 34637770743823)) (node (lf 135804653068439) (lf 1022398488803180558) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007675) (lf 8117360104038119899150) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 117656670470230) (lf 8191327255104513048646) (lf 1220629)) (node (lf 1405154423445192728) (lf 119860458373196) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 193520355475488) (lf 140752723378208) (lf 193520355475488) (lf 193520355475488)) (node (lf 3211543) (lf 936857584076898324) (lf 3211543) (lf 3211543))) (node (node (lf 1810621) (lf 1135002774213197870) (lf 1810621) (lf 1810621)) (node (lf 47834058006599) (lf 1144014369366769718) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056429) (lf 1022438074309378108) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 6789149504627947126816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 10604306552) (lf 990883183661137958) (lf 1335443)) (node (lf 15637749927) (lf 9371729710346070769708) (lf 15637749927) (lf 15637749927)) (node (lf 6107586579) (lf 9298140915524447191126) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 7969786150348663422988) (lf 811091) (lf 811091))) (node (node (lf 9887797121270329483268) (lf 100063611633671) (lf 8117450201319434911804) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 9297996778346138517550) (lf 62125695688749) (lf 62125695688749)) (node (lf 104576584825608357357961290) (lf 1044959917650018318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089087) (lf 8191246159524894654478) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 1080983766262743130) (lf 1153042465382170712) (lf 6715326495144419672198)) (node (lf 1548475) (lf 14362280022) (lf 1548475) (lf 1548475)) (node (lf 108203214782563847118798886) (lf 1022413883576811558) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 8560009908611962896406) (lf 3211559) (lf 3211559))) (node (node (lf 10671546511) (lf 100066161967158) (lf 10671546511) (lf 10671546511)) (node (lf 5973286983) (lf 1080966172667134010) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 124808530001988) (lf 7584194637) (lf 7584194637)) (node (lf 3359079) (lf 936852087323983904) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 1080958476085460999) (lf 1153022671488221232) (lf 581639)) (node (lf 11745452195) (lf 837764093925867564) (lf 11745452195) (lf 11745452195)) (node (lf 14564237461) (lf 1135026961187274842) (lf 14564237461) (lf 14564237461)) (node (lf 1859795) (lf 1044949472155336716) (lf 1859795) (lf 1859795))) (node (node (lf 711647915559436422) (lf 1135009369605242938) (lf 1153042463503122492) (lf 711647915559436422)) (node (lf 16174686353) (lf 1035923578652753966) (lf 16174686353) (lf 16174686353)) (node (lf 14832853197) (lf 1044959918052671508) (lf 14832853197) (lf 14832853197)) (node (lf 17249050865) (lf 936831195797438484) (lf 17249050865) (lf 17249050865))) (node (node (lf 10268893333) (lf 1080990363466727526) (lf 10268893333) (lf 10268893333)) (node (lf 12685025441) (lf 138553901154406) (lf 12685025441) (lf 12685025441)) (node (lf 62129454243913) (lf 1022420481317765168) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309881) (lf 936849887629606934) (lf 3309881) (lf 3309881))) (node (node (lf 12013838499) (lf 112160789872716) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 102262635266106) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 138003206504536) (lf 7584211047) (lf 7584211047)) (node (lf 3457393) (lf 999913477223727136) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760605869320014184452) (lf 1135002772669693998) (lf 999913478297468976) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 8855419034664868462636) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 1022407284762116108) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1153003977508569102) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 119855693643854) (lf 999920069864292414) (lf 11879456909)) (node (lf 34638307581975) (lf 12214632502) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 140752723296278) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 936845489448812564) (lf 3244301) (lf 3244301))) (node (node (lf 1794195) (lf 918828892587393068) (lf 1794195) (lf 1794195)) (node (lf 13356277955) (lf 9371864823832450269238) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110232232) (lf 124808529903672) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211591) (lf 8191246163922941165590) (lf 3211591) (lf 3211591))) (node (node (lf 88858040197222780681601030) (lf 1080981568917209174) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 981896877006602316) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1044959922884509788) (lf 1974385) (lf 1974385)) (node (lf 3473789) (lf 6936804524210208047140) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112160790323276) (lf 8191147093527231856678) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1144046257351671920) (lf 3288670247) (lf 3288670247)) (node (lf 12322920488879339945998) (lf 1144034160575987790) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9445818464107210014896) (lf 6493974566855176880140) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11476770955) (lf 983047) (lf 140751448506424) (lf 11476770955)) (node (lf 97318524510351) (lf 138550143057966) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076770979996205891734) (lf 1022408384407977998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 1153022669206519822) (lf 2056379) (lf 2056379))) (node (node (lf 10268876947) (lf 1080981567373705302) (lf 1153043563685855302) (lf 10268876947)) (node (lf 101717040758936) (lf 138552156323916) (lf 101717040758936) (lf 101717040758936)) (node (lf 811075) (lf 846766896543399972) (lf 811075) (lf 811075)) (node (lf 3326231) (lf 999913476418420756) (lf 3326231) (lf 3326231))) (node (node (lf 14832377997) (lf 13691502668) (lf 14832377997) (lf 14832377997)) (node (lf 98531217821732469624815622) (lf 9298239977124063477814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 1044938474623098940) (lf 2056431) (lf 2056431)) (node (lf 3490139) (lf 6789194540624220913696) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106501) (lf 139648581034110) (lf 1153030367398641702) (lf 106501)) (node (lf 12416589993) (lf 11543363628) (lf 12416589993) (lf 12416589993)) (node (lf 1728659) (lf 9298194958719975735382) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 936849886958518284) (lf 2023669) (lf 2023669))) (node (node (lf 11611021453) (lf 918836587625283642) (lf 8117459208518689669180) (lf 11611021453)) (node (lf 91882494582086001678942224) (lf 9298077843139431333934) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12765696389844703002698) (lf 1022405086275698708) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544365527102) (lf 999913476015767566) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551422750854) (lf 1135026961791287386) (lf 1153049062720471132) (lf 7896026205551422750854)) (node (lf 1548461) (lf 126458467762266) (lf 1548461) (lf 1548461)) (node (lf 128108608413863) (lf 124805710331942) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326247) (lf 1153011674626949142) (lf 3326247) (lf 3326247))) (node (node (lf 999887088878010510) (lf 1080963976731164726) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 7047159881) (lf 8486466146488078221370) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 1022439174357893188) (lf 7315693613) (lf 7315693613)) (node (lf 3211625) (lf 8560136014899087638560) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1630343) (lf 11678048302) (lf 8560136023695180660784) (lf 1630343)) (node (lf 12550758539) (lf 837764096744439852) (lf 12550758539) (lf 12550758539)) (node (lf 16443482261) (lf 1135033558256894052) (lf 16443482261) (lf 16443482261)) (node (lf 2007157) (lf 1153040261258608652) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 112159246368844) (lf 114362363183166) (lf 1187857)) (node (lf 12550856883) (lf 1144009971320258606) (lf 12550856883) (lf 12550856883)) (node (lf 2072797) (lf 1022408384944848918) (lf 2072797) (lf 2072797)) (node (lf 3227907) (lf 6789122476433113088020) (lf 3227907) (lf 3227907))) (node (node (lf 10805780629) (lf 1144040758250029158) (lf 10805780629) (lf 10805780629)) (node (lf 17248493745) (lf 139654083887216) (lf 17248493745) (lf 17248493745)) (node (lf 62129454227497) (lf 138002669371440) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 7305757412386998288406) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 1080976071359070284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 1035930176930496570) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 124809469624414) (lf 8523735143) (lf 8523735143)) (node (lf 3252619) (lf 8191345248612301635616) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646727) (lf 12214902838) (lf 8191327243009885143088) (lf 1646727)) (node (lf 8707709976289488486564) (lf 8855473077860397006892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038939215052822) (lf 846753702403866636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783959) (lf 7231844330904412749838) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 126452763508814) (lf 140753058463806) (lf 14027202705)) (node (lf 135802102669463) (lf 139650191573046) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202699579551) (lf 1022418281220735008) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162383) (lf 936849887495389204) (lf 3162383) (lf 3162383))) (node (node (lf 12550660243) (lf 1080958479173025836) (lf 12550660243) (lf 12550660243)) (node (lf 8338874188302428700867) (lf 1135007169977630774) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 1022439173552586808) (lf 909421) (lf 909421)) (node (lf 3375437) (lf 1044949472826425366) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120685952352403462) (lf 119857371447386) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 1080976068271964236) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138928) (lf 140752723886174) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3408255) (lf 936852087592419364) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 117658348478550) (lf 7231952430489609371686) (lf 1597573)) (node (lf 3825541157) (lf 6715398563727063498796) (lf 3825541157) (lf 3825541157)) (node (lf 131955422757064) (lf 126451891093582) (lf 131955422757064) (lf 131955422757064)) (node (lf 9445818463007429755056) (lf 8191075021639542636556) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13624270987) (lf 17046683653) (lf 1153049060304551992) (lf 13624270987)) (node (lf 131403384938639) (lf 8043600166933097791534) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401673) (lf 1022420479036063758) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675347516) (lf 8191201123528620867598) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10256632912558071889926) (lf 1135024762902249558) (lf 140751985573976) (lf 10256632912558071889926)) (node (lf 11585104751533025091626) (lf 819278) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1859747) (lf 1022425978070679588) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 1153042460818767892) (lf 3277089) (lf 3277089))) (node (node (lf 14832607381) (lf 1294436) (lf 14832607381) (lf 14832607381)) (node (lf 127008023044291) (lf 918836583800078394) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 140754334220348) (lf 1859755) (lf 1859755)) (node (lf 3440993) (lf 8191147090228696973344) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155205) (lf 11543830572) (lf 1044949473900167206) (lf 1155205)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 14832836819) (lf 119854821310554) (lf 14832836819) (lf 14832836819)) (node (lf 2007219) (lf 8117414146134136815628) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 963872583899070522) (lf 990906279848017980) (lf 1171471)) (node (lf 132503030849709) (lf 1080959575597367342) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810525) (lf 1022418280415428628) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 8191345238716696985614) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3825410071) (lf 126452897726564) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148527) (lf 139652607492186) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394278) (lf 138002669289510) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 8191102048734865047574) (lf 3211569) (lf 3211569))) (node (node (lf 10805829785) (lf 102265185222714) (lf 10805829785) (lf 10805829785)) (node (lf 15638012103) (lf 9371909862027747311674) (lf 15638012103) (lf 15638012103)) (node (lf 16980517101) (lf 124808530018374) (lf 16980517101) (lf 16980517101)) (node (lf 3359083) (lf 990879885126254624) (lf 3359083) (lf 3359083)))) (node (node (node (lf 335879) (lf 95666571952174) (lf 999895880608235568) (lf 335879)) (node (lf 33538124898341) (lf 918828888695078956) (lf 33538124898341) (lf 33538124898341)) (node (lf 1098999269854691476) (lf 1135033558257041510) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2072821) (lf 7231790287708884205582) (lf 2072821) (lf 2072821))) (node (node (lf 2214731789) (lf 1035940073541779532) (lf 118761215164478) (lf 2214731789)) (node (lf 12550824083) (lf 9371981913024715604014) (lf 12550824083) (lf 12550824083)) (node (lf 6376087631) (lf 1022425977131155478) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 8560009907512451268628) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 1144046255808168048) (lf 14563942553) (lf 14563942553)) (node (lf 140750106329264) (lf 837769591484006454) (lf 140750106329264) (lf 140750106329264)) (node (lf 66528037642281) (lf 1044959919931719728) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 8560136009401529499670) (lf 3547567) (lf 3547567))) (node (node (lf 10773348921001831055364) (lf 119857371365454) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504331) (lf 1135009369001230394) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 138004280246376) (lf 8523735087) (lf 8523735087)) (node (lf 3449251) (lf 6789149506826970382372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646725) (lf 1089614) (lf 1153043562209460272) (lf 1646725)) (node (lf 8707709976289488437388) (lf 1135001672419835948) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135804653084887) (lf 124808529543180) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 936838891976294414) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 131948912164871) (lf 140751448604740) (lf 3422740499)) (node (lf 1107986675685277862) (lf 119859250413626) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139652943790238) (lf 1022424878290599968) (lf 139652943790238) (lf 139652943790238)) (node (lf 3293455) (lf 936852086518677524) (lf 3293455) (lf 3293455))) (node (node (lf 1319053) (lf 11678236718) (lf 1319053) (lf 1319053)) (node (lf 11953940559313576148996) (lf 9298122883533751631926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007727) (lf 124807186726972) (lf 1007727) (lf 1007727)) (node (lf 3440975) (lf 1153042460952985622) (lf 3440975) (lf 3440975))) (node (node (lf 127005875314855) (lf 1135026963469008986) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886822541) (lf 9298239989218691383372) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363537) (lf 936826797213990924) (lf 141303419363537) (lf 141303419363537)) (node (lf 3539327) (lf 114360215650340) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286727) (lf 94568604278828) (lf 1044949473765949476) (lf 286727)) (node (lf 6715398561535624495238) (lf 138549069316196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854109071898132620) (lf 1135024762163740750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419347121) (lf 7231790286609372577804) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1646745) (lf 819207) (lf 114361557827640) (lf 1646745)) (node (lf 26941189316623) (lf 11677581358) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631447) (lf 1130525561656688652) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024123) (lf 8191102044336818536462) (lf 1024123) (lf 1024123))) (node (node (lf 14161207443) (lf 138547525812302) (lf 999913479773864006) (lf 14161207443)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (node (lf 6241853473) (lf 1022438072430329888) (lf 6241853473) (lf 6241853473)) (node (lf 3293461) (lf 936856484565254164) (lf 3293461) (lf 3293461))) (node (node (lf 1810581) (lf 963865988372807726) (lf 1810581) (lf 1810581)) (node (lf 13758963909) (lf 1035927976699265078) (lf 13758963909) (lf 13758963909)) (node (lf 109412288176133264657432618) (lf 124808529936444) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490135) (lf 6789140497428692369440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 131951999623280) (lf 936852087726637094) (lf 1204363)) (node (lf 11342766245) (lf 8855220876281263800364) (lf 11342766245) (lf 11342766245)) (node (lf 1080978823225868432) (lf 139646433427534) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974947) (lf 8191093036038052151308) (lf 974947) (lf 974947))) (node (node (lf 9887797105876965343236) (lf 100060793061383) (lf 140750105329724) (lf 9887797105876965343236)) (node (lf 1071953480082833550) (lf 837765193437495342) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14564384969) (lf 138002669092878) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 140747018321934) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171548823) (lf 119855827943514) (lf 140752388227166) (lf 118208171548823)) (node (lf 1548349) (lf 17046683726) (lf 1548349) (lf 1548349)) (node (lf 57731273252903) (lf 1130525563267301412) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 720658407912374294) (lf 3309861) (lf 3309861))) (node (node (lf 14966595743) (lf 17046945918) (lf 14966595743) (lf 14966595743)) (node (lf 1035945575395639430) (lf 963872580610670650) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 127558583386174) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 7969822190140798730272) (lf 3391845) (lf 3391845)))) (node (node (node (lf 122887) (lf 1035922481221517356) (lf 1153049059096592422) (lf 122887)) (node (lf 11611234467) (lf 6863008545114027376684) (lf 11611234467) (lf 11611234467)) (node (lf 16443482329) (lf 9371981937213971415130) (lf 16443482329) (lf 16443482329)) (node (lf 2056419) (lf 936856484028383244) (lf 2056419) (lf 2056419))) (node (node (lf 96217938927759) (lf 1080966172666970119) (lf 8191327249606954909756) (lf 96217938927759)) (node (lf 11879686289) (lf 981880382990008366) (lf 11879686289) (lf 11879686289)) (node (lf 14832853197) (lf 138002669142036) (lf 14832853197) (lf 14832853197)) (node (lf 141304359002353) (lf 6789077440436839301140) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3825475609) (lf 138547391594596) (lf 3825475609) (lf 3825475609)) (node (lf 12685090993) (lf 17046683748) (lf 12685090993) (lf 12685090993)) (node (lf 62129454243941) (lf 140752723427366) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211577) (lf 8560081966206000955414) (lf 3211577) (lf 3211577))) (node (node (lf 2617548835) (lf 102265185566778) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 9298140900131284402234) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1044959921408114758) (lf 15906480301) (lf 15906480301)) (node (lf 3375473) (lf 936857584882204704) (lf 3375473) (lf 3375473)))) (node (node (node (lf 335897) (lf 1035923580867362862) (lf 1153030368069730352) (lf 335897)) (node (lf 90673421238059478307651596) (lf 8043744281021662281772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106587207) (lf 1022398488668962828) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 6936651389728249266190) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456911) (lf 1144026464598868044) (lf 990910671452045374) (lf 11879456911)) (node (lf 34638441930791) (lf 12214452278) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909938767) (lf 1022439171270885398) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 6789149498030877360148) (lf 3326217) (lf 3326217))) (node (node (lf 1532063) (lf 11544018988) (lf 1532063) (lf 1532063)) (node (lf 1597507) (lf 918834386253217846) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 1022420481854636088) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293509) (lf 140747555192854) (lf 3293509) (lf 3293509))) (node (node (lf 1368103) (lf 139648580960334) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 9298122895628379537484) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718439) (lf 1022439175700070488) (lf 17114718439) (lf 17114718439)) (node (lf 3391869) (lf 8191147092427720228900) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548875) (lf 1294471) (lf 1153049058962374692) (lf 548875)) (node (lf 8486322024707295297670) (lf 1135033560538775654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232104501263) (lf 1080983764853276750) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789224625) (lf 8191029985643268849676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1006739467) (lf 16107044869) (lf 990906279579582520) (lf 1006739467)) (node (lf 34637770711055) (lf 126455514972206) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 8191147080333092323342) (lf 2072827) (lf 2072827))) (node (node (lf 1243006692703223812) (lf 117656804687958) (lf 1153040265150922822) (lf 1243006692703223812)) (node (lf 1405189058262794264) (lf 13691027532) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 193520355442720) (lf 1022408385884373028) (lf 193520355442720) (lf 193520355442720)) (node (lf 3227927) (lf 8560181044298291658772) (lf 3227927) (lf 3227927))) (node (node (lf 10805747853) (lf 1144009973467955246) (lf 10805747853) (lf 10805747853)) (node (lf 56630687948871) (lf 1035927977907241014) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 999902478013808700) (lf 1941707) (lf 1941707)) (node (lf 3391835) (lf 747685503234785312) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 138549069389948) (lf 999890383050096678) (lf 1597587)) (node (lf 11879653541) (lf 100067101294636) (lf 11879653541) (lf 11879653541)) (node (lf 1761491) (lf 9371927891819419615318) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 8191147079233580695564) (lf 811059) (lf 811059))) (node (node (lf 9731940491) (lf 1135007170581987382) (lf 1153029269363392572) (lf 9731940491)) (node (lf 62125695672361) (lf 9371783754641110941742) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765696389844770185298) (lf 140752723230734) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14093884496544902529118) (lf 1153030365788028942) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7895918115861830975622) (lf 1080983766396960858) (lf 1153043564893814872) (lf 7895918115861830975622)) (node (lf 16980091067) (lf 138552827412566) (lf 16980091067) (lf 16980091067)) (node (lf 108203214755541699262988326) (lf 1022418281623388198) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227943) (lf 936838892513165334) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 963870386419318838) (lf 14966579351) (lf 14966579351)) (node (lf 7047028807) (lf 102262635085882) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 138002669535300) (lf 7584194605) (lf 7584194605)) (node (lf 3424615) (lf 7969840204539308245024) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1171591) (lf 94566053412871) (lf 936852088397725744) (lf 1171591)) (node (lf 12550791339) (lf 7896044227642150830124) (lf 12550791339) (lf 12550791339)) (node (lf 16443449493) (lf 1144034160576233562) (lf 16443449493) (lf 16443449493)) (node (lf 1859763) (lf 140751448145932) (lf 1859763) (lf 1859763))) (node (node (lf 783705509597364358) (lf 1135009369739460666) (lf 8560289152679581302844) (lf 783705509597364358)) (node (lf 8855234388183685070992) (lf 1080959575597547566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16980353243) (lf 140752723279892) (lf 16980353243) (lf 16980353243)) (node (lf 141304291885296) (lf 7969669061156398088212) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10805780631) (lf 126452897874022) (lf 10805780631) (lf 10805780631)) (node (lf 17248526513) (lf 139653412798566) (lf 17248526513) (lf 17248526513)) (node (lf 62129454243881) (lf 124806381420592) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 7969822184643240591382) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 981896879556739148) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 1135009369001066554) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 124809335406684) (lf 8523751535) (lf 8523751535)) (node (lf 3482023) (lf 1044949473497514016) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187975) (lf 1144009971790233646) (lf 1044949474571255856) (lf 1187975)) (node (lf 130303739076749) (lf 981879284820557868) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 1022408384273760268) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 6051252710184853962766) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 119855827861582) (lf 140752253059134) (lf 14026940557)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612375) (lf 1022407286104293408) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260685) (lf 8560081965106489327636) (lf 3260685) (lf 3260685))) (node (node (lf 1532043) (lf 981879287370694700) (lf 1532043) (lf 1532043)) (node (lf 13624713411) (lf 981884780365332534) (lf 13624713411) (lf 13624713411)) (node (lf 128108541313192) (lf 138002669436984) (lf 128108541313192) (lf 128108541313192)) (node (lf 3260743) (lf 1153030366324899862) (lf 3260743) (lf 3260743))) (node (node (lf 88859811084653856798556166) (lf 117658348355670) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 9298140910026889052236) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171752) (lf 140752723869788) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3506557) (lf 936849888569131044) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 112160790339660) (lf 8560081975002093977638) (lf 1138821)) (node (lf 3825541159) (lf 139648580960376) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644899552838074382) (lf 126450683117646) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8892402629997261095088) (lf 7231844329804901122060) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624254603) (lf 1106040) (lf 8191345261806441168952) (lf 13624254603)) (node (lf 97318524477583) (lf 139649654702126) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061472918) (lf 1022413881966198798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 936852086116024334) (lf 2072701) (lf 2072701))) (node (node (lf 1220755) (lf 117656670634070) (lf 990910679236706392) (lf 1220755)) (node (lf 1531963) (lf 139651667968076) (lf 1531963) (lf 1531963)) (node (lf 811043) (lf 1022420480512458788) (lf 811043) (lf 811043)) (node (lf 3178785) (lf 1044949472692207636) (lf 3178785) (lf 3178785))) (node (node (lf 14832607393) (lf 1294414) (lf 14832607393) (lf 14832607393)) (node (lf 98531217821735768226848774) (lf 1135007169977974838) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958091) (lf 1044959920737026108) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 936845490254118944) (lf 3318163) (lf 3318163)))) (node (node (node (lf 172037) (lf 783720902222528556) (lf 972891879862108198) (lf 172037)) (node (lf 15637815465) (lf 117659287601196) (lf 15637815465) (lf 15637815465)) (node (lf 14698602707) (lf 1135024762164019286) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 1153022669072302092) (lf 2056437) (lf 2056437))) (node (node (lf 13758505101) (lf 102259816349701) (lf 8191246184813662093372) (lf 13758505101)) (node (lf 11216124826914795094032) (lf 963865983540903982) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14967087323) (lf 1022407285298987028) (lf 14967087323) (lf 14967087323)) (node (lf 115457101795695841518534718) (lf 1044949472289554446) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1253401) (lf 1135026961925505114) (lf 1153049062854688862) (lf 1253401)) (node (lf 16980091053) (lf 131956025983066) (lf 16980091053) (lf 16980091053)) (node (lf 131407143297191) (lf 1022424878693253158) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 6936723451720333836310) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 100066162311222) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 8855401027962940342330) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 1130525565414785092) (lf 8389501005) (lf 8389501005)) (node (lf 3228009) (lf 1153024869437767712) (lf 3228009) (lf 3228009)))) (node (node (node (lf 57349) (lf 819750798753185838) (lf 1153024870511509552) (lf 57349)) (node (lf 6862972516324592599178) (lf 9297996777246626889772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16443285653) (lf 1144040757645852772) (lf 16443285653) (lf 16443285653)) (node (lf 8389599349) (lf 8191345237617185357836) (lf 8389599349) (lf 8389599349))) (node (node (lf 1140973581) (lf 981896878013235276) (lf 999906875724562494) (lf 1140973581)) (node (lf 12282388643) (lf 8855473078959908634670) (lf 12282388643) (lf 12282388643)) (node (lf 16980353229) (lf 1022418280549646358) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 7231844334202947633172) (lf 3416479) (lf 3416479))) (node (node (lf 12416393365) (lf 1135039056419192944) (lf 12416393365) (lf 12416393365)) (node (lf 17248493729) (lf 16912449656) (lf 17248493729) (lf 17248493729)) (node (lf 66527500738633) (lf 1022435874480783408) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 936852086652895254) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 112160790216780) (lf 1351717) (lf 1351717)) (node (lf 14698520779) (lf 9298194943326812946490) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 138003609157726) (lf 7449927759) (lf 7449927759)) (node (lf 3375481) (lf 1153042461624074272) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1187973) (lf 12214919222) (lf 1153040263674527792) (lf 1187973)) (node (lf 8707655931444491223180) (lf 1035922480349102124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441748167) (lf 1022420478901846028) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 936836692953006094) (lf 17114783927) (lf 17114783927))) (node (node (lf 7674638256168252850316) (lf 126450682937351) (lf 972891881875374148) (lf 7674638256168252850316)) (node (lf 100617327796375) (lf 112162668904506) (lf 100617327796375) (lf 100617327796375)) (node (lf 139652943790294) (lf 846764697520144416) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211535) (lf 7969822183543728963604) (lf 3211535) (lf 3211535))) (node (node (lf 12550660235) (lf 94568604172332) (lf 12550660235) (lf 12550660235)) (node (lf 1613893) (lf 8486466144289054965814) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 1044959920468590648) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 140751448227862) (lf 3457357) (lf 3457357))) (node (node (lf 100616656707747) (lf 1035947771666677850) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306960662733) (lf 112158239916108) (lf 130306960662733) (lf 130306960662733)) (node (lf 1657386792527921200) (lf 140753059471464) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3441023) (lf 7969840206738331500580) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 119857371717722) (lf 936849888703348774) (lf 1138823)) (node (lf 7046766629) (lf 6862972516317008347180) (lf 7046766629) (lf 7046766629)) (node (lf 114912656949392) (lf 1135033558256894030) (lf 114912656949392) (lf 114912656949392)) (node (lf 974965) (lf 8560009903114404757516) (lf 974965) (lf 974965))) (node (node (lf 1400971) (lf 17046741118) (lf 114361826263100) (lf 1400971)) (node (lf 792729753094504590) (lf 8855256906177794457646) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8120901719) (lf 124804099719182) (lf 8120901719) (lf 8120901719)) (node (lf 14020088513050675216444) (lf 1153024868229808142) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10256777027746147745798) (lf 1144031962157006934) (lf 999920077514719324) (lf 10256777027746147745798)) (node (lf 11585104750433446281258) (lf 15435874382) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731139018789) (lf 124808529739812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 1153043560330412052) (lf 3178789) (lf 3178789))) (node (node (lf 14832607373) (lf 15436333158) (lf 14832607373) (lf 14832607373)) (node (lf 963880284776317062) (lf 8043699252721969889338) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056395) (lf 124807723647038) (lf 2056395) (lf 2056395)) (node (lf 3473761) (lf 8560081971703559094304) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1220741) (lf 837764097616855084) (lf 140751448358950) (lf 1220741)) (node (lf 3154485291) (lf 131952938975276) (lf 3154485291) (lf 3154485291)) (node (lf 14564352197) (lf 1135026961187111002) (lf 14564352197) (lf 14564352197)) (node (lf 2056439) (lf 8191201122429109239820) (lf 2056439) (lf 2056439))) (node (node (lf 9961448974183116652550) (lf 981886982408585274) (lf 999913479102775356) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 95665565319214) (lf 11879702697) (lf 11879702697)) (node (lf 6241869901) (lf 846758100450377748) (lf 6241869901) (lf 6241869901)) (node (lf 1153061709118619886) (lf 1153042460416114702) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 5972893719) (lf 131950321729636) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 15435874404) (lf 69823216705591) (lf 69823216705591)) (node (lf 8781695141208057757862) (lf 1022435873809694758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244337) (lf 8560036930209727168534) (lf 3244337) (lf 3244337))) (node (node (lf 10805829777) (lf 963872585442574394) (lf 10805829777) (lf 10805829777)) (node (lf 14027399365) (lf 981886980059775034) (lf 14027399365) (lf 14027399365)) (node (lf 16175177933) (lf 138002669551686) (lf 16175177933) (lf 16175177933)) (node (lf 3391851) (lf 999887084515213344) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598023) (lf 963865986829303854) (lf 140749300023344) (lf 598023)) (node (lf 33538393350181) (lf 8855355984270085161004) (lf 33538393350181) (lf 33538393350181)) (node (lf 1098997070428668052) (lf 1144040757646000230) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023543) (lf 936830095883141134) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1080976069815566412) (lf 120960238452798) (lf 3288473613)) (node (lf 837769598262853778) (lf 9298239972726016966702) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8523604059) (lf 124808529625110) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 6789140490831622602772) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 138547391594616) (lf 14564139161) (lf 14564139161)) (node (lf 140750106329248) (lf 8486340043499488362550) (lf 140750106329248) (lf 140750106329248)) (node (lf 108807456308923179341512744) (lf 140749300326448) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178821) (lf 1153024868766679062) (lf 3178821) (lf 3178821))) (node (node (lf 774711505958748292) (lf 126454441230414) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 981896882577490058) (lf 1144016568390189114) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449731119) (lf 17181573219) (lf 7449731119) (lf 7449731119)) (node (lf 3473785) (lf 936839992964333604) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1253521) (lf 1105998) (lf 1153049059767681072) (lf 1253521)) (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 138002669076492) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 1153011674090078222) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 131950455947342) (lf 8191345268403510935620) (lf 10134659219)) (node (lf 1107986675685277846) (lf 12483067962) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139652943757470) (lf 1022425977802244128) (lf 139652943757470) (lf 139652943757470)) (node (lf 3178773) (lf 8191201126827155750932) (lf 3178773) (lf 3178773))) (node (node (lf 1548449) (lf 819750800296689710) (lf 1548449) (lf 1548449)) (node (lf 11953940561512599404548) (lf 981884781036519478) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 909387) (lf 882808887701962812) (lf 909387) (lf 909387)) (node (lf 3457359) (lf 8560289131788860375062) (lf 3457359) (lf 3457359))) (node (node (lf 100617059360931) (lf 1144034162723766362) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306960629901) (lf 1135019264605880396) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419363505) (lf 1152999579327774732) (lf 141303419363505) (lf 141303419363505)) (node (lf 8926117895) (lf 999889283538468900) (lf 8926117895) (lf 8926117895)))))))
set_option maxRecDepth 524288 in
private def p31294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472c52085c116a249845ac85cf0cd6498c92c526585760a92931d1cb14822d0c32d85110b8e2c4c34687f10fee1fcc3ee87e50fa2492c319842923b949868d3858d0b121b0a926c7cf0f6147762c7858d097a130c25d8b38a397472c3f987e506521a342d3924b23ba131458951cb9346472c0b48b38a3671a3419f91b2a397268c3c6868d234e16342c491cb16b21b0c8f4c4f5165a2c8c26083d3249d472e120868d244e1ef42d38b430a22472c2c351d583ce08148f48b4aa34f49345ac92551672469c5a885bf0b7a2c4c9038b56a34f49345ac91a7249a2d642e791e516061a242c8858923aa1abc35a92430cbe19b4335834116962bc45968a931346081409582a106aa0c0a8ead24d16b2479458186890b4e1fc43f987e523aa2c4c2e385c323ba29041948b56a3ab1fe43e787c1249a2d642e792551672479458186890b4e0f448ea8b570b8a2d0c52085110482161a92fc3cf164549763f8874f24b71a24358862b063149668ef8b22a49b493492bcb3924ab05a44d1431b8d1a163c2c684bb097a492c18d9253a2c21f92928c58d0b1244ea926d1e5160649343648b5724961f943f9878d23964942925c68d0b4e492a928c68d0b1a16244d1924f165a13d433a86c4a49f10ac26d84aca49b130425f8b570b862c4a925d1af0d35484e3649212a4931fa43cd524789e6268a922c7e50ef31fcc3bc51bf8a2646fa921c6690baa1aba920c38f0a55478e3c791e2a47f039c066523d8b7a1b34352523b8786022a91cc71d233f467c03647498faa1d2291bc2330ae11efe16a91ba8ef71efc3f4877a8e9b1e5c3a65235885611ca192c645064948ce2e786aea463179430c522f8f82161a916c5e30d7948ae2f282a0a45319d435e46d78dae1f9a36dc6db0fca1a72913c5db1645489612785a4a4470f542d252198d161e3c90c91e2a44318f4328845ca43f1a5412785eb064a1914362521b8b8e486a90ec2490662486e05c8278a4331e3435786db0c3e1f9434d52178fe61e328f1c68b096212bc2bf91e2a42b1a2435a521386661a54908c65d09aa1a9a907c5db0d6948362f186c28f4319b4359478f8d0e1fc43fa86db0dae1f943c7920c8db31b643d0520d896212bc2bb86230d35482e0818134a4132c4c903d1f1164548162dc8a40a3b31a548ec51fd8b7247f43574433886610d401944978cfa04ac1824491892e190c24852038bba1a2433683430d61480639c8b38a3ff1a2434d91cd0d1219a42ea86b08a63144c29851fda39a1a828fdc5190a3a08228a2d1450d5d47e636d87bd0b0d47de2c387e50fe61ef23cac6d90f2947d626091eea3e71a5419251f18b6e130c8f7c4eb0d1247b434d87e50db61e343f89150a3db13ac1e985db0d12187c31186af084612b21ecc7e90f1d0f561ec83d50065108e211878ea3d71f9c36b87c90be547a62a3852ca3cf47043fb51e582ce268a8f1c6290d5d478628d851d006547762e18b5723ba2d0a8efc66b09da1aba3bbc7cf0eed477632d869ca3b71f9c3f487c8a3b30b5419251d7a2861f1a8eac3d10d121fd436b878f0fe21b6c3f284c30d36188c25651d38d121ac28e8c24f0549473e33e812b05fd47368d187f0a3970f4c59151c98f5a471e36d87c70bdd47163288498a3870b5419691baa3831f743d751bf871e14c239cc4eb16450a4635b8739052146f62c387930f9e1f028ddc5990b2a0c928dcc2c904e946de19a8274a36b02e413d51b385a60c628d8c5790b0a17cc1418414a35f196c5a151ad96b21abe34486aea357197435151a9895a0fa43c687f30ee9469e2728b22a34b1e348d1c7f30fc91ce639c87cf0ff1468610385e90415467e3e286e2a33b0b64329810705fd466e1b683a0a333010411381c903c1465e38091958fc61c628c9c0dd03714646096867d025d44fe33d913ea31f0ee4210518d8c8a19442474f95a31a3e541128f9ea31b08841118fa882af00fc0ab808aa2e714d41de91728a6f146429b85a4a30b01548c2431d86520c728c5c053048a091c10451898452089c13a5183a3063f3a8c3cfc707563f128c2c371073d460e1d98fc4a30344f41d283b7077210028bfc695049216927c9c15f079245ea7c2cf851f26084c7c54f858432087c7c2517d842a088c7c9517380a645ca8bdc0530456022a8bcc221061945de12285c722eb0f5c2d2516b84360034000825f03b245ac1595173841600c41d15171877210928b7c055077a022a8b6c3c70c1615c28b5c73d0e431f8c3905169844e014c0e4820aa2cf014c114820c8ed71f843b551658bd61afa8b1c3c7011545863f9874e83ef0b5c18881f705f9457e34482d30cda0c848aa86b0a2bb1d4428444238dae1fd220ec41d0106108a8adc3cf07d14536347914ca2b31c3c3ea86f8a2af19f432951478d1e163c32e9146a2a31a242ed83d30d5e18a42564751a2861e6218ec68922a21b6c3f2831d0ea21b5c3fa86b30d6a187c2ba869c863b0c6c312831ca2ab1fd48a9c7e90ea14546344874f0fe20c6c31586b2a29f1354351514d89aa1aaa18ec31d0af21a728a5c3c30ae14526344878d0f1e1b6c36b87e50fea1a6c2ba86aea28f0ce435551458b0e1fd43f487bea2871fcc3f851418cba1aaa89fc5190bd208142a1513d86e20e9a89dc6770d8944e626484ba8ad713841e7838f082115a62b480890ad5) (ReplayFast.packedGroup 6 0x49f628c927ca43b171c90e520d8d22483291ec68f247948b6348922ca4531a44914519180a246428d0c053234145063479140a4231a3c908519b80aa466a905c0512415477e2ed91dea2e708b48b9516d847245b28b2c69122c9081e02982068413014c104420b80a6082a107c053041d0e8e02a83a2874f01541d343a180aa0e821cfc055073d0e9602a83a4a27b015489e46c18d221b0235fc6910d7d1b0e34886c28d7b1a4435e46c58d221b1289dc69122750836029820c89771a4c25d47f18d261fc2353c68f0d4d075628e81d486eb146c1ba40cf809e033a069c04f01a5150e28c8542825f0144097413180a204c209ac051026904ce028813281a3013c06840cb809e032a066c04f019902ee01e80ba825b014409645418a32150229fc5190a7d14f628c853c8a77146429d41df8082077a0f2c04103c9078602081e083c701040f1438980860e22355c68f0d551aa634786a88d4b1a3c35246a38d1e1a8a953c04f254d4a7e343929ea51f0104947527f8b8249fa8fdc05323f538a6131825f1c511b463688014a55f032c04d92ad813a1692955c3a30a360dcc32952a98342024c05d52a781d24a8a952c37107414a8e04e80cca543013c02982a2a53f1a2c3468bc6a53b0154248529b8a22144c62a5299879e105256dc5dd0baa2b6a94bc249066205f413c5295885e117a949c4e509be304a948d28d005a040c1048304a51f01cc01181e0a51b014402983048db71a1c36d47a5a2861e92945c65b250f090c924c341250d1f9e92487e6a5130b2413e52878bba468e34391a2a50b196c2d8869d8d0e1a7239bc7cf0e6d1a7e343869ea4bb178430a51a38d3a468c92e477f8f9e1dfa3a7c4e90d5d1b6e36d874e88ef11dc329528385be194a940c68d04860cf418c527f807a010415e824504ed1f463ee84290fa1499e1098d44a03b01b493380ac9fbb01040218fdd2042147c80e527d8bc214f293dc4f5245949e62f186be8f1b1e343f992778f32142293ac5e5058618523d7c7af0fba1df2939c2d505f91eae3e787aa8dc31f54370806ca4e31ea43ee87eaa4df0544045526d88f6120c0da470b8fc21c2a935d24d0f25492e0ad924aa4d30ca441e46e38dc601b2614cc290e1d1c063f18700a4cf451436f526381f6047a617c691185e302626d84dd09be3022617c6930d2230569308c2f09c23052930c4e309ca300a8cac15302592e6e0dc86eba32a1baa556c34315592a8e5b18aa3173530e63ee87d18fa218ca37ac7e10de930a63ea871a89db13b46288c2909ce30e292fc33d173545163f186ea89db13b4274914489db30b42768c12a4b30574925c0f10115491e19f8aa386822a8a8f4c32910714776079808aa3970e3c47951c780921c3408f4927924e248c04546e38dc6043c3e28704a35b013c15447238faa1c8a8d5c0e90115469e0af808aa29f0b0c1b1514589d6301a89cc2cd0596022a880c5e50549118e34784d52281116e22d863b08c5403634886730bce1afa3e0c68d067e1e823dec693099246aa3d8c68f0cba453a18dc31b0f0747945814325864a1afa3bdc7dd0f050c6e18d8b570b862c4c92f87b116720c6c5ab858f0b1a1dec26c87f08ef70c6c5ab85bd16a22d0c59185d10b4e14442e28a4104821a342c387bd0fe61f1c2f78547169615143e087cf0ff2162c2c4877b071614ec32f867323591fc621891388f632c8c3d88b2d0fe2136418d8b570b862c4c1e885c5148209045a185110b7a2d4434685a70b1616242e8877b0b0e0e2c3de87f30f8e17bc2a28547169619e429d47b186362d5c2e18b1307a217145208241168614442de8b510d1a169c3d88b59201a2c8c2e88896a01b1fc426c831b16ae170c58983d10b8a29041208b430a2216f45a8868d0b4e162c2c485450a8e2d2c339853b07162c8c3bdc5d10b0e1dec20847818f461e023f8c31b16ae170c58983d10b8a29041208b430a2216f45a8868d234e169c2c685890fe2151c5a5900d165a1ec45ac86730d79403618d8b570b7a2d445a187f10a8e2d2c2a285c3234e16342c58589112648a433c8b590a7a14ec8cc839d07362c8c1c484eb2202147c80647f186362d5c2e18b1307a217145208241168614442de8b510d1a469c2d3858d0b121fc4596922916b2173c44bc587238e1ef23f8c31b16ae170c58983d10b8a29041208b430a2216f45a8868d0b4e1ec49308b588f63173c274866b22891ad607a808a8d631d743ab431b8636472c52085c716261a343588b59098a492c3f287f30f1a491c59c91e913451ac618d84d9239629042e38b130b822d442e786b10f621aba358d1cb148217045a885cf063613642e38b130d1a1ac435a87b18fe21fcc3f284c524951ac63348b4b0cda2bc42c8858924cd0c6e8e58a410b8e2c4c2c8858924c22d648ee924b0fda1f943e787f30f621fc492c926316721ac4315866d0cd2225c5788b4b0636499e1a08a93040a475615d82a08d6317045a885cf1686144434685910b121ac419f834115e22a4c15d91d50541498e2e39208a4b3472c520926116b2171c5898431240e2ce28eec4c323ba10c459c4897a34e472c520926116b20c9c933889724b22cb4931866d15e2268c09581bb06c20aec16381b502ca033a931d1cb148217045a8926116b2173c34692630d61499e1a08a9313460aec0dd8360a4b3)) (q (ReplayFast.packedGroup 6 0x2240408424a78b0ebc37051c58cfa04ac8e28496a78719ec2f482050a794f062c785a304e90c0e1f583fb0b490bee181864505f54d6611c9358a77f051407d846d02414ef621f844b0ca54eee0719392a773042432953b781f6043a9dac1cd03c14ece034806500d6076439387070de24ec6087800b01494e9e0348065001a00449d353af85ea0bc432953ad85ee194a9d5c7270de14ea637680a4a74f02949b6810ea74b122c1cf53a381f64dda9cfc08f273d4e868a286f6a6ef043c9bb811ea73f030437b9145014d4e7604880e301990c0632786410601496e346939d0f521d4c3fc925aa73b189c317939ba3a64e668aa8318a72f08bc0f053958462077a99fc4c109be4cfa91dc04324754e4e04880baa7231e2c341531989d24c629c7c665093e136c2385271a4e214829c6c62b06314e2e10a82131fc54e2606d80d91f2d3b8601b803b00723b829c3c6510925457e1db915ea70b1e2c3fb5383838e07629c0c26b03bd4dfe269845ca6fb010c01e8404a2af1a5416a9156a6f7053c0995379821e4dde380870ca6eb177435b537385aa0bfa9b8c21f233d4dbe32b869ea6db1bbc3825369a33e4da29b5c6610d654da63c484a4a6c30b549b05367840a0c129b2c103025d4d8e314857f09594d860c692d8a6bf19dc35f535d85aa194a9adc66126990a462ee8290a6b30f242b9531b86564c6a9abc67722c94d563318c38a6a70b5c104535181ba02b29a7c42309614d3634d91cd0d6546ee36086c30c8a46ea2c1c58309594d2e2f586c4a69316e434d534785760d829a2d14923c54d0e0a6812ca68319e429e533f8f1e1aca8c0c5df23014cf605e82a4a6771e2c34253398172171c12282bb04f148e691c81b8a66f195c96053358b4609e2999c15302654cc6115820c864b17ac1278324a28f1fc42649146a65f0edc1c4532d8712116a995c42f08b94ca68d284b0a64f3dec2369110a64b0e1422c532380fe109a990c14f02594c7e1eb9310a63b11840ae83c109554c6e12491f2a633198432b930ea62f1fd436b869aa62b16c432d869a89af135c355531384a6095421946bd8ce6179c35e53118b8e02e4203530fa29212b42bb857f0d364734357530d8f361e6436b914326171a6c2ba86aea613450c256857f0d5d4c1e2a2838b0a754c168e6869ca60707340ef530181d20a9297fc5c90b494bf61b6839ea56313149608787a5621fba319c7870c654bee2f3867307760f2429d52f98bce19cc2a1853b045a15ca97bc42f08b1031612880c505494bd61168206a5e7040c8c852f187b212b2977c3790eb601b2976c7db0d024bae3d687d6a5d31e5431952e78dae1f62972c10325c7054409652e1847215c296fc2a5054e093410552dd8e861b7a96dc2190dc14b6612791f281a702640694fab9fb63f4c33f8faaa5af1b7c3a182b6a5ab132c25d52d386724842968c6d30ded4b3e090870b0da94b3604c80cca5970b0415f808aa59312fc1e887b8a58f131c962c43109754a4625f9290a58717ac36152c1898a4afe2db869aa57b19d48b252bb8cae4abe2db84c3255e4ae68d2869aa56f03a406852b58efe1e4a959c47b09554ac636c85088d47170c26b86a2a55f10ac261929187a212b2944c22f03c949ee1e984aca4c70b1c162808aa49f040c096524b8dbe1d0c15c51ff8b6e13148ff524186721a92917c49f0d0147f61218320a36b08dc2b8477d8efa46c63bd8470a353039c0685181847e1ea28afc36d074545462a48680a03b00d480e47f38bbe46c2148c68905211fa634591a88fc71a1c8fe47e1809e4aba3eec2d925211f6e3379240864b1a4419247d580aa46023e9c4eb22a11f3e19f915e8ad7175c2b547cd8092498a3e2c69124f51f0e2e092888f7708d492547b98d16493a3dbc5c723691e8634487a08a5f144c29745218a221482295c5130a55076e01c81da83bb00e40ee41d9807207621bfc03b06fd0dee01d837a86f300ec1bc437d80760df2054c035015102ae01a80aa814b00d405240a7806a029a056c035015904860248120823f012408f41238092048a08ec049023902fe02380be8187011c06140c1808e03020f7c04b03dd07c602581f083db012c0f641f5809607d2089c03702250e0601d838083e7012c0f94111806e0442087c037021d0e4e0268392872b01341ca4391809a0e421cbc04d072d1ace34486b28a5b144c29647a78fd21e9a3d6c7f30f591d963e287648e631f1439847258f8a1c92377c7c50ddd1d063e287408df71f1437d476f8f8a1dba00ac7d500291e8e3ea87b68ec71f543b1472f8faa1cba387c7d50e1d1c0e3ea87028f0f1e8c3c347a98f9e48ba3cbc7cf0f991e2e3ee87da8ed31f743d4475b8eb61da23b9c75b0f751d863ad878a8ebb1d6c3b947598f2e1ee23a1c7970e851cce3cb87328e4f1e5c39346d38fc61b4a395c7e30ec11b463f086d08dcf1f843ac46e58fc21caa319c7d30c65161e3e1858680db1b9c03646df8dca01b236ec6df00d91b5636e806c802b1b5400a46d38da600523abc7570eba1ff435b520f8d12483a18cc68d06310c863468320863f1a3418f469b8d0e1a6a350c6870d411ade34486b689631a2c25844b58d1612d2256c68b095912be34584ae89671a2c25945238a22148a952c05525494a8e02792a2a32b01448ca52798d2249e291fc04f247d) (ReplayFast.packedGroup 6 0x1c0438c81b8aa3b057c8bd551b87760e7aa8cc24923b1545e0d694f6aa2b19dc360483586225442419c8351066022aa89c3c509554f1602693c4aa230064010808aaa1f005c00f808aa9ff06bca7f53b1a28a4ec2a86c14322f24fce9f981128de7004c00583e50de6029aa85c3e5014d54260249238a8a30f14a28550786de0e22a82c3c508f60e7aa81c04d06d24bbaa80c2390add025e04a80970b4953fe23f94f6a9fb0a3c05f544d844e5132a7dc71b037153e6042808909551b8e01b86e2a9ef054c9b254f5885e1262a79c03d01d6022a9c9c3fb272553c61e28426a9df0de4a76c72b0ed90a6632b869c852b0a5414c85a4a9d706bc9b254e988da047a9d5c0ab27564e0aa73c5350ae153961de85352549538e36f94e18e9a0c32a6fc73303e1121e01c813f00920ed49b84107890e041c09754dd82064652a6dc21d05d20c32a6cc3a5074e020c01580cea9af084c0e381dca5d304e49d144b381fa4ba425954d5884a107ca69c5bf0811534604d8295019d4bf61db92fca2c703d48b154cf88da33aaa66cde90a0a37c2a65c09923c1531e2ce94c6860301440298300a993014408191e102ca04b2652c0d91949531e13d94b304f145362e2863906764532a62c6110839530e0a1810ea98304e4a5fc0fb02392fee2a38bfaa97b1464a57cb3f1686152c5a054ada95a3762933d4af24ce34a2a5dc01103b152e63068568a96f038c04880caa96b010401e827aa96714749cb54998a3219fca4c54b1a92e2d2aa57c21f0432343aa56c3b31b59529ea5386dca957037463e54a98dc21b7437693b18e024ec2a53c7010225529604880cea947528c6ae82151a89528e11182191a5951ee1dd947aa9433404a4fcdcb0a0a3752a4ec711023d526ea3c87188ea71ea43a9831ea7fb16a49fe549996962d0ca4bc54716a152562a48b48a9271bd405f54918a3a518aa47c51f19f9523609d811e8ecb1d94388548b809a012466e548981c2492aa43c6410c9a146428d83a1092952166fb8deb0cfe35e2a41cdcf0a0e372aa40c51d28ff08cc0f0547d89b610ac257547b8a32146c23d83a2a8f34514052547787e251d61df8388a8e70bac668545b807e516aa38c6410c9e0bfaa37c4f528db0f14a35d3d3084951a61df80ef07ea109aa33d2dd05654a8695091e0a8cb03bc20f546384620782a30c14104324f826f3cdc51bce11b4673545f857a1852a2ec2290411516e080809323c15166363922ca8ab0f1c307945381ea1092760c17102da00ca658c5cf0cc2474a44ac4e3176514e602485391cd9221e2c48591054914e60258e8927ce3a540268eaf28a614d47608539112a3aea29cc04b1d12466473f8caf1962013475794530a7251549fc85351d82515c17b8886a8ab0134757804b1d12514c29a8ec10a7232c4657863d27ce466474a8e7f112a3aec443d3bd110e3aa2a29c04b1d120134757945505e63a54a2d84831d765164a29545b80963a240268eaf22be3aa48cc8e7f28b2221c7605459845a5162a2ac04d1d5e012c7449455041600b4a2b8ebb27ce3a5444a8ec128b30ef42b7545782a6120c0985455809a3abc044808528aa3aec24183a3005e04c2a2ac04b1d1208ac74a822d28a73b0444ac67f11295146079841e8f131d943c448878a3e221aa27c22b04154eb68c893ad025951360e481de8d471974351538f88564e3aa25c2d50cf60bfa129c2db04a647ca97ac54325ea14eaa02c5c704f5414e32c94049ff338fc7fc826120a551261af861106b5511e365920c8ac7158c3ac8706a88b0b2430a54438cda474aa00d4010fad51061eb84baa87f08c40f2543d8cd610aca1b543b896a1e543fd91dea8734c143575433885650caa1bc4c1261d1876197923c8c3718742c4861a8fb7144c3ed5435829e04baa19c4c1234b1a6c8d2927aa5cf1a6c9738680a86314ac340838b0936123aa17c4ef0d894bb62e885130a964bb2a16c7ad0fc950ae3f687970bdd1d3e335874ea8531b5c34e54278aa21a02a12c4d12281508e19791d8a6bb1a549ae541f8d621ff48e942b5814a507c15a542181be0acc052941fa28a1cf2975c68125d614aaa0ed1d30b020c62a0dc78b0f95506633c853aa82f08cc0f2541587860e22a09c4c124f61e543f786a0a8234694257540f8b9e16b42f7540d855617c2a05c67b0ca550260e48206a7fb173c330855127fa474aa01d4030ff11e9e3d387c8a7234e443fb5407885e12aaa02c5510a41500e3cb85f0a803450c35753ffa3ae1aba89ac52722694ff68eb85eea7f70a3c0f653f9820e041432953f78bd20a82205c153090604ba201c5890b2e10121ffc40b0b1e100a1f7c3ff07de16929fac30d27e71d3438353f187560da49f7c10f27920de29f6c52703dd4fae0188388a7d3000c05353e782a208ac1798314872f149c0f783970eba1cd29f2c70b02394f8e1f983888a6714cc1d053e181ba00d402480fb0dc54f7e2c885a3080d056e0ad80e524754f761e4856ea7b71c0403381128e2b1d7438a4f6d809a01247b653d98bce1b12379c3790eb61bca9ebc571010a12aa4c2c98509c2261a9eac0f5084d4f4e03f84aaa7a303bc21253cf823a00440f6531f899a4c7a963c3d7258d4f3631a864308b94f2e2c48597080d4f263ad8708958b05742554ab7956e136c2708ab8956f2b1426e8ab6a78f))) (q (q (ReplayFast.packedGroup 6 0xf6e1ed83dd0975585628996148a6317542985249865209042dc9248acdb557c129820883ff09142f582bb054a0a849ce81f903fe078413955cd899a5732b35c5a90f5159a60d0809302f1599e078966584520b3ab31c6772a95598633e8437025613c4249565f839a194ab09c2d72c25597686490d30cfe4212b2dc6750ca559662f5942f8cea50baae9c14d2ba5595e61c83d90b0559562ee91d2a4fb19ec93e5653884649eab28c41b22f5593e0da964d8132033a912c5e5244956962f295a48873124c24884390741592e34885eb244959261209153063d591e1eb84cd2ab5591633a84ef0d81590e27a86c0ac8319dc93c537d80fa010c01e807729aa4df2b1fc245243558f627a913aac771744af85639abd24bd208dc11b08e558deb038408ac6b179c29d51c78da604e48e356318cea17acb18563389b24f62b18c4f50d8958be33a848eac5b04ac27a81b487cf1ddc1f353558a264d52b15c51f06f558a62ef87a8ac4f014c02a85428e6307b43988710abeb1734afa562581120822b11c1c9041158862e6854b0cc614b2b0fc54b0cc61a0aae8c2d72ba14a0e0178031250558760928160ac37031c07b561981724f7c90d5617886e194ab0ac5d723f1584e16c8032ac23021c0428572ac1f16a42a885eeac1b414cb05c7a70bdd58262f386730a79581e2c785a304f55816020803d04e5580e9ec8568ac0317ac89d4bf98b5a16a45fc55ff805e05e2afec10b02f145d62df9174abf719e493e55f98b761ea21b7c36f07bd57de2e885f2abeb152c2f84c5d8aa23172af9c3ed07fa1692af8c7970be557be2c48597080157b62e985f0abd7068407692a8abd301541ce8032abcf08ac10447ad8f5a1f1aaf2c20527ed4d9e33d936698af152c62b55e38bd208040ea94170a795786028804f0369577e8c69195093157768ec85992275576e1ff840700860f52978c74f085613a497887f4abb30b242e08618abaf40041328e44abab054409755d381fe04baae8c24d03fe0752ae7c5b10cb6148a1eec3dd006510ee10181d487b710ec1ed84baab9b0f5c05c85c70811572e1e884c326524c523a9c68d0ea5500e2e785a919621544a0155c98bca091415e85c10542466413a55a5848a17042d2552da27e54b49e153978b8e50149cb82788d4f1aa435385890c6a1afa982d30523a512ce11b95a4885b10b425953178b564c5a997c42f265d540e1d59502a757084c9d5541389ba504a1cbc3af072d4bb633792eca557015495547e987a21fa2a0fc66d283d1e261d68788ab270ed4ac9558781ae561aa6dc13b29b507ce10c81f2a81747eca054765875a1d92aabc6612aad225626f8894a7c304ec9f053dd84724f729ebc3c927ad56ee16995baa887179ca2155b38cea56caad0c1512b41571e0a18112a3bb01448ee54e9827e53a2ae2c141021d4e7e06b939e82b708e40ad53ed84324fb2ae1c21d03b156d633995b4ab57054cad555c18466568a9f1c3c727c556fe0ae9512a727038c9c95531847254d2a63c22d2a614e0e1099382a0a716a482954938b16531a299c3bd0a651f6e2eb87daa74b0ee49d25381845e4e0299cc33526711f3609c87cc8f8b19d43e2473b81b60adca49873aa813089ca0454d181ce534229cc0470a71529607194a4a7b319cc9ec54258b865092adec3b92549466e1db919aa83f0cfca0f91b2ab77090419f8318a88719cc97a5317a62e510aadcc4eb096156de25884230d6d4e6e19c923c8af315d42bc939aab6b13d49ec55b38bce4f642458542ab632e545ed833d15bd469e11a91a6ab5f0e2401580baab5b08bc0ef4789827e0da4236837d0f121292ad5c485026156a639587b4ab4f0ee41d255a5a27215c2ad1c3c30add568617a83148887110c22b8652ab3f012409f86e0ab3b086428f81db838e076a956c0e7019e5344956559b801e030aaccc251053a4ab2acbc0e92b2b06c49665593844a56460a586e0ab1f170430b558d80761d8c370800906f11bae3759192a74f4e9c9d9558b8bda0ae2ac4d1452a8d561e1f2939eab0b4be42b455838b12166413a47418e821c72ac0c0e9019d55260779548a2c708dc8b1557f8142027c2d2557d81e6109aabdc3f5071155e60e581e0aaef0db41c4557581d2107aab9c5bf0b494cbe9e6845b265e1252ab8c5b707a2130c1f351dd829e4772ab7c67524f155b60b7816b23c11f8614a80e70fc155ae1e783e6aad30ee41d0556793e6279c27389fea7a7002c08e42a781064f4a14fc2a70b320a7aab2c2450576221c13c55638ffa4852ab0c2d52635557e16a92d8aabb0394966555b886e13bc25d55598c7a0bfaaabc6572871555612187ceaaa7178429d55518f32450c8ef54bf81f652faaa7c139276d5536245812eaa971b2c93c554987ea02ea9dcc25903c5042e08593b8aa8f023caa341f3851e07caaa3c0d7014d55160e381ecaa870eec045550982765422aa0c1b3273954fe1d99238aa7b17b420e553b805e54ea13ec0e9019907ce29381f284e709cc2c8827caa77120c1cf5539824254de38a83948ecb0da49df876506f953ce0ae94f2a81700b4103820905b2502aa9ac15f062954ce1ca94ed06f954c629a820aaa5f14d41de83a0aa5b0ef41cf552b87ea107aa94c239011552fe09c9379297d549e0d19364aa4b023c06b80c0aa4703eca90c10f2a3f) (ReplayFast.packedGroup 6 0xaecb6a564383760d6ab1ac5bf0c290cee26a833b0b8a4502b07c1410dc557e6b2780e703694d1e19a9346804f04c401380ceab6f0f1caba520d89e64832a2fc6732c69507e2f195d8a837152c2a48b40a7fb1544940534d8b524c5e2a8942728364a02950c79b0a11494e9298a90a50317442f752118b9a17ba8c6c33d152d312634886750ca612648c6815327f204b2569c6752c852a4616992808633090c18c48418b5a57da3f8c5d12c1d10e624883b908711f063f8858f22811ade2e085e528bd161635b88410b0a2b4c169833f2dd61f0442086b7148525c62d685f28b0b25c442086b7067e199c2c291d30bb65b622c2c68d05a61fdc62485110cce196461c84290ff21a4c54885e50586161426683d72d1e5ad40b8816d047a4a848ba45858f82210435b85850482290a2c2c68d05a61fdc62485110cce196461c87f9242216d42c252118d1a0b4c28886670cb230e43e088410d6e29842d9858590821adc33384cb2d961612548c4290f82210435b8667152213341eb968f04825a8453d4a918f82210435b868d2d4229ec1208a909893210435b8b4497fb173c2f74adf81ba48e22c2c68d085218b42c287a8952318b453d8bfd18462a162ed95f88f9f19645a247c18f821f3c4b8c6670d6e2104265843112e20f5cb478243152925c633384cb0862161435b884124222b7c3fc45858b0a25c23e7c8410d6e507c19f8b4527fa57245a947c195221f3c42086b70cce2a1419f866705a6137c3e087f522a656da5f7c6cf06c12b7e5a28a952da22c52569d2930f812a4635b87cf1082199c5488a85987e2fbc5698a8515961fe4b6883cf18252b4e42086b7067e30fc9fe8c49283e5722548c6b70f9e210425f8b14950b1f04b5184df15951f3e99c88410d6e507c54282c9243646cc11e87ce950b210435b833f150a4ff4aaa8ade950b555456948419082132c5424a5d8cce1a045488684908329744208657067e199c98b8a330b6e13149a684e51469296e26084c514b54c5e52e8a8507ae1a4c420833f0cce20e441e8a3b27fa28fc218968f02e205b411e824323c245d42f28a1a950b29744208657067e199c51d8a8514712a4633f8508950b16c4b7947418e8206e252ed3170cae507c333833f05a65bc428885b12de6297496087e5228645848e985810641297652e84d309962c3252eca9116222c3421895c9150a5a8c52e87f89523555499c8a9115160b2421883d7243608f4b4756f389be13049a656f1867e4cfc599816913394c5e19f8657262e4ff42629555161e4ce454656ef855a2b4ab74c5bf08320e1c30b83c908b55b9e0e4947eada314442d996e8a4230cfc8d991d294bb090cb748971879a5a3a420c3292da11adea0f833f0cce0b4c34689710d6e173c65887f90fee1fec3d587970db2509432e84d508c6169c2e296e709be5bbc4208a5d108a12fc2f785f30a12484428656ef99625bae3fa915304820c82b73c78b2dd548462ae855b01c25b9a35bd41f242250943668b1112e2507c23185c524221b3419f8667097e28fc35b8b20addb165c20456e98d1a177412187a892e325c419f866705a61a34b748cb10ff21fdc3d5878b0cba135459996eb8a2219643e8c7d12dc95ba64b8941f24221b3459b56e7894648e2b50c33f27f925c6b5084cf283e199c32e84630862163c2e287f12d1e13640b482410f821fe43fb87ab0f165b9cb728970adcf199c218968f048228fab72d053284e0ddc24d8458a84f1964a1356e389ca483ab48c0e12471594e1e084608d6f176c35b96532d221fe2b29c6b709d6594ab70c119062956de19085810b0a56dab48c62d2d215b7e1ec84b0adbb197491e56d5848a09d2a0fd41f064e5b4419c96d4adb7127c284541f864e5b4419c82412b76507c35885db0ffa1f0426f8c132db305a44f256d7876a1b82b6ac33514855b4e12285e5057a0a82b68c6670cae15e2b67c4df25215b3636c96c8ad97176c59256c989ca1422b61c5db16415aee2de86cd24e91ade2ed84eb0d6d46ce2ee96c28af30b4c19f85790d3a46ccb5d56c78cf217a429e56c5810201fc18a56c38bb62b02b60c5e10a7d5afe2b286790bc20e6c29d55558bba5552b4ec07f2d395af60a68130ad7715e498251b38fca16048b091b2a83317a4a0c56b98462560ab06c5512c195ade123947ead6b16fc9be56b3abd2150ab57c5892d5d49962f59264ad6316ac34d56afa79610241df8424ad5b144c2ec91bcad5706bc90545c3846a055a26bc5c309ad5aa603f82cead4f0f1ca8056a585d2425a912c69525b2193c91256a386865952353c6c90d4d5a3e19f82d309761364b4786b2ad43133cb4d569f8482507ab4ec127037a593ab4dc3392d054c1e2f793070821160e3f587e51872485c2c1569989de4f62b4bc5e524ea0a7c11692dead2b4e74acb8406ad270f1c20f53178b9e4c5ab48c68d048257e61e795f8ad1f4554190568d83d65882b45c54b0a555a263309232acaf1a2c35787f72cae1fd2b43c5190ad237da918c30706c512be16192308847108c257568598721e4425656838b7a1b343545681a85e165caad567f84a20aa2b3ec5df079e47e2b14c3d32c5159ee19a82c906c159e6161829eacef0b5419692d8985330a409156758cf6554a8d8d1b10fed59ce2cc8278ace31334a20566f8bba555a1eec5b92aad)) (q (ReplayFast.packedGroup 6 0x1b1c45a88c1097e451c45f48c1917a233c363849b118222fc26f88c9252222ea464d6c911752306363806f00ea132445d841f09ca447a45ec6c700aa014c02780510936230445f971b11a222f421b84990cf219f43ba88cb114a195c96388b5098a47fcb108343119259e442c48bd918222fcb8d88d10d8e126c45e92c7116a131445d95512d915c6e36396cca3df19d421b9732918322ec26086c72d9a23448f785b111815b36038807509564a8633a842f2e654a461e9805500a21e6c3cc83d9228649ec3dc87d3085222f446886750931454626e84c111864a82363c6c71175230e1ec86d72522188cb9247bd85f60b7a363c8c109b201c403a849b0d8e233c32d88cb09561ef43f587e50f16450c40988d12e6e1dd433191509027176c46147bd91824c5426088bf09e2204a363c7bd11a2126c46086c72e6e1dd40398075119615bc33186a3269a23242de85e32e2d1b1eb9b87750d8e2324b8d88ca8f7b2304b6687bcae7301c403a84aaad9b136424d88cb2e061b3446447bd8bb6230426c849b119619843de86a30d5e22fc45a87fb097e5b323dec4d909365c0c46485bd0f795cde2f386732c4d1e063c08410aa770eeca9d9456ae6b043c00881dcae67014402a849891f723fc47d8032abbf1914aef52d1a5a203029a1c0ff2685550e02a9542a6fb168c2c8937cae630394b97d6c506b5285e4fd84df142d5cb62629122a4d70f4c3dc926b237d5cae0a894eaae531a2ca09862d2c514d1e0dd9346ab37134c0d052198b7248621c9c06d0dc21d7437c959b0725350e28e820f1a855c9e1948241068218962ee8624ae4b130c95f54eda9da0e5220bc3d32daa4ad420b572387720e8a8dfc66f237d59ae09d9238a7331444b3551f78166102236dc5110b6247dc942431f8db60c7a8d1c5190add18968d197230c4a4e62b91d1d30c3e468ab90c6c925a55c7e2d5869ca83b19b4a0e571d8c4a0c7a8eac24523a95bce11981dea37f175c8df55b987a656e28eac5eb23a9585e0498032a46b1a4cb0b47578c6218a41a0875723f91c5629887af082d14f62a196f30a790b96238923507260b9438a811c802b1c0c00a805b021d076610d82b30e7e1c8c370800703b15c6e331934cac6f171cb1b52eb8cca0e3c2eb92eaae3303bc8b8522f8cca48ba97ac5e125e95c162889704a863198ca1854458b825112b8bc6130c2a03d420f57158b461002b89d0630a3e3faab88c16909fd5c3e0d2955cae1b1514b85c38b28bd573e4e48341131953865b7858517514bae2a492ea8ab31564186533b860e4cea2acc559043a573a133c50d01c203741334713a9c21c4ab84cbb10b0a2dd2984d21726115c1e2c28b70ae0b16d48c057038cc25a249c29426ae03062c2004579865215e2b7fc34124292aae550833f15554e3690a86b30b024e32b7ec4f326955bee12196288e971c943a556f98a8e2832b7bc5cf24295bd62a39210ade70ef411985728c0b18142d256218cc616ac2a592e6a85b16acb10942d0d3559c61e29452abfb176c27586aea72319849c8968898b3152c2a38c58ab934574b44552987760e8a95cc3852b9948b619a82c9243548a619a95c89ba74b5c11082230d052f6622c819308bd2f5e2db84bf0c52187c95c929097ab1f9c2864bd3aafe57f25e0d36d2a9d2ed60818bab813205e25d1c6cb09f929761fa845a93870f1ca94477593862eac52e8775176a13840b48bc1259212fc90b87990a12127c5ea4b5f8b5a4a0252eca5d17462d7c5ec8bcb8d921a8a5afd229174629743ba8bb50fae1a8c36486cd17aa2f645e98661093e509c5e54a5d97ae48b45eb8a5d0fca374a52eca5d24522f6252ecbd70eea2ed49168bd5093e29742bb85ab17a6178c365920d0d862f0426c878d0f7129765ea86570eea2ed4916869b14ba13845d54a5d97aa1dd45da8657093e1fac3c587ef0db259c45af922d14b959c65ea86570eea2ed424f922d2cc62eac5e984e12ae316ac9e7c5090fce1a6a914d1430eea2ed48ef8baa9187198435747758eea2f5c461922917b1230e27a88c2a4532f543ba8bd7175648a40b48bc1279e2e8ca2cc33928494f3e27286610d5e1fd41ec83d3155312fc258477597562aa45d1877517b248b46e987e5242e450c3e98bc1086e13c4b38522d89825bca6e9d31517952aa65548bd90eeb13d433a87750d9648b2554cbab23e25bca462c4c126291ec62de86cd0f61230e33a94590ee91de60e982de8eeb13d45d5963115522f4c91488c511864f3c5d1841d0b5a0f3c6e98bd7098a05a45e084dd0ef21dd43cc87c72ae2456c2868509108217bc1d980df0292088c91c4dd389ea19d436486c08ef31de434584dd21c2374c20a828d23f14f3e9e785a917954f3e27a86750d821b245eb84f517aa48a432b93cf0fda1e5c2f7855117954f3e34d84c1258e2f02914d22917a6173c2e98bd92c622aa2914c5cb279e2aa42ee8bd909ea1b2c91456f382d22f029e7d63117b2176c5d5470f8e1e1cbc9e756f1811e02fab75c3c10086013c07391a6adb3127c95856d58856139c93d56d18f3e14228cbd1970225494e19492530d395b2e07d86e2ad6b0f443d4562b876658aa8bbc69322ed45d63499174a87b137ca1e520d8d964832298c6690a612fe62d58bf888770b5c21d415b809e056ab51c3c925c15a860e69462ad1f) (ReplayFast.packedGroup 6 0xc9c56a46a5955e269c53c86a510de164c2ce81e705da0b9c15481ad19ad2d3e5578da912f629e4352886f0602164c2ce83172eae2d3c0f382e70542359c1a78da12dc22e325a7cda912f60c5cbab8aaf2482269c18085930b3a146428e851b1a66082c6be8d19011201ec15280c900660e845a74d33955e0c042c9859d054234cc1a78da12dc23512557ca790d4a46345578a790d4a0cb4ba04aaf8a321474180820f1b5225ec53c859d0c9e47ccbab8aaf1a6536a653c86a50c9e4c6cba083011b512d3e4d38a790d4a21bc28c8b4f164e5d146bb8dc705d20e3c6758129166136a66d4859d0b160aec8db52418b2616748d6c04f00a60aa26d4c5930b3a14648b494b30541369e13094208be317c48ed971e92f718e42c5897b248136862c9859d0a3235f415082c30ad1315e1768cd6971b35dc1738d4492f714748a681e314f21a9443783010a321b342b48c571aee0b9c6a28d19067225ea352c3010d4a36a428c8b99171a15a43058da2971b0c0428c86a517262e342a48da694f30c0457a46a58d4a29e41a78da89a33146428e82290415317ebaf805318bd2f465e88cf498bf164c2ce91ad2ebd29e653c86a510de0c0428c851d0a36317c6b48d4f2ef2082c8b485592dc2022468c83a106a200e46d08cfb009a0ebc0a39690aef700fc28e851b0132040401957798b2616741508d7d1b4d5b862c5854524ea315a53cca79152d55b628e81e29afb146428e822d04151a963528d7ca8e703649cdc0bf19ab1bd4630c71703711a9653c83010b3a162c28c86a515aa2a5c15d827522d2317a56ac64f2eae4b64ab646a58b16146431c8ad50d49317e2c9859d05412f46a398cf095ab1b3462b85691b4d29e628c851d060209fc1078d350a3207ac5a7486f86025dacb708bd110de0cf453c8d3490df21bc2c98cd506aa1674180976b0542146456e8ad50a922b825e8c86f0c9e33541a5859d23e614645e887750a922f7a53cd6e10c9e33541a5859d23e6164c1aa83012ed60a8428c8c5f273635f44378c5719aa14642c983550b3a0c04bb582a10c9e0d2c8f98c5f2dc24e6c6a78287193e07ac557858b0c7248f4630832914f2529413c56e190de0c0428c8b8d172615245cc539b867a2aba62fc86f0b2633541aa859d06025dac150851915ba2b542a48c5e955f1dd40f58aae90df33542ce859306aa0c04bb582a1273635146ae8da7050a2a9443782ed19d60544a644cd5a73637dcb70823519aa057c1808314adc3162c9cd85930c2a315a66ad39b19aa5de262fcc5f173207ac5704cd5a736162c2c98615059618e4180864d19aa5b8422f4cd5a736162c2c986130c2a03d4165927506025dac32685190a3618e41df947708ba055c1d08cd4aef3315c6fb57779a12332c64293e119cd5dc6bb88dbcaedf5dbc67f57759bb20ed46e55773875e0eb46f454778a3651dabb8cdd90a4e34eabb7ccf10a4e342abb4d7691bed5db61d983b51b615dae28c851d289d34766d5851f1a395da66a385271b915d9e1f2901c92ab22cc4aa81eb10e15d9628f8d20aec737dc6dd851f1a555d86a478d0aaebf05d40bb91e0ae8346345834cd58602146402888b312aa21c4a4381eb123e34fc66a846d1a714e6e28c8301047215bc043831486035d04180863927355d761e49758aeb708e498c5759846e468aba8c51d2b5946e6679825f19f10c06180975904725d042ce931929225d6c8dc91d916b65d446c3575b8b26162c1a3834b0c315d665ad83012e8a5d042ce975b2eb2365c8ec9750aeb70c04ba0859d0b160b24bac949104e95d662c9858b068e0d2c30a575796b65d46ba88a44a37316742c591b8aea30ca458355a38a3208e4ad1556d90de21c4ab6574b98d633cc1308ceeae9308b410457478792468a4bdc58b0b3a09d4ba88d5c8a43020c04091a286035d04ba58b5b0a425d1c18097452e821904326859d0c9e146431c81c1038606ec17e974906a247644bd8b070652365c116856f24760f245ec497b8b16167413a897aae93164c2c5852d8a32186430a83c7045a15ba290cb5b0a5a5d24ba28520aeab356469182611905156610e82211a2114be28c851d2ea91486327864105fa079c5a3865b0a322d3c2dc832705c24a142908b588a5b5d2419a8a448a431fb43f586630f5649343c586810d061484297852d245e12840a5855906d2175c3a2876b07215d5616582c304115d4e0ce8458ae935d04320864f2e920d6aba8cd291b2e097c522574f8a32146c24183a2ae9b343c28f8d36ae971904327974985960b0c8fd82fcae8f19043279746ae8b1464948548fa91e33ba628c4bf18a15d06ba283392e815d16ba28b5b0b16118aba3d19905f95d1634b974198ae5d025f8c4c1098a2fc28fbc59b0b1647da62bcc5716a95d0e28e851b1d815d063679686ae7f08b48fd4c5b8a32020c040856c98af146462b85510a8e317a62bc51918ae316ab9ecd230a3e36cab9dc64d0c725c6e1e0845cac43002cae254cb8206532aaa8c5190ad151061e28424a6330f1c8d1529196b22d1c2a48b4ea3ff16442cc8614a3cf03748d5c1410371451e1e291aa8a63490c8f38530919710bc32e91569193141c88e41bf837e586a460c42b263122f62db86570a9650ac95f48b58cae5882363c6c72e362342363c8bd119e51643634437886e5102363c8bd119e)))) (q (q (q (ReplayFast.packedGroup 6 0x51dc31c845d1a120efc0ae85192336190439d84d9093212aa39dc64d28ee18e422e8d09077e03cc212851b0712337439d807301e6193431c845d084a19042c9954b060220f41a8834d234658d241ed2410b3a193c2c586390d5647cc363949310aa20f444d88890b6a0ca4945473b8bda193431c845d02ba146c1c483e10a32466c021859d0a3a022c10891391a5a1cec0bf922d03c602f432085930b3a1464aa582a509fa350c53c8d911a4a023c13293aa8e77069c6398a791ab6023c39d4d2d8c82193c18882fe9a130efc079842502ba010c02891dd29fe53241709663062244e418084e51ab6332ca868d7498e702f42c9859d0a320a946ad82871a8529e663d840f190907ce28c919b19fe103c6808d090a360efc1c483e119ba31acaa386ed0e0651dc326863903e632d422e954f29fe33420f9ccdd18d6035c01a83bf28ee010c28e844d1a0a0eb40f98cd12b3e08440f08cef2346087c68541f3822e04643978c6b01ae00d405e851d00a206148f0949302ca53240f181f305c233bc6858d3514f233cc678821b050e5512061c0c3021a146c63983bf19ba0e241f08cfd273e31ea56ac16315a931ce639810c9a371bbc0524c738a32466c6de40c3821a030c6d54111831e064c68d40c3818604446ec8519163e2c742a48b228223146c1df838907c24e7c1df8cdd008e010c64483af022231c406d82231a5a4774639817b18cd31ce0a78103034604b417083112a1a31ca696ccdd18d205ec63386fd82725b2a296c7330df9044666e83591915030e1e180c301ae036c6cf8cdd1a6a31c2061c51b07860e241f0859d0b16147408886ed0df2551c6cf8cdd1a6a31c429680c302fe09e463b96f322d631b2296c27f050e5cfc63741118e0614b4005808f1b3e33740bd811118cd14b66a78d2d0a360f0c1c483e1008e030c37e86f70e8645140538d9f19ba31c46d9860b0bda0adc296821518dd36ce38183c30a3215b49708211046631cc63680392b8e36d4633844d1901367e0be8c7c9a9f0f0c69a8d8102fa346a696c27f2e7e34b469d828f1b4534b61e18d2d1a6b14646cf4d2d9a9e09fcb9f8d2d051234d26a7c287051e36cc3078d4e9b6b0eb4ac84db3878614648da8d4e9b57146c68083bf19ba0e2463583e1273d367e30791b499f70bccbb541f3875e1cbc023864d0c72126cac9845d19ea5244677821f2b3e33449a182e105e633ec0f98cf09b03146c1e18d6b89a60e226a8cde508da339251acaf9164a0ca451a4d378c9a146c31c971b0711346e2cd858b0a36101c1c4817b2e7533f628c919a99bb146c1df957a99b7379c66d846908d6337266dcdc108de338a660c14f2a4d328602881031ad531e69d080a4955f562438c410d821a36d242bc6410c9a20260288055092904364048cfd0a3251ec23f8dab19b604340298d37155e36e4293885710492abe0868a6180e601d48d1496f94b62982086c10d198200fc08b91e11942367c6d9810d1982162c31c8185030605946c086ab18f2524c68d8979098225ba404c10d19822abc01f8dbb2e8606140c18d8118f23544a4988089b7733f455784f89b6b367c326863908b1367e0868187198132860868cc1007e5d0a557ccfd021a3304557814d29d52abe66d8857821a330401f86410c9e04046d6816523c232846cf8053251a490469b8aaf05da215a630c70b18c1283630893d493df0564a8949e3941a27bc1c789e29b6303fc8f04da18c1615a267ec10d198236846d98db502f6140c67e4da1821a33042248db5021a33046d885051b4136b6027977a9b53146428d97229b43064c67e4d5184b2346e13282631a365d446a8410d821a36b26b5c51d0a3600f4b0b4d6784520a5c8fd41218aa25252086c121021a33f2090c1211ad6050c6b380dd01b231e4650803d009e565ca658db519b636a49d14d67824235ac0a18d67037120ee01b8261014a4ec441d800d27661b726b3c1211ad634ce38c897b8e02571a090c5191b5a04846a8810d19fa05044bd871b1a6636e48b68dba9a6704846a88223021a33f407081411ace00dc8db86e0821b0434326863903021182090c1210e0234cc63c803d012605f467e8141021e03e407d91e100a2336a699cda10242524468d835319fa05049d882651a65368606e92aa9acf012c6b3976b1a6d34ce1a38d8082431c340908da12ed504866d68d3319b603ec090870d078a0ee46d894e91b554aae1a98cfc824334dc6998cdb0e1a190432786470a3218e40908db1290e4aac6d59497277d048669b8d3319b61c340af812108ca12aa090c0fb02720484a4bc2ed1b3d46de28c851b075246dcbad8db9075e0e846d551b78a3246da98cc0d72de146dea8094ac9a6736b46dd8d37236e354410a804b006e14648b68db91a66525c36e80e12631525e0a0931986ae33f28dbc3551b7546360d680d09b53119428c851b08d611bc6d895291b55368617982e12982336a6bec04b04321b726b3c04b009234dc1798cda9a670ea4bb683af2e9e36aa62fc3a92eb252b25c6c6f52de12d3e11b860d0ad92b560b291e0955f146428e827f051e083c69b4a798b261674152973e8a5f03640708c968a5b164c2c5852f0a5921be11693188d4b1524a4b43018a32147418089a7155e2d3c352886f1a66082c03d8c5f160d25ee07081b890df2abc13f8da912f6) (ReplayFast.packedGroup 6 0x20ec0318cfb0ec120eea488d108ec3146428e820904fe5dac1708d67292232dc6368cd319265bc48ac94c08e87524493346f1821a0234a3b8dd88027043404694771b961294086808d28ee030c6f0801301c20d546a9401381861294086808d28ee5dd4378897b02921d8401b86dd00da1c043ae883b0e8636f4ae293e10026337c1ca93e72ee11d86086808d28ee1d8253cd4a505764eea4bdc88919f6522a41dc465021a51dc6de846908da3754b958cde8ec3114c66246f1821a1bc404644a5811a043425294770e87062c63e46f18a360edc6b544a5818620ec086808d28ee5dd428c949f1bb21bbc66284a51ae208943788dc122be122c9f08ce28de3089406180dd006a01344bd86dc894b030c086808d28ee37643778cc5293e037401a883b2eea35b433f8225096e1bc46de804d0dba01b438087612a9e129466f8465035e13e2378c0c3021a14648af848b27c2337a377c10d08a602322b6c41b18b5156611c923a82ab164c2ce85190a3a08ac104917b01ea4c02062c0511b610236061810d011a3374a41408d818a146c08683c30712030c2cd858b080e34d40468d570a0e3562046c6ef0186031408683c30b16146c1c4859b080e34d464f864d290218e422e811707c20464021851d0ab205540288033011a029c3788743290255442b6860b04c234aa2b6d58b2aa105560868043018a0f0c28d83890c9a18e422e81192902162c2cd84070ab21bbc0618d35193e0f8428c948718ae457c0aa8d2104c21bac05645599a6a14641088559043608542b68d132ca2343a0aac15504c2141c6914155a91640741d681548ddf320406140c58c9a18e422e80c5169e030a0aac5071b8503160868a79077e193431c845d022e146c28e8043193a0144019808d07120f8408c8cdd018614640c294932992078c06281552336325a0aac6ef01b2011c64095470dda1ba437086f5029220ec1798da529fa34fa062c0510b2608440aa808b01ea031264ec10d14f20efc326863908ba146c1c48cdd0b3a147464e8cb503c606149cb4cb58186146408683bf290e457c64b8c5729163374640810d19ba1bbc06180d90a360efc1c483e1011e551c37686e90dc21bd40aa827f017d327653c864d0c72117408b811919392d3e6d68b4e993b030c0868cdd077e1464a43915f192e32045a780c301ba00d428c810d077e521c8af948b0a360e241f08cdd0086147402780e90066022c04682111939327e07080dd18e1327662b86dd228a029c640cc810a0e320a64bd7731b820ed46e34c57829204ec6714b4f9952141c6554a79a906030a444c04d009634e2437cd511b8520f628e81e0907705240a38d708ddf00e401a8c6c82ab08448fd9266824300dc01c8cb6822337a4a678dc681d734bc62b8d6881870554b8780c281971464a5e812114f1030e065815501d6030c0868111088a51dc6548cad0b26162c1ac83570c2e526464c41ab85d252fa088c17b195a044469b8cab0b3a162c28e863906a20d6464e86ab192e486c0f18c9304be290c0d2c4c11471044602185190a3a146c760805300aa325465185271119032e0aa817b021a030c07580cb02220f0c28d83890c9a18e49bf4111878607cc64b95a3193214642268c8d0ade08b464a8c9f05ce5432065c0eb021a0f0c0f9851b071205542c9859b0b3a162c02780e503560444222815d080e48ec0d28091045a0a840654111821a055408881ab82aa0394075810d0786056e305842482ab03ac061810d0c9a18e464881ab02aa3404a3b815b08b907ce28c8b4e82ab340428d81ab089a34141e1838907c2146466e860b233645b469a8c6b0ada33fc67a8cf302aa084402683ad02961bba0d5cd01035618441df80e9084906ae1df8cdd28ee07cc677864d0c725d2c6d681ab08b907ce6858d01292214749dc8cf5044a14648cd8cff075e013428d83bf07120f8466e8c6b03e6113465a94b3028633cc377c0df203907cea3b864d0c7236b422e40eb818603ac68641ab889a146c1c483e118d6010c0d587050dde1c9405680ab01be003467995c32dd633d20d5ccb5009e553ca658cd0835308e40ab415b99ba0efc69a815518d633cc06f851b07120f84226975b196a33d40a180ad0dda1c0c08941558a3a0964b79974a81d704340aa80eb19ba03cc0ad83c1088a010c41e842481d711142268d370b36162c20380eb195e02440d280cc82b707ccbad844d078234d466e80f300861904326859d0b161464adf856f2b8221bc039821104ee20ec8cd974302b612640d584fd22ca03420adc5930b3a06a44444155821a05540888d0902b632ba684c3c30c9a18e4a3b845d1a6a31ce0c8835c82230f0c088415582aa378253cc519296252f2088c59b0c9a162c28d863907124dfc269811082ab04341df80f3084a0efc326863928ee11740aa80430b26162c30a8a79195d222615080d0907732346328c99192e324c0a195c701be4db441d483d8b26162c30a815d22720d34444883c94f3013c89c41f38782164c2c585190ad25d6430c4111831e101a061c10d018604440f948558ba61cee2d4960c8223043439d81110c9a18e442a818108b92226320859306b21afa42ac59b0b16146c1e08445071205f4203473b821a010c320864d0c720efca3b80f319ba05ec22e84250e7605fcba1954b107b20f4180473b8c9a)) (q (ReplayFast.packedGroup 6 0x3db42f691711ee514be14382b2874f08a417d41118882113c32940118022060c008801306ee193431c818b08c103ae00983770c9a18e423040c580260ddc326863908bd0046046801306ee193431c80c501be1bc40088bd919e5004638186f1074e36a4046801306ee146409080eb00220b8468c835319a23414685976f19fe11b46189491291d004607580c501ae02340088d6706a63242008c0eb0e06048437883a71b520234030806500c6004c08883531a0a33c4bb78cff06d211b41ca95390ee20044a6f411181d602341a98cd081d71c0c09086f1074e36a404694711a3203ac088871f19e90446a388d1902420e9c6d494b302220d64a4241118a322e245c78b7b0a5e044238fc5191a0a342cbb7867f171d03aea388d1917a203ac1ac8ced05d6351a075d4711a3203aa1d3c6410c9a0e9c24a47038e060312378c0c50de21c0e6f0808d1a02037c1ac8d528de3035400983770b360f14378945109a65352378c3c5018a037c04680d519e610943088d0c874f0ee4a4340c5811a31ac0bd80c518f6146428d83a718ce31a423280fb00c24dda062cc7d011a31ac06280610de20f846348c6701f64fc400946f180260ddc326863928a2117a062cc7d011a31ac0c9801306ee166c326858b0c721024a288458811b019406e80d9011a0314a558c650242359c6448c6f02aa31ec29386f118d2004c0aa8c7b06d236b4acb8c67190a11bca9b87cc8de30374062808d2956048464480d918ca359c637815518f6149c378804f29951bc60098519008224ec28f8c6c818b023406a86f1194a02446b38d3b018a14749c08d1f00260ddc2cd858b27060964b8080ba818b1bc40468ca51ace34ec027803d0122478407c80610e3e1c9438280c519be1c0c6d140c5807a03140878cc48e07018417693e48de31474046938101b2004c09086f1195a324c28f815519461c0c654874300a63464170876119f63264398867f183228141c7812b18651d866548ca30026323c3b2945b19191d0e06c86f10e0605546518013011a0484656851d2702324c28f8c950a4e1cc41aa8cae8e6332a46568519193219fc629470381b21bc40aa8ca3002602340908cad0a3a4e04649851f007a035428c83c50e62323c3818c950a4e24f48d3947119320bac5c34731878a004c06c86f102aa328c1b4808d024232b428e93811926147c01e806501aa01440a9808b04523254393876706f91c9e39394d68e07014c68c91a728e11bc6046804f007a02448f08163247d14be00983771a3a149cba641558a32146cab44121878e34d2086c3690721030e398811c811b038464f808d03163562046cc9f0a5e013c25e803d0122478400983770c9a18e408b846080270434061808d0026327c66e81548027030c0908141002606e2374c223044a087c41d8d488adb14646d040138e320434009812101861c04222844d1a6e0f84252954f0ada33746508cde8adb043400984450186320c634850329fe3212252d1450e0258840534155811a030c0708d528243043428c919b021a004c2268cc3198a0434009844d024233340868013089a111469b856d0782056c6674121821a004c2268cdd18ce030c222808d1976038469b83e10782010c2528cbd02be05540908cb901d23234aa38287171a1ba2252c08d021a004c2268cbb044633746338035018611140708cc91a6e0f840a393c50dda140caa38ccb2b2e3232090c3af011a0434009844d1976088c66e8c670186111402680e11a6e0f84021815f024232340279147046232dc130901d0276532c6594121821a004c22683c102be010c8bd8cb90a4e319c222808d197634dc1f085930b3a146405e9547050e0a8c37688670e5e022c9f68231038e32da046c10d0026111409084a5011a370a252ccfd02190236061810d002611140468121190603741e0858b089a34dc2cd84071a6a37b42528141006e0f841d786f11956551c37691450e064f146be954f044a35046728cfb1ae51bc60868013088a0f042c5844d1a6e166c04684071a6a04846f68c83094a030c021804f1ace532c6a0946119c9048608680130782162c222844d1a6e166c04684071a6a030c0db80430a32140c090804f2336359ca5992672b2e532c6f88dc5075e5dda090c6f10186140c2c5810d002611142268d370b36023420380f5078204846fa46f1894a043400983c10b1611142268d370b3602342038d3501ea030c021947b29fe1bc46328cad1946323c1d793e1044a086464c951d19291bc6252810d00260f042c58445089a34dc2cd808d080e34d407a83e10186036437895470dda1c0c212954f0c2233b2378d48b191231ec63483af297e1bf417082191a3231ba252c58b021a004c222844d1a6e166c046840701ea0f0466781218c221092046c0ed021a337400983c10086023409091a700aa014406181410a3236f466f93a303e722341c7887e8243030c04681410a3a4e040868013089a044c383874d094a1c140908cdd088a0f046e78d6d1a3e140c10e830d1baa3784170947b03e634644448dbd1bb20ebc8cf44a5821a33740618063194a35b46b3830d1a760b9c6d1408d821a004c2268cdd1989004e046810d1b02004c086808d28ee14743788223043e129468f93811aa51bbe28e94a32702499a252c013094a1d0c37780130de2087c25282110446) (ReplayFast.packedGroup 6 0x23640ec894705cb19743b041d9a66e1f948a180fd11e202762728812802f03f43568077007a010c03e84d1002e1b3c16185e524fe16fc181809d0a8a185c0ec894705ca248c26383d729a907662a285bf24fe03f42a4841503b21c8c47a884709ca176c8fa955712520c9c19483d7244a1dd2391d27f0a8a152420a81d90bca1464391888301fa47d443e44158586179407e890512a213942ed88130a324f0c3fc8723115e1dfc49a858507a6233420a824f2679005e07e84d10eca15141818017128e15443eb8956802f03f43b283030a8a005c3eb879090071394401479180ee00f4021807d084a1e4426383fe9007176ca1c401781fa151400c80170036007417285510b6247d447d87d78b7e49d2172c0fd11e247d42d582e48f2324b42a88922860713444af89430b6201dc01e804300fa24048fa8931098e0c0a3b2c0fd09a201ec03e87650bca49fc04e894312be24042d891f512621c8c8d18df6813b134444c81d90cae198404e86810936200a04ec6570fb21f5c36b91430d3612f4260879126fa18e48ba809d102623b2401c1d90cae00fc021845b097a131c34d809d0fca450c409887c8ecb01f403b803d0086134c13844d180f200fc021807d0cba13443b2479180f200fc021807d0ecb116ca0384608ec301e401f804300fa1d8421787908ec300fc02187fe81fb03f444f4723898e4df48ba4557807e010c284849b10090dae1318fe681fb01e401f804300fa1c8c3b2880306d610bc255845b097a03f448b890112625b543ca87ef262a250a07ec7230eca200c1b5842f007e010c03c807d0956116c25e86570c8603f2298c49f0cca1a121b5c36b10061c8c3b28079007e010c03e845f08c2126c25596311056206432b85312562134c40a436b90061c8c3b28079007e010c03e86350caa207cb18934b0956136422d84bd01fa245c4808943126216c4a1940fd903e4d2c26c963101fa248c478890d093e50ccab882e583b249fc49f40fd8d0e144498a87eb0fca1fbc3bd878b242e1b643b088e911da127c332842b245e4e3c3dc84730a161a1461c85570a920dac09d80fd05c91d8698a87ed0f2e16c49fe954b0ec224b240fc82b103e206441184c10b624c543f6879727fa552c4134803807e010c40188058996116a401c07900fa596425547ff89aa11823c8c4ab09aa116a3b2c079007e010c03e882f120a257cb1884ab1236116c24f8665097a1d944ab87ff126a5b543c8877b271e0e3c4a886732a951ffe01f804308625bf431a845e8ecb4d344a34761a866244a3a1c42b28251cc62d586a08e4701e401f804300fa197436491650c8619d4255845e8e3f194423047158c6a190c23047038ca2117a378c21f07664f82301cf891f9e147c7e2453189ba207a181c3d729aa0ffa15ac1471ded0a6e132883884e310941ff41d98b6216e442140a9811e035c63c96f0813b137c27288ec80bf014c02886510c860c1202dc81b09d6208202cc0df04c2567439487230eb61bb4b15800f0151015e02580471eda3cf4735809d00ae017c707805903b216fca26805b1e623dfc1378f4504c2211428f8f7307e63da2137c0e72cc907667b9804b1e7a016404e81d9289a3cc402f8e0f1eda0ee430486032aee3d147bf8f6904c2147c42241d9808e39ac7b68f7301d2463a02ccf6d00b202742e085c7008e39ac7b980e90841017e02b8047294a39aa02dc22d077a539a02bc05700b6383a02bc05704b2011c735804b1e7a0a5c14d8f4480b7015c12c80471cd61bc404e405780ae02740238e6b00b6383c071809104e20ad405d405b808e39ac0258f3d052e3d1413f800300ba508202cc3b91ee5015e0258f3d008e39ac14b8f4504fe000c02e8f5b0606015ca108e0e80af012c79e80471cd60a5c7a2830304fe027402b805900b6017c15a93bb04de076479842b580963cf415a82052c02027402685c710a214c4424430380963cf412c825f289a3cc215ac0471cd6012c79e82971e8a09fc02b805900b6017c18191691e620ad412c81d8856b012c79e830322d23cc40238e6b052e3d1404e82b504c2383c378d3931ee50ad615a830300963cf404e85891eda212442686f110a21b1433a884f22e6152c7bf46f18096013429842b580963cf418191691e62011c73582971e8a09fc04e858f0006016402e8ce919ce17b4ad285bf2776383c13082b48607012c79e80471cd60a5c7a2809d0b1e3db46748ce70a6a3dfc18195a50b7e51349dd8f311c1e0984422851f1ed2104e1db957686073db40258f3d008e39ac14b8f4504fe02742c88589000601746748ce71ee603a41dc84210606171c707944d1b4e3cc204ec0471cd602740748f72853751341308f30813b011c735804b1e7a3db4674829b01390a7602b8009000e00140018059002a4ea204ec0cf005600a404d809d0a6e58941d0429b808e39ac0258f3d1eda33a4673829b052e0a74acc8f630b4a03341e694e506e21bc43818617077256f41cf820127864f64209880502c657a2209cf6d0826229c3ff833f2bd205d445c4413808e013420985db0efe1fe435788130cda22b2381cf6d06e20f34022880311fa1c7c38a913d2a5a08049ec88ab0e0600ca38ac047009601341cd96311296256c2eb87148e3f200c1b894e5254a0e7c10093c327b257a4455870392b60cfc0ba88c68de3))) (q (q (ReplayFast.packedGroup 6 0x4c34284473f8cae1984214884e8567594c22e41edae820cfc00ac3431505002614280dd042a5084159800d0e7e1cbc0f64007846a08c413940058012001c0028003002a4ea241cc83929f5256e07d94c292af198426f86ae898f1394263457b8afe15ecb42495189be0ccc387c6b3242a1e549b140c3842a1c3c37c80bf0016003406146a986824dd2199c4df0ff64dacb7b833316a1187e1dc957486670ccc26f87fb26d6187c90a85db1849187e26f87fb26d61fbc260861e86671b3426f87fb0eaa4dac4a885bd0d520c9c9c6920f06662eba4a8c4d509be1fec9b584bd0fde187e90786b3242a187c2ba869b1849252e0a594e2928f089cb114097812e02ea0fec1fd0ace49f24a1c3c7084d17a6095913f040a17a49b3839d121a0324b3f493f855a57b249dc68b2d6924d605c9607262124c61df8420925b4e0c39287052a9d1df6337838f0bae139c1e9842b0efa104200bc01715a924a600b91469247005cba1491b802e550a48bc0172c71244e00b96b2921b005cb0943db802e0f6a482c0172bd1240600b95ea91eb005c8ee48f1802e469a259c017096523b600b8ec091d3005c8b148e1802e4c4a46cc0172595234e00b92a8919b005c93147bb802e1eea463c01722710f5600b83d48867005c21948af802e4782456c01722f522ae00b8f92914f005c8b74033802e00ca045c0170115227e131825f1c45226672082611ff5224e555834306822d82050c0a107bd2246348965a911b0a9ca78488b8bd6179c10446b5802e0f1435a488589b650ca441c0e72e61005601b8014907716e441d483985da20e2252c0dd0949105e27384168db71a1c36d48818ca2577a43fc65925d521f634596fa84e30134138429b897e0a6a0dfc2c1037d1d5e2ee875690f7195ca16410d87560432017c3bb005d09be14b826e853b099414e40578092015a43cc4ef23dd21d62cb96ae90cf06c4b4a45838d16160a432c24d2bc510b6345842c90c31a24542485b8d1658a2429c3c72565214601d9502872f08641cb484f89be50da426c24524c9212600b83c9046e4962423c2f325c50e4609c80fb08de0e44a4e48458cf2589a3d2d6890f4a414a421c4ff258d210607d813927e114be10a92dd0a5d20fe41084c1106115ae96492b50ad520ee12083292e3a1a7241cc285042a1c3a417c151020e4ebc0968133091a4fe2415c0172c26125a413c017233a488a411c56724b9207e95380d1019a109420f809b0bca55ca40cc4e509ba27fa406c017138509c61d782708edf050c69991928df738dc72d867f1ca90e4637d876f0182003c1c8430d82860c32403c36907560df2402c03501ae1b523ebc0dd1c9d1ebe33e848f092a04ac27e4791871e4e3a391c52b0f5e1042312c2fb26a60bfa2f7c6610cd231122e2c3c51419155e2d48665093e4c5a1d1c665093e509a19bc289050e40b2172ce8d1d0a0a14751429ba592136c90b87992db50a061a08a1084e300e49b8411f8346557203ec13f023d01ee139957904f101de00b805124dd00be2419457005e0e8a01ec2e9298100762c4859904f5006e11f9728803316b4144828d108259f43e34017901a00f444f88930032224400b885300ee006c00e807b00fa109443e8271110213d4ada820911160e842b8854b238a40f40f5887484e30b9444c8893003222442d58665093e4c5c44240798cee49ca00cc07b00f200f444f9663062a224c43a80170036081c365885300324034ab7888b026207ac442807b00fa15242b78f3f1fba0ba48184041a0ae38cc1328fea807f0b54182403d912609c4140832f007a17143eb403d866e09c4140832f00f600fc03e8573002e01dc1678557007a059c411403d807a01042a88fe91c620a6c82a4557807e155a19bc281007e0cdc2abc167104d0cde13882ab066e0a0440c82ad100d0a0613888190aae0a0415582ad10720cde19b96048aaf00fc448428190322214a01834110f100fe01f87b1113109c601f889880870d04312403f808600fc269887a8087010c3f687912581010e03b807d0aae17b41f08427007a1a5c35686cf1c9e010c87e83e3008240246ef85cf007e12f413885ab0d12005c3cb87a90bde17cc28f894310ca0a0465842718b56005c3fc87f50f2e1b5c2f987230d420aac193960510ca0ab4421403f8aae17b434b86ad00ee01f401f83e1084e1b3cb96403f84e200fc021845b0936155c470866111b24d3446942718aae17b403b803d008601f4138455791221e444028557002e207c415817310c247c442d482b900a1e4440f882b100f059c403482b900a1e4440f8885047e17742ab85b70d12144441787a90fda5c94415482f879e21f2415c1731105207e2ab85b7103220ac40f883e905747a4943481fa49221e240cc01710a520563308684900b00f402083350f85155e448887b0aae16c4442455790fa47d42ab88828faf0924a5a4625848618923c8c65b11091d9619691d88ec348cc8e696b08ea304ac17d45798cda15e237ec0490df91c8e32d92c08aaf00f402183d7099a534a07ec5cf0b5650e200bc01710f60b9407e41d980924b3a07ec1d901fa21f444c84d1813a473499b44c7ad921d4440941d981fa005c0ec82e512be2384263893109a2139448044d1898a4c543f786d90aad131e8f88900882b18a4919430389be5a220ecc943002e) (ReplayFast.packedGroup 6 0x89468f4aa5931e2a926d9d129075e442a6d8c0d71d1536be7cb80dd1c5534b66968e7301ae38526d6cdad1c32035c73b4dad81ba03646fe4daba97e36a682482e920b1369e7498e69007a3a826d2c14702763b1a6d1d06b1b43140c83641338d2204cc09786772339367e9a594a49b03036475c4d7da7123a2a699d0690a0e41aa3f3c3bf0fcd09c608982710e0920ee2d585f30f92454c36b92852e3e28ec32b883b179934b606e80d91bf528a67cf8eef1a5a38c22fbc3c9095517d62fb85750be917c62d586570be11f9e0778d328b3f13043f344078b1a167c2034a25a50a196c9384a21945628a451288bd144134e60a08d389aeb050c9f9830e9ae3036c73b45718ae25cdc0454d6f87ea50521dbc055076e022a6b6ce0d04c63d5a1b9c47b06e534ee7668f07009204ec69d4d6b9c123b347838035009204eca9f4d579aae3c5a6b4d1210a0644926adc2711e19355e6968e4c9aab4484283911a9aa70504a8f4d5182a2354241cc0e110712eae0d88baa9aa30bcc0984d4f947615442a38a76815b09840564d49827620e26a3c0e11da23b947848f0f0276086c4284c1584c2305269fce1f01be34fa6a1c0db01be37e269fcf8b1e5a387c10d8261274e1bf269ec3af0df90dce97e839f06e6118269dc03b2a7d34e60a281391e55335666a80c09a6f04ec0a48ece9a6b3c8467e8f829a67543caa44d2d8282465c8f34d219c16385c68fc3b30df9347608181309927070c21389311925344e2f684249a1f134c20e4003a28a000c0524d099e26140c78a4d0385124e6a670c141198f547c0894c93878a117a63fc48b026930be0a193f50225279e76e86fd1e591a4e4f386931bae141463f8cc71b991a4e61789e70d26375c23281410a0a37342418ce1192633fe07d937893cf279c6814cfd895611949744cfb8776120c653c15309551a4e4f38dd70d26340c63fc5031ba11a4e6eb8cfb0c7e19243498691169e12640a9973319fa279c6f18d031b7e34246878d1d18fe344c6538d6f06aa355410a93e71a79329e348868f044208946aa8cff1bb931fe06a80e101ba03640458d5518fe329c15f94a49a3b0504663c449198d344e02692389a1f00dc01a8cc7033631fa684c3ab088a36ba67fc60d0d9d33f667d84a7185d33ee324863f091e30be6178dd699e311b44884ce989be139454ed4e11821292e19f83411539279e0dd8dd70d261a4440cca4b1032279a202c58b0b361012673c28704c602a2671cce319ce088c10a902099cf338c80882192095338e10b82250442405a66fd3c9100d33760d7848e8e8b08a4103411d843a0ba4a6d87450e8e1c2c39094bb023926ae57d8b3106822a22389c13905d21c4c01e498393560d0c4c14cd38cf21252665d1d7281d332626f934f12ad030e14380c280b339cc7378e791ce2016473a4bc1978202921c8c40f0721226687e8e4f07ca448a020c0411c5222623c6c4dd093e1e34b6a4a0d84862832661c385006532ee2dc823f0d0e0f4c2ef8cbb0f521e4c3f6927b0c464d2265dc62d0c42469265cc09d239a4d2265ac5d107a6130420892452d6132ce3e5928090c3036474b47e389ca176c2db832904821f8c350862710c21fb2657d16122860b4c19f941c995b16e4b934ca9885e129c22f4929809e24a21c8c0d7072132960e581de994305140a4814b1da9327e04c809f054932760a19734993300dca544c9781de0efca95415b878e056a4a1c0f50c1e250a64ac1032ba9324e07d948c99234fe4a1a4a59810a5aa250eca1d14b1323e0e8820a991b39dc7c882871f2d320e7c082ed208932061698af498f7438c7fe851f21a9299e63d84df09c6299a63dca7309b629aa52cca1f14b12ef65de84db179131e60de816098df039c0454c698b9e5b0a633c0e501ce0d8a632c05100a60bea62dc053045a022a626c12b0c4930e61568a8c981307340f1489f913e302261bc5d30ba2173455d4c3389be49821b5cff906d6097c1328e2e86d70dac7134c1984ca305628f8a3a9827020c04482ce98133fd41308e38980f098471d4bffaace138c26f89e897cf141488e4a478b2216248d64a2d93220d0c4be4a1f943e0d0c5234a1d943a28b25f2c03b007200d4710498f867e263a4ddc341067a26ea5ecc28901512f46a2681e5057e0a824f9cb8d13ce13844f94b8d89ca138c4ed4b4f98123052525c4e509be2772516ca4b067a28b250ec341067e2872554c3d115511a662bb86230d3212b230ec65d0c392b5624f877c8fcf14343f386a09557194c22c8377002514ae2c8846288cf19948e0878b26aa14ac2338680950b059c90989a69423420c84f82e7204d28362e991f88ff7021c99144298852132c59e8a0d0ff610a426984bd162e4b243ca87ef262a2d1a506c42909aa2d6a4afc5ad24211fee214842f16611cfe1d8837c88531fec39f842f0852134c26584bd12bd27fe51c832915f9257e59c91af09be4c3ca1e8bd717c91fee26a84d30e7e2ffc26584d508521cfc3fd87952d9e31323fdc42f09aa1fec61b84d523be3092427c3350b8259ec1648615038220341ae473f8996135439f84d3085210bc42784e3097a257c3fd89c38db25b6a4bdc13b0371257e8ef84bd18261984271849f261249da427c661185a2f9cb6787950ff657f4603473f899610bc39f8b29097a195c330849f09c6)) (q (ReplayFast.packedGroup 6 0x874112900a8a6f06e438d92392b1a011c72e43818bda51342b981831dc2062c739871f07c21a446e8918313ce058c5e88dc110ca4be41ea853707020c6a6e0d44d1df12f460318e7493cf51342f6857317a10e061c08de70aba3ea21c0c6dd1b8a279c3958ed70aa20e025e8c60313390fb603083ed10cf06c49ce44b99b4a37721f6c5ed00c20dbc0c4835b01da1ae403f818303161c7c17f80eb0d765c84348886707da0964135826904da0b1498d8ee10b4a246c6e084b928be459c1498bd1075239946d287131bbb48e40dc91971bb939960c18e6497a312aca8884f52cd10fb62f6836f01da060c0c5849b18260b3c1f68de31ce2084411784652d0213d423d92f905263b8477c8da50e2648e43ee8b8b0aa630a47ba48678bda01841b7818906b603b403f818303161aecb9082bb057e240448d8dc11ce6517c5e888671df3060c72f8e759db23e9473a8f289def0bec5c38b8b9dd6421c7b082eb20552e1e5bf8b8b170e10d45c44eeb9dd63d341738f3a9dd70ba4176901e9dcb0ba41768f8c8fbb281c50289f5140210d626088b481271544b7c406180fe17b40c1818b0312024c38a934b0e3e01840af835506de4f6436285890b32165ca5291f3080206d421a84bb02f23b9418887dc9dcb5b1418a96b911a537366b88ed91f2e3f3c1118e0e80c301fc0c1818b0e3e1c549a58093031217b49ec835b0d8a03b42c485990b2e033cb2791f3086a12ec0bc802d2702510438a871f05fe459c8f9840112020964030471f8c7a1c7a030c5ed086a12ec0bc856901f239946d282931dc201840dc8d690e321c6c6e687010dc2043c1d98f069dbf095c768c02d02f13b3e01b803b1e0d10d621a84312cd139f621e84471cf93b06220844f1cfb4f640af8691062a022425586751cf93a4e14f822b1d1927f625f84c513f939f6a7a83fd074139ce2c897149cbf17b42b48de70a9e3ea2705c13b028e3d326fec6770c49047610e900680c3018406c8e931d4239f408e8e6890cf36943dec71303721c6438081131bba34ea389c06301b23a4c7508e690e26397a1fec51b25050fb66098a5909550dbe1e293d083a7074c76c4293809237f20e9cf951c1d04260248e0a80ff1a441bb8445087e0f04225801300fe02e405b80b307da0ff41b786b90d76194caf981d30646095c084815f115a0d54433829e821301fc05c80b306ee004c348836f0d7657cc225843f0d72194c0e9832304ae0ff41f68e730d22194c14981090f79356e6ad8ee29b5703847768dab1e853a8e070906e9afb03846be4e8da7b217acb0092de9d0b35c469e436f887e126403f83c1093612ac0af836e9cf30b9c7914e75985e0ba47dc436f817202141fe83ed016e0ddc1b78e7383120d6a6b8cd711af90dbe00986910bda0b3c9a582950cbe06d4057c99d13464d344cb407f80fe0ddc009844b078210fc222844d0d2217b4a3480af016239d4255867511225a0424c810b06de1aec27a8179273a455c16d917f109a245c136820f107320e47668e7301c2338241cccfd02763bb478188391dd539d61e080af066a0ddc009869102be0d6c15d826904da541c2d285cb0d7657e44ce873b1345369eaa786ff0e021c2c38c81b901b2369a24cc67527b212626d2c1411b4930a609d8c29037112668cd84989ce73bb467e8f42815f4eec1bb8013089610fc22286911cd603b405782a70cea0624085968106b65b149ae962d02f139ae04980ba80ff39ac15585ed2e4201fc7398335016a0d6c0af82391b8139ce2f6807f2e420ddc00983c10d2217247398097010215ca739c5e70ad101fe73582ab078201fc111821b22fa3e547c5815f289a02d4456407f8bda51a473582ab0782113403f8335016a02c41ad815f115a4754b0480cf233635c469ecfc71e523b6469e8fce80ff17b4a348e730782113403f4e73878256ba03fc07f1e5233f476c4e71846e15c2735c5ed28d23e5c2f694690782111422680ed069e234c9f5825905760b14135841325f20824732cf291db23e244968f909cc72e6caa34e31813209f26eac3b30a3e3754056400fab1a38c40074e55811e464c9cd8719055a51e26a9cd532a9d391e7ca85ed1c8e04f420e8fa49c8f1bf402485ed001e107471cced908923f2a007c03b0dc21bb41f2950b001e4bba71ac0d501c2037c2128e189c631bb49f44e2f9812078c714c51d0ca5389e12f8a3a9c4722bc3294d3b9a763c5a710c03b247135d610e8d749c2f3e546ba8ed89c2b3d34841909321163fbc71a908f009204ec13283b3043e0374bb346f19e9a3bd4849908b1fde1bc471a46e3828e3cbc7718e232006401c02480fb01ba0ecc11286e29c1f460c37e8f288f7b1a44329964b0b4a074c3de4e0b809a012c79c4dfd8096011c7324dfb9bce3ea410f8f869bd33fc410f90989bcf08741128f8a9bcb52cc117965f03c137460248dd09bc7014c114808a9bbb377477c821f1dbd377610e82251dc937566ea86ec9b6336c47154dd79afa33847764be797ce449a66eccdd092937563b183809ba3011c7314dcd843e08647ef4dcb8dfa37140238e689b8b00dca5342b599420ad26e0c3c90ae21b3a6dfc28f015136ee10b94e29a3f050c0a081391e491556776906f20c2412468f8f428a9f15742aa854f18a536e67268e471a3e3832637c04f18dd36d6a8780ba9a3f) (q (ReplayFast.packedGroup 6 0x153488483ab21f504765f282690a9e047470a42698dc609a20e9c06100fe01742268449015a056415291871f8a3f2c70c8fa51e5234f47d2821d1f110176002807f00c217b451081a109a6111405681d309aa1d241b9847b054e565402e8da5198e35ac2a943739b4a0d6c34885ed28be0dcc0d880e723524a8c15d82970b92042414a8c5f24ce032c6e28ccc86e71d241b9805d80ba01ac25c43739b4a1d240dc85530e321c6c38093c50dc2044c0248eca83a717b45108ed91f4a379c70740ad81aa56546d64005830a1bc42f6807f000a51bc20e8a2103a6517c1f083c5065a0d3c35d86b900c2565c1f980ad1c6a369404981b906e614da056c7491cbe1c4c04b8dd11a861b843768839015a551c73748399a4238021f9c4d301d60f14348844b07e6042cabf84250a860a9a378c5ed00fe0014a378a2103a6517c1a78061030a024c51441d388f60a9c8b8400580fe17b45108004812f347c761813d1da900161a78061012e074c26984490009074e0c281d28dc701340248f6a83a70d3c030809707fe00160e98e0b1a7620e46ab82230de235ac3718db91aea0984002855b1b8920e669d8554812f0d3c030844d012e31ea1b9c8390e31025e03f8061089a0dcc1a7809686e7112c1e08445089a0dca63dcd571a21025e6888e0b1a76025c138ceed20ca09c47f14a21879215ccac280850549150e27a84ef02f101fe03085ed00fe35349ec96a306965c841aa82730a8612f426984491ab6059caee921f2d8a4cc4a7880d11a9e30dc6eb889f1476288463d828505123a0a6adc43d088e11242f693d92d461a4473e82e10cee44ec2c9841d0ca60bbc6a78d3b1b56153c6708d6a9a9f3e146ad45438bda4f64b5181a11a9e059caee96c528820ffc2a18d5c9a9f110422782730bda4f64b5186911d820b8433b913b0b12165c2c984090ca610741778d5d1b56368c44f8d4e94ef154453b4daba1c641bc726903d113e00226aec5ed083a31c47cb8fcb1f9e38647c48fc507ca37526adcc711c1e3b626a6c44d088a351e1a581a09a7f0ddc009950725fd34f609e800f87ca003a69dc0e11b5d31c66388dae9a233e5c7ca8ed90e2638647d28f2901be385c2ad86fc8dc3153c2a686e080ff01842f693d90ad201fc25e84d50996134c2248445031a0d6c2e28d111a761bc478b876f1c99154e6d28dad0372154c38c4d3b86b64f6424d8d3b003a0aec89d916717a134ee9ec835b01264f6424d85ed036a09bc5e84d119f723e9479481ab1c7101fe2f6806100fe59c41ad81851a221c5436285890b2e102420e4d118bda01fc1e2843f093251aa41cc701094a553c7084749806e00e401a8e028e273e7c69f8edc80ff5c8403f41d3a3063e5c7e28e191e52037c723407f8bda4f642b4806110720d6c0c2871300fe1c7c38a82ff2696593c04080d5041a074c6d281b90e361d242aa86f1171645e203fc5ed27b215a421f83c10932457c25581371a2236ac0dc8d6900fe368a688c5ed0ad23e547cb8d3d18e3037c70c4c5387da02ca455c02b2bfd20e62f693d90ad2018424d834f0342113438981b502d222ac13788391ad22f4617d8ef71716279e2a38551171d22ae15d95f890734f640da85ed0ad2126c13786031ded1c4e38993d90a851ef675985031d691c4e2f693d90ad202ca2a1c5ed0ad20fb60498d688703004c1398c711a9a357460c8d1084d3382c91c40b381263f3a04bc1b900ff1c741118d5b0e321c0438d80372a9e4f147b5406180c21ae4134815f00fe08c418a8095ad424664182407f80c209a40af82a50bda0dbc1aa86b900fe1a4404a83e1016e02cc9ac809700a608ac456831507520bbc1c0844f0882045c711438185c20e0443383ed1afa338429bcd471ddd0e06433945f0a9e3b847428d7d19c23b3409d85368127024c502854b1401025e2f68269012a018403f84d306de1aec35c97210306025a152c3bb2565025e2f693592c12057c24d871f060a0c5404484ab285e13d404b8f1719fa3dd204bc0930fb902562f6806104d2057c1b7834b06aa1ae4b90807f0d22126c04a80b501624f0404b8053045622ac456831512360ea497d82e105de462c13a858b07025294ae8843306ea194c22788ed03621f7404983ed1d460a921f6ced9297e3cb21c0c1831b9a35f413682a599c23c5a136c54f1a7605042a78dca84d709ac0498f75297e3c5a135c9d12562281a04bc26906960d5404a93c1016217b4030815f06de1aec35c807f23aa09aca528097095611ec0c1818b0e3e0c1418a821110723a1204bc15f00ea02241dd8315060a19441ba890c812b17b4030826902be0dbc1aa86bb2e4201fc348849b277609b4115831505c24d642e48095010603541538465285e11ec97c84f5030637343ee8c2901263dd204ad3bb0176025c04a8293854a47ea136c2690696018435c807f0306062c469871f060a5b12135c15f2d4617dc23d854284d3018443383ed095204dc0388085010e018435c807f0306062c38f82ff03120d6c07586bb0d2217b41c08259017209ac134826d057617142d2918505264be4106429383063b842f682930a8646d47328713037212e438c854d0aa71c040898f16870306241ad80ed0bda10941c0454d8aa6156c2a68c52870306240c1818b0bda0d6c07682cf120239cc154944d0ae61ef41c048659bd2) (ReplayFast.packedGroup 6 0x227c0548a5b066d017602e8eb7224a4424860840f1469017602e8be500b2096c91c81411dc63bf47838c191c11075602882f1227616642cb81d503a509c6059800527ce582467d815306aa1a442f68377089a111421f83c10896004c25593af112211940948315278e059c10881ad05be071413880590a9a096c6be8d0904bb00dc0a0923884b73e446468fc70de20e5a0e9c03308660dd2098c5370aa2152c2d58657186230ec4428c1681670014a7f80b2823b13042628bec816700140a98051016604c421784a7090a0474227869104b904761418005016604c4242934b094e33ec0a980510bda4f6425c86c503a651342c48597012a078c0f2841d00520204108822f06e602ec0678dad023a016412d92390282051c77a425b8bda107412d4283800a02cc0988485094e10bc0a980510d22112c12ec4b91c5d04c60a984ab011246640f0802d039a04c433b82fc84b7016476c8fcf191a3e947e38e770de235c47c8803702860ebc29383928267096c14180a8816717b49ec856907fa00140a98051093617b4059844f0882112408b8cfb04ba129c24286c50b12165c04a841d2e4212e40998271a24a44842818fce82674f6436285eb0d22164c32982710b96060c9ec85370a9e17b420e83732d020a4c0968553074204cc0b380dd17ca0aac0d6883b00b248e40a38fef1832422a2a9cf911f4a3ee430182e7170d0a4e9ec812b052509c617b81d1041d09760028cfb0166045c220844f07fa054c0288691025e04c433b913b0b2e164c1ba85530ca504ce1f98da2816717b405984d3083a00140a981330cea19dc68e413387fa02cc26a84d317f2001467d843d088e12f49ec815300a21a44362934b0b2e172c2c983750ca64fe409984a7097209c41ad82ab0be61f243e386d70dc24a6c29b8a43164a2a5458a90c1200e376c12e967c8dc35ac498a8657168509c60cf834f0dc601741f982711f2e0504776413380a204cc098855382ca2432059c3fd0bda1c5436285890b2e02cc1e28095083902ce1fe87150d8a17ac2cb8589000a054c02884010dc2129c25c8553069e062405983f30dc7424c7268fcf0ede3c5a370d3d902a6545c68e82e10dc2424c8038f17043a30ba370c54f0e263b646178fa48aa724041ad44b9866a23341ad43fdae4217b49ec85690aa6059c2a985ed000a4f641bb801308960f0421f8445089a1a443718483090a04ac44881292c621b141fe82df0b3207441c484b906b606843db94531b3e1b8451a86f10e271ef406c8ce11a111bc67e68e77081e3f1a370ca110dc112e661b8327066a12e2371c0050782329a370d0831dfa43041128c2e8aa700141bb8013089610fc222844d02a61a440998483090a5a0462493f90d8a4d2c8ab85cb2cd20cd419383770971150eb778a3a8a6f316462e8c54897312e42d5883b07e6289461c8a3a89732d5c39d8b4487e70fcc1568a3b0aa229021f9ca8d0aa22a4a149c5ed083a314a059d06b1b423e5a04ac4d30812100405b842480c33e4470c8fb91b7e39da02cc04d0096011c7404005800a01640af8231062a19dc04a4059800a1a4405986b900b2113c220806107e50166348800501661ae402c8447087a0a4c1f9cde506b50a4e0598059087a111c34880050d72018619a8e2e80b3018400280b303420cb419a805903c613d4277826980523b42059c293030a0d6c14981590892110422780050bda4f640e9919905f60184348822f1bca59c40f081e50cea00a415384ab12360ea415d80b31716033c6d6887304d2153c6b440b3ac9e02ca1d0ce490a06392a149d3d9000a018414984a70cea53d41d0803103c2078c16282ef866a0d6a149c05905260d6a02cc33500b202240f24293845e0d3c0f081e5034200a401682530576132cafc817883a70f2491b411d806e00ec01a8e06815b07849da8e2880ff19743ff40598956021419a81e4800b018434885ed00fe1ae435d800502be0a941aa811d078a1074a3784ab07c2134c232842f015a4d6497c8425278e035407496c506960b840d0844f052601640498c291e8e3d747088f331eca3cfc132800880b301640498fb51f3e3f047c58e1f04ca2f6202cc0591bf10476002815f06aa01fc15286bb0d72018434885ed00ba04740e984d50996134c224844706964d64139945f0b920bbc0d8959501a65b149b08bd30126338466642ef83a6111403f800502be0a942f686b90d764d64a2f837300c20d2c21e8447023a0d5402e80f705de22b4255810909ea14dc41a84b883a70474030800502be0d5402e807f054a1aec35c85ed015a4d640e981a1022e0fcc25384f509de14dcaca80d31756557cb62453789ea517c1b983550d7203dc456810909720c4418282d52a1e150a25ccbe506aa017418a8211012659ac7ba43f38882113c0af82a5054e12acaca82ef82be022418a85ed26b2517c34883f305270bbc329859d05250fce0af8089062a0b842f6935906e62f940848dab0a9e48e409d8f431ada38347b080091e75074e1a58004823b00140af835500fe0a9435c80610d2217b408e8449088e10f422293591a02517c6a7865304560bbc647411d800a0d5403080ad07fe17b49ac8d5c815b11346a3405d9a7631c2002c5ed000a0174a2080f506b50176002807f00c20174226844902b202b40e982a50bda2884a2f811d06e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5454a9a8362872300140d3815d09560f040c087150d810dce00281a72a2a4b0c0dd826b2c9e06d4040855c86df36cc7bb8e4f1e32442c89383911d710b7e1f881a0854b1bc4696426d881e3aca0d3c26d0306069c13681870de509ee1e283fe834f09b40c1826d034e13cc0ac84ab25f617dc2f6888d000a0eea0d3c27b054a13e4002826d0cee05640d394f9062a0d7a13dc26d030a09b4220844f0bda001434882a729f213e40d391650d7e16242cc80ad04f60b3c1b042a5830a09b6152886704da17b4510426d854a17b41b7800504da40341dd426d800a403408585ed28de069c15294ff03120b7c1b98fd11b0209b46708f2085bf5ce41e08434854b0a940d882a725990a962f68a21054a134c2f6946d054a0ffc1e084ab02be0e14002854f29fe4034a9482de8a9f2b140c083c107fd0b7e6d687ff0a9e0b7a3ffd0f51f063c840d5909c8abb54d463342a5854a17b4002900d27ae1ffc153888d29fe4b340858dad221644a416f855d13c50a962f68005111a53fc0ae8ac503020a941e0889922163c647bb884121f91ffe2f68005034e53e415386910ffe10f4223818d06be0d84a9a935726be19dc1678de500391ffe2f681a7111a06c4a7f81a1000a36b47e88e4f1e323ddc75c81411caa369c1a390708fbb036475947bd81b203746ff47b7898a12fc565475386c605fc1ae471f866a068238dc13902863d42389c9a50dfb259c19489928dc31b8483f46f393de11341ff46f181c2350a371c5c704f11b8680c852720cd180e226819907fd15562c496ec8aa735f46b8454d85da0bac84444b99ece3d041738f5089330ca43ba443586c20d7c07688f0880b239425f893687fb12fc53843bb812644a21d0d3571bf90e5e1109238866f5c4c83f42e593fa276426089ce85bf3ddc78c8db30df90a4e32d92b0847708ec172829320b503360668447087a11142028652819b03ac06642d784c23e22061c13d01850a8e2c5859b0811074e1ea8cc303a50a4e1479012850703fcb5e42718cca199c3318b7681870bac061426b82a6347212dc23718dd08ee19b82e48417162c2ce827a83ff1bcc1f293f083ab163c99a41cd8b1259ca08ec5510a962fca04bcda5012d042e1dd83a4819b4ef41ff40b385ae209a04ac2410ea500160028357000a0604002817b0bda02545109602812b001406684a7012a02cc1fe81c32d025c841ac810b074217b4212815d093605f496681cd289a338c17d8b8b053e07fc08e41cd839a014c0458211023a227c5218a3d147210d4520411d872e0472098c2ff121a0e1438f410b8bda001406684a7012a02cc1fe81c3084a5a04b9083590cea10bc24d81d50216546498d921d02de05ac16d871f02fa4b3494b8377093255942c484d92812245c5c58c3702621cec5c3413197062e5c5c495cb16d5042e002809501660ff4066835903aa17b425381c3084a5a04b9080eb0cea126c0be92cd2aca042c1ff871f23320bfc6719609171604c20eac17d04e5073617d823b171621dc045410b8cea1a4422593bd021607341d0829305bd03962f582a2819b0334b878004819b00140ae80b306b203342fb809502f62b1497d80892b7e075426584f91d1a37f407241ff95020ab44b441d5958a4bec1e080892b7e1c7c38a82ff03aa17ac96f41d58e2a1c7c17f80e5841a338c5c5825a819b00140bd800507fa02cc0ea8ac501124bec07280d1019a47540ff802904150756002815d0bee09ac22285ed088e134c21e8c93032a132c19d83fd0166025424d8ac506b2213404492fb04e637f4a048bd103aa2e2c141950d1e2d09ae002815d0bee0ff4059809509362b14adf8359109a0f0497d961902fa09aa098c271026109ae0448dfd041a1c7c98d8715067609cc0f08029005a072c0bc8279086216245c582b30d8a195426c826a87fb0d4400243f3897e2cea1d0d45f08f64f621cbcda91e850e4e7a5908105da406a149cdfd05f608a4113827283ab36c42aa4105ac0237f204ad4ff012902be2f6941b0aa22cfa04ac005030200140598105038612149a5817b27b201440ae84a7011617b4212972106b20d442b481052d02121436285970b32162410884a727b2057424d85ed03aa18f42258095015e462412d82e1025a00b4107425b823a0fcc12d40af8422126c17e813104e2199c05742838126424a138c11d170e154412dcf172a1a424a0ead6810d8a164c2cb842f27b21a449fc846111224eb41bb823b181230dc98881310e761f72098c09313ae27f4890411d9dda30bc8244105958a4deca1a80890cee44ec016810511160bf2059c1bb00090176830906b20ca3a2c83682831c55001600294ff016600142f6811d00ba4f64b51411da9ba1a441788677227616642cb859302220bc40818c95085e2244223955b06961d94b34405d816600141aa827106965c849f3960919f6054c028869102d2005c0b381ad02ca3a4c02c805d04620c54ad081e105e204ac92881cb022212ac1d483c503ca096490d827903163b3c08e8eb71f9e41bc81e8ea31e2e0504297411d8a6e04c408e911f20723acc8358287156d01760a9810327ce582467d80510bda0754b6283151a3a56ac0448211278e119436283730b12165cac1809503a602ec0e2805d0892357412d90fb1d6e449488491211c9a0a0e207958684b714dc3de8da30742) (ReplayFast.packedGroup 6 0x9e412380330866078460b8081083d2e7e5f081a0915717044558b9f08b6060c0808279049605e2552caa517a130266468d330a0e40dc1438eb087af0f5c6044c6fa1ba437c2838fb898cf0ebc88144bb9aaa3f3a1ebc16909760f5c27f92c498bb317471682651fc93176131825f1c4912ee25d841c98b3036466a4aa5954a14142808fbc954b439c2818fba93032a944c04c55945a07b457a4c5381de39aa624c13d1e55311660993d4988351a461cc18308b512ee0b984ba982f0efc1dc837498135c445cb49138b72244a5fdc60b0c1e0d9255dc6af2486176c2ee8aba97cb0c4c188808a908705a442144bb897605a45f284ff172d2f9630884ff170d12ee0b48be508625a0c27f84bb172e168c953910106dd1bf637e95ce97f3195c9ad4bf7898a2bdc519c32914652fce33094010d052f961649711086212ec5cb81d503062f8664b845a973f5054a3a8616972f2e5c5cf4bd9a28216f4a12841c976b2f6485e4b8997122ed25e8cfbf21d2141c87648c99192448a5c3cb8717a12ed68628fb10a0a432a5cfcfcb223e141488b4b97976a2e7a5c4cb9717112f7e20d841901152f667d6850721751f763ee923897a7091c0194bd19fae44b42829132975743ac2838fc2919323247e84b9f97563f325c3cb87173d2ed628085031f912eae2839118973f3f64283912e97330ccc3ca84b4972f14042818fae97133ecc28390c6970f14042818fd295c72b8c92f8be0820b13d4b1e812b0bce0412148c66105212d965cf858516c90e8680683a105f608a41b14b7f8cf24bd259fc5fd2bdd2b8600983e518f92ad6009837701720a8a40fc0e9103d2ac688a91370a4e41123dbc7b71562130455a4ab78b722ada563c3c9078a185a55bc241063d28f61e2957494530f241e2861a84f70f0413d4a2580260ecc1d58dc6944304ac0fcc1f905f527be188836293c71ac4ab149d9a22644d482146998d421a6434f498f8982263a4e7d3cb0c2d263e8f6869f0fca485c8a187d292d30b4c57549138b6228ea449c4df0982142241dd76912791af606596868b2b4a8c14a455585d23bea23ec165019d002623e80088033551c00c9524801300241a6834f068e06340c2889908fe1bca2a0c6750d8112162f6945288fb17b4b38800885031b1436741d192260d0c4c0417fa2b24c6207bc76b072900260c68009107603dc28c85ed01265a1a004c17f0bda20ec004935906c500260c4817f03a211fc41d889903a212a407b924f065a0cd467d847f090a20ec2f6896904d20b841b193e7272a1504049800883a312a4253883b050207440c88892850320ec0e888991076074423d8e4f1fa236cc7bb81851e324f84894822320e1074641d80f703a206142f689690952129c140898f0d7a2062140cf1f19fa3e020e8c185107603dc2f6841d08f611f425484a7131e1504a2f853b09fa16542aa817102da07449de40099fb641fc72d90f5208e0a04004498f812634d216bce1905ae3e5a15ac141056924fe2d88a24922f32045834913867a263a472c5af127d22f62d59280900b011c402430d843a0c321d3c311074d222e0d68bb490cf19dc9b94835828234da0edc21303b5209e63288268a5f012c29747238bae1c8a3ffc5cd1179108633c8916854b19e44894281a01e098472d420385021dd207bc18511160d2444580f706960a94253815f22463f4410187fe854b17b4439420389b2239207bc88b0692129c445815f0696080c2a9926d0a72062407b88ad20e20a947e88f191b6640fc01b8141042a48e2152c5ed26b1080e0c485ed11160d2c193816702ca058c569871f26b217b441a82a510ce49b410194f502565b14a2042038bda273c253815f08fe109420e8d3500de5b140e98373287e00c4ae8882b040614dc26084210aa2151c62249cf89e225a241ac6a308390a9615290ef1cb23c747eb907b1d7e050441a4969886e1072472cf19224e33f423f8f76913f01340238eaa9133448c89385031fa1224e78c8cfd1eed0a86b0d8c5b0541224632b971e911b417c7a482e92099222e41d875290e703a4a20483b8bda001441d486788fa12140da483b86721b3a41cc7cd0e161c5c8d54835811e340a3ffc503224d06ae84d90f31e3e06ac7c046f39e32439484a81ab1eed1bc6b05852288c30154019843306da11822fbc55d223d069e44981a717be0cf45cc41a791262b8208ec11d034d17ce2c28b7e8abb392c1f290f88a9f16242c882a0886b513498182fc88432b1c61f8bbf008631021f6c0d91d69074602981d103a50eee9ff85f286e716a42d78a3a86df269c4b389a5132632b44be41a797f62fda02ec36f000a069c02e9515050501761b9836f0bda00140d386bd00ba0e444f783bb258657e21b9c17b06dd017602e818306dd01761b784490de65c8400281a70bda01741e295bf0842020421a405d800a069c961836f06e6112422686bd0216448c72782a701a20b9402e8185258a430c44c81d504c625b2136c26d22090dbe1b78005034e54541354391879246d21b7c39103160dba1c8c391054e153c2f694410bda00140d386bd0ad20fb47e8454f86de00140d38391258652940da436f86de134c002836f0bda069c15388750d850dbe0d3800506e60dbca8a933286df00140d386bd0bda4f5c00281a725861af408583730bda034c446836e886b)) (q (ReplayFast.packedGroup 6 0x342a551caa319862ab2668cd05027e33426d7c07500de109a6d5c527122125be0d8896e958f164c2c58ac699eb164c2c58dab0c29335e66b8cf5027a334266bc13b028e335a6d5d75b0c3134d644396968c0b195c69a45fb8bf6181225cc4b905d2313a54cc28f153136a61128217043a3f82563c47f158d369e219845c95432a8424f8a9a945b28b44d34ac7958e329a638cc7105fd369607991709b470beca2582089b433e8c1758f8e8a9b40cc2a68f669893021c04483149813302411d43f987f251922b7c56f0c350f0e99683c308b513b62548160881313b42048c491f4d367e110821b1fd935f6004805c9aeb53e4a9a4c3d8c6a30f25c9c2732d6e09e20bbc1770065199e3338b929ae30874112900e995300dc01d8f0a989f0bb481143939ae20e4c7a982eb2049309e21783b9077e123c31a8ca8954f2afc5534495989e13746134459892a104c22c421f844a087c7f64d7187260ba41738f369adb00ec01c90049ad714d4ba44d6986d20eaca77839498f312a463c44818cc219b42404d5d9d8e3b9c1768ef29aaf194424a4d43885e12525c9c66317252f4685d8d43217d20d641a8bd08cd318d431d8492890319a45c74477890211da69cc0e922e12f4669c8bd1027e3b0a650cd5722360ecc87b42b5856a32846ae44ed829213b26a7c67d1a9d35767d38d5b8286051c76d4d5787620ed487d4d558092011c7334d4f82564e1c8e74d4d9cf23c9265ac4dd19692b362a585511599351e26e8cba9a8714147d6452f81b614ba218c43108b934f6863846d1eb5001e003807b8b8e01ea15ec5e5048a0af41f74cb3a38215dc6594d3b84821a34b0a4d3789c25b6a69ac54b2d62476c45e4d33ae1a48ba696c5450716517c3ba4d2187a633224f1c54527862dca18cc34113c60c6268fc545245d160e21584db0b05257e2a5895e88d311a42378f588de316a437843ef8b8e0fbc13c44678a96119a20bc66b082d34462dc8a6c9a13195cb5840bd89ce1a2c2eb80bc882f19b420b4d038cae2d62671c2c72e5d2e761e983d117393356121834124b5330e9238ae2988334740da4c3d8c86117a5bdc6570d01105e3308b7a855319843358bb8817b0e3c289842b24f6105c63d8793017a08f49268c41055117ce2f98c3c992b2bcc2c28b5699275c246124c8f902630768e6936e95871984b2a4abf95862afc2c28a9891cb42dc859846b1ea91eb6b838c1c86e31eb4afa40a186e20282233d68d0f5a2392171d61f05c6119a646c1af060932063ff877498f70f4c8de96d498e3579c1824c5da1923d7c23590d098a70e3c391461f858612bc89f82050c3e0a7a555c641155531060f391be980f1f6436b87c1a50a1a742dc8a3a8be3152c2f844018f8210025f3c42b28212f860fd93f697b31aa48aa8c7a8187036c0614a6b85120a3c80a47c18b1e165c30944c989921f0252dca6b0a02296a5e8c8351a723b6a5dec037006a3812555c6390c9e193455549318c2224c204fc09f1dbd2e7e312820c955f0b9c6dd4aa597ce3f423f0d2a70c1218043f04a71809a011c7564a5b94b641e24e7c5bf139d29961e18c5a949f0a1410a946687df0fe434983ee92df0b0c8d44969839a563a455c433264a00ca44ac96915f9222e32c85510b9e5a249c887f9060e1e5ca06835a8c972f941ad463f86b6181c1af43d5973e2e5c5ec83d489db04fc0a58f248813051c09d8f4e87eb31747fb8c0720a10f5e31f864b05fd0f561eb88ab08120f845cf8b8717122e5c1ea83f509da3f5489581491116060cae98be1035a464c5578ebc9117068405b8a4f0d9d13b65ff84ed14ce059c19486eb912a2ef21facb97170e0fd40c18be114ca2e241f08a6b04c62d3c7ea912b02921baa1facb97170e068405b83f5154a2d3c0ad8f1b21fe015c8958f7b07622f44a5f83552d490f5644581a1173e2e5c5c48b87081222ac1eb8b4f12de0f541318a5b14cb184436743d5969e04041ea9757034a29c45348a6517ef10ac1e9943a87ab05bc12983d500660e14a6986ce94b741d42838f9c949f512420c815117ca3472445cb9f08122e5c0c18a5c881322ac1eb8b9f17122e5c6298a5b17c210240b3816f17fe09f47ea912b029203745cb8b871d7a2fdc0478263273629ac13f8611188910265cf88ab172e314c52d8be117122e1c1eb84091116187c5528a4f04c65314535d07920e614147cd4a4f94ce3f548958f7b222203742368a6b149e0cfc6144409973e22ac5cb8c5314b62f845c48b8707ae2fdc1318c4106aa1022620cb4f20f12fde5338fd522563af406e8149011e526c0dc4be19cae39442828e1a94b722ac5cf8b8907ae0fcc0b382e492df38742838e5287e72fdc1f98b148813512420443fd94b60ff44b746eb8dd64d425e8d0791faa44c478d8f7b01c2088c07d960e973f0f5c27b48ab87ae2e7c45583d7188206840808c7117c207541aa8bd098fb190c22c4c7b868247f2638c8ab08131b3c1af41d58b8e075490d84090496091c6614be1883a22ae1eb88ab173f13dc5cb48ab973e22aa5e8c4f7170d2e7e5cf87c3859217043e18279000e091c0f048ab91560b242e080b9245a06840ea824b048e0404661840891570f5c16485c11156092413c8b9f83062e7a455c2c906ca17f4455816502c62f440ea818308b60efca834bd1859217045cf81830f86) (ReplayFast.packedGroup 6 0xe00185fa857b000c15e4477800611da1f7c00307dd162e00187e08167000c059457d800632422bdc003105d15b600188268a43000c40f451f80064eba088c0030221147600188ca8a37000c91a4519800655fa221c00322ed0e060018442852b000c14a436580064eb218cc00326b90c0600185a485c7000c32942b986d20e52151c5910b32184a14ec243047e25aa149c5d50a9250c20bbc25302ed0a065b48585174909e66258b810b0a2f0a13bc6572d621fac3c586870b9a152c171887a844f198c11342638006039c2ca42278b9a5a2a101c20315b9078e001827905764ab20cac6610d0505560938c788297177466a40f78bba0c62075c49b14b5037e1e28c26819703d449840c581c23522058c6610ccd02360a58d5a808b213caec4017acae15f42bd4013898a1f8a008c21d1939000e008800302f603aa008c00300260ddc28c851d002e01cc029805514c20044683976f1a1624f4a4781df229a254c2628ab511b90046001801306ee004404682a28023011400b801100de01d4001801306ee166c06580b129aa2b82058c003011b060c0754045802e037c02284652e71004600b8a6100aa0144008806f00a601d4001801306ee166c6758dc7018a04ec20f94d507c21bbc428404594c2015451280510022014c0228003002600ec6728d411b8637b409d821906d2149c023c0f70da9005e001801306ee005c8fb88af022e000c0754017808e000c491858b0c720234355801705c90236001818501d5011e001801306ee03ac023945b0545011e001804701d605640aa851d0a360654113808d022e06640198cc30162078a113c0030b8a37ba046c003032a004c02380eb02b205546f683b31a0e023401d851d1ab21ba413194911ae6051c41e8081044e53c46a085ed00964ee492542638006004c1bb973d04ed06560018dce82ab000c683808d002600ec28c975d0ad214841e497471ab217b4a808c5b042208cc6b98d41028e012c0aa924b25ae5d5413f94a51955055600180130756370c0aa8dce81bf215c530805500a6014400185191bda35046e1886f1b55032e28c88e311ba152446d40c594c23762023c6471556000e0c084d5000601bc03a84d3083e162c2c9800314c2011c26c80c509a6112406580df0c2e0d541a78a7481bf126c36780051282256414988de818b000c06f80c5032a1b2c105c06f00ea10920cac003008e215c090c4b709ed037e001885714c2015402980510a3237ac676976919e23722065c05314c201cc41e8055107503160018de114c201545128053008a0144062835519de2222062c05118ae298402a8a250022014c02280130076528c91c8d00808f298402a805300a2190432685192e665ce466d8919121e24442a494cd2edd000e26a80470c82000c0c980cb0b26048422480df0189048600181930329037e30882808197000c0c980cb0006011c2ce858b0a3a067413c84490242078c2ce858b04f20d941c08cf3182a098c06f8a3a824306542b68120832b011c001844929410486001819d0c31037e00994cd0a0a5d92065c19b0007060426a818b01be011c0018a5f0c82164c28e851b11da032ca5986c504161b3c3088d8706023212065ca5f0195037e00180df03160d3c3b740df868e000a062cdf51a1a14146f54003802600ec2ce858b018a06340c5827901be55b41b28381182a098c51d812107661ba4327851f0bda31b465b82b902821cf400194888243098c6948ccd1912086c14e8141274e3262066c4d3083d03160c6835b0a324f740624047819a1af40238197032a0d640904047819a1af4023819b033a04843088d0e82430484065d4b319a1011e53b80cd0d7a04840aa8a25008e52cc55686110196342c6bb8d29011a08746514aad94ee0d7c53b819f0edf34346bc8ccf0ede322a53bc641019a0d542c986bf096e33d235ec181019a1af453b818714eb29d4009837718be52cc0c58aad011a0314a3d94ff008e51c468c8cef194529de0668a7506aa164c2c58613296637dc00983770a325d8ca574a758a3252e46f046bd819a06742c9858b14be0d3c35e4a5faeba0312478c0f5078a23c2327c51914761a9453b8a74819b061c06643658b3a162c13a801306ee31da066c4d5030203345d18ac6819b06341ad9491018a2b1c0c68d0f06ca16742c5827503160e046c38263147612dc36784d90c82193c32380cd000a29ec52f95cb14d92b1e0c6836086cb0634062947b0a320f242b491a32a022b1c108801119ae522c1b2856d197a37146624cf5802e13f25d1c4b7002e2e8a30cc5190ad233d42c9858b17f6186235ec6130d79101620284c1098a235a679cd91190b004c6f88c851832349213bc59d0b1609dcbaa8a3a995735646a08287195522264448d0099df33bc11282191a5d33be6bb82171a8920ee00983770a325d8c41d4cd18416004c6cd8df71916306469543018602190432684d9169e137cb9980171335330e2ce858b04ea004c1bb8d8d1ab237b4691973d1c4d328e009803b1945098e12f826318d932f600983ab1b7922260468cd71111328e91c8141028e32f2444ce210025011e0238d67111131de6779761237228ea556c20b155a004a60ac01318ee345c60a8d9698d701d4037841e81bf023467980df18d5315e62b8cd0808f01340238ca2955b33bc67c8c6b1832))) (q (q (ReplayFast.packedGroup 6 0x2d442d5868b0486174c59183d3000a116459684f52b6a10bc5a5962f0b0e0e2c3c044598b561a2c63d862105ad0fe626e8b2287c70e241948a4124aa2ce491383e315260d0439c925516721e3c90a43e3a4aa2ce499c92088713268c1f1925516721b2c5a885ab07122a4cb188b2d0e862c8a1c4d2551672130439887ed0b560e221f1d25516722d644c78b2287132c8c121972886f7037406c8e3f296e3a721a4d42507110cde26a92f684bf10bc22c42138f261fe43e941d989a622aa0aec1032641031631a8c7c8183030474f815d018a3a52060c1d91cf6084c0c78e6100a63a240288e6d04be24b4060425f83b239ec0ae8e95004609649ca8e7f04be0cda109c1d91cf605ec73082131bfd0cde1a9802e8427014473680531d120304132892c83ff337c08741d98182014473680531d1201c403981d91d52084c0ff8e61125a09643f38eb883ff066c0ff421383b23aa40298e8900a239b46ff8265125a398422981ff889a3afc2838eba83b3014c744821300a239b409d80551d5e14e41d581d91bfe1ef4132901d125a0f9473081871d7d07660ec81831cc107660298e8900a239b402a8eaf00e201bc0398075125a09646da83e1108103161a48e7b02ba3a540298e8900a239b41a38ea7018a00ba0aec15d00a60144374887682bb0144029830705f503069478e7e814f085c17581d8807b012c96d402f805e3e8401e9077014e05740be80c120e1057601781811f41029e0538ef1005e3e8401e907703fe18e47a440c1805e3e8407981ff1e921194236906707724bf48c294d4807b00bc7d0885120e20f1401e40a7805e05ec7d0403d805e3e840ae81ff19fa3d22017d071005e029c0c38ef1066e38cc06e91ab094a1c62017c02f007a38c4748403d866e38cc01e9077005e20bc04780c11e9253fc081840b20fa419c2078c5881830cdc719808f007a41dc05381871de212f406e8d611abe1114aa792e91782418c37f85bb07c61bd4060931909c24604b6840a7807a41dc1e283371c660374017882f1ac641ec281907d29fe14847a48e91104e0cdc719808f01ba00bc417837b1736029a1bdd07b066e38cc01e907707ca11aa19bc02f273a062c83d837b03063bc401e907729fe3d2474880d9005e20bca9141c7878a148201ec8570a0e063483d402f83763e8419b8e91005e41dc0d883f8805f41c40dd8fa1038e3d2409d83371d2200bc494815902be3bc4826905f19fe00f2235c44d20c50cde19b8f49038f06bc83e81bb1f420d840c681c6866f06ec7d080d908d60d82017c33703fe00ba1fcc50520f900be7a4802f060e05ec1fc446b830a213a1fccef1111a52fa1bdc50320f90cde918802e838f140c83d402fa0e2413411c802f038e06ec7d082311fd600e40408089010a22b480c804b0422325c831833728ca4f441fc83e107f617b4b1a907b10461794a528e9101b211acab487d506ce0dec283872b20ee1b74241813b1e9111ae83f90670dc20da42af95a906f5071e83f83b320e2325c831402fa09a06ec7d08e3304623fac01c8081011202144569019038e08e4108905f005e3a4423581ad1e9111ae108808101120214456823904623fac80c81c7007206ec7d08e3320be00bc74880dd20fe04ec176880d20ee121c388812308d606c483e480d827638cc06e823920fe02040448085115a40641188211101a209ea918ef0901b3fac01c804b089a418c1d986dd0e4256740c28040805f037480c804b20fe023c14794fd0df21cbc9fd81ef05c20bb429286e11e9200bc83b81492dad07fe83880f3101a3bc40a781bb02fa493c08f81811c663a4483d80d7104e0ea41e283bf077241dc8319067028a07fa413c2e100a2022c5f28211185e4132406cc7301fe053c0dd8d63104e41dc0c9907b26860bc4280907d2a9a419c0c78e332ba61194423919100a2070c1c0906307ca35a4370880d20e121ee17882f5022121be1e38c5a90af06dc1b0485182f63bc2427cd531de120f6380954e907700c4a3f482f9ac605240a3813b028241dc8268f491de2209e9a195d305ea0bc4227847905c5207e11c88a6866319849a242498662094c12447e38a0a42323f0d08f0cfe44823b7c38707fd0926124833101724e5a3a7c5d30a964724b46473d89a623340ea4289851251ca377c51902f11ba674482eb1cd91af61df95cd08391aae1948a1a86e30dc4b4645478a96151c5e646a593fe2cea337c0512539199e8e1935e812b175c28983d30b7202522f8c5cd0be109f619c8b0b04fa197491e8b1084fb09f430fc65d09aa0ce418d86aa840b2c2c19c82050c3e0c6c231461f84fa1ec42c28ba502ce275213ec49f161e138cb81420586722dac32e923d16ce138c24f970316d107f626091e2837b07f416184af2bca081430f8251053e2f7c13e81bd0626453a2dec5bd2cc61b2416196bb095e56dc69a46538a22154444b464f8aa2503a16bc5ab1109018616b80608a5b14b498c464d8b721a72274c66b0e9e13a421591b08c8f17448fc46418c821a9456b855115b119065688acd159d092e0b692b904962f4a31cc13f2745186632b92e68c2726044dd89ca8bf716dc2d88bf48be718f417e45c586822fe22d9c341157116962d985bb1475161e28985d90b0d167604c958088d323942348d3c8b3710bcb1745958cde314a2c9c5f3177d) (ReplayFast.packedGroup 6 0x2f4030401f80c21a5c053807100de008400f8023004a01cc03a805f0d9e5cdc2b880b109e613d40dd81df11f624bc1fc891483bf01c403a84ab03be12f426084bb0a9624aa0efc6572d621fbc36c81df1222181447541df893e34dc45a88f8816301c4037807300ea1a5c36785712e6e015402980b104da077c4a688df098a448488285272071077e26c86970d9e02c4b9b826d000a077c277831f11f2235426287fe863f195c18f88dd2db2244218fc605098a205a136c4bd10522094302881a8163134c05884f908ca1a5c367973703be126c002894d0c3e198c26084151281077e27c807100de01cc03a86970d9e15c435c805300a202ec18288292e6e014c02881df06ae2e2c40841df8976152c41240b180e201d434b86cf09de12ac98f84cd02e601bc03985712e6e014c02780b1053e0d641a784bb176a077c2a5882883bf126442540b180e201d434b86cf09de12ac98f84cd00de01cc2b89737059e077c058835702fa0ffc1bb805300a22e2c23541df80e601bc167807100ea1b3c2b8973700a237f41ab80b180a6013c60484bb159a21a202fc061014e203c13683310d96195c34b84d900aa014c0b4816709ee02c4632805f092e1ebc1aa82d10d8e134c0db852112260c7c2c082432aae21c2058c65700aa008c5bf80b10692077c26081e28693014c46888711166255419e902a83c722fc454955510c5077e8a4934503be22fc0f188a884db0cc4365880f02ce09b2198c053009e59e2136c6570d2e13640b48405069209b44688331117d0d2632b88e70662235a136c69702d2101432b84d90b6e4afc3f2921703be171445141df90e2478c431406191361b34030413f927222fc1a088628177015402886451aad0186364833928b2029c0378053003e008c012804f00a201cc03a84d5067619742318349101e02ec0ef81bb1b5a05a452384f7059e119497b835b2a6a0b840308c291cd23cec7a1813f1ead06de19a9618827f339c70640a7814e206c053853f120e12d495088eb04da04fc02a8051098251f490b87992bc206dc0c093270a1509b626d813f82d223ba053c4b500aa0144053813f04da1384b66849109cd09b625a80a7027e09b4216800500aa441c0288f730922446423684e782d2242a216c169125d09b636584b4827f5cdc02a8821104a21e440e84e109d5029e26e84b5014e5b3488c40a78a7e12d4273804f00aa01447b983d32e6e014c24d813f0922247440089110982144c13689190cae1284331842d09a62c2c461879b0fb240ec883850d0ce20fb4053868289cf5cdc02a84e70982254c275c38f220d139e02a804f04da5cdcb669119093e253c269856b11c512d629f86390bca0f4c35084eb09ce12d4027805500a2139c7b9842b098212b413687930f2a1ddc3f7931509a6239c2db92bb2ad645443c4910689d714fc2f286a10c72015402784eb123e1304337826d0936454426988e689d714fc2f286a10c7213ac8f88055009e2c2c26084d304d913ae2f2853f0c721ba4337805109d63dcc0388075089233f478a46e9809e015429f86390bca1a84260826c8d430154028863912ca1a8448e86e1a9ea19f44b088b10b0a1b76467816710611a864b284eb17ed12d68ef842b0fea0f6425a45e58bca015402894f50aba19f449989391152161445f8167101d179602a80510aba2d3c4858f730bca01c403a84ab223118e602a8907121201442ae88ef098218e426f88eb0cde53d4481849b0cbe195c98688928c73130446089028abb05a4407453f8d9a1b2429f89090aba240c47f807300ea23cc2b986a08abb137c4778169103514fe31c833900de0154029801f004a013c039807509ca1354a2c833b08c60d2413680bb0ae616242ae91250a7e047446f463980e601d44b1895d0c7215cc4a486a18aa24492338c0530a4e40ea31cc07100de01cc03a84dd127205a4419461f922a21e449745e588da441a2c3c5a91115160e2ed8d208a4349a444d44c38f0e1a82256c4dd24f512962d8899c84db09b488f448793f227ec2a889f4847f4b2434583d1047e5ab2075c0eb20e641d42818f9888d72a045788aef10aa2bb222cc6710982160a20ac5b10a921862146c4db257502a62db85db0d0e131427292c10fda1f943bb877f2286456c94c920f0d5e02a414686272cf90fe6260878c87c728bc1948af2871302f430f8b56848b4c7cae683bf01724f1ca29807a817b02f492b41e385a619b45ec40bd87f22cb41f18b13098616dc1228b5903c60e24549900d0bd62d2c05e8b2287f309145ac81e307124af454943e3848a2d641c48a9303c640345a592bd165a17ac59193390982481405e4389a3ca2c0c121824516b2078c26089a315a62cb48068b4b0bb20e2457881eb24d62c8a1c4c24516b2078c5698b2d0982598c591845916a109168f28b0309be13041228a9306821e3c4a84245a40e2c4c99c8a410b7247d459141e38f06495459c824503c612fc58941e383c651645ab431b89be1e4c3fc8415095909160f18b57048a2904120925516721a2c36486cd16b22d442e78b4316460f4c9cc8212848b078c19d8b5683c7078c92a84c11671078e1c4832914820c9c92a8b390636268c1f18b590d221b2c5a885ab07f211ac54985eb2c624ce44268245165a2c4c0f1842b01461fa2235d25516720f8c5ac83f90d96)) (q (ReplayFast.packedGroup 6 0x105c20e8819005611240c185f7130642947ff90d721e23064721402b8056197426a8460882f1a3c32e842f05c60b6c16e824f82de00ca096c417025a1a3c32e842f0cf20b8c16e82db065e0c64a1292d30676118c26a83590b1e24040b3934302de097c0198905089a0dd2096c68f0cba105c217867905c60b7416d832f0632509430e846309aa16240b3824f08de021c253812d04bd093e19784630b12105c33c865d085e1a3c17182dd05b60c64127816f0841093e1278be088df19e42b993410a76081c64f8904882f0cbc32e831900a3484c0b38bff150a18740288417134248cc4cd87f507a212fcb6f4319a3b219ec072831880a7014c36484d700a61b2c25a846f176e58c44e2446f898a11bcb2c84b5137e5bf45dc8673190111be25a84cd17662ee45d3933723b611ba266d6310cea27049a584d9138e26f446187c908dd12d625a84cd175e13840b480bd255e2f12266c9c7096b014c36586650b6e127c99b84c5096618643f78bad0a961b643ba96330a110a3624f9337098a1e1a029c3e100a6139c25a92c309e60a348068775258613cc2de841d099a152c2b49128899b2eb456a8bc2896b133c27384b500a640343ba8bb1093e1332267c4cf06721a9a267c05308ca133c27c92c289cf13ac96184f3138d12d634b84b5051b014c14684eb178e2ea4259c657093e12ca146c4eb00a60a3427344eb975e2f14029856b0eea19cc8b24053a57a014cb908bba80a7014c95e8bb880a74af496184d9137e13cc5d993370fca485c26283e100a502f632b80bc89af135c5e38bdd09ce2eecb1889c889cf2ec425f878c89af05a425a97211391133643f8bce896b12d40b489c6896b05a425a9659137d12d632b849f137a12ce27092b089331b2c8a7449789821a62237c4c10cae32d43028d2d117911ae33a954a8867264c2c28990885b18d4aac40af815e0e22212c5ed04890f7e1ef830080c301847d244158cae2212206c6cb28891016271922f270a490a0fdc5e10ace07ec9a043f9876a44221edc153047907662ee96fe803f007c0ec43d5803e17a21ddc01f0e79092e00f824a837b007c0de4177803e05da1a4c01f11e10d0e00f8da68663007c2e14321803e0f5218fc01f17bd0c7600f8be48533007c32541d5803e0752145c01f2bb504c600f81308167007c05941d3803e074a022c01f008909f600f855884db007c415423d803e1ad2105c01f29e507ce00f88488353007c0d441e3803e24320efc01f07b5055e00f84b2827f007c47440e5803e2382060c01f247502ee00f88d88163007c46640a7803e1eea045c01f118d01d600f843280e7007c0ab4033803e00ca038c01f011501be0378ee51b4101be6a68f2680c31f8c848405fa1c2141486e405b8982351a029d47d09620f44585404fa8560a62012c5cf077500862d496f4803f009401086ad009e0084012801f12321984029891d0cae242c02ac4df004713049a2401f803e014c05e8960803f008401286ad009e127c01084e30cd6007c28480e50f3615fc2ee85cf07b21ee44318331125d007e011849f0042138c0128071003e544c0378075084a009401086ad003e015427b912f221a01cc0584023893e0084271802500e2007ca8986ad098212fc0288023120e13dc3be912f00e6254a028c339284a09f2012c05b00a6015402880250dc2008202dc55d004a029c00f806f00ea1094010805b00be1e6c3cc83d92286490c03085e11089018649588f909821f4a02fc02100b61a5c02a8051004a124424d883f0a11014e00f806f00ea07ca012c01f00de01d421281df004a136401086ad00be157427e805300c2059c47788bb03c6130406040538042176c01281df00be136435684fd0662059c105813f07a6014c1a084c1199221aa029c0530d8e216405d8343092e2292105c021241e1fd41ec915303c607f445f41e38662008418e81e3064247f411e922d106d078e02982d10c56125c99f81e280bf13640108831120e05a40b389370662233c1e9886d00be1d5c5cc41df8d9a077a0f9c65d067248f426b842683bf007c351865d067248f46d740e5a2ba1aba060c6b10ffa1c3c3aa407380aa014c30596c08043228c01086cb0045013e00f806f00ea210c20f4021803e01bc03a88a3019a008400f806f00ea1094027890710625cdc4a9805500a60144b2087c5116224741c790351ede0bb486d404f803e01bc03a8bcb083d0086b9b801f00de0154029805100ea008443c8675085e1094a7a88090f8a136424d804f2086444c284879d0f361e2c1ec86d7262a01cc06088f9120614a42938b7a818312b43118629104a20b4293868080e701c4037807300ea249a027c697107d0096635801e8043009400f80210982242c0b4881c8043243c2d89737122223ac2eb85130d0e013c060805500a6410c88989d900421034a2a87ed0f5208f414580e510bd009601280511efa0154889846f08da14243cd86d708ca5cdc010402588ca007c038951309825cdc0f98024816324ac1c788ee804b01548878501093e445441684f31265008e105801f901e007c0128023009e03040dd8fd11b0204ec0dc87170dea1c2c87282ed27a653f2053c1bb2bc10186484806106622172030c3411036059c45d405f86821b72012c0511eed008e029903e8043015498a9113121e472c49e401f803e) (q (ReplayFast.packedGroup 6 0x33dc0a980be800301a467b800f1a96002c631810f000234c407a8d830072054c10d96e71a2900e601c8111107634520a9c04d01c2002c03385150a26467c36a871d0ed60e542328283235632fa088c0351ade31d207ac36d0a664f8c07a4001842a0002087c069021e33da07ad4c70a6a073cade83008197003c6a5806919ee02040428211019603d46ca886f1a620004087c3ad017f360c1b693a5017d03d610880e100ce0ed40008d31045635940d187a329f5000607080670002326c0d980bf8a0a363a000c04b0a2e144c14381ef0dca1cbc36a86f9000202fa065c0850157002c927406980160572007c5170a2636141df80f500d235940558cf7029e23d409f8de304223654698800f1b12068c3d986e503e20b9c6bd400f801e56fa055c00b019602ac1358d88815702ac6c240cb9b0a0efc0078d890157141c6c58d9907e2032a007c0f502a60f6c09f8de3045e3654698800f1a2901a611a806880234bf46c1400f8a22072c39387708017003c698800b02a2004410c82151b2a352c09f8d8480d30efc07a80768023002c034823105c2145c289800f1a6207c43728717015632fc0088d7f1b0a0efc47a807719ee03bc8f38c7480d30b8428b8513001e34c40f8872d0e4200446bf800b02a201a46c485111a2a076c12c810f076a36146ca813f0472352c3f3826118e9043e17085170a26003c69881f10e5a1c842888d1503b6002c05587350ee61ccc65f8037002235fc0a8804b00ce1b7c06a827d1b2a157c1588110815700446bf800b05ea0bc46318380802301a46c483b11af6003c69882e10a2e144c07f87670e6607c40fa821504fe0a3c6a58c9b01ce4632005c00f1a6201a46c482e10a2e144c6b2821703e21cb4395800b002235fa005cd65001e34c410b82e10a2e144c0f8872d0e4207cc65f81dd1a2a01a46c487350ee6068c6ca8701228a019ca0b947f04b200c4a0a83e10172043c63a800b0155077628b851103b907ce0348d891aca003c698821703e6082e6bf84531b16141c0bd8cf6818308dc06041f385c2145c289800f1a6207c4396872b00d23624008c5150a221cfa007d19900d236241798d650a22145417b82f918c600441c08d7f07620df43b38759034636543958719029a019c68a821d001e33dc0f980d50371003e0338193031e362c63a800f01aa07ce4378d8480230bcc6b280691b120b8465f80110e8e1ed40d18d952dce0c3468a41a38a26144433f8225076a1582008ccbf1aca144438087210022082a07fc5150a220df2034c069197e0b8463180ff089610fc28f8d65046630ba07fc0ff19ee01a465f82e10a2e144c2888d7f05b60bcc0f98d31034607c439687010e56571440380f90816360a16dc069197e359411982e1185d08ce10b821d1a62082e8cc8d1483e703fc67b8069197e0b8428b85150a2614441798d7b1a62068c0f8872d0e5e1c0439586f92b8a0df40058065035a53f464d41a3842a04466a583551b3103fe170806718c6145c288820b1b2a07cc6a581a30eb603fc6bf844b087e044428f8d151b3e35940ee874b22f1068e1058d9500d232fc63185110e121ca46608479034635fc22581110a3e34540088d648347040c0d1840b1b06330423285150a2603fc1d594ec841708cc16d8d7f01fe1d7c3b5820a85b70b8463185170a26112c21f851f1aca08940f88d3105ee0be4171423380d232fc63185110e5a1cd438087210e561d7407f8d7f089610fc28f8d65002234540888d95041733040e5c5150a2611942418d83075e0e52088c3c103e651fca0b82330062072c10586e3282903fe28a851106fa201c1d48d8309062b12034c2e118c6145c28a85130a2201a40888cf70326362c07f818f089a34c463a8d7f03e20f94396872b06fd01a60348d6518c6085c07f8d3082230b840338c630a2e14542898511089a35fc07f8d3103e21cb4372872b0e2e0df403281b881ff0bdc17c811080d3318c43d406798c6019c67b81410292051c09d8cbf1b12359466c887b00ce33dc09d8cd9028232fc07f81491b1201a428a85130a220a0ca2b8465089a360ca998d7e80cf019c16e815d83460572033c0671b12051416d406780ce0b7666c813905b705ec65f40678346040c170806900ce04dc63185170a2a144ca1a840b232211946c183950ee21ccc0f88d3105e60bdc6b28111028632fa131c58b083a4adc1fb826282ef07643ab842282eb4bdc8cd8d4282670f3c2e885ad0eee1dfc3cb87a907d24a6409995f6801b012410e8c992a9e4ecc382800d1a3504b60ba8176823b57dc3e380938d160f4c323407f8ba2194a028c4df004900ae015832f08c61644a1180508057059c0968a850a3a1204909807f0b9e00ac50b86af0ff21e5c50280930b522ff2015ca850a3a01fc2e7812d09020cbca12802b05b61abc3fc879705ba2a1424085cf0d5e1fd41ec87f90f2e0cbca12811d281e2c3a08ed4251552047216ecbe91876152ca0742db89be27d2015d213103201fc542802b0cba1e941bb833680ff18744d0402b80561914197852b23e500ae28e868f0cba10bc90982e305ba00ac27e888080570cbca1284130d1e197421782e305b612a4253851d025a00ac05d807f089205ec8a0835b289e153a015c42f0cba1a3c19d8e2f08f60cbca12841305c60b7416d851d0c3a04b42b48a852426) (ReplayFast.packedGroup 6 0x2c86480371ebe00ec78080fb027203cc20f83e10082119424e92fd073e42bc1b393ee808f002c86480371ebe11b4020400ba186002c232804080170f1456280371ebe00ec78080fb02723edc0059520808300ec780803725d23d7a01dc17b008201348648159089a42bc861803b07660eac8698853217100ee02690c902b2011c7db90c301de0f140388211089a42bc01d8041001600dc7af813b009201b43ad806707c200441bc90b906ce5412033c04d2192430c1e29465008d013602380ab1f6d011e0c38fb7219a011c28390c8808f010422690af219a430c72083e51f6e037401b8f5f0276565c7318e9e8083011c7db403d80163eda01bc06b00823edc01e90c9006e1414868403da18601047db804d00ce00f2026c0411f6e00dc86881411e02112403e403d811e120c85c804d08ca00f40208fb7006e434428190cd0892111478090af195204343b6876b27b61b52047c483217201047db803721a20eac857844500fb140c866400b81ba002c720403d807a01ae0208fb7006e434428290c30072432201ec0411f6e00dc868803d0a0a432201ec03d006e43446ce84832172103c86181c71d3d00f609580411f6e00dc8688505219200f40d68e9e80cf367407080dd01b2415c7208e9f00ce52941f583fb0529011e86885030a0a433422490c88083430c02090c9006e43440238193006e03cc660804101be033486490d1008f1404866404182ba05f40208181219901067208cc1006e12f4020843728a2430a020c4bd198204ac24190b9006e434408f8e9f2186103c9cf83c507c227f4b41957c807b00dc868840f2a7642e201bc041210a00f40a78cc102ba53fc0bd848b05c2432478090b9006e01341d6817d1c82047c74f80d7218603cc4a58211044a01c41e390d28083010474f803d19820574a7f817b02fa122c17990c91e0242e48148145075a390406b8bbd06a60c44023802f0a5e09640f24041823e00f601e972b06bd00f67db809108ca11fc24590b900fa00f4035808f1c8243241d6804d1f6e05246ce90c30a0e4334020826301463a7c1f083f12a8e42bc37687630021010686195970081028e8428f01006e43244a190d32cba08949b4406b807a01f478080371f6e0244093806a807b00f4047c47f21923edc283818b219900f60d78e412186054403e8f01006e11fc864848b21720eb47db814901224b94acb90a705e63a7c814808f29fa0a2437c9057007a04fc869407d88fe43247db80911b3a029403e81af0af6115405140ab8336028a052c03b215e114c051c5072199024606e80d91c82550474f407d829a01ae842847f2192122c85c83ad009a3edc0a483972186415c09f9239044a434a034c0e1072d010674f8fb7210a023c051802f028e03840dc94730e320a1c8a29029014a0964a26804080cf024407180cf2776019c35b841c80cf038cb49400b81c2036482b8e9f14f2036474f809101c2415c86180d51b3a0fac1fd800a808f012c1a9802f0082293c853401186d20eac1bc400f8bda1fea005c295019d00060008cd900d632fc07d800b1b12004403e870d00023364035883d197d002e0358d85008e003c64d80ab001635fc16f8a3c808f003cb878c9a801f145428b800119b201ac65f80fb001e01240558c75011e1b4c38686f70da202fc6c18d8500ce011c3e694c126320e34170827f100a07a469894091a2a01a410e8d4b06923592023c00119b201ac65f80fb001e01240558c75011e035c02340bf815631d40008cd900d632fc07d800f001635fc02485170a2a0db4a8d8465017e326c04791c6817f002c6bf836d1b0a54146c784451b16140cb878cf68157002c6bf8c971b0901ae0058d7f089a3624005820a801f002c6bf8037006a32fc63a818f19ee11346c48453001d011e28b851525a100460058d7f00023364232846d0021002e0238d890a221454005873e808f011c65f8d85078a000466c806b1aca057c67e406b808e32fc005800119b21454288837d100e52fc97483b31b060b8417584651b2a45cc69840478016145428880471b2a0ecc1be404780161454288837d00d60eac6c28d83008e326c074815b1b31011e0ac813f1a960f240008cd9008e06a462d8d65018634c2023c5170a2603bc63a80471a620a1c29681ee808f03bc63a800119b2019c29a952f021600c423294c71ad60b8413f817f0245002e0058cf7015632fc023800b19ee1cac38c800112f63362055c75b0e12000466c8067276d01a611082231aca54c46ca404781ba060c63a400f8a0e362a005c75b0e12000466c817b2a9e32fa000c00b02ba003c00081af1b1d00060008cf70a0a36146c48039878a329a000c00f19ee00046bf800b0a2a144c2888465025200e46c785051b12515c6c183ab2a6500e60d7800f99ee002c9a18cbf000235fc289800f1b120ec428280ff1b1e1d7c3ad876b0e12571407c920b18fe119415c8d82801f002c9a18cbf000235fc0338511232a4ccc24180f903fe360a000cd85001600040ae8cf6800300046c483bf194e00046c4847f1b1e140c2228d8a80030efc0078d4b0016019c0348cf7019600e40009343197e02ac0a88d65017e0884070804d075a011c8cf84650e0a04d407c95c4808f145428983ad008d00e601b8035197e31d40a680ef00e100060008d95076a003c6a5822300d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8420790d881e75b140798bfa8327143c1c6950882e305c40f14191867e56ec8aa87a0831f10ac33285130c661e420bac12b07aa05d209cc13914a105fe1bb90530f4e17d20aed6c728320804482415b8c360ef429a822d0add054e0c8819708b9053608b80a4828b15a4339853c827f19f428d405380a62a0a09dc0b92b35013e2d5804e82470e1401940df8246037a093c1852799047e1c283fe81eb0fb47e6407f82823184a60402b80560ce4b6e80f500fe0e2408f8b0106061fe43cb942515ee193c57f411f86765b7403f80f50712049c32e942508c613542d3811f132a1a2425f83d1134226744b385cf063609049cc411f823e2c4425f813b0cfa04ac12f8b210936131a09dcb1107a22cac63492f0823f137c0dd8587023e2c3a07ad6dd00fe0e2409d8b37166603d458d413b82d20e2403f866113422674a1284c90b9e26542a884d919961aba093c14502d2516419c802b071201fc330865d08c6135491e85a70276049c102842f05020c0c3fc87f70f561e2cb72813f1741049e0dd811f15de1614580411f897e137c356811f2b920ddc24d812682771984356868904f204ec44a85930a2219642a8940f0f961da43c587d0828b00ac03f8433071104fe2c28aec802f18b4317801680ff5c845a39721067629140a28389027e2a14b908b070d1a090403f8b26828b1ec4b908b5480ff16b41e7807e827f0ce4a129721162d04ee5b28bec827316145244135a4021252094c4c1279d004e00980a8824f4bdc190412394d63a1c1428e8e823f0f4425f83e7063504463f587f72615043e9af8c488203081c8d091d0814716fc1e083c90801024622480a302ce002c16682c905860b2c0ac891b047a022c1d483c10792028c080834f06aa1b2c08692890122043c0c1827a821f05a4b4d810f02220fcc27b8b4f217d044644f8d6d10ca30cc0888fcb028e1f72088c1af212d043ebab90bd17e231446004101814605a408682cb02b208f4005810109ee2262080c159021e022a051c15901160434051810109fe043eb3181851892029a080c2cb02b208f4051844900162262051c2cb02b208f416682c301160434365860709fe17fc1aa834f2ba6110422784492d360f0424d82c900161a4c087810117fe044405182530e8a2e2c0c183c104f617dc4c18b6c8223018c17d940b0ddd040608792c5258e040473583cd0b46077c1299289014610ec0888b8d130a5d5c10185d91432282414e86da822317dc58589d713a6273443f89d0821f437c87085031f71043625484a70115017e02f8fb881ff1b3c01b40fb8fde136c4e140f98b721d0a07ac09d23ae1fc2078c5db071e13a2077c009170d038e19a80a681bf40bc82e82871d49037632d899c81b70cb405340a38146287430980d712fe32b44d440d795462b8a06ac68d1419032e2698602814b02e405240c3875a0fe2060c5e3081902fe2d585fa81570b64016810318e1029e1ae800b06bd012e0258aae814b134c0ea4091abf201960b484f6801b1a5c03e400b86a6002c006842d074e06ec07881c100e201940bd8181056500ae0b9802a801b06ec006899080fb0f8c572406384a6557c6d1400b8376053c1ac834d00fa00341a9800b05760b1416480b101e2053c0ae8cc125e605f4031818102f602440c0817b0062091c0e48269280a1af425383c31e3242546b88c2e812308241cd84a72332116c00e80c10a75018e0c0817b00c60bf432882b2811f269c4c9834112f9002e1ac834d00160244389807d829e0d34078835304a606ec0ae955f2a320b5466092f305fa08a46f196672d7e0822026c42f094e0e6c669400d82f60032024c4b90a9900360dd807d05c20d341a9835900920134129815d0016422438d8f670a9a1d1414b808f1d4e40040be8e452bae035c006404d871201340e082bf00920d4c1ac80a500d608f487240a5838201241ac813f21c90136026809186b24b4a026c04906a60d64844834d06b200dc4c9807d028625f402482e106b2024402694090e8a400401681c5043a4c847b3895b0e0a1c1c392874d2b860c3c12c85852ead0136170815d00990246170900d22ce40cc0f5899e80930b840ae835906a60d340248091014a313c7a840a385c2028a052c2e10e8a459c129900d014707443094091869a0d6401b804905760d341a9835901221ab4051896704a656b40be8ff304ca38da048c359069a0aec4d383252e421c4a024c34d06b20ba404882bb0092029405382532b5a05f44b38f3504ca384a053c3590122012415d92d30e250296170815c8147264c19f89a681230b9c17482e1069a0d6404882530e8a05747a0409193260cf44be407d85c2057403e408fa8120aeca26407d86b23c141ac8ed306a60d642aa406d9aba01b477482eb1d9101b617482e71d8901360268f6680d74224875867f21e9019e31e870280cb18ec32486510c8610bc2be82fe80c718d42f9404d85d640ca024c34d06b200da023c0b904e624d4b1b83bf0161010605c83ba807b1304302403b8cc20d0460e9654806f011c01e800b808e035400580370082317401d95951d3d00ee00590c9006e3d7c020846d21721194023806500c600ec780813901b6430c82b83b91b4a569c05394550bda14949db90d32cba158a023d0c3006e3d7c01d8f0101f604e402395211f6d011e02390b90772) (ReplayFast.packedGroup 6 0x3f546708f1a86332b4ca23951514b23102172c67708690b560b98bfe85a73c7c64194be857719ec29d42b386522ada153c7972bee265a152c32d04a50a5e3f88996852b132cb40427780f200f2138c0b900f509562f196630089091e2f58044848b067c464423f9fa23ddc41a8dad2a463c62114c2fd0b0a01f2104c1192c3907d632c8549080907a618380a683ab485c0c7c3d309ba12c20afd42b2581057626f84e304f9054e2f682ea829f036caa54045808a1b2c01ec0450d2200f49ec814f065a05cc12984f9085e05bc0b5803308420a9496c815d0c7a2684002815f2c220d920a7c9a1007a0e2410b865702521fb43cb814f132e22f42a2945f071632d4243414fa85e0e244cc89970293155c4ce4129a5825c7cb58832709820cfc4cd8245132900f601e942f042e0e244d0899f132e181408fc4c11335042e3168132807b00f406d86c502e613e201ec389023e195c3438271021600f44da89e113f2282c4f689c505a6063a01ec12913d627a401e89da825304a44d689df13ba130413b4129893e16ac32b888525da27da08fc11f0711011680686c30d7e197c33a80db09f201141c4810b023f091c15d82b30aae07a2085c0e513d627b44ed89af0bae18142a58381098a013c4c38b0b08860cfa072c997093e195c0728a0b269a2802072d2ed10fe280a022c6bf0cea01141af82a7201a042c99994f92a6a12641b1820d01a2012404889b3135a26bc1c78f6f297e3c42022c6c30d7e18d433a80db09f20114b3d84cb067e10c40c28036808b1afc06d86430c6a054c0e18037008a0cfa04ac2d30652025205dc0bb06c501e6b3b807881870754061911a80f30b5498d8667065a059c3df913b04a605ac08380e506aa2964609886700f2553411492f90411041e0b380d281cb1d9412a816b065a094c01985a30f7e44ec0b381730d22047c0c0835b062603942bd81072a9a11441ba40e584a60b5406d8c710632111c072411f8cce05ac19682530f7e44ec3b282d502ce05cc17080db023e219c638835702520b9427c841d08ca3f2c7b88553185104a627c8255120a074a08fc6670eca09540b5832d04a600cc2d187bf22760b540b38173263653fc08f831106260d5c9ca972b27ce041caa695b306ea452c0e9805905ca107411d91171f9640e42a9938b101605240619238823f0cb43df913b29fe1d9412a816b04a600cc2d1816702e6036c03c835b029e05f40e181072a9a0dd4532853b2cda4f1c08f82e507121f8488b40e581b60b541298c7104aa00cc3df913b01ca057c27c40db83ea19dc14b8a2f01b60dfc33986750c8a18d4094849f171e0cb40b992d923e6094c5c18aa104aa05ac11f8384825319dc517816706fe19dc0b98295136e26c42dc865709b604a214bc6452635036e33a8677052e35d406d42ed96a22e0420a8b72852f19d402e81f50cee1b2c0b389b483eb19d40b3817309f2191419691f304aa168c33b82530ce64b64107867502ce482c98d86430c6a511c8dd82ed030207d41ad8c1314b212ac2698c451dd6017a0fac645065a18d432186750cee0dfc0fa931b25b2059c90582530ce6083c8f985a304aa511c8dd82ed031612f46ba835509a6518c14b42ed865a094c0b5803305da35d41ab8b97182e007cb62842685db05ac196825305da05ec98e834285db0d6c5c58a59188a544c00f4297852e0fd44ba896d12ee1ffc4b94297893e0e22130cc1314b212aca2988c883eb07d435c837f0cee19cc33a8645065a4b64b5580a726620e2424f8d7521d63de4176904083eb511c339864502ce0cb498d92d9048e0e2413081f508ce0a5a1c2c01f16d508fe2dd823e870316ac3a7437f8cea059c4cc40038b22163c2c693c3000657921bec65b15fd0de69428afe86df1fd41b4c3d90dae125a1b3c4df09821d821afcac5001628a20afc39d19a503fe1e4815f00e100ae01580fe80fb00ac03e435d80561f3a1acc02b0d490d4e0158c92869b00ac64a433f80561c4a06bc02b01ad0cee01583fc867300ac37e433780562fba197c02b0f6d0c96015836e863700ac29b430f805634fa172c02b05c90c36015854285ff00ac51a42fd80565d5a17cc02b23650bde01595b085eb00ac56d42f380564a7a178c02b25250bae01586ce85d300ac5c842df80562d8a16ec02b17090b6e0158b7c85b300ac56542bf80562a5215dc02b13e10ae60158bb0856700ac4f2429d80562c9214bc02b13190a5601589b8851f00ac53e428980563092143c02b17b90a160158bba850700ac582428180562f1a13ec02b185909e60158b5284cb00ac5ba426380562722130c02b141d097e0158c1e848f00ac509423780562b02119c02b186908be0158b94845b00ac6114221805629fa10ec02b17b5086e0158af2843300ac5ad42178056269210ac02b165d082e0158b3a840f00ac521420580562d32101c02b162908060158a2a83ff00ac53441f5805625e20f9c02b14ad07c60158a7a83df00ac2e441eb805630fa0f4c02b140d078e0158b4483bf00ac5e741dd805625120edc02b0e262f420eac3b518cd07465da84b717a1073e1c896a306b5072e2ff86070a31071e26096b10fda1e5c3bf85ab09ba46943f9862d10b5071631081a883831514b3a92908353127c33287850fbe34cc23841a3845e4ed20cdd0eb21e614147e14197a1c2)) (q (ReplayFast.packedGroup 6 0x15e36596632a6a029a006c2c905960b3400580fd09a600343659279288e042405386350c8601cc03b845f2b5e25bc20f823e801b03f426582c900ae022c08c800d04a656b40b38bff09f60b0c00580d304a6022c03383550c2218340b080f524160b8406740678586002c16582cd014e066c03b831d0e8a0b4c7c0400d80ae03f426582c905860b34005806709f6021ca248611063a00340cd408780160b240ed406780ae022c07e84cb09a6002c04382cd083e019a006c0d7006e07b4006408786260822033c4f705920b0c005801597a2017c1c482fd0452005403e4057810e015c68e80fd00ce184400582c9031618341aa928909960b840558dad09ee002c0c38b4f019f018478a8ce11bf630ba055c0ab059a0b0c06740ab810e015c0b2936480af019c306861106aa0b2494483a901fa132c161800b021e02ac5ff80d301ea015c2048113030e3c52089c1130e02371438c81b91bf5049620481871cd606c43a48efd1b5a355408987050e02467c38c91ab1bf5046e1c482fd06b233242ea85dd05ea1aac3ba40ab85860d7a033c11b024a029c624808701fa10a426584bd05920b0c16582cd0016183c304860107720efc22f8067187a2d3c27b86370caa14ec28c80ab026e04bc6a88167006e0e2417e8359156219849a28204826f02acb2783052cda05e2092c18701f904866f98db71a4e364c60c8c868237002c552810f824203f600580fd0232022c19081098d96178c08780a681fb4f34aa5832081f30b2c16683552a6a03fc1a482a323b1028e26980a281cf0c5c11440bb814e00941b1406b8b2a32cc3ed405d982e514a024c5ed1a71010e0d680d2806b220c067402792261a6a012c389065a009416182c9006a0c94024805d004a0b0c164802709b20d1c15583270086081c12082bf0cc2076407b8341069a1fdc31882d105221dec8e781e7042a0bec24f811a808701ac05d8913008502ee32b86611446244c401406b8cae19842dc8803195a2a1a02ec32d00920094013832709b20b241618a830bba01ac344805d09e202ec14381f305720a04072c81307a61fe4b8281de817702ec2dc8a51131e293205dd557178a47d45d7406b92d6271c1ee826280bb0a0c1618a830bba136415486af0fea1b5c164837d0f8101261968327006a009416482c30092340c3e08b070fca458454b8a9100ba1fac3c5877b0712269c57a8b31245e07041c5938f02d22cf202ec035004a0b2416180491a06009c1938b07152e1f043f682431226269c2788b272e522cf2024c035043100e633e8c4c804b00d40128219004a01741c483270cae5c7c3f68797006a012415595f7164d0096013803909b20d1c193802516a202ec072806b045a059c8e783351026087416881f12c921fd2072c32d16a2195c01380bb09e2198426c8327066a039c072898f175903962c286570cc203945a480e70982263c01d8b7307aa2af2073cc0f14da16e440140e5a48617543fa943906d2344205dc33504f20cb4193802709b22d4405d8b490cae19843e087eb0fca1e2c8a188130d5e30145d685dd245e16144f18abc81772d4432b86610175009601384d905560c9c19a80e707121984072802481cf173c2d59557071103962d7820681771754489943880d708bc1938335065a07c40c8821c80bb00d45aa40498b5616bc19a822080730e2410b803505560c9c32b8039142a16acb8f82a70fd900e6193802709b2195c33080fd134100d61a782ab064e403401a8389042e09544d085f1133d00d61a78ad3006a009c279966300160d1c24c833509b20c9c01c8a2f04362bac57384c10b721d0c65d8a9a80730d3c01a900d00160d1c24c966322ce009c0d78048806b0d3c569806b00720cd48068347001600d48b282c101760ea402e80e5077e039a02ec53900ba51045a88fd11b024254184830b111e48e205dc34f201a2b4c19a803900d600d41a3800b28a602ec0728ca702b21bca072c18d119100d6170834f0a720d1c0058a591826459c13081570956514c1d2819d033e030c84a90e5056a393c1738fd1006a2b7c112904680d70d3c01c8539004e13cc5698335201a0d1c00582ab064e01ac1d09357024a304c0ab84ab28a60e940618261212a06740cf8fd11e321f5c12e821105ca35c2035ca2f071203e403582db04ca0ba456a82dc80d716bc32b864d0be21fb4b1d8b708073009c279834f15a60cd480686ad068e002c0d9826f074200e413f91650bd6032402480e5145e514c05d91b5071204dc035805d01f308bc5bc85b905d903961378327009228bc072805d16e608bc5bc80f917010396a6880e501cf190c31a9753187901ae7d5806b068a1b9c38b9193048a1bea072c69107060e1c0f783de80730d3c1a3800b004e06cc569833504de039c80694a514b2304ca6c82cf04b6514c08482110956102406183890df60dd47d54027869e002c19380390a82511c961951501ca0cd4afc831914b2039c01340e58d82197c806854105560e2410b80e513da17c44f54039869e0d1c0058365007206140c68b8729ee27cc0d54039801600e41c282c32bf10e161c2800b007206d41a7818d10e622621c2c00b069e0dfa01cc365069e002c01c837f831a2e1a01cc039031a22621bac03515bd08f65c3823d11310d960c6800b069e2e1c086967111310d7e00595f88687) (ReplayFast.packedGroup 6 0x94c04082ad04fe036c03c81c301a200fc36293d902e6083c0be818110ea0cec11d4087a63605ec0c08005244100e60b38039065a0d6c03c92e480730a9413f8107007101160b3803f80ee1aec13b403981b60e24043803f0072059c03b86bb008900e606d803f0036020415680df036a265c10b84e109ba16ac01c874f0c0a26c44d784bd2d0100e69ec89eb12e60cac01c408780f20cb4080822b06b5020603c80770102059c00d80830d7600f2041c3890cae16ac0b993d9132e071c4d8837113ed02060b3821680ef05cc06d86c100ee059c27c407781b61afc2cc8765201a5914569801b042e0e244cb8657038e27dc1c089b0802f189c00b4047866a011a028c5ad00a101ce32b835c80cb1b2ca0f40638cb20a4a030c63d0165016e1299443073a05ac127401b80e62684040808302ce09e45a886572b6a01dcb1880610036298c5b98bad24a62af200dc27916a2195cb1880650036289c54f8ad7012a2a0a00dc07700ca09e402d80630d3a1fb43f291611522006c529406380c609e2030c1bb04f2018c030405b80ca09e402d8a2e810726840408073066a019a040cb5116aa019404087e5228631a44ab408180ca09e44628b4080830cd4020407d81f61a6a03bc91304f101ce5a88b2b04f2195c0328b21110a16c45a0406d89825b6a033c1bb00b1019659b81691341018e5808329147d0186b1884f515a604acb16964f0b3a0204021834b0209016627a803880af1ae417540438cea1b142f580570086034c5e884651f5a42fc74b850310c2103c85e90b1030e120c77e88391ead010e02b86750d8a17ac5e88fad217e140c85e81871dfa5a7402c80432c9a3d5c0418cfc80b33a5c936840f2161015e4cb93d90a8219d436285eb00ae0d54afc80430256459c84f8e9714222a64813405797a24f640e7904f21823eb485f80e10446140c85e8187088a3bf476790a902820ecc02b88fd04b9015e11180e10712152c47b9238807319d436285990b124f6401c80570b36466c0c58c3880af015c25484a706b609d411880b500e100e633a86c5039a007401c8029058a078201cc6750d8a0734162854106aa00742f5859727b21a4401c8059085e124c081806104a60782030d2d502f1016633a86c5039a015e25484a7016100e60e6801d058e0b14b4e80b100725a742e5842f094e33748b8919b114e0e64201812d015a19545cb8169097a075c02f806100b22d4417b80bf0d361fb40318b410f56144402b852280c72b2455e8ab3159e1374ae54059928e075c02c82e700c60cf4320903c80c71dd42a3903c80b32bb44f386f080af15246218c1b10fa1dd2025c11f2d6100563308388801b009416182cd2c9a002c16682cb001a043402c801506aa015c025848b1192061c0c5823e80af183c304860107725c5c03984d314ba566a025caa5170e183c30486010772134cb8b4015801a0434164800b289200540b48173067e074200ac00b28920164006846b021a0b2416182cb059a0054244848b09fa01dc0258bb500ae046404596bf173e189403e405788b613b41db404b814e18340059449001a11ac08682c905860b2c16684bd030e134c276808b07525afc944862500c50056053860d0bfe002c31f944900b20034235810d05920b0c1658b970d2601840c3818b09a6072c6d680a1060232943a4841300ae328433481030096059c6a780148097002c046805f08d60b241618819013e094c025890528ba40ea02cc2cb001a10bc086800b08d60164a24806700ee0192033c4912b42123a032c00b001a11ac02c94490c221804304860f021a0b2416582cd00ca0cfc01b4065885e13c466e87af0c6a3124b8b807326fd0166005800d021a10bc16482c305960164032806706aa18340438119030e022c6378bb52d7e0f2c17e845707060ce403681af041a01f65c5807c810f016403bc17302ce13f2036c7af02e204fa033c1871191019602c800d021a10bc16482c30016019466e84fd096e23246378bb50bfe183429d84bb252205cc19c406580b20034086800b0cfa19e424693cd096e062c27e959b096e059c166818b097a002c16582c3059208fc1aa860d03ca030c031c12507120d641148b9d02350166006810d085e0b2416182cb0016124424786350cfa19e4ad0820d014e016430680c300c64cac26582b52656062c6d681e5002a059c40c8f1500c236a46e24063801600340868187172d015e97b81872529003616482c305960b34005800d0936015c031806700da019467d8ca707520f04944816729fe09ac0b4951705c202447708b4f01ea29c404388d30e2a028caa98355068601dc4d5809705fa0d6417f84c101e20812043d4ff19f6545c5a78a7101ea329c1e08ee104d60b841d484bd087a111c0c581210a3e0e240438097a1063bfc867821f0286538a043c2fd06b201fe2c182fe80ef065c17f90a480df08641a6828280cb018c16182cd08fa0192036c00b06925122033c2cb059a03fc30680a680cb0034165805700c6002c03281b480c70b2c006805705920b0c005806705c2018ca7b91a9012213fc19f89f31f663bfc7ad837b00fd018e16580f929ee018a033c2cb001a015c16182cd001654d4999944900ce094c0b982d501a21d1427d809101ea025c4c8806f198e01b2033c00b059654d4a24805705920b0c19f8c55213d))) (q (q (ReplayFast.packedGroup 6 0x6c40d6804307124f6404c800501e6015ca9e958101d2012468993392c0211a40b08c49006d010e9ec800501e6015c33a8439008500de1ad80f1072500160028057006d019e60687f11875015e097806700ae1ab400e802101a9019e02b8067017a0e2403e80210ba216ac00e82f3007205bc26284b302be1fb43f28551242e042c615407d804200e458c829b1635019e02b832700ce012a02bc057003a1ab403e80d502e6591c1ac4173809601f402b84f52b6a2b4c14e8389040a0f4c26e854b0cc61c8c1c580050b3501f602b801d009658c40b482ff017a0d640e386ab0219015e00e81710712127c1c4801d02e2012c0b483590856136c03e829d07a61df4102900d27b2015c2f3837306ba05240d4407d8b56195c260807c82e3085451b832915f505be00e8039266e014a0b6c05b0edd04fe24f86650cae301c342413782ea18f48e7410d82ce2a0a085c4ad09ba042a06ac21900a704bc1058053042a00e414d838880a7043414a816d007216b40b780d500a60b6411b83d1009604dc1c4813f0401035601c85130b5a0a741c4874f079e152c16f80d50f8e2d7a0b7c04b2b6a08120b6d631009504fe09f895e821b012c217867715a613d40958005092500e6101816d009606ec01c80d1001a0174051867306c65b14624841f00b3043411c803c8073012c0b48b0d00722c2c05e82d7161100e60b6804b017a00e457b81bb09ea05a4ada8ad3003601641c48a33000a22442cd87ed071649341138beb196a2f8a0b6cb17009605a41018b0d161213042c1838882d716c457640df81be00340dd9643053202d407f416185b6023c5bb415ba28632bc9018a82808b00340224159817a1a720abc49f0429047621583d30bce19cc2d78241023a05240e2414f87a6136c21585af055e0ac40a487850f3e4e3c0c98472829317443bf8797260d05162e895f70bea15dc2a2970b0821016619a80588287134c05c81bb0e3e04640234141a50204fe69d87c6826f0cd40334097817a1a7a04ac097012a01c205fc0bf009504be0b4804a824b00ac0064123817a1a6a079c1bb009503769e6845b1a860db499740c182ce012a010c02101ba2ccc1c4802126722a340f18073038e2c72010c38900e6134c2a885a9066a03cc01081d70a461eac3ef933902a6048c54b80c10de1048e0f4819480430e2403984d301e60e242a885a903ae148c3b487cb23321bc401085f50b96174c15581232c7e582454740f38aa202e41399637055605fa060c5df164d023e2e6854b009d012e047804b01822662025c0650146012c1c48217132e181425e84c12d02266a025c04b0182267cb4c8998818301944cb80a302920e22025c997042e019405183890cae012c3f29217133613040c740658712023c01c8065067e085c32b89911326259c32687e522c22a44123897c80cb023c19a8125001a019406080f3025e5a4a092c389011e085c05e81250fda1e5c14b899c824b085c01c8124825f171c05c8b92811f023c4d3412d871632d206ec16d014b4c7cae683bf066a0294242800c811f023c06e81731335037604780dd12fa177410b86ad0982137c0968a2d2ac248644b3412d842e13044a887f50dae23144ce408f81ba25f410b8993011e266c26084df02ed023e10b812d01ba1ab4047832512fa0c9c09784c5132a092c21280d2825f085c1c48ac30fea1b5c98a899c81bb04b410b812f13260cfc1949339132a0374054899681bb037410b412f825a0c9c10b955f132205cc336899b0982137c05e9344825b0e2410b84a50cc2085c32b8803132d04a6652944d021d006600c9318803b17b400e40678bda019a02cc5ed00b1010e2f6804280af17b402b401b88d6006a006c00d003504962f681288007000c00d40f381e6006a091c5ed028904860ad801a805717b4015406580ca006a060c0c10035047e0fd801a823717b4b8c4113837a006a087d22b003504362b7801a82130af400d4107a88e006a082c9690035040e4e7801a8203440400d40ff8f86006a07ec31f003503ee2f6833681f32cfc00d40f59452006a078c5ed04dd03b68ff801a81bf5afc00d40dbac6a006a069d22d00350346aa5801a819f48a400d40c3add2006a05fd20d003502ceafd801a816312bc00d40adada6006a055d67b0035028eb31801a814317b4a34409fa4ea006a04bc567003502562b2801a8123182c00d408d8bfa006a045c5f90035021e2f1801a8107178400d40818b82006a03cc5bf003501de20d801a80bb1b2c00d405b8832006a022c617003500fe30a801a807b186c00d4039829e007200fc4c112a100760b9801b003a059c01c8079003e0cb427c898b00b60afc54389890c0a1304545401f865a094c0b780db0d8a05cc360859902d647cc31e801f27b2262c10b803d150d007e1978005003d00f6302898880730cb4aaf8167048d007601f803900ee0d3c0b782530016006c002801d0342116c91080ed02d64c6c0918e6a803b00e403b834f0316059c03c80452636068c00e803c808b00e403b834f09a6059c03c80450c7a47cc2cc803c808b09fc01c8c1300ee0d3c0b3803f04a601d400d800500f20aac06d869505c6117c191830f0d76020c10b403f808a045c00d8077000a00e41a782530016036c362859702de061c019807500ba2e5a01cc167003601dc01c808706a2) (ReplayFast.packedGroup 6 0x5a403384c11976469413386290d0a01ce25084a31ba501a6039805709ba012c0b48066809305a402482b300d101ce27284df009601ae0b48b1a80bb00341b040038096002400681bb06c20c9c055805d00b204bc1788051000601c2019c67d0256350a001c009000606ec03580ab001a0d8c4f7812f02525744039858f110e153c06480c700ea0c7407a803302422a94057806c8067032460b8163006501ce004809f2d4e02c2001c009001a06ec0358361064e02ac02e8059025e0bc402880710006044a038c05900e20a7415f81e3040e0f4c2da814a80e3016434482b9050e043407281f280d70144037405d825e082a028c009037600341968360809b2f1453785791705011e6748a9d191e176c5e28a6f2d3e2e0a020c5db0baa303201bc009019d00c608c815480531314014402d8b662ea2015c4bf007100961ea825e802f030406b400980120e22007c621002d002608e804b03760094071833506c20aac11a82c7001e0c4c18e80090072134c0a180b9070e08f49da919904f603146464009809604740129347005a198406085cf001201444b887c7228605a4658828106820b62007c04b0376047419a8361058e038c11a93470182002406b8c49062a0cc4872813b001d009608e80c10062009401b802e804b03040158039005a198402582ab004a0494028816906b100c60158039005a0024025940f0f8e450c1818169041500ae08e80c1005a012c0dd84d302d201cc018802b004a00bc01b804124624e42020c11d005a002402581bb09b203bc0ae4037805a00242a2831b0aa2077c186858527862bb2018c11d018200b4004832706b2029c26f8307272215440f1402d80120162010c7ad0ee900261c48657009606ec08e800901760c1c0168361055600dc40a8021093600c201bc5cf0b5657c43ef4031805a0e2400485cf0b56012c0dd80db097a47ac684402d809606ec1c4811d001202ec18385cf0cae16ac19388912aae1fac26c878b102a126c1bf4021809606ec08e80a7005600241c486570cc20d9c0608195102a587c24d8021006e0c44189812b2cc20d641638071009a2cd2010c3890aa2002432b866106ce030402581690b25002608e8021066a0094017802d00620e24010832711221fac3c58657023a00943a983072c3e14c40258087085e05a400483d5015e01f4096805c80630e2401083271122047419a80250ea61f9406085ab00965b146248053009e09040b4806700ae344c6ef8092805b013c156806a804303040158021014500a600580388043012c1c48657004200e426292bf0fca05a403381d500ad002e25e800b010a022402080b9022e03cc38f400b805200b405c8335097a01ec0f0800b008e04540d04029849202e419a84bd04e2003400581a1014a046408e80470082038c8cc803103c209ec18a802904d209b406d403180620782000c00110850496000812480570004015411d8002054a037c00100dd039e00080e6823700044f9410b80021baa083c001026903ee0008d0281e3000455340eb80022afa06bc00101ad036e000832081b300040d340d5800226aa068c001122d02fe0008a66815f00043d740a380020bf2050c00111410266000889c811f000457a408780022cc203ec001184101b600084f680d7000454b406980022f22033c001167901760008c4680b3000410c405780022c9a029c001160d013e0008a4480930004539404380022d1a01bc00101f500765ae881316c1006e01c8019829a04ea002c4c517aa4cda000c001014602fc00d8107000a13e2008c4c5098500160008087001a017406881bb0ce60d8cb628c49000a107ca8080da800b000402e800d00b1000600c8011009600141c484f500ae00042d581590fda1e5c58c87f1011e30c2000c0190022012c00284f509e6000419a801d053a09f418d823303fe0a141e985af02810066008804b000a13cc1c484d900ae006414e831b00d6081200cc5ab017a05643f687eb0fde1e5c3c586d9245e152c03680668023012c00284f30712004424f866509b2000419a805706e601cc00c8159027e1fb43f587ef0efe1e5c3bd878b0db20e8c91785450ab6517c1c5938f08ea24844928c0b027a0514034850e8033012c00284f30712127c33286730bce13640008335003a0a742ab8a3b03d6077c0ee814f0239004633985e700960014279838909ea1364000833500ae08541b981590fda1e5c58c87f102920f4c6154005800235f4002833501e6015c9ec818d030a0e24008845b269630dc1bb80eb0e760c34057804e802306340934005804a000602184d9006e00140798057003a012c27984f505e60e24024953d09a6004400c80530a0e428474c800101b225ec0d78f5880a7014c74d40198712001402b80f302ae3eba008c2f30b56056405e87eb0f1600447d7859f093e2ca2008c0111d32141c74d401181b2014c28384c1214200040dc81470a622ca2000d53d07c2000438b87190dea451439580191c76028408d90ab002242ca029c0d92a7a0f8400090c52146128c0dc87170e321bd48a2872b003238f4050811b215a004485a40498086012c2798389003a0bcc27a84d9000a015c00080f3176a12f4269803900a605bc14687ed0fca04cc90b8aa91805010e00280f300ae2e245e884d32a7900de00280f300ae012c0d88bd10096)) (q (ReplayFast.packedGroup 6 0xe2432b800515f650f457e400b82d20042003c04b00120034060800b066a06ec1ad8005001e02046718d751892036c00b8039000e042400e4017801203040058335037600341ad80051aea036c1838019097a00dc00b803b002e02f406c80050fd61e2c29880d48033002400680c100160cd40dd835b000a003c00c8ce31aea312402f801b003b0024001808d0182002c19a800d006a107c04d83ee80374ce420f401980120034060800b066a0d6c0028d7501b5002e002801900b203ec068800b003605a408d401b800a042c15980be8017002c00c80d100b203ec193800500960124260809717ce021a00cc12f00de02f400c804d112a04e41598afc8033005402a401181a2023c02c80fb000a019c260802708b2021a005c009001a002c079835a801700146ba800b000a000c1ab800f01d20014001835701b63124066400f809631040a881b48017000c1ab800501b612f45e8838900de039c05e8af900a632e45184005825e001402540078012003405c8b93020900160028007001e0304008803701ae0064005802a803301641998795018256e41a9401180120cd4006964306260c4400980ff001204ac19a81bb001a02d414c84a70316060c06e400f8012016426f8003001a0064060867d02560074007803909a6006c0388011003e0d2c01881f9026204dc07e80ca803f0024006964306260c4400f80fd016e06fa00dc00909a601e400e8059001a0c9c1c4964306ba0c1c1898311003e2fcc07e80b70a8a4f2c022400f80b2137c25f800f0035007602c85db0baa009417c401b897e006c02c87f90426255c144401b8182006c2d2893b04820a0a00dc3d1097e0164664828e8033059c037400784160016003800500ad001e00380190982009c26084dd07a64ca200cc0090376003419a80bd00360f4c26e84c126524b02009c009001a134c07e81b6800f019c002c005007216dc2628007018202f4011801d003213948f88c8f00262f1200cc67d000a00e42db84c502461f948a187eb0f161fb49268007003210bc01083d5163e490c26c84df020e018c6054021818216dc01180bd005a137c5eb94390bba2a1a00ec005007216dc26281230fca485c0608007004633a45548046800b0024269800700320304001800d12260014193834b02b202f401887e5228600bc0198103011a03f400e8a21023e008200ec009228601e4060815b003a19f409581f707ae10b40b282570ad900760608ce901b20074b37881301d500ce0c48004805f0014001800712260c9c0ac87e50696030401780090006024404585450062134c03c81bb001a05b420393df07fe0a841bb815b127e2bb433e8061239d00be0048003011600140038913064e05643f29143069600c405e84d3018200340cc80b70186025462d8751004333a4240924310060082002c009000e244c0dd800d06b6001405b801f017a030467480230d3a1f948a1802f153a204c026402f817a1a743f2921703f9008e1ac91f505fd007e00484d300f206ec001800d05320c4c253838700b600cc07c881f008900160048007037600341ad943f09a601e4acd816d022e046400280fd062a040c14593df08765402002c00909a606ecacd8117000e003400c835b287e05940608311047208ac67480b3000a0a7c08781b10b4209343bc801f03a6113c23b40058902030467480d9157600143fa8a4b06b21b5c1bc401f801200341b58b89034a0d6403f8388800f00240dd800d066a0bbc00f80390172001a00fc009003206ec00682ef066a02040178009017a4b043f2914304b202a419a80c1005a137c5eb8abb0d5e177406f80f0803300240068023064e0064b21801f010200be056968f045607240f0401f8182008c1ac84c1003e1fd436b8027817a009a00cc02f0032137c260878e803300bc3fa86d7004606ec0b38009064e003401e803900320d6201ec4c5007716dc091402f803e00ba011c03b004619b401e80c119d21acc3fa86d7250a164a01dc03d017a00ec1ea85ef00824c148e985b70fea00e436b93390f8100f626f836f003d00ee05e802f0fea1b5c04b864d005228e2017d6e318222b0c55c402380461f948a1801f2dc62dba011c16b02b10046004825101920402002c6610cae008a001c009000600340798069005e013c02883890b0a0d840558363064e0c1c01f8545044600f401c8005098a16dc070803b00220adc2518740807f195c0ca8bf30fb215d4a14403d801201e4006803d007e016c03b85cb063a555c2dc8a2e80a3013c001805d00a22ebc0398327066a02f452a85b9002a200a039c00900e9017602e805180a2012a02ec00901e600341b18009000603cc034804f00e600e403c8657001a0c1c03d85db10262fcc3fb87f50a8a1e2c36b803d01da027c40a805b00ee034c24d831d00ba0c9c647864d143e2eaa02ec00900b901ee004800301e601a40278073007201e400683610012195c1938335149a16e4326966f0fd62a0c3c5809f0a8a0652039c0090cc2195c006802f098a16dc96084d102224c343f687e50f16030439b914306c202ac1b188b711721abc1938a4d060e16042ee881504ce01ca027c009009e01d6079805c809f0cb40298335009e002419380030712195c006802f00d203cc2dc82410c9a1fb43f587ef0e6e1e2c36c8057013202840258363060e) (q (ReplayFast.packedGroup 3 0x3c3fb878b0016001c1c4800300264f0c1ae8d1e8027002c0038389002308140fa81e2801f002c1c4809d0539002e0038389017a50f4005800f013a01aa007c009017a06ec1c4800d0fee1fd43c586d70a620c1c1ad83270f81002e00480bd0712001c24f81bb002a003401482ef26760442003c009000606ec002801507120304006821515f6001c54486a9195a1fd451b86d705de4cdc1898311002600e2003c005042a02f400a80c1006e05c451b85b910062c62001c00300160d2c1ab80051aea036c00384cb00d9002e004800d00ca06ec1ad832d05de00141c4806f0cae05a4005800f0b0a2baca1e8ae8801f) (ReplayFast.packedGroup 2 0x6016407d8389000a021c02b84b30072000403388850b62010a001c04b000a000c27184df09ca05a460140038712001c005801100160e241ae80090106000c0058013057e003c3fb878b0ef603041418389000e127c0dd8015001a48bc2988545060e0aec1ad838b064e11c431880f68027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31294 : (runProg 6 (evenMask 217) (s31294,get4 s31294 0) p31294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h40 h48 h64 h77 h78 h90 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31294 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3938,(R (R Z7538 u64 64) u95 95),(R u1 Z4 1)⟩,⟨Z956,(R (R Z5042 u15 15) u114 114),Z956,Z956⟩,⟨Z1971,Z5707,Z1971,Z1971⟩,⟨Z2895,Z6733,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4278 u26 26) u90 90),(R Z7688 u95 95),(R u68 Z169 68)⟩,⟨Z1131,(R (R Z5193 u26 26) u90 90),Z1131,Z1131⟩,⟨Z2223,Z6010,Z2223,Z2223⟩,⟨(R Z3073 u64 64),Z6964,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4542 u103 103) u124 124),(R Z7816 u64 64),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1391,(R (R Z5336 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u48 Z2455 48),(R Z6326 u40 40),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3413,(R Z7136 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R Z4923 u15 15),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨(R Z1738 u42 42),Z5484,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2729 53),Z6538,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3686,(R Z7291 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4092 u15 15),Z7586,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5061,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2079 u103 103),(R Z5746 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2916 57),Z6798,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4311 u26 26) u90 90),(R Z7736 u95 95),(R u77 (R u65 Z219 65) 77)⟩,⟨(R Z1177 u95 95),(R Z5219 u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u48 Z2259 48),Z6070,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3182 u64 64),(R (R Z7003 u40 40) u95 95),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z517,(R Z4625 u114 114),(R Z7838 u40 40),Z517⟩,⟨(R Z1473 u13 13),(R (R (R Z5369 u26 26) u90 90) u103 103),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2581,Z6382,Z2581,Z2581⟩,⟨Z3489,(R Z7172 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4948 u15 15) u26 26) u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1814 u103 103),(R Z5526 u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2750 117),(R Z6574 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3762,(R Z7433 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4165 u114 114),(R Z7626 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5085 u26 26) u90 90) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2166 106),(R Z5827 u114 114),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2936 121),(R Z6847 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4400 u114 114),(R Z7757 u40 40),(R Z303 u15 15)⟩,⟨(R u96 Z1216 96),(R Z5266 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u48 Z2351 48),Z6138,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3260 u95 95),(R Z7036 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4680 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,(R (R (R Z5404 u26 26) u90 90) u114 114),Z1568,Z1568⟩,⟨Z2663,Z6434,Z2663,Z2663⟩,⟨Z3548,(R Z7226 u64 64),Z3548,Z3548⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4971 u15 15),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1859 68),Z5561,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2783 117),Z6634,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3806,(R Z7459 u95 95),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4222,(R Z7661 u40 40),(R u4 Z152 4)⟩,⟨Z1088,Z5136,Z1088,Z1088⟩,⟨(R u106 Z2187 106),Z5868,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3000 57),(R Z6900 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4502 u124 124),(R (R Z7784 u40 40) u95 95),(R u4 Z351 4)⟩,⟨Z1341,(R Z5311 u124 124),Z1341,Z1341⟩,⟨(R u48 Z2406 48),(R Z6212 u40 40),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3353,Z7087,Z3353,Z3353⟩⟩,⟨⟨Z595,(R Z4724 u124 124),Z595,Z595⟩,⟨(R u96 (R Z1656 u95 95) 96),(R Z5428 u124 124),(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨Z2690,(R Z6491 u64 64),Z2690,Z2690⟩,⟨Z3633,(R (R Z7259 u40 40) u95 95),Z3633,Z3633⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5008 u15 15) u103 103),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1924,Z5586,Z1924,Z1924⟩,⟨(R u117 Z2833 117),(R (R Z6670 u40 40) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3866,Z7499,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4052 u15 15),(R (R Z7556 u40 40) u64 64),(R u1 Z11 1)⟩,⟨Z966,(R (R Z5046 u15 15) u114 114),Z966,Z966⟩,⟨Z1975,(R Z5724 u103 103),Z1975,Z1975⟩,⟨Z2901,(R Z6742 u40 40),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z4292 u26 26) u90 90) u114 114),(R (R Z7704 u64 64) u95 95),(R u68 Z173 68)⟩,⟨Z1137,(R (R Z5199 u26 26) u90 90),Z1137,Z1137⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4552 u103 103),(R Z7821 u40 40),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1403,(R (R (R Z5352 u26 26) u90 90) u103 103),Z1403,Z1403⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6338,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3420,Z7150,Z3420,Z3420⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R Z4932 u15 15),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R Z1761 u114 114),(R (R Z5496 u114 114) u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2737 117),Z6549,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,(R Z7405 u40 40),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4108 u15 15),(R Z7596 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z5070 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2083,(R Z5752 u103 103),Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R Z6805 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z251,Z4340,(R Z7742 u40 40),Z251⟩,⟨(R Z1181 u95 95),Z5230,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2272 106),Z6082,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3208,(R Z7015 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z532,Z4630,(R (R Z7842 u40 40) u64 64),Z532⟩,⟨Z1509,(R (R Z5382 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2633,Z6394,Z2633,Z2633⟩,⟨Z3496,(R Z7196 u40 40),Z3496,Z3496⟩⟩,⟨⟨Z736,(R Z4952 u15 15),Z736,Z736⟩,⟨Z1818,(R Z5534 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2754 53),(R (R Z6598 u64 64) u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3778,Z7442,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4171,(R Z7637 u40 40),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z5094,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2175 106),Z5833,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2940 121),(R Z6870 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z321,Z4408,(R Z7762 u64 64),Z321⟩,⟨(R u96 Z1223 96),Z5288,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2380 106),Z6154,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u96 Z3294 96),(R Z7044 u95 95),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4692 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1644 96),(R (R Z5408 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2668,Z6450,Z2668,Z2668⟩,⟨Z3583,(R Z7237 u64 64),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z840 65),(R Z4977 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),Z5565,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2805 u114 114),(R Z6650 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩,⟨Z3827,(R Z7474 u40 40),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4240,(R Z7673 u40 40),(R u4 Z156 4)⟩,⟨Z1105,Z5163,Z1105,Z1105⟩,⟨Z2194,Z5962,Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R Z6911 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4518 u103 103),(R Z7788 u95 95),(R u68 Z367 68)⟩,⟨Z1347,(R (R Z5318 u26 26) u90 90),Z1347,Z1347⟩,⟨Z2413,Z6224,Z2413,Z2413⟩,⟨Z3372,(R Z7098 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R Z4906 u15 15),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨(R u1 Z1663 1),Z5450,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6498 u95 95),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3641,Z7269,Z3641,Z3641⟩⟩,⟨⟨Z922,(R Z5021 u15 15),Z922,Z922⟩,⟨(R Z1948 u40 40),(R Z5681 u114 114),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2845 117),Z6682,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3875,Z7510,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4064 u15 15),Z7567,(R u1 Z15 1)⟩,⟨Z970,(R Z5050 u15 15),Z970,Z970⟩,⟨(R Z1998 u40 40),(R (R Z5729 u103 103) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2905,Z6762,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4298 u26 26) u90 90),(R Z7720 u40 40),(R u65 Z202 65)⟩,⟨Z1151,(R (R Z5204 u26 26) u90 90),Z1151,Z1151⟩,⟨Z2237,Z6042,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z4604,Z7827,(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u96 Z1425 96),(R (R Z5359 u26 26) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6354,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,(R Z7157 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4937 u15 15) u26 26) u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1787,Z5501,Z1787,Z1787⟩,⟨(R u117 Z2741 117),Z6558,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3737,(R Z7417 u40 40),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4116 u15 15),(R Z7603 u95 95),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z5074 u26 26) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5802 u114 114),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2928 57),Z6827,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z262 78),Z4364,(R Z7748 u40 40),(R u78 Z262 78)⟩,⟨Z1198,Z5250,Z1198,Z1198⟩,⟨(R Z2319 u13 13),(R Z6100 u64 64),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z3233 u64 64),(R Z7022 u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z543,(R Z4638 u124 124),Z7849,Z543⟩,⟨(R u78 Z1534 78),(R (R Z5389 u26 26) u90 90),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2639,Z6409,Z2639,Z2639⟩,⟨Z3503,Z7212,Z3503,Z3503⟩⟩,⟨⟨(R u77 Z746 77),(R Z4958 u15 15),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u4 Z1833 4),(R Z5540 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),Z6610,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3789,Z7449,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4187,Z7647,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z5107,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2179 106),Z5837,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2944 121),Z6874,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z332 u103 103),Z4420,(R Z7767 u64 64),(R Z332 u103 103)⟩,⟨Z1235,(R (R Z5300 u114 114) u124 124),Z1235,Z1235⟩,⟨(R u106 Z2391 106),Z6174,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3317,Z7051,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z580 68),Z4702,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1648 96),(R (R (R Z5412 u26 26) u90 90) u124 124),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2677,Z6462,Z2677,Z2677⟩,⟨Z3591,(R Z7247 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4996 u15 15) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),(R Z5576 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),(R Z6660 u40 40),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3837,(R (R Z7478 u40 40) u64 64),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4252,(R (R Z7677 u40 40) u64 64),(R u68 Z161 68)⟩,⟨Z1122,Z5170,Z1122,Z1122⟩,⟨Z2210,Z5982,Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z6933,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4530 u103 103) u114 114),(R Z7794 u95 95),(R u68 Z377 68)⟩,⟨Z1370,(R (R (R Z5324 u26 26) u90 90) u124 124),Z1370,Z1370⟩,⟨Z2440,Z6298,Z2440,Z2440⟩,⟨Z3378,(R Z7117 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R Z4915 u15 15) u114 114),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u65 Z1698 65),(R Z5459 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2717 u124 124),Z6514,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3649,(R Z7279 u40 40),Z3649,Z3649⟩⟩,⟨⟨Z941,(R Z5027 u15 15),Z941,Z941⟩,⟨Z1961,Z5686,Z1961,Z1961⟩,⟨(R Z2881 u64 64),Z6702,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3880,Z7518,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4078 u15 15) u103 103),(R Z7577 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5056 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2068,(R (R (R Z5740 u103 103) u114 114) u124 124),Z2068,Z2068⟩,⟨Z2909,(R Z6787 u40 40),Z2909,Z2909⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4306 u26 26) u90 90),Z7728,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1165,(R Z5211 u103 103),Z1165,Z1165⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨Z3175,Z6996,Z3175,Z3175⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4612 u124 124),(R Z7834 u40 40),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1469,(R (R (R Z5364 u26 26) u90 90) u103 103),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6366 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,(R (R Z7162 u40 40) u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4943 u15 15) u26 26) u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1793,(R Z5507 u124 124),Z1793,Z1793⟩,⟨(R u117 Z2745 117),(R Z6565 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3758,Z7429,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4126 u26 26) u90 90),(R Z7619 u40 40),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5080 u26 26) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2123 121),Z5816,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R Z6842 u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4379 u103 103),(R Z7753 u64 64),(R u78 Z274 78)⟩,⟨(R Z1208 u32 32),(R Z5260 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u77 Z2336 77),Z6118,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3243,(R (R Z7026 u40 40) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z548 4),Z4648,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R (R Z5394 u26 26) u90 90) u124 124),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2659,Z6422,Z2659,Z2659⟩,⟨Z3540,Z7220,Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4964 u15 15),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1851 68),(R Z5556 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),Z6622,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3799,(R (R Z7455 u40 40) u95 95),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4200,(R (R Z7654 u40 40) u95 95),(R u4 Z144 4)⟩,⟨Z1076,Z5114,Z1076,Z1076⟩,⟨(R u106 Z2183 106),(R (R Z5860 u114 114) u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2948 57),(R Z6880 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4490 u114 114),(R (R Z7776 u40 40) u95 95),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),(R Z5304 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6193,Z2401,Z2401⟩,⟨Z3337,(R Z7076 u40 40),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z587 68),Z4716,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1652 96),(R (R (R Z5416 u26 26) u90 90) u124 124),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2681,Z6478,Z2681,Z2681⟩,⟨Z3606,Z7252,Z3606,Z3606⟩⟩,⟨⟨(R Z885 u26 26),(R Z5000 u15 15),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1907 117),Z5580,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R Z6666 u40 40),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3859,(R Z7487 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4258 u26 26) u90 90),Z7682,(R u68 Z165 68)⟩,⟨Z1126,Z5186,Z1126,Z1126⟩,⟨Z2219,Z5998,Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z6944,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,(R Z4536 u103 103),(R Z7805 u40 40),Z387⟩,⟨Z1387,(R (R (R Z5329 u26 26) u90 90) u103 103),Z1387,Z1387⟩,⟨(R (R Z2449 u103 103) u112 112),Z6310,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3385,Z7126,Z3385,Z3385⟩⟩,⟨⟨(R u77 Z651 77),(R Z4919 u15 15),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R Z1734 u42 42),Z5477,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2725 53),(R Z6530 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3680,(R Z7286 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z948,(R Z5032 u15 15),Z948,Z948⟩,⟨Z1965,(R Z5696 u114 114),Z1965,Z1965⟩,⟨Z2890,Z6716,Z2890,Z2890⟩,⟨Z3884,Z7528,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3959,(R Z7540 u40 40),(R u1 Z8 1)⟩,⟨Z958,(R (R Z5043 u15 15) u114 114),Z958,Z958⟩,⟨Z1972,(R Z5717 u103 103),Z1972,Z1972⟩,⟨Z2897,Z6734,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4282 u26 26) u90 90),(R Z7691 u40 40),(R u68 Z170 68)⟩,⟨Z1132,(R (R Z5194 u26 26) u90 90),Z1132,Z1132⟩,⟨Z2224,Z6014,Z2224,Z2224⟩,⟨(R Z3074 u64 64),(R Z6965 u40 40),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4544 u103 103) u124 124),(R Z7818 u40 40),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1392 u95 95),(R (R (R Z5337 u26 26) u90 90) u124 124),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u48 Z2458 48),(R Z6328 u40 40),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3415,(R (R Z7139 u40 40) u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R Z4925 u15 15),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨(R u106 Z1740 106),(R Z5485 u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2731 53),Z6541,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3719,(R Z7292 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4098 u15 15) u114 114),(R Z7587 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z5062 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5748 u103 103),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2917 57),(R Z6800 u40 40),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z228,(R (R Z4312 u26 26) u90 90),(R Z7737 u95 95),Z228⟩,⟨Z1178,Z5220,Z1178,Z1178⟩,⟨(R u48 Z2261 48),Z6074,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3205,(R Z7005 u95 95),Z3205,Z3205⟩⟩,⟨⟨(R Z518 u15 15),(R Z4626 u114 114),(R (R Z7839 u40 40) u64 64),(R Z518 u15 15)⟩,⟨(R u77 Z1490 77),(R (R (R (R Z5370 u26 26) u90 90) u103 103) u124 124),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2582,Z6386,Z2582,Z2582⟩,⟨Z3491,Z7189,Z3491,Z3491⟩⟩,⟨⟨(R u77 Z732 77),(R (R (R (R Z4949 u15 15) u26 26) u90 90) u124 124),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1815,Z5527,Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R (R Z6578 u40 40) u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,(R Z7435 u95 95),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4166 u114 114),(R Z7629 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5086 u26 26) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2171 106),Z5828,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2937 121),(R Z6853 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z304,Z4401,(R (R Z7758 u40 40) u64 64),Z304⟩,⟨(R u96 Z1217 96),(R Z5267 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2356,Z6142,Z2356,Z2356⟩,⟨(R Z3261 u95 95),Z7038,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4682 u114 114) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1571,(R (R (R (R Z5405 u26 26) u90 90) u114 114) u124 124),Z1571,Z1571⟩,⟨Z2665,Z6438,Z2665,Z2665⟩,⟨Z3550,(R Z7232 u40 40),Z3550,Z3550⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4974 u15 15),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1860 68),Z5562,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),Z6638,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3808,(R (R Z7460 u64 64) u95 95),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4224,(R Z7666 u64 64),(R u4 Z153 4)⟩,⟨Z1090,(R Z5144 u103 103),Z1090,Z1090⟩,⟨(R u106 Z2188 106),Z5914,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3001 57),Z6902,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4504 u124 124),(R (R Z7785 u40 40) u95 95),(R u68 Z361 68)⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨(R u48 Z2407 48),Z6214,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3355,(R Z7089 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R Z4728 u124 124),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R u96 (R Z1657 u95 95) 96),Z5429,(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2691,(R Z6492 u64 64),Z2691,Z2691⟩,⟨Z3635,(R Z7262 u95 95),Z3635,Z3635⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5009 u15 15) u103 103) u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1931,(R Z5658 u103 103),Z1931,Z1931⟩,⟨(R u117 Z2834 117),(R (R Z6672 u40 40) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3868,(R Z7506 u40 40),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4053 u15 15),Z7562,(R u1 Z12 1)⟩,⟨Z967,(R Z5047 u15 15),Z967,Z967⟩,⟨Z1976,(R (R Z5726 u103 103) u114 114),Z1976,Z1976⟩,⟨Z2902,Z6749,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4294 u26 26) u90 90),(R Z7706 u40 40),(R u68 Z174 68)⟩,⟨Z1141,(R (R Z5200 u26 26) u90 90),Z1141,Z1141⟩,⟨Z2233,(R Z6026 u64 64),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6976 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4592,(R (R Z7822 u40 40) u64 64),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1404,(R (R Z5354 u26 26) u90 90),Z1404,Z1404⟩,⟨(R (R u48 Z2477 48) u64 64),Z6342,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3422,(R Z7151 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R (R Z4934 u15 15) u124 124),(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1765,(R Z5497 u114 114),Z1765,Z1765⟩,⟨(R u117 Z2738 117),Z6553,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,Z7409,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4110 u15 15) u124 124),(R (R Z7599 u40 40) u95 95),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z5071,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2095 57),(R Z5790 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R Z6823 u40 40),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z253 u14 14),Z4355,Z7743,(R Z253 u14 14)⟩,⟨Z1182,(R Z5232 u124 124),Z1182,Z1182⟩,⟨(R (R Z2293 u112 112) u124 124),Z6086,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3209,Z7018,Z3209,Z3209⟩⟩,⟨⟨Z538,Z4632,Z7843,Z538⟩,⟨(R u96 Z1528 96),(R (R Z5386 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2634,(R Z6398 u64 64),Z2634,Z2634⟩,⟨Z3498,Z7197,Z3498,Z3498⟩⟩,⟨⟨Z740,(R Z4954 u15 15),Z740,Z740⟩,⟨(R u4 Z1822 4),(R Z5537 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),Z6602,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3780,(R Z7443 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4172,Z7641,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),Z5101,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2176 106),Z5834,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2941 121),(R Z6871 u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z328,(R Z4412 u124 124),Z7763,Z328⟩,⟨(R u96 Z1226 96),Z5290,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6158,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u96 Z3299 96),Z7046,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u4 Z566 4),Z4695,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1645 96),(R (R (R Z5409 u26 26) u90 90) u124 124),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2671,Z6453,Z2671,Z2671⟩,⟨Z3585,Z7238,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z843 65),(R Z4978 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1865,(R Z5572 u114 114),Z1865,Z1865⟩,⟨Z2806,(R Z6654 u40 40),Z2806,Z2806⟩,⟨Z3828,(R Z7475 u40 40),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4244 u124 124),(R Z7674 u40 40),(R u4 Z157 4)⟩,⟨Z1114,Z5164,Z1114,Z1114⟩,⟨Z2196,Z5970,Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z6914,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4520 u103 103),(R (R Z7790 u64 64) u95 95),(R u68 Z371 68)⟩,⟨Z1349,(R (R Z5319 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2415,Z6226,Z2415,Z2415⟩,⟨Z3373,(R Z7101 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R Z4907 u15 15),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u1 Z1672 1),(R Z5451 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6502,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3642,(R Z7272 u40 40),Z3642,Z3642⟩⟩,⟨⟨Z935,(R Z5024 u15 15),Z935,Z935⟩,⟨Z1954,Z5682,Z1954,Z1954⟩,⟨(R u117 Z2847 117),(R Z6686 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3876,(R Z7511 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4068 u15 15),Z7574,(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z5052 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1999 u40 40),(R Z5730 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2906,(R Z6763 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z4302 u26 26) u90 90) u124 124),(R Z7721 u40 40),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1156,(R (R (R Z5205 u26 26) u90 90) u124 124),Z1156,Z1156⟩,⟨Z2238,Z6046,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6986 u40 40),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4606,(R Z7829 u64 64),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u96 Z1426 96),(R (R (R Z5360 u26 26) u90 90) u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6358,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R Z7159 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z691 78),(R (R (R Z4938 u15 15) u26 26) u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1788,Z5502,Z1788,Z1788⟩,⟨(R u117 Z2742 117),Z6560,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3738,Z7421,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4118 u15 15),(R (R Z7604 u64 64) u95 95),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R Z5076 u26 26) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5804 u114 114) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2929 57),(R Z6828 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4368,Z7749,(R u78 Z263 78)⟩,⟨(R Z1203 u32 32),Z5254,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2320 u13 13),Z6102,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R Z3234 u64 64),(R Z7023 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z544,(R Z4640 u124 124),(R Z7850 u64 64),Z544⟩,⟨(R u78 Z1536 78),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2645,Z6410,Z2645,Z2645⟩,⟨Z3505,Z7213,Z3505,Z3505⟩⟩,⟨⟨Z749,(R Z4961 u15 15),Z749,Z749⟩,⟨(R u4 Z1834 4),Z5551,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),Z6614,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3793,Z7450,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4190 u26 26) u90 90),Z7649,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5111,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2180 106),(R (R Z5854 u114 114) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2945 121),Z6875,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4470 u103 103),(R Z7768 u64 64),(R Z333 u103 103)⟩,⟨(R u57 Z1248 57),(R Z5301 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6178,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3319,(R Z7052 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z581 68),Z4704,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),(R (R Z5413 u26 26) u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2678,(R Z6470 u40 40),Z2678,Z2678⟩,⟨Z3594,(R Z7248 u95 95),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R Z4997 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1885 53),Z5577,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2810 53),(R Z6661 u40 40),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3840,(R Z7482 u64 64),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4253 u26 26) u90 90),Z7678,(R u68 Z162 68)⟩,⟨Z1123,Z5171,Z1123,Z1123⟩,⟨Z2212,Z5986,Z2212,Z2212⟩,⟨(R u121 Z3036 121),Z6934,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4532 u103 103) u114 114),(R (R Z7795 u64 64) u95 95),(R u68 Z378 68)⟩,⟨Z1375,(R (R Z5325 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2443,Z6302,Z2443,Z2443⟩,⟨Z3380,(R Z7119 u95 95),Z3380,Z3380⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R Z4916 u15 15),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u65 Z1700 65),(R Z5460 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6518,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3651,(R Z7280 u40 40),Z3651,Z3651⟩⟩,⟨⟨Z942,(R Z5028 u15 15),Z942,Z942⟩,⟨Z1962,(R Z5693 u114 114),Z1962,Z1962⟩,⟨(R (R Z2883 u40 40) u64 64),Z6704,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,⟨Z3881,(R Z7521 u64 64),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4080 u15 15) u103 103),Z7578,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z5057 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2072,(R Z5743 u103 103),Z2072,Z2072⟩,⟨Z2910,Z6789,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4308 u26 26) u90 90),(R Z7731 u64 64),(R u65 Z213 65)⟩,⟨Z1167,Z5213,Z1167,Z1167⟩,⟨Z2242,Z6061,Z2242,Z2242⟩,⟨(R Z3179 u64 64),Z6997,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z493,Z4614,(R Z7835 u40 40),Z493⟩,⟨(R Z1470 u13 13),(R (R (R Z5365 u26 26) u90 90) u103 103),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6370,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,Z7167,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4944 u15 15) u26 26) u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1799,Z5508,Z1799,Z1799⟩,⟨(R u117 Z2747 117),(R Z6566 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3759,Z7430,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4127 u26 26) u90 90),(R Z7620 u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R (R (R Z5082 u26 26) u90 90) u114 114),Z1018,Z1018⟩,⟨(R u121 Z2126 121),(R Z5823 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z6843,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z277,(R Z4380 u103 103),(R Z7754 u40 40),Z277⟩,⟨(R u96 Z1210 96),(R Z5263 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2342,Z6122,Z2342,Z2342⟩,⟨Z3245,(R Z7030 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z551 4),(R Z4674 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1546 78),(R (R Z5395 u26 26) u90 90),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2660,(R Z6426 u40 40),Z2660,Z2660⟩,⟨Z3545,(R Z7221 u40 40),Z3545,Z3545⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z4965 u15 15),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u68 Z1853 68),Z5557,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z6626 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3800,(R Z7456 u95 95),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4210 u103 103),(R Z7656 u95 95),(R u4 Z145 4)⟩,⟨Z1079,Z5130,Z1079,Z1079⟩,⟨(R u106 Z2184 106),(R (R Z5861 u114 114) u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2951 57),(R Z6883 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4492 u114 114),(R (R Z7781 u64 64) u95 95),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z5305,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2402 48),Z6202,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,Z7077,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),Z4719,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5417 u26 26) u90 90),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2683,Z6482,Z2683,Z2683⟩,⟨Z3613,Z7254,Z3613,Z3613⟩⟩,⟨⟨Z887,(R (R Z5003 u15 15) u103 103),Z887,Z887⟩,⟨(R u117 Z1914 117),Z5582,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),(R Z6667 u40 40),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3860,(R Z7488 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4266 u26 26) u90 90),(R Z7684 u64 64),(R u68 Z166 68)⟩,⟨Z1127,Z5188,Z1127,Z1127⟩,⟨Z2220,Z6002,Z2220,Z2220⟩,⟨(R u121 Z3040 121),(R Z6945 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4538 u103 103),(R Z7806 u40 40),(R u1 Z389 1)⟩,⟨(R Z1388 u95 95),(R (R Z5331 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2450 u112 112),(R Z6314 u95 95),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3386,(R Z7127 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R Z4920 u15 15),(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨Z1735,(R Z5478 u124 124),Z1735,Z1735⟩,⟨(R u53 Z2726 53),(R Z6533 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3682,Z7287,Z3682,Z3682⟩⟩,⟨⟨Z950,(R (R Z5033 u15 15) u124 124),Z950,Z950⟩,⟨Z1966,(R Z5699 u124 124),Z1966,Z1966⟩,⟨Z2892,Z6719,Z2892,Z2892⟩,⟨Z3885,(R Z7530 u64 64),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3971,Z7542,(R u1 Z9 1)⟩,⟨Z961,(R (R (R Z5044 u15 15) u114 114) u124 124),Z961,Z961⟩,⟨Z1973,(R Z5721 u103 103),Z1973,Z1973⟩,⟨Z2898,Z6738,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z4290 u26 26) u90 90) u114 114),(R Z7696 u64 64),(R u68 Z171 68)⟩,⟨Z1134,(R (R Z5196 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2225,Z6018,Z2225,Z2225⟩,⟨(R Z3075 u64 64),Z6967,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4546 u103 103),(R Z7819 u40 40),(R u65 Z427 65)⟩,⟨(R Z1393 u95 95),(R (R Z5338 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2461 48),Z6330,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R (R Z7144 u64 64) u95 95),Z3417,Z3417⟩⟩,⟨⟨(R u78 (R u77 Z684 77) 78),(R (R Z4926 u15 15) u103 103),(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨(R u106 Z1743 106),Z5486,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2735 53),(R Z6545 u40 40),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,Z7398,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4104 u15 15),(R Z7588 u95 95),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5068,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z5750 u103 103) u124 124),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2918 57),Z6801,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4316,(R Z7738 u95 95),(R Z249 u14 14)⟩,⟨(R Z1179 u95 95),Z5221,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2266 u42 42),(R Z6078 u40 40),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3206,(R Z7006 u95 95),Z3206,Z3206⟩⟩,⟨⟨Z525,(R Z4627 u114 114),(R Z7840 u40 40),Z525⟩,⟨(R Z1495 u95 95),(R (R (R Z5371 u26 26) u90 90) u103 103),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2613,Z6390,Z2613,Z2613⟩,⟨Z3493,Z7191,Z3493,Z3493⟩⟩,⟨⟨(R u77 Z733 77),(R (R (R Z4950 u15 15) u26 26) u90 90),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R Z1816 u103 103),Z5528,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2752 117),(R Z6582 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,(R Z7438 u40 40),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R Z4167 u114 114),(R Z7631 u64 64),Z88⟩,⟨(R u117 Z1053 117),(R (R Z5087 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u106 Z2173 106),(R Z5829 u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2938 121),(R (R Z6855 u64 64) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z310,Z4403,Z7759,Z310⟩,⟨(R u96 Z1219 96),Z5277,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u48 Z2362 48),(R Z6146 u40 40),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3263 u95 95),Z7040,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4685 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z5406 u26 26) u90 90) u114 114),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,⟨Z3581,Z7235,Z3581,Z3581⟩⟩,⟨⟨Z811,(R Z4975 u15 15),Z811,Z811⟩,⟨(R u68 Z1862 68),(R Z5563 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),Z6642,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3823,(R Z7462 u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4230 u114 114),(R Z7667 u40 40),(R u4 Z154 4)⟩,⟨Z1093,(R Z5146 u103 103),Z1093,Z1093⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R u57 Z3002 57),Z6904,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4508,(R (R (R Z7786 u40 40) u64 64) u95 95),(R u68 Z365 68)⟩,⟨Z1344,(R (R Z5313 u26 26) u90 90),Z1344,Z1344⟩,⟨(R u48 Z2409 48),Z6218,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3357,Z7093,Z3357,Z3357⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z4732,(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u96 Z1658 96),Z5446,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2698,Z6493,Z2698,Z2698⟩,⟨Z3637,(R Z7263 u95 95),Z3637,Z3637⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z5010 u15 15) u103 103),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1942,(R Z5677 u124 124),Z1942,Z1942⟩,⟨(R u117 Z2836 117),Z6674,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3873,Z7507,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4058 u15 15) u26 26) u90 90),(R Z7565 u64 64),(R u1 Z13 1)⟩,⟨Z968,(R (R Z5048 u15 15) u124 124),Z968,Z968⟩,⟨Z1990,(R Z5727 u103 103),Z1990,Z1990⟩,⟨Z2903,(R Z6758 u40 40),Z2903,Z2903⟩⟩,⟨⟨Z175,(R (R Z4296 u26 26) u90 90),(R Z7718 u40 40),Z175⟩,⟨Z1143,(R (R (R Z5202 u26 26) u90 90) u114 114),Z1143,Z1143⟩,⟨Z2234,Z6030,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6978,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z440,(R Z4598 u114 114),Z7824,Z440⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5355 u26 26) u90 90),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),(R Z6346 u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3424,(R Z7152 u40 40),Z3424,Z3424⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R Z4935 u15 15),(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨Z1770,(R Z5498 u114 114),Z1770,Z1770⟩,⟨(R u117 Z2739 117),Z6554,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,Z7412,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4112 u15 15) u124 124),(R Z7601 u95 95),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5072,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2102 57),Z5794,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),Z6824,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4359 u124 124),Z7744,(R Z254 u14 14)⟩,⟨Z1186,Z5233,Z1186,Z1186⟩,⟨Z2316,Z6094,Z2316,Z2316⟩,⟨Z3211,Z7019,Z3211,Z3211⟩⟩,⟨⟨Z540,Z4634,(R Z7845 u64 64),Z540⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R Z5387 u26 26) u90 90) u124 124),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2635,Z6402,Z2635,Z2635⟩,⟨Z3500,Z7200,Z3500,Z3500⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4955 u15 15) u103 103),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u4 Z1827 4),(R Z5538 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R Z6606 u40 40),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3784,(R Z7447 u40 40),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4175,(R Z7642 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5104 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2177 106),(R Z5835 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2942 121),(R Z6872 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z329 u103 103),Z4414,(R Z7765 u64 64),(R Z329 u103 103)⟩,⟨(R u96 Z1228 96),(R Z5298 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u78 Z2383 78),Z6162,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u96 Z3305 96),(R Z7047 u40 40),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u68 Z574 68),Z4696,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1646 96),(R (R Z5410 u26 26) u90 90),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2672,Z6454,Z2672,Z2672⟩,⟨Z3586,(R Z7242 u40 40),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4991 u15 15) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5574 u114 114) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R Z6656 u40 40),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3829,(R Z7476 u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4248,(R Z7675 u40 40),(R u4 Z158 4)⟩,⟨Z1118,Z5168,Z1118,Z1118⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z6916 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4522 u103 103),(R Z7791 u95 95),(R u68 Z372 68)⟩,⟨Z1358,(R (R (R Z5321 u26 26) u90 90) u114 114),Z1358,Z1358⟩,⟨Z2418,(R Z6230 u64 64),Z2418,Z2418⟩,⟨Z3375,(R Z7112 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R Z4909 u15 15),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u65 Z1689 65),Z5453,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u114 114),(R Z6510 u40 40),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3644,Z7275,Z3644,Z3644⟩⟩,⟨⟨Z938,(R Z5025 u15 15),Z938,Z938⟩,⟨Z1957,(R Z5684 u124 124),Z1957,Z1957⟩,⟨Z2859,Z6694,Z2859,Z2859⟩,⟨Z3877,Z7512,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4074 u15 15),Z7575,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z5053 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2001 u40 40),(R Z5731 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2907,Z6781,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4303 u26 26) u90 90) u124 124),(R (R Z7722 u40 40) u64 64),(R u65 Z207 65)⟩,⟨Z1158,(R (R Z5206 u26 26) u90 90),Z1158,Z1158⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4608,(R Z7831 u64 64),(R u78 Z467 78)⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R Z5361 u26 26) u90 90),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6361,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3430,(R Z7160 u40 40),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4940 u15 15) u26 26) u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1789,Z5504,Z1789,Z1789⟩,⟨(R u117 Z2743 117),Z6561,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3739,Z7423,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4120 u15 15),(R Z7617 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5077 u26 26) u90 90) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5809,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2930 121),(R Z6833 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4376,Z7750,(R u78 Z268 78)⟩,⟨Z1205,Z5256,Z1205,Z1205⟩,⟨(R Z2321 u13 13),Z6110,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R Z3235 u64 64),(R Z7024 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z545,Z4642,(R Z7851 u64 64),Z545⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5392 u26 26) u90 90),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2649,(R Z6414 u95 95),Z2649,Z2649⟩,⟨Z3506,(R Z7214 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R Z756 u95 95),(R Z4962 u15 15),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u4 Z1838 4),Z5554,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),Z6618,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3794,Z7451,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4192 u26 26) u90 90),Z7650,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5112 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2181 106),(R Z5855 u114 114),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2946,(R Z6877 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z334,(R Z4472 u103 103),(R (R Z7770 u40 40) u95 95),Z334⟩,⟨(R u121 Z1274 121),(R Z5302 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6182,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3321,Z7071,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z583 68),Z4708,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1650 96),(R (R Z5414 u26 26) u90 90),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2679,(R Z6472 u40 40),Z2679,Z2679⟩,⟨Z3595,Z7250,Z3595,Z3595⟩⟩,⟨⟨Z859,(R Z4998 u15 15),Z859,Z859⟩,⟨(R u117 Z1903 117),(R Z5578 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z6662 u40 40),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3854,Z7483,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4254 u26 26) u90 90),Z7679,(R u68 Z163 68)⟩,⟨Z1124,Z5183,Z1124,Z1124⟩,⟨Z2214,Z5989,Z2214,Z2214⟩,⟨(R u121 Z3037 121),Z6938,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4534 u103 103),(R (R Z7796 u64 64) u95 95),(R u68 Z379 68)⟩,⟨Z1377,(R (R Z5326 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2446,Z6306,Z2446,Z2446⟩,⟨Z3382,(R Z7122 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R u77 Z637 77),(R Z4917 u15 15),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1706,(R Z5462 u103 103),Z1706,Z1706⟩,⟨(R u53 Z2721 53),Z6522,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3671,(R Z7281 u40 40),Z3671,Z3671⟩⟩,⟨⟨Z943,(R (R Z5030 u15 15) u114 114),Z943,Z943⟩,⟨Z1963,(R Z5694 u114 114),Z1963,Z1963⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6706 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩,⟨Z3882,(R Z7525 u40 40),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4088 u15 15),Z7580,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z5058,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R Z5744 u103 103) u124 124),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2911,Z6790,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4309 u26 26) u90 90),(R Z7732 u64 64),(R u65 Z214 65)⟩,⟨Z1174,Z5214,Z1174,Z1174⟩,⟨(R u48 Z2247 48),Z6062,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3180 u64 64),Z6998,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4616,(R (R Z7836 u40 40) u64 64),(R Z514 u15 15)⟩,⟨(R Z1471 u13 13),(R (R (R (R Z5367 u26 26) u90 90) u103 103) u114 114),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6374,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,(R Z7169 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z697 78),(R (R (R (R Z4946 u15 15) u26 26) u90 90) u114 114),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1805,(R Z5521 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2748 117),(R Z6568 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3760,Z7431,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4128 u26 26) u90 90),(R Z7621 u40 40),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R Z5083 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u106 Z2163 106),(R (R Z5825 u114 114) u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2934 121),Z6844,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z281,Z4388,(R Z7755 u40 40),Z281⟩,⟨Z1212,(R Z5264 u103 103),Z1212,Z1212⟩,⟨Z2348,Z6126,Z2348,Z2348⟩,⟨Z3258,Z7031,Z3258,Z3258⟩⟩,⟨⟨(R u4 Z554 4),(R Z4676 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1564,(R (R Z5396 u26 26) u90 90),Z1564,Z1564⟩,⟨Z2661,(R Z6428 u40 40),Z2661,Z2661⟩,⟨Z3546,Z7224,Z3546,Z3546⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4968 u15 15) u103 103),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1854 68),Z5558,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2781 117),(R Z6630 u40 40),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3801,(R Z7457 u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4212 u103 103),(R Z7657 u95 95),(R u4 Z146 4)⟩,⟨Z1081,(R Z5132 u114 114),Z1081,Z1081⟩,⟨(R u106 Z2185 106),(R Z5866 u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6893,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4496,(R (R Z7782 u40 40) u95 95),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z5306,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2403 48),Z6206,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3351,Z7080,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),Z4720,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R Z1654 u95 95) 96),(R Z5420 u103 103),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨Z2684,Z6486,Z2684,Z2684⟩,⟨Z3620,Z7255,Z3620,Z3620⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5004 u15 15) u103 103),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1917 117),(R Z5584 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),(R Z6668 u40 40),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3861,Z7490,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4270 u26 26) u90 90) u103 103),(R Z7686 u64 64),(R u68 Z167 68)⟩,⟨Z1128,(R Z5190 u124 124),Z1128,Z1128⟩,⟨Z2221,(R Z6006 u40 40),Z2221,Z2221⟩,⟨(R u121 Z3041 121),(R Z6953 u40 40),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4539 u103 103),(R (R Z7807 u40 40) u64 64),(R u1 Z401 1)⟩,⟨(R Z1389 u95 95),(R (R Z5332 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6318,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3388,(R Z7131 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R (R Z4921 u15 15) u26 26) u90 90),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨(R Z1736 u42 42),Z5479,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2727 53),(R Z6534 u95 95),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3683,(R Z7289 u64 64),Z3683,Z3683⟩⟩,⟨⟨Z952,(R Z5034 u15 15),Z952,Z952⟩,⟨Z1969,Z5703,Z1969,Z1969⟩,⟨Z2893,(R Z6725 u40 40),Z2893,Z2893⟩,⟨Z3886,(R (R Z7533 u40 40) u95 95),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4050 u15 15),(R Z7555 u40 40),(R u1 Z10 1)⟩,⟨Z964,(R (R Z5045 u15 15) u114 114),Z964,Z964⟩,⟨Z1974,(R Z5723 u103 103),Z1974,Z1974⟩,⟨Z2900,Z6740,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4291 u26 26) u90 90) u114 114),(R (R Z7699 u40 40) u95 95),(R u68 Z172 68)⟩,⟨Z1135,(R (R (R Z5197 u26 26) u90 90) u103 103),Z1135,Z1135⟩,⟨Z2228,Z6020,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6968,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4548 u103 103),(R Z7820 u40 40),(R u65 Z428 65)⟩,⟨Z1394,(R (R Z5339 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u48 Z2467 48),Z6334,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3418,(R Z7146 u40 40),Z3418,Z3418⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),(R Z4928 u15 15),(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨(R u106 Z1749 106),(R Z5494 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2736 53),(R Z6546 u40 40),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3722,Z7400,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4106 u15 15),(R Z7591 u40 40),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5069,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2082 u112 112),(R (R Z5751 u103 103) u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2920 57),Z6803,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4327 u103 103),(R (R Z7740 u64 64) u95 95),(R Z250 u14 14)⟩,⟨(R Z1180 u95 95),(R Z5224 u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2270 106),(R Z6080 u40 40),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3207,(R (R Z7008 u64 64) u95 95),Z3207,Z3207⟩⟩,⟨⟨Z526,(R Z4628 u114 114),(R (R Z7841 u40 40) u64 64),Z526⟩,⟨Z1500,(R (R (R Z5372 u26 26) u90 90) u103 103),Z1500,Z1500⟩,⟨Z2623,Z6392,Z2623,Z2623⟩,⟨Z3495,(R Z7193 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R u77 Z735 77),(R (R (R Z4951 u15 15) u26 26) u90 90),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R Z1817 u103 103),(R Z5533 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,(R Z6594 u95 95),Z2753,Z2753⟩,⟨Z3776,Z7439,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4170,(R Z7632 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5088,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2174 106),Z5831,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2939 121),(R Z6857 u40 40),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z315,Z4407,Z7760,Z315⟩,⟨(R u96 Z1222 96),(R Z5286 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2379 106),(R Z6148 u40 40),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3292,Z7042,Z3292,Z3292⟩⟩,⟨⟨(R u4 Z563 4),(R Z4686 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1643 96),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2667,(R Z6446 u64 64),Z2667,Z2667⟩,⟨Z3582,Z7236,Z3582,Z3582⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4976 u15 15) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),Z5564,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),Z6646,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3826,(R Z7468 u40 40),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4236,(R Z7672 u64 64),(R u4 Z155 4)⟩,⟨Z1100,Z5157,Z1100,Z1100⟩,⟨Z2191,Z5958,Z2191,Z2191⟩,⟨(R u57 Z3003 57),Z6907,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4512,(R Z7787 u95 95),(R u68 Z366 68)⟩,⟨Z1346,(R (R (R Z5316 u26 26) u90 90) u103 103),Z1346,Z1346⟩,⟨Z2412,Z6222,Z2412,Z2412⟩,⟨Z3359,Z7096,Z3359,Z3359⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R (R Z4905 u15 15) u26 26) u90 90),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨Z1659,(R Z5448 u114 114),Z1659,Z1659⟩,⟨Z2699,Z6494,Z2699,Z2699⟩,⟨Z3639,(R (R Z7264 u64 64) u95 95),Z3639,Z3639⟩⟩,⟨⟨Z917,(R (R Z5011 u15 15) u103 103),Z917,Z917⟩,⟨(R Z1945 u40 40),Z5678,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2843 117),Z6678,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3874,Z7509,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4060 u15 15) u26 26) u90 90),(R Z7566 u64 64),(R u1 Z14 1)⟩,⟨Z969,(R Z5049 u15 15),Z969,Z969⟩,⟨Z1995,(R Z5728 u103 103),Z1995,Z1995⟩,⟨Z2904,Z6761,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4297 u26 26) u90 90),(R Z7719 u40 40),(R u1 Z176 1)⟩,⟨Z1146,(R (R Z5203 u26 26) u90 90),Z1146,Z1146⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6979,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4600 u114 114),(R Z7826 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R (R Z5357 u26 26) u90 90) u114 114),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6350,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3425,Z7156,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z689 78),(R Z4936 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1782,(R Z5500 u124 124),Z1782,Z1782⟩,⟨(R u117 Z2740 117),Z6557,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3735,(R Z7414 u95 95),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4114 u15 15),(R Z7602 u95 95),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z5073 u26 26) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5795,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2927 57),Z6826,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z256 78),Z4362,(R Z7747 u64 64),(R u78 Z256 78)⟩,⟨Z1195,Z5234,Z1195,Z1195⟩,⟨(R Z2318 u13 13),(R Z6098 u64 64),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3232 u64 64),(R Z7021 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z541,Z4636,(R Z7847 u64 64),Z541⟩,⟨(R u96 Z1530 96),(R (R Z5388 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2637,Z6406,Z2637,Z2637⟩,⟨Z3501,(R Z7209 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R u77 Z744 77),(R Z4957 u15 15),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u4 Z1828 4),(R (R Z5539 u103 103) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),(R Z6608 u40 40),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3787,Z7448,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4179 u124 124),(R Z7646 u40 40),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z5106,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2178 106),(R Z5836 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2943 121),(R (R Z6873 u40 40) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4416,Z7766,(R Z330 u103 103)⟩,⟨Z1231,(R Z5299 u114 114),Z1231,Z1231⟩,⟨(R u78 Z2384 78),(R Z6166 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7048,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4700 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1647 96),(R (R Z5411 u26 26) u90 90),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2673,(R Z6458 u95 95),Z2673,Z2673⟩,⟨Z3589,Z7243,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R Z4994 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),(R Z5575 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),(R Z6658 u40 40),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3830,(R Z7477 u40 40),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4250,(R Z7676 u40 40),(R u68 Z160 68)⟩,⟨Z1121,(R Z5169 u124 124),Z1121,Z1121⟩,⟨Z2207,Z5978,Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z6932,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4524 u103 103),(R (R Z7793 u64 64) u95 95),(R u68 Z373 68)⟩,⟨Z1369,(R (R Z5323 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2439,Z6294,Z2439,Z2439⟩,⟨Z3376,Z7116,Z3376,Z3376⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R Z4913 u15 15),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u65 Z1692 65),(R Z5456 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6512 u40 40),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3647,(R Z7277 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z940,(R (R Z5026 u15 15) u124 124),Z940,Z940⟩,⟨Z1959,Z5685,Z1959,Z1959⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6698 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,⟨Z3878,(R Z7516 u40 40),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4076 u15 15),Z7576,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z5055 u15 15) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2003,(R (R Z5738 u103 103) u114 114),Z2003,Z2003⟩,⟨Z2908,Z6785,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4304 u26 26) u90 90) u124 124),Z7727,(R u65 Z208 65)⟩,⟨Z1161,(R (R Z5207 u26 26) u90 90),Z1161,Z1161⟩,⟨Z2240,Z6054,Z2240,Z2240⟩,⟨Z3158,(R Z6995 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4610 u124 124),(R Z7833 u40 40),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1447,(R (R Z5362 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6362,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3469,(R Z7161 u40 40),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z694 78),(R (R (R (R Z4941 u15 15) u26 26) u90 90) u103 103),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1790,(R Z5506 u124 124),Z1790,Z1790⟩,⟨(R u117 Z2744 117),Z6562,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,(R Z7428 u40 40),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4124,(R Z7618 u40 40),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5079 u26 26) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2121 121),(R Z5814 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),(R Z6838 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4377 u103 103),Z7751,(R u78 Z269 78)⟩,⟨(R Z1207 u32 32),(R Z5259 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u77 Z2325 77),Z6114,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3237,(R Z7025 u40 40),Z3237,Z3237⟩⟩,⟨⟨Z546,Z4644,(R Z7852 u64 64),Z546⟩,⟨(R u96 Z1541 96),(R (R Z5393 u26 26) u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2658,Z6418,Z2658,Z2658⟩,⟨Z3531,Z7217,Z3531,Z3531⟩⟩,⟨⟨Z758,(R (R Z4963 u15 15) u124 124),Z758,Z758⟩,⟨(R u68 Z1848 68),Z5555,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),Z6620,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3795,(R Z7452 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4196,(R Z7651 u64 64),(R u4 Z143 4)⟩,⟨Z1070,Z5113,Z1070,Z1070⟩,⟨(R u106 Z2182 106),(R Z5856 u114 114),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4484,(R Z7773 u95 95),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),Z5303,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u78 Z2394 78),Z6190,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3331,Z7074,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z586 68),Z4714,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1651 96),(R (R (R Z5415 u26 26) u90 90) u124 124),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2680,Z6474,Z2680,Z2680⟩,⟨Z3596,(R Z7251 u40 40),Z3596,Z3596⟩⟩,⟨⟨Z864,(R (R Z4999 u15 15) u124 124),Z864,Z864⟩,⟨(R u117 Z1905 117),Z5579,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),(R Z6664 u40 40),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3858,(R Z7485 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4256 u26 26) u90 90),(R Z7681 u64 64),(R u68 Z164 68)⟩,⟨Z1125,(R Z5184 u124 124),Z1125,Z1125⟩,⟨Z2217,Z5990,Z2217,Z2217⟩,⟨(R u121 Z3038 121),(R Z6940 u40 40),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z384,(R Z4535 u103 103),(R Z7803 u40 40),Z384⟩,⟨Z1381,(R (R Z5328 u26 26) u90 90),Z1381,Z1381⟩,⟨(R (R Z2448 u103 103) u112 112),Z6309,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3384,Z7123,Z3384,Z3384⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4918 u15 15) u124 124),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u53 Z2724 53),Z6526,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,(R (R Z7282 u40 40) u64 64),Z3675,Z3675⟩⟩,⟨⟨Z945,(R Z5031 u15 15),Z945,Z945⟩,⟨Z1964,(R (R Z5695 u114 114) u124 124),Z1964,Z1964⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6710 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩,⟨Z3883,Z7526,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4090 u15 15),(R Z7582 u40 40),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5059,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5745 u103 103),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2914 57),Z6791,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4310 u26 26) u90 90),(R (R Z7735 u40 40) u95 95),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1176 u95 95),Z5218,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u48 Z2248 48),(R Z6066 u95 95),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3181 u64 64),(R Z7000 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4620,(R Z7837 u40 40),(R Z515 u15 15)⟩,⟨(R Z1472 u13 13),(R (R (R Z5368 u26 26) u90 90) u103 103),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2576,(R Z6378 u40 40),Z2576,Z2576⟩,⟨Z3488,(R Z7171 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4947 u15 15) u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1813 u103 103),Z5524,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2749 117),(R Z6570 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3761,Z7432,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4134,(R (R Z7622 u40 40) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5084 u26 26) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2164 106),(R Z5826 u114 114),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2935 121),Z6845,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4392,(R Z7756 u40 40),(R Z302 u15 15)⟩,⟨(R u96 Z1213 96),(R (R Z5265 u103 103) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u48 Z2350 48),Z6129,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3259 u95 95),(R Z7033 u64 64),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4678 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1566,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1566,Z1566⟩,⟨Z2662,Z6430,Z2662,Z2662⟩,⟨Z3547,Z7225,Z3547,Z3547⟩⟩,⟨⟨(R u96 Z792 96),(R Z4970 u15 15),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1857 68),(R Z5560 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2782 117),(R Z6632 u40 40),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3803,(R Z7458 u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4220,(R (R Z7659 u64 64) u95 95),(R u4 Z147 4)⟩,⟨Z1087,Z5134,Z1087,Z1087⟩,⟨(R u106 Z2186 106),(R Z5867 u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2999,(R Z6895 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z346 4),Z4500,(R (R Z7783 u40 40) u95 95),(R u4 Z346 4)⟩,⟨(R Z1282 u90 90),Z5308,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2404 48),(R Z6210 u40 40),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),(R Z4722 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5426,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2689,(R Z6489 u64 64),Z2689,Z2689⟩,⟨Z3632,(R Z7256 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5007 u15 15) u103 103),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1919 u103 103),(R Z5585 u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2822 53),(R (R Z6669 u40 40) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3862,(R Z7495 u40 40),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4272 u26 26) u90 90) u103 103),(R Z7687 u64 64),(R u68 Z168 68)⟩,⟨Z1129,Z5192,Z1129,Z1129⟩,⟨Z2222,(R Z6008 u40 40),Z2222,Z2222⟩,⟨Z3072,(R Z6958 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z415 65),(R Z4540 u103 103),Z7812,(R u65 Z415 65)⟩,⟨(R Z1390 u95 95),(R (R (R Z5334 u26 26) u90 90) u114 114),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6322,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3412,Z7134,Z3412,Z3412⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R Z4922 u15 15),(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨(R Z1737 u42 42),(R Z5482 u114 114),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u53 Z2728 53),Z6537,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3684,Z7290,Z3684,Z3684⟩⟩,⟨⟨Z954,(R Z5035 u15 15),Z954,Z954⟩,⟨Z1970,(R Z5705 u124 124),Z1970,Z1970⟩,⟨Z2894,(R Z6730 u64 64),Z2894,Z2894⟩,⟨(R Z3931 u103 103),(R Z7536 u95 95),(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31294 ok31294)
