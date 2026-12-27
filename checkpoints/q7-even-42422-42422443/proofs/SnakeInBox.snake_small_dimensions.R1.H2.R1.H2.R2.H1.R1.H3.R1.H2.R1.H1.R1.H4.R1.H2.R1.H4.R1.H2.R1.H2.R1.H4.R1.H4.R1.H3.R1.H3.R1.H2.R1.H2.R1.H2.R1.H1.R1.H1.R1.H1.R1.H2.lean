import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 936830092528189460) (lf 90117)) (node (lf 1035927981061849222) (lf 100067638165556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 1080966172667134010) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 1022407285701640218) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 14362386518) (lf 792718202986954778) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 17046683732) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 8855473095452583051340) (lf 48934106587159) (lf 48934106587159)) (node (lf 9224480056518695862450) (lf 124806918537272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 1080963975053443126) (lf 8560118002699601379364) (lf 14161191059)) (node (lf 101717040857240) (lf 138546787237934) (lf 101717040857240) (lf 101717040857240)) (node (lf 794711) (lf 1080989262411497556) (lf 794711) (lf 794711)) (node (lf 141304358887615) (lf 7674638245168773726220) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805747853) (lf 8053751815) (lf 1153040264211398712) (lf 10805747853)) (node (lf 918844288368394372) (lf 1135006070466052148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 9298240003512342544486) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473717) (lf 855780695753490446) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3539313) (lf 6789122477532624715798) (lf 1204359)) (node (lf 11879653541) (lf 12214452278) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 981886981401952314) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 1022424878290599968) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 16912539772) (lf 6789194540624220913696) (lf 1155085)) (node (lf 101716973625493) (lf 125359358771296) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270018969750) (lf 139646433132622) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523817079) (lf 124808529952848) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 112159246417996) (lf 855785096081768496) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1035947767908483118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321753) (lf 981902374564741206) (lf 6510321753) (lf 6510321753)) (node (lf 3293443) (lf 140746884349964) (lf 3293443) (lf 3293443))) (node (node (lf 1812127759) (lf 1008926172358901850) (lf 972880879779774524) (lf 1812127759)) (node (lf 1035945575395639430) (lf 1144013269855305780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 1044959917515800588) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 891817189354029070) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1220741) (lf 3416479) (lf 7305739397988488773654) (lf 1220741)) (node (lf 26941189349391) (lf 123157785346106) (lf 26941189349391) (lf 26941189349391)) (node (lf 1080987069898653896) (lf 1035940071326990412) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057660081) (lf 124805576359972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187857) (lf 126452763508782) (lf 855787294031314976) (lf 1187857)) (node (lf 11437512781245968597014) (lf 16912449656) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 123159866687688) (lf 1035953265466703950) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440295513) (lf 140752723771472) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3825410069) (lf 117656670355534) (lf 936845485690978352) (lf 3825410069)) (node (lf 139650796044470) (lf 8043600170231632674868) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709555343520) (lf 9372081014206750490710) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162383) (lf 7674521152677973508110) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 1080989263955099748) (lf 936857580318883910) (lf 12013838499)) (node (lf 14027399365) (lf 100063611879478) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 124804099964942) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 5903633724897170210836) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 1105966) (lf 972859989058846742) (lf 598033)) (node (lf 16107577512) (lf 688206) (lf 16107577512) (lf 16107577512)) (node (lf 981902380672499858) (lf 963882478497087564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 1022424879364341808) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 1008905281503756340) (lf 1153029267484344352) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 1008908577555300398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332555817037) (lf 117655797940308) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 7231790286609372577804) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 139646433083399) (lf 972881985465417784) (lf 3959644171)) (node (lf 13624713411) (lf 9371864822732938641460) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1135026961187274842) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326245) (lf 6789122473134578204686) (lf 3326245) (lf 3326245))) (node (node (lf 8412526037914533249156) (lf 1144052852877934716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504331) (lf 1035927977907241014) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 1022435872601735188) (lf 1941675) (lf 1941675)) (node (lf 3473755) (lf 7231952420594004721684) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548871) (lf 3260777) (lf 1153049057888632852) (lf 548871)) (node (lf 3825541159) (lf 12080283700) (lf 3825541159) (lf 3825541159)) (node (lf 1062963875027697860) (lf 981886979388637242) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177933) (lf 124807321698330) (lf 16175177933) (lf 16175177933))) (node (node (lf 2885787659) (lf 15033171975) (lf 1153022670011826202) (lf 2885787659)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (node (lf 5839052823) (lf 9372026965513663807564) (lf 5839052823) (lf 5839052823)) (node (lf 8121131093) (lf 140752723574840) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013756563) (lf 1144014369970962486) (lf 1153024869706203172) (lf 12013756563)) (node (lf 1531963) (lf 123151745450030) (lf 1531963) (lf 1531963)) (node (lf 6107619407) (lf 1080990361923141716) (lf 6107619407) (lf 6107619407)) (node (lf 1153061709118554302) (lf 7231952416195958210572) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 846764701211852940) (lf 139646903238740) (lf 936853188714823740) (lf 846764701211852940)) (node (lf 1026932878649892996) (lf 8265123228703135580212) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 1135039055815180400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 1153018271159943182) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3539315) (lf 7674566193072293806102) (lf 1335435)) (node (lf 15637815465) (lf 123157516910646) (lf 15637815465) (lf 15637815465)) (node (lf 62127843418129) (lf 8486511182484352008250) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 124805307924512) (lf 17114734831) (lf 17114734831))) (node (node (lf 1207006482650996740) (lf 100064484048942) (lf 7969786161343779700768) (lf 1207006482650996740)) (node (lf 134702859460757) (lf 139653010145376) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426882133) (lf 1035945568885194830) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 1022435875822960708) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 1008918475643289676) (lf 855787295105056816) (lf 118209782145171)) (node (lf 1548349) (lf 1026943867054456878) (lf 1548349) (lf 1548349)) (node (lf 6510288929) (lf 9371954913417183887446) (lf 6510288929) (lf 6510288929)) (node (lf 3383707) (lf 5903624714399380570126) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 1135026961925505114) (lf 972885284402954308) (lf 1318945)) (node (lf 5973286983) (lf 918834384776822838) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659625) (lf 1022401787338113038) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522881) (lf 1153029266276384782) (lf 3522881) (lf 3522881)))) (node (node (node (lf 122887) (lf 3539325) (lf 855787293360226326) (lf 122887)) (node (lf 91277957880799342247591950) (lf 12483231802) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1080987069898621072) (lf 1144026463994495052) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419117745) (lf 1022418281623388198) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5435957263) (lf 138547525812270) (lf 846764697050382368) (lf 5435957263)) (node (lf 105015777091735) (lf 837768490630152238) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008925627905540248) (lf 126451891093582) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164280) (lf 140752723837016) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5973155865) (lf 123154362794062) (lf 8560262124484747264048) (lf 5973155865)) (node (lf 4094107697) (lf 819754096281436212) (lf 4094107697) (lf 4094107697)) (node (lf 1859683) (lf 9298167939321234718810) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 1153003977508569102) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 1144039658738401380) (lf 8560262136579375169606) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 8855401025763917086774) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 1022399588717477908) (lf 909411) (lf 909411)) (node (lf 3211601) (lf 6789095454835348815892) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384583) (lf 12080701492) (lf 1153049058022850582) (lf 1384583)) (node (lf 1466419) (lf 15301640270) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 8486484170782192386124) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 124806381666352) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 98964972961844) (lf 7969930276531855818784) (lf 14027202705)) (node (lf 3825655861) (lf 981896874993221678) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605901) (lf 1026940568519524436) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050138345532) (lf 855766401967898636) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12550627467) (lf 119855693643860) (lf 7674728341350577111096) (lf 12550627467)) (node (lf 14161633475) (lf 1008905279020580916) (lf 14161633475) (lf 14161633475)) (node (lf 134705543946405) (lf 8855464099248444571744) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359023) (lf 7305631307199385174030) (lf 3359023) (lf 3359023))) (node (node (lf 56628540203047) (lf 13690830894) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140427) (lf 1144014369366933558) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958059) (lf 1022405086409916438) (lf 1958059) (lf 1958059)) (node (lf 3342685) (lf 8560117993903508357140) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 855768601662275606) (lf 548883)) (node (lf 7046766629) (lf 125356405981236) (lf 7046766629) (lf 7046766629)) (node (lf 1062962225558880396) (lf 1135009369000935482) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1022435873004388378) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 15436128358) (lf 1153049058291286042) (lf 11476770955)) (node (lf 33538930286613) (lf 139652339056726) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 117653516222542) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 1022431477239513148) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 102263507550266) (lf 8560081975002093977638) (lf 46732801155093)) (node (lf 11585104750433446215706) (lf 138546787287086) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 745551) (lf 131949449314388) (lf 745551) (lf 745551)) (node (lf 141304358904033) (lf 1153022669072302092) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 103364428988556) (lf 1026938371710943318) (lf 882808887232200764) (lf 103364428988556)) (node (lf 98531217785703672605851654) (lf 981883682867068980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 1022405085738827788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 7305739393590442262542) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3424633) (lf 1153009475603660822) (lf 1597603)) (node (lf 3959808043) (lf 12214796342) (lf 3959808043) (lf 3959808043)) (node (lf 101553901350691461164236816) (lf 8486529196882861523002) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 1022413883442593828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 8926117934) (lf 6936804522011184791584) (lf 1171471)) (node (lf 9002857885867424759956) (lf 138553766936676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 1144031961552699470) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798647) (lf 1022431477910601798) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870386017198214) (lf 1080976069681348684) (lf 104465416552496) (lf 963870386017198214)) (node (lf 8389107765) (lf 125352379449390) (lf 8389107765) (lf 8389107765)) (node (lf 53332555735073) (lf 8855473100950141190230) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260681) (lf 5682272792713718054926) (lf 3260681) (lf 3260681))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 118760007237720) (lf 15100813457)) (node (lf 7047028805) (lf 100061195911222) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 1022413881966198798) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 1153030365788028942) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 3441023) (lf 882809990636142614) (lf 1171591)) (node (lf 3288719401) (lf 13690896460) (lf 3288719401) (lf 3288719401)) (node (lf 6107603027) (lf 1026932871938080844) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107209818288) (lf 936839988602601510) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288604689) (lf 837768495663366196) (lf 936853186835775520) (lf 3288604689)) (node (lf 105015642841239) (lf 98964099989550) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584816600607743361050) (lf 1135039055815114830) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024123) (lf 140753059471464) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 131950455947342) (lf 1153049059767681072) (lf 14563877015)) (node (lf 175925887434800) (lf 8264979113515059462196) (lf 175925887434800) (lf 175925887434800)) (node (lf 1876195) (lf 9371972930014716657754) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 855768601125404686) (lf 3162391) (lf 3162391))) (node (node (lf 10773348921001831055364) (lf 1135033558995271782) (lf 972891874896052304) (lf 10773348921001831055364)) (node (lf 5167996995) (lf 8486484158687564480566) (lf 5167996995) (lf 5167996995)) (node (lf 811051) (lf 1022408384810631188) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 6936696429023057936404) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384581) (lf 12483338298) (lf 7231844337501482516506) (lf 1384581)) (node (lf 3959873587) (lf 17046683726) (lf 3959873587) (lf 3959873587)) (node (lf 64327672045637) (lf 9371927886321861476428) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023651) (lf 1022420481854636088) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 837769595174993974) (lf 972865486616985632) (lf 1812111379)) (node (lf 8120639541) (lf 5637783598) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556749) (lf 1135026961187029076) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445872513900345131196) (lf 6789122472035066576908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120409073868939) (lf 125351037140999) (lf 1153029269094957112) (lf 120409073868939)) (node (lf 55530505150531) (lf 1144013269854961716) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003056068993060733092) (lf 9372081019704308629600) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522863) (lf 8560009904213916385294) (lf 3522863) (lf 3522863))) (node (node (lf 100616656707747) (lf 14630469678) (lf 100616656707747) (lf 100616656707747)) (node (lf 51132458639373) (lf 8265060181606887161914) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056363) (lf 1022420479572934678) (lf 2056363) (lf 2056363)) (node (lf 3490145) (lf 7969840197942238478356) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 7969687076654419230742) (lf 1204357)) (node (lf 11342766245) (lf 138550545711156) (lf 11342766245) (lf 11342766245)) (node (lf 5436465167) (lf 8855401027962940342330) (lf 5436465167) (lf 5436465167)) (node (lf 7584210991) (lf 1022408385615937568) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 983045) (lf 6789149504627947126816) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 131956025983066) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270019068102) (lf 126450682986574) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980549861) (lf 140752723607612) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981059645284720644) (lf 1144016568994218042) (lf 828753597075750950) (lf 10182981059645284720644)) (node (lf 105016045559963) (lf 1135024762163740718) (lf 105016045559963) (lf 105016045559963)) (node (lf 1040471) (lf 139646433427540) (lf 1040471) (lf 1040471)) (node (lf 141304291786976) (lf 7969876222341210996748) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 270363) (lf 1080981567373705302) (lf 1153030368875036732) (lf 270363)) (node (lf 963880284776317062) (lf 9371954894725486215220) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454227497) (lf 1022424876948422668) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 1153022669206519822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 172037) (lf 3187075) (lf 7674638250666331865110) (lf 172037)) (node (lf 12550758563) (lf 12482887738) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556881) (lf 9372080998813587701818) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312604388730732592) (lf 1022425978070679588) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 79174434898054) (lf 117656670355502) (lf 7969822190140798730272) (lf 79174434898054)) (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 119854821228622) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783927) (lf 140752723689542) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797335) (lf 1144026464464650316) (lf 882802290162434096) (lf 2214797335)) (node (lf 16980091061) (lf 139646433427502) (lf 16980091061) (lf 16980091061)) (node (lf 123709622460577) (lf 9298239994716249522262) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244301) (lf 6936651389728249266190) (lf 3244301) (lf 3244301))) (node (node (lf 3422855203) (lf 1144037459580928096) (lf 8560262135479863541828) (lf 3422855203)) (node (lf 13490512069) (lf 1135007169977630774) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 1022425976594284558) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162439) (lf 1153040261392826382) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204807) (lf 8926167047) (lf 140750240268310) (lf 204807)) (node (lf 7583703081) (lf 125358016593996) (lf 7583703081) (lf 7583703081)) (node (lf 14430134467) (lf 1135019264605585484) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 1044959919260631078) (lf 958515) (lf 958515))) (node (node (lf 10805715087) (lf 98961684070407) (lf 140750240350240) (lf 10805715087)) (node (lf 135801968320663) (lf 1008906378532012078) (lf 135801968320663) (lf 135801968320663)) (node (lf 137453651968154) (lf 1144052852273938510) (lf 137453651968154) (lf 137453651968154)) (node (lf 2072827) (lf 6493893502061884063756) (lf 2072827) (lf 2072827))) (node (node (lf 12416458905) (lf 9060679758) (lf 7969840217733447778360) (lf 12416458905)) (node (lf 1597507) (lf 918833285667848244) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 9371981937213971415130) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 8559982882616152113166) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436579) (lf 1144040758250029158) (lf 1044953867785830488) (lf 125906229436579)) (node (lf 13758980291) (lf 8412724203990356328502) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 1022424877485293588) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 6789140490831622602772) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646737) (lf 1089614) (lf 1153012774407028762) (lf 1646737)) (node (lf 92484965266054652776169490) (lf 15301640276) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974708232082422267924) (lf 9298167931624653324364) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056403) (lf 972878681226281016) (lf 2056403) (lf 2056403))) (node (node (lf 5570256915) (lf 100064484294710) (lf 1153049058693939232) (lf 5570256915)) (node (lf 101717107974313) (lf 125351037091886) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523620443) (lf 123153356161108) (lf 8523620443) (lf 8523620443)) (node (lf 2089087) (lf 7674584201973245181964) (lf 2089087) (lf 2089087))) (node (node (lf 12684894363) (lf 131950321729620) (lf 7969930289725995352120) (lf 12684894363)) (node (lf 97926681079912863791333380) (lf 1026919677798547508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 9298240002412830916708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309875) (lf 7305658328797149446158) (lf 3309875) (lf 3309875))) (node (node (lf 819747502366670982) (lf 16107044910) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114897932) (lf 102260219166778) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 1022435872735952918) (lf 7584194661) (lf 7584194661)) (node (lf 3424613) (lf 972881983049498644) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 1153035863748902932) (lf 548869)) (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 102262635085882) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 1022413882771505178) (lf 8389501005) (lf 8389501005))) (node (node (lf 1138699) (lf 14630821978) (lf 1153018271965249562) (lf 1138699)) (node (lf 12550856883) (lf 119861129461846) (lf 12550856883) (lf 12550856883)) (node (lf 5973401671) (lf 1035940072535146572) (lf 5973401671) (lf 5973401671)) (node (lf 2007157) (lf 101163324899384) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 100064484589622) (lf 1153022670682914852) (lf 10403111059)) (node (lf 833265998702641304) (lf 139646433083438) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8523620431) (lf 125352379449428) (lf 8523620431) (lf 8523620431)) (node (lf 1153061709118619886) (lf 792710506405560332) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12684894357) (lf 9060679764) (lf 1044936275599786040) (lf 12684894357)) (node (lf 8412634141899923931268) (lf 1144013269855010868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 1135033558257041510) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522869) (lf 7305703364793423233038) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3359091) (lf 6936696430122569564182) (lf 1335431)) (node (lf 12416524453) (lf 12214501430) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434573) (lf 9298140900131284402234) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 1022425977802244128) (lf 8523735087) (lf 8523735087))) (node (node (lf 1206973497100812292) (lf 17046741118) (lf 855780696961450016) (lf 1206973497100812292)) (node (lf 134702591025317) (lf 131956428636256) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 981902372551442510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147495) (lf 12751495260) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 963882479369502796) (lf 828759094633889840) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 1080983764853276718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321745) (lf 9298140915524447191126) (lf 6510321745) (lf 6510321745)) (node (lf 3416479) (lf 1153049057351761932) (lf 3416479) (lf 3416479))) (node (node (lf 221207) (lf 1035947770123173978) (lf 1153040264479834172) (lf 221207)) (node (lf 1646665) (lf 9372080995515052818484) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 140752723214348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440961) (lf 936853185627815950) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1351813) (lf 3441021) (lf 7969822184643240591382) (lf 1351813)) (node (lf 26941189316623) (lf 125356808634426) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229187940496) (lf 1080976068271784012) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303419314385) (lf 1044959919126413348) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1140973581) (lf 131950455947310) (lf 7231970441589584003104) (lf 1140973581)) (node (lf 11437512780695877238806) (lf 17046683768) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008925627905540248) (lf 1080989262411497550) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66528440295481) (lf 118753900331096) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5972893717) (lf 117656804573262) (lf 8560226095687728234544) (lf 5972893717)) (node (lf 139650796044470) (lf 8264961099116549947444) (lf 139650796044470) (lf 139650796044470)) (node (lf 140752589619360) (lf 8412724223781565628506) (lf 140752589619360) (lf 140752589619360)) (node (lf 3244303) (lf 7969669057857863204878) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 125352379449351) (lf 8560226107782356140102) (lf 11476983971)) (node (lf 14564270277) (lf 1135007169977679926) (lf 14564270277) (lf 14564270277)) (node (lf 1007725) (lf 1044959917650018318) (lf 1007725) (lf 1007725)) (node (lf 3440973) (lf 6789077440436839301140) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605869320014184452) (lf 12080021509) (lf 8560262110191096102934) (lf 79791760605869320014184452)) (node (lf 16107577488) (lf 14362001486) (lf 16107577488) (lf 16107577488)) (node (lf 51133264076883) (lf 9298122895628379537484) (lf 51133264076883) (lf 51133264076883)) (node (lf 679987) (lf 1022425978875985968) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 1026919680013271092) (lf 7674737335355692335136) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 1135009369000722478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 1135024762163740756) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347548) (lf 7674512144379207122956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6107389979) (lf 139647037456462) (lf 104465953423416) (lf 6107389979)) (node (lf 14161584323) (lf 98961684283444) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644037) (lf 1144034160576233562) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162407) (lf 6936696425724523053070) (lf 3162407) (lf 3162407))) (node (node (lf 1026919682161262724) (lf 12080021550) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 981896882577490058) (lf 9298194941127789690934) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958115) (lf 124804502618132) (lf 1958115) (lf 1958115)) (node (lf 3490139) (lf 7674674278363839266836) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 5903651740395191353366) (lf 155659)) (node (lf 7046766631) (lf 117659824472116) (lf 7046766631) (lf 7046766631)) (node (lf 936861435992506508) (lf 1008908577555513402) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484325) (lf 1022424877887946778) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812062219) (lf 15033491552) (lf 1153024869035114522) (lf 1812062219)) (node (lf 12550824083) (lf 131955757547606) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1135019264605880396) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131061) (lf 140749837393976) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 918836587491065914) (lf 7674728330355460833316) (lf 14161240211)) (node (lf 32439015923739) (lf 126450682986542) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523571287) (lf 126451891093588) (lf 8523571287) (lf 8523571287)) (node (lf 1148555360443678910) (lf 7674674273965792755724) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 87971266199692) (lf 139646433132551) (lf 104466221858876) (lf 87971266199692)) (node (lf 1630279) (lf 8412697181293080428596) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1022395190134030348) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 6936804512115580141582) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3252619) (lf 7969714098252183502870) (lf 1597579)) (node (lf 15637881001) (lf 125356540198966) (lf 15637881001) (lf 15637881001)) (node (lf 101553310987325458780586000) (lf 8855446063959214129210) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 1044959918857977888) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758472331) (lf 100064618266670) (lf 792721501521838112) (lf 13758472331)) (node (lf 134702322458773) (lf 126459138850916) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 1080981565829988430) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800663) (lf 124807723843652) (lf 8523800663) (lf 8523800663))) (node (node (lf 819738705199775878) (lf 1008918475777507404) (lf 7969840213335401267248) (lf 819738705199775878)) (node (lf 4094124085) (lf 1135030259721961518) (lf 4094124085) (lf 4094124085)) (node (lf 6510223393) (lf 8486529212276024311894) (lf 6510223393) (lf 6510223393)) (node (lf 3178761) (lf 855765302590472206) (lf 3178761) (lf 3178761))) (node (node (lf 270361) (lf 1144034160575987719) (lf 107764890959940) (lf 270361)) (node (lf 7047028807) (lf 918834385179476022) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 1022405085873045518) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 7674737325460087685134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3359103) (lf 7305757412386998288406) (lf 188423)) (node (lf 11142328842871013457934) (lf 138550948364346) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8855446076609772716176) (lf 963882476215369804) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107210014928) (lf 124807321796646) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214731789) (lf 139646903238702) (lf 8560136014899087638560) (lf 2214731789)) (node (lf 135802505339063) (lf 98961684070446) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866572952) (lf 1135033558256894030) (lf 123159866572952) (lf 123159866572952)) (node (lf 13872496543863466033208) (lf 127558583386204) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893333) (lf 125353251864654) (lf 1153040263674527792) (lf 10268893333)) (node (lf 4094107681) (lf 9297978767246163886132) (lf 4094107681) (lf 4094107681)) (node (lf 827491) (lf 9371954915616207143002) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 5903651735997144842254) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1080990363332509798) (lf 1153040265150922822) (lf 1351717)) (node (lf 15638143177) (lf 963870383869182006) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 1022401787740766228) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 6051252713483388846100) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646727) (lf 12214902838) (lf 6493974574551758274586) (lf 1646727)) (node (lf 3691421747) (lf 16107044942) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076869) (lf 8855419052257054507084) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007267) (lf 1044959919931719728) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252850316) (lf 98964099989511) (lf 936836689597956128) (lf 7674638256168252850316)) (node (lf 66524279136309) (lf 1080976068271767598) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767885) (lf 1035947767908483156) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852565098911132447113276) (lf 6493947545257412608012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111115) (lf 119855827861588) (lf 7969876246530466807864) (lf 14698111115)) (node (lf 8338874188302428700867) (lf 1035926877187457076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 8855473106447699329120) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 7674566188674247294990) (lf 3408175) (lf 3408175))) (node (node (lf 88858040197222780681601030) (lf 639022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140421) (lf 918836583800078394) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 1022407285433204758) (lf 1859787) (lf 1859787)) (node (lf 3244383) (lf 1153022669609173012) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 7231817313704694988822) (lf 548899)) (node (lf 3825606697) (lf 126455917625396) (lf 3825606697) (lf 3825606697)) (node (lf 1062963875027648652) (lf 1144016568389894202) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211047) (lf 124804905271322) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 16107217008) (lf 6789140497428692369440) (lf 13624254603)) (node (lf 31339638464533) (lf 123159932829786) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 119852807913550) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564565) (lf 1022435875286089788) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182836929063844724740) (lf 1026922978548154426) (lf 1153018272770555942) (lf 10182836929063844724740)) (node (lf 94905178115550791936065562) (lf 139646433132590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1040475) (lf 1135039055815114836) (lf 1040475) (lf 1040475)) (node (lf 141304224686305) (lf 7969840193544191967244) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 103364831641740) (lf 1026938369496236039) (lf 8560172059089269456956) (lf 103364831641740)) (node (lf 98531217821732469624815622) (lf 9371927873127721943092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 1022413881831981068) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391803) (lf 7674674275065304383502) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 1153012774138593302) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 138550679928886) (lf 3154468875) (lf 3154468875)) (node (lf 123709085556937) (lf 9371972912422530613306) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 1022418281489170468) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154255887) (lf 5234868231) (lf 855785095008026656) (lf 3154255887)) (node (lf 9002839869819446395028) (lf 139653278580836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769369) (lf 1008926169741606990) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986667575) (lf 1022435875957178438) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 112159112495180) (lf 1044939578966605872) (lf 963870385950048390)) (node (lf 12685107381) (lf 1080990361923141678) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 1035945570093285462) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 5903633721598635327502) (lf 3293449) (lf 3293449))) (node (node (lf 123156108083344) (lf 1035951068658057312) (lf 17181425756) (lf 123156108083344)) (node (lf 5973352521) (lf 963870381587415094) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110461640) (lf 1022418280012775438) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260741) (lf 936826793993306126) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3473791) (lf 936853186164686870) (lf 1237127)) (node (lf 3288719377) (lf 117661435084876) (lf 3288719377) (lf 3288719377)) (node (lf 6107586627) (lf 1035940071327039564) (lf 6107586627) (lf 6107586627)) (node (lf 9445818464106941382832) (lf 1022431475763118118) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5436088337) (lf 918833288956182580) (lf 972881983854805024) (lf 5436088337)) (node (lf 100617327796375) (lf 100060793061422) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 1144046255204073550) (lf 120410684874907) (lf 120410684874907)) (node (lf 1040507) (lf 5534662810227242549260) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 8053702661) (lf 855787295641927736) (lf 10805780629)) (node (lf 175925887434784) (lf 8486340042399976734772) (lf 175925887434784) (lf 175925887434784)) (node (lf 1892579) (lf 8855473103149164445786) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 7231817309306648477710) (lf 3211543) (lf 3211543))) (node (node (lf 88255274414891845003001860) (lf 1144040757645852677) (lf 1153040265822011472) (lf 88255274414891845003001860)) (node (lf 6107537483) (lf 981884782378696758) (lf 6107537483) (lf 6107537483)) (node (lf 1007659) (lf 1022413882368851988) (lf 1007659) (lf 1007659)) (node (lf 3490133) (lf 855771900062990356) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646725) (lf 12483354682) (lf 7969714100451206758426) (lf 1646725)) (node (lf 3691405347) (lf 14362001492) (lf 3691405347) (lf 3691405347)) (node (lf 51132995510293) (lf 8412724216084984234060) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 1022424879901212728) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 918834388467810358) (lf 1153040262600785952) (lf 3422724115)) (node (lf 8120639529) (lf 117653516173358) (lf 8120639529) (lf 8120639529)) (node (lf 12839366271999406669900) (lf 1144034160575987796) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1153060609606975676) (lf 855771899526119436) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 981886983751221386) (lf 125353386082388) (lf 7674737348549831868472) (lf 981886983751221386)) (node (lf 55531042054213) (lf 963869282075836468) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1035953266674679908) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 1153009475066789902) (lf 3211569) (lf 3211569))) (node (node (lf 127004935774371) (lf 15033172014) (lf 127004935774371) (lf 127004935774371)) (node (lf 100344827939109294114947140) (lf 8855355991966666555450) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1663147) (lf 1022424877619511318) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 846758099980615700) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 693636812161368086) (lf 1335429)) (node (lf 11879653543) (lf 139650057355316) (lf 11879653543) (lf 11879653543)) (node (lf 5302181903) (lf 9371909862027747311674) (lf 5302181903) (lf 5302181903)) (node (lf 8523735143) (lf 1022413883174158368) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476885643) (lf 1089656) (lf 855775199403229216) (lf 11476885643)) (node (lf 93091568025196665124454420) (lf 14630715482) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972895731106496662) (lf 131948912214094) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549813) (lf 140754334220348) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 112159112151116) (lf 8560118003799113007142) (lf 12147925139)) (node (lf 105015911276699) (lf 1144031961552699438) (lf 105015911276699) (lf 105015911276699)) (node (lf 1040463) (lf 1144052852273938516) (lf 1040463) (lf 1040463)) (node (lf 141304157569248) (lf 8560172032700990390284) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 2214780943) (lf 117656804851798) (lf 7969930291925018607676) (lf 2214780943)) (node (lf 1035937878814244998) (lf 8486529193584326639668) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 1022431474018287628) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 855787292823355406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 303109) (lf 3219847) (lf 792716003963699222) (lf 303109)) (node (lf 12550758539) (lf 12482936890) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 112155823816780) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363537) (lf 936838889090973732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 79174434898054) (lf 123154228576302) (lf 828750298540867616) (lf 79174434898054)) (node (lf 31339772698647) (lf 16107110512) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048137830297449857048) (lf 1135026961187029070) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781975) (lf 1022435876628267088) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 1144026464598868044) (lf 1153029268558086192) (lf 3825410071)) (node (lf 138551150198964) (lf 819754093462863924) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345441441) (lf 9372026971011221946454) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260685) (lf 855766402102116366) (lf 3260685) (lf 3260685))) (node (node (lf 3422871587) (lf 1144037459715145824) (lf 1153040265016705092) (lf 3422871587)) (node (lf 14027399367) (lf 1144014369366589494) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110232232) (lf 936826794463068174) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227975) (lf 140747018567694) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598023) (lf 123154228576263) (lf 7674737329858134196246) (lf 598023)) (node (lf 7583703057) (lf 131955086458956) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 1144026463994544204) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 140752723427366) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 98965106884660) (lf 7305793446681575456800) (lf 11879456911)) (node (lf 7010591510958326464662) (lf 1035927976698888238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 981902372551442516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089211) (lf 855762003921321996) (lf 2089211) (lf 2089211))) (node (node (lf 14563942553) (lf 138547391594574) (lf 846777891189915704) (lf 14563942553)) (node (lf 4765294659) (lf 8043699249423435006004) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1080983765390327898) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 1153006176531857422) (lf 3227941) (lf 3227941))) (node (node (lf 125906229469349) (lf 138547391594616) (lf 140751984623704) (lf 125906229469349)) (node (lf 14698520779) (lf 8855446061760190873654) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 1022425976996937748) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 7674584206371291693076) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384601) (lf 1105998) (lf 6789194537325686030362) (lf 1384601)) (node (lf 12282405043) (lf 16107044948) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 8486529206778466173004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859795) (lf 1022435875017654328) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 981884783251111990) (lf 792723700545093668) (lf 10134659219)) (node (lf 101717107974297) (lf 126450682937390) (lf 101717107974297) (lf 101717107974297)) (node (lf 794715) (lf 1135030259721961556) (lf 794715) (lf 794715)) (node (lf 1720444884832141422) (lf 6789194529629104635916) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10403094669) (lf 131948912214023) (lf 936849883737489464) (lf 10403094669)) (node (lf 97926681115941660810297348) (lf 1035926877187506228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 9372026978707803340900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 7674593210272011567118) (lf 3375413) (lf 3375413))) (node (node (lf 1035920284480454790) (lf 983086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 963872580610670650) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389533805) (lf 124804636835862) (lf 8389533805) (lf 8389533805)) (node (lf 3457381) (lf 104463537504276) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 90119) (lf 3457383) (lf 1153040261795479572) (lf 90119)) (node (lf 2751782949) (lf 112162266251316) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 1135009369000886330) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 1022418280818081818) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 14630838362) (lf 7969822186842263846938) (lf 1006739467)) (node (lf 12282388643) (lf 123159664394326) (lf 12282388643) (lf 12282388643)) (node (lf 5973401623) (lf 9371981929517390020684) (lf 5973401623) (lf 5973401623)) (node (lf 8389599349) (lf 1044959920468590648) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 100064618807350) (lf 7674692301558441803812) (lf 12013723795)) (node (lf 101717040758936) (lf 117653516222510) (lf 101717040758936) (lf 101717040758936)) (node (lf 794703) (lf 1135032458745249876) (lf 794703) (lf 794703)) (node (lf 9445881521099734106302) (lf 1153018271025725452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684894349) (lf 138547391594580) (lf 140749837140024) (lf 12684894349)) (node (lf 1026930679425286276) (lf 963869284357554228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 1144040757646000230) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359031) (lf 7674638246268285353998) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3391859) (lf 855771900197208086) (lf 1597575)) (node (lf 15637749925) (lf 117659958689846) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192783) (lf 9371927876426256826426) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 1022431475360464928) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797105876965343236) (lf 17046757502) (lf 7231916398394055458848) (lf 9887797105876965343236)) (node (lf 134702591025301) (lf 15033368672) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1008923970718318670) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 1022425980218163268) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 963882479503720524) (lf 8560118009296671146032) (lf 84023517546404981246148614)) (node (lf 9224218816401005428890) (lf 119854821228590) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321697) (lf 9371927891819419615318) (lf 6510321697) (lf 6510321697)) (node (lf 3514795) (lf 5534689832924518449166) (lf 3514795) (lf 3514795))) (node (node (lf 221199) (lf 1080983766396960858) (lf 140750105575484) (lf 221199)) (node (lf 4899528773) (lf 8264979114614571089974) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 1022398488803180558) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473729) (lf 104463134851086) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1613957) (lf 3473789) (lf 828744800982728726) (lf 1613957)) (node (lf 61026184060943) (lf 126456320278586) (lf 61026184060943) (lf 61026184060943)) (node (lf 1080978823225868432) (lf 112158239735884) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419314353) (lf 140752723410980) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214731791) (lf 8926461998) (lf 7674692299359418548256) (lf 2214731791)) (node (lf 105015777091763) (lf 139654889193596) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159866687640) (lf 125352379449422) (lf 123159866687640) (lf 123159866687640)) (node (lf 66527500640313) (lf 124809066020952) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825475609) (lf 119855827861582) (lf 1153035865627951152) (lf 3825475609)) (node (lf 17047216314) (lf 8486322028001467220020) (lf 17047216314) (lf 17047216314)) (node (lf 140752589553824) (lf 8486511200076538052698) (lf 140752589553824) (lf 140752589553824)) (node (lf 3178773) (lf 675618015605342222) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 1135032459483644004) (lf 1153035867104346182) (lf 12013854883)) (node (lf 15638012101) (lf 1144014369366638646) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 140752723230734) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 855766402504769556) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187975) (lf 12080685108) (lf 1153040261929697302) (lf 1187975)) (node (lf 131953274978448) (lf 14630469710) (lf 131953274978448) (lf 131953274978448)) (node (lf 48933972369477) (lf 8265123241897275113548) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395718072385586) (lf 1022431476434206768) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 1035926879402246196) (lf 8560181050895361425440) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 112155421147182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 1144031961552699476) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020088513050675347516) (lf 5903633720499123699724) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550627475) (lf 117656670355540) (lf 1044939579503476792) (lf 12550627475)) (node (lf 13624729795) (lf 963869282075787316) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 9372081016405773746266) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309863) (lf 855771899660337166) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682362613892) (lf 12214255662) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1679437) (lf 9371981917422762115126) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 1044959918052671508) (lf 2056431) (lf 2056431)) (node (lf 3539291) (lf 7969822183543728963604) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 6493947550754970746902) (lf 548875)) (node (lf 3288670245) (lf 119858847760436) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 1080966172667183162) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 1022425977399590938) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 15301640197) (lf 140750240301082) (lf 9597722763)) (node (lf 1482805) (lf 14362280022) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1144026463994839116) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 1022424880169648188) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 102263507501114) (lf 6789194543922755797030) (lf 7748434236364146507923)) (node (lf 11585104750433446281258) (lf 131948912214062) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 745559) (lf 1135033558256894036) (lf 745559) (lf 745559)) (node (lf 141304359002353) (lf 828739303424589836) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 103364831690900) (lf 139647037456468) (lf 140750240579644) (lf 103364831690900)) (node (lf 56630687948871) (lf 8486484157588052852788) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1022399588180606988) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522871) (lf 855785093800067086) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3375481) (lf 720658409925640214) (lf 1335443)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 9298167921729048674362) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 140752723378208) (lf 1974385) (lf 1974385))) (node (node (lf 13758505101) (lf 102263507337262) (lf 8560081971703559094304) (lf 13758505101)) (node (lf 6936804533563976614036) (lf 131956697071716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 117655797940302) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 1044959921273897028) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 1026932874152804428) (lf 1153024870511509552) (lf 963853893275631750)) (node (lf 8389107771) (lf 1035953265466703918) (lf 8389107771) (lf 8389107771)) (node (lf 53332555800657) (lf 8855464093750886432854) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211529) (lf 666610816350584846) (lf 3211529) (lf 3211529))) (node (node (lf 794657) (lf 1144034161180262490) (lf 140750643249220) (lf 794657)) (node (lf 5436416069) (lf 7896125297933001785398) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 1022407284896333838) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359043) (lf 891790797719519246) (lf 3359043) (lf 3359043)))) (node (node (node (lf 319495) (lf 3383707) (lf 7969840199041750106134) (lf 319495)) (node (lf 11142328842871013425166) (lf 139650460008506) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728595) (lf 981896874993287244) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 1022424878693253158) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473613) (lf 139647037456430) (lf 1153024869437767712) (lf 3288473613)) (node (lf 101717107859607) (lf 981883680853491758) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1144040757645852750) (lf 1794139) (lf 1794139)) (node (lf 13872496543862660726840) (lf 17181728860) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805780631) (lf 126452897726542) (lf 1044931877553274928) (lf 10805780631)) (node (lf 4094042145) (lf 9371765743541136310324) (lf 4094042145) (lf 4094042145)) (node (lf 843875) (lf 8486529214475047567450) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 6493947546356924235790) (lf 3293461) (lf 3293461))) (node (node (lf 55528894308389) (lf 1080990363466727526) (lf 140750776664134) (lf 55528894308389)) (node (lf 1663051) (lf 8265123229802647207990) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 1022405086275698708) (lf 909355) (lf 909355)) (node (lf 3342673) (lf 6493974571253223391252) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187973) (lf 12214919222) (lf 6789122479731647971354) (lf 1187973)) (node (lf 3959857203) (lf 983118) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076821) (lf 981896877006602316) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007251) (lf 140752723509296) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 1144013270325116980) (lf 8560226086891635212320) (lf 1204243)) (node (lf 8120639543) (lf 112158239719470) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 1080983764853276756) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 6051252709085342334988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698373275) (lf 123154228576340) (lf 882806688208945208) (lf 14698373275)) (node (lf 1613893) (lf 98964100202548) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 9298194964217533874272) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 7969714093854136991758) (lf 3440943) (lf 3440943))) (node (node (lf 88859811084653856798556166) (lf 688174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 918836584202731578) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 1022413882503069718) (lf 1859755) (lf 1859755)) (node (lf 3277151) (lf 7231970434992514236436) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 7305604289999667413014) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 131953475846196) (lf 7046832169) (lf 7046832169)) (node (lf 5436465223) (lf 8043744288718243676218) (lf 5436465223) (lf 5436465223)) (node (lf 8523751535) (lf 1044959918455324698) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403045515) (lf 16107044871) (lf 6936714450018637217824) (lf 10403045515)) (node (lf 33538661720085) (lf 125358956118106) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 123151745450062) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 124807186972732) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981044251920580612) (lf 102263507845178) (lf 855785095410679846) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 1080981565829988398) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523538511) (lf 1144046255204073556) (lf 8523538511) (lf 8523538511)) (node (lf 141304291885296) (lf 8560136003903971360780) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 2214813719) (lf 1026938371845161046) (lf 1153029269363392572) (lf 2214813719)) (node (lf 98531217821735768226848774) (lf 8412724202890844700724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 1022418279878557708) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 828740402936217614) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3473785) (lf 6789194535126662774806) (lf 1089541)) (node (lf 3959775267) (lf 139650191573046) (lf 3959775267) (lf 3959775267)) (node (lf 132505178579145) (lf 1080966173204283450) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992432) (lf 1022420480512458788) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5301985295) (lf 8926167086) (lf 7231952427191074488352) (lf 5301985295)) (node (lf 9002857884217955877012) (lf 131956831289446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 1035947767908483150) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783975) (lf 124807858061382) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 112159246712908) (lf 140750240481328) (lf 1253401)) (node (lf 139100906021045) (lf 126451891093550) (lf 139100906021045) (lf 139100906021045)) (node (lf 12986944727638820388896) (lf 9298194958719975735382) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326217) (lf 6493929531958414721038) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 123154228772960) (lf 8560181070686570725444) (lf 2617548835)) (node (lf 7047094345) (lf 981884780365332534) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461608) (lf 1022420479036063758) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293509) (lf 8560226076996030562318) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 3539327) (lf 104463671722006) (lf 1368199)) (node (lf 7583703087) (lf 119860458373196) (lf 7583703087) (lf 7583703087)) (node (lf 6107586579) (lf 1080976068271833164) (lf 6107586579) (lf 6107586579)) (node (lf 9445818463007429755056) (lf 1022435873809694758) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5436219409) (lf 98964972617780) (lf 104464342810656) (lf 5436219409)) (node (lf 105015642742935) (lf 100061195714606) (lf 105015642742935) (lf 105015642742935)) (node (lf 137453652033738) (lf 138546787582030) (lf 137453652033738) (lf 137453652033738)) (node (lf 1007707) (lf 5903597691702104670220) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 8926462030) (lf 7231970454783723536440) (lf 12416393365)) (node (lf 175925887369248) (lf 9371783757939645825076) (lf 175925887369248) (lf 175925887369248)) (node (lf 1859779) (lf 1035947769116541018) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 7969687072256372719630) (lf 3326231) (lf 3326231))) (node (node (lf 99517145063587) (lf 1144040758115811430) (lf 140751447752784) (lf 99517145063587)) (node (lf 6107553867) (lf 9298140897932261146678) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1022418280415428628) (lf 614443) (lf 614443)) (node (lf 3178841) (lf 7674566191972782178324) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253521) (lf 13691297868) (lf 720660608948895770) (lf 1253521)) (node (lf 3959840803) (lf 14630469716) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632900) (lf 8855446073854818779212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 936849884207251512) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 918834388602028086) (lf 1044923081460252704) (lf 1812127763)) (node (lf 8120639513) (lf 119852807864366) (lf 8120639513) (lf 8120639513)) (node (lf 6510305367) (lf 1026943867054456916) (lf 6510305367) (lf 6510305367)) (node (lf 1153060609606910140) (lf 8560009903114404757516) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10805797013) (lf 126452897726548) (lf 7969885253729721565240) (lf 10805797013)) (node (lf 55531042086981) (lf 981883680853753908) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 9298194966416557129828) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 6789140487533087719438) (lf 3309873) (lf 3309873))) (node (node (lf 127005875314855) (lf 15301640238) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947084) (lf 9298077849736501100602) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023323630321834) (lf 1022425977131155478) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375461) (lf 1153024868632461332) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1153006177068728342) (lf 1597573)) (node (lf 12416524455) (lf 102266795671606) (lf 12416524455) (lf 12416524455)) (node (lf 100949364581849158054887438) (lf 8265123232001670463546) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927759) (lf 1022418281220735008) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624369291) (lf 1106040) (lf 7674593220167616217120) (lf 13624369291)) (node (lf 103916265447589) (lf 138553095848026) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 8053751886) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443547829) (lf 124807724646468) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 112159246368844) (lf 1153022670817132582) (lf 12147957909)) (node (lf 105015911211163) (lf 1008926169741606958) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357932333449294) (lf 8265123247394833252438) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 3162371) (lf 1153029266142167052) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 1144031961552699399) (lf 8560226102284798001212) (lf 270359)) (node (lf 8486466154191170060422) (lf 9371972909123995729972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 1022435872064864268) (lf 66527500738601) (lf 66527500738601)) (node (lf 3350935) (lf 1153024868229808142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 565253) (lf 3375485) (lf 1153018271696814102) (lf 565253)) (node (lf 102266058326154) (lf 117660227125306) (lf 102266058326154) (lf 102266058326154)) (node (lf 132506252353737) (lf 981896874993238092) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 1022431475628900388) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9664848006) (lf 123154362794030) (lf 8560118000500578123808) (lf 9664848006)) (node (lf 11437512781245968695334) (lf 138554572243056) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123709622509769) (lf 1144034160575987790) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781943) (lf 124808529150032) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893719) (lf 8926167118) (lf 7674737344151785357360) (lf 5972893719)) (node (lf 140200551866551) (lf 819754093865517108) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345375905) (lf 1135024762164019286) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293453) (lf 7231799294908138962958) (lf 3293453) (lf 3293453))) (node (node (lf 11208532131) (lf 1035953267681312868) (lf 140750642446404) (lf 11208532131)) (node (lf 14564270279) (lf 1026920777310175286) (lf 14564270279) (lf 14564270279)) (node (lf 1080992018976014504) (lf 1022431474152505358) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3260743) (lf 1153049057485979662) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204817) (lf 376837) (lf 891795195766030358) (lf 204817)) (node (lf 11216124826914795094032) (lf 138552156323916) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 8043744298613848326220) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 1022418282294476848) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 963869285229969460) (lf 7674728328156437577760) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 100063611633710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 1026938369496236116) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056411) (lf 1152999579327774732) (lf 2056411) (lf 2056411))) (node (node (lf 14564139161) (lf 138547525812302) (lf 1153024871048380472) (lf 14564139161)) (node (lf 97322144410151951708749891) (lf 8265060178308352278580) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 9298239996915272777818) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 6051252710184853962766) (lf 3260709) (lf 3260709))) (node (node (lf 810740302977712260) (lf 138547525812344) (lf 140753058463836) (lf 810740302977712260)) (node (lf 13758980235) (lf 8486529194683838267446) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 936830092997951508) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 855780696156143636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646745) (lf 1089620) (lf 855780696558796826) (lf 1646745)) (node (lf 12550840499) (lf 983124) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400518164) (lf 8855464088253328293964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859763) (lf 972878682836893752) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 1153018272636338212) (lf 10403094675)) (node (lf 833265998702641304) (lf 131948912164910) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510272591) (lf 1144037459110920276) (lf 6510272591) (lf 6510272591)) (node (lf 141304358953199) (lf 855780695619272716) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12684845205) (lf 131950455947348) (lf 1153035866164822072) (lf 12684845205)) (node (lf 125907840311491) (lf 1080962874132299828) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 1135032458745413732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391797) (lf 1153012773601722382) (lf 3391797) (lf 3391797))) (node (node (lf 8486322021408760414342) (lf 16912449582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 1008908577555464250) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1044959918186889238) (lf 7584194637) (lf 7584194637)) (node (lf 3506533) (lf 7674728321559367811092) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155655) (lf 3539303) (lf 140747421220884) (lf 155655)) (node (lf 3288670247) (lf 12080234548) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 1144016568389845050) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980517101) (lf 1022420479841370138) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812045835) (lf 15033171973) (lf 828747000005984282) (lf 1812045835)) (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1080976068808933452) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 140749837197368) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 1135007170716205110) (lf 7969840206738331500580) (lf 14161207443)) (node (lf 101716906541208) (lf 119852807913518) (lf 101716906541208) (lf 101716906541208)) (node (lf 1040481) (lf 1144039658134208596) (lf 1040481) (lf 1040481)) (node (lf 1153061709118619838) (lf 855785093665849356) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12684796045) (lf 138547525812308) (lf 1153049060304551992) (lf 12684796045)) (node (lf 1026932878448541828) (lf 9371909858729212428340) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 9372081023002843512934) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 792711605917188110) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3424627) (lf 7231844335302459260950) (lf 1204363)) (node (lf 12416589993) (lf 119858981978166) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192781) (lf 8412724206189379584058) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1022435873407041568) (lf 16175194343) (lf 16175194343))) (node (node (lf 1207006482449645572) (lf 98964972404782) (lf 7674638256163890004000) (lf 1207006482449645572)) (node (lf 134702859460773) (lf 138553498501216) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348821) (lf 1026938369496236110) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 1022431477776384068) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782161559) (lf 981896877879017548) (lf 1153022671488221232) (lf 118209782161559)) (node (lf 9224227823600260169882) (lf 1135026961187029038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288977) (lf 8855446079352376918102) (lf 6510288977) (lf 6510288977)) (node (lf 3547567) (lf 5682263785514463297550) (lf 3547567) (lf 3547567))) (node (node (lf 188431) (lf 119855828107354) (lf 1153049060572987452) (lf 188431)) (node (lf 5436416071) (lf 8412553067204515938358) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404901) (lf 1022399588314824718) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506497) (lf 140750240202766) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1153022669743390742) (lf 1105927)) (node (lf 11142328842871013457958) (lf 131953878499386) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1080987069898653840) (lf 1135019264605536332) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132506789224625) (lf 1022413883576811558) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473615) (lf 9060679726) (lf 7969840204539308245024) (lf 3288473615)) (node (lf 105015777091751) (lf 819754091852234798) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374549144) (lf 1080990361923141710) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466164312) (lf 1044959922616074328) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972959257) (lf 123154228576334) (lf 972874282710007856) (lf 5972959257)) (node (lf 17047216310) (lf 8855256909476329340980) (lf 17047216310) (lf 17047216310)) (node (lf 1153045214162190496) (lf 8855446081551400173658) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195157) (lf 8559964868217642598414) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 1144039658604183652) (lf 972886377337913414) (lf 12013887651)) (node (lf 14564335817) (lf 8043744286519220420662) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 140754333843470) (lf 892971) (lf 892971)) (node (lf 3457359) (lf 5903651739295679725588) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253511) (lf 12080021511) (lf 140747555438614) (lf 1253511)) (node (lf 131953274978448) (lf 15033172046) (lf 131953274978448) (lf 131953274978448)) (node (lf 48933972369429) (lf 8412697194487219961932) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 1022435874480783408) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 1080962875541815348) (lf 1153030366995988512) (lf 14027071633)) (node (lf 1515577) (lf 112155823800366) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 1008926169741606996) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020088513050675216444) (lf 6493929530858903093260) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698111123) (lf 117656804573268) (lf 140750240546872) (lf 14698111123)) (node (lf 14161600707) (lf 981883680853704756) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 8486529217773582450784) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326247) (lf 7231844330904412749838) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 12482723886) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1135007169977974838) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958091) (lf 140752723279892) (lf 1958091) (lf 1958091)) (node (lf 3195229) (lf 828743701471100948) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 6789095455934860443670) (lf 286739)) (node (lf 3825541157) (lf 123157382692916) (lf 3825541157) (lf 3825541157)) (node (lf 1062963875027697804) (lf 102262635135034) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484301) (lf 1022431474957811738) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403029131) (lf 15301910628) (lf 1153035864151556122) (lf 10403029131)) (node (lf 33538930286629) (lf 138552827412566) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 9372081008709192351820) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566549) (lf 1022425979681292348) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 102263641718842) (lf 855780697364103206) (lf 1220629)) (node (lf 11585104750433446281242) (lf 8053751854) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8523571279) (lf 1144040757645852756) (lf 8523571279) (lf 8523571279)) (node (lf 141304359002337) (lf 8560117989505461846028) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 103364831690892) (lf 1008923973335646294) (lf 7969876248729490063420) (lf 103364831690892)) (node (lf 98530627489893313900199942) (lf 8855419039062914973748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1022401787203895308) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277113) (lf 7231952417295469838350) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3408249) (lf 8560009908611962896406) (lf 1597587)) (node (lf 3154468899) (lf 131953610063926) (lf 3154468899) (lf 3154468899)) (node (lf 101553901350691461298454544) (lf 9371954898024021098554) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 1022408385884373028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918813498284261508) (lf 112159112134702) (lf 1153018272367902752) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 15301804132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 1135024762163740750) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 140752723673156) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026202252887867526) (lf 1035940073541779532) (lf 972881984928546864) (lf 7896026202252887867526)) (node (lf 68723570860085) (lf 1080989262411497518) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800609) (lf 1026938370838528086) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227913) (lf 1153002877996924942) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 1026943869269082208) (lf 1044943977952641094) (lf 15100813465)) (node (lf 5973286981) (lf 8043699250522946633782) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 1022408384407977998) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 8560181040999756775438) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3408255) (lf 1153024868766679062) (lf 581639)) (node (lf 1450033) (lf 13690847308) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1008918473160163404) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 1022425978204897318) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957261) (lf 819754097153851444) (lf 882809991307231264) (lf 5435957261)) (node (lf 105015642841255) (lf 1008905279020367918) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869851) (lf 131949449314382) (lf 6241869851) (lf 6241869851)) (node (lf 13872496542763149099064) (lf 140753058463843) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416393367) (lf 131950321729614) (lf 140749300269104) (lf 12416393367)) (node (lf 3825606689) (lf 837768491972378676) (lf 3825606689) (lf 3825606689)) (node (lf 811075) (lf 9298185953719744233562) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 6789095451536813932558) (lf 3326229) (lf 3326229))) (node (node (lf 10773132748219717271556) (lf 126452897874022) (lf 1153049061244076102) (lf 10773132748219717271556)) (node (lf 5302231115) (lf 8412697182392592056374) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 1022407285298987028) (lf 811083) (lf 811083)) (node (lf 3391829) (lf 6789122476433113088020) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1253509) (lf 12482723845) (lf 855771900465643546) (lf 1253509)) (node (lf 3557187603) (lf 16912449614) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 9298140910026889052236) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 140754334122032) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 1144013270459334708) (lf 1153035864554209312) (lf 1543675923)) (node (lf 66524279136281) (lf 1135019264605519918) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057741) (lf 119854821228628) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975724) (lf 6493974566855176880140) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120409073868947) (lf 123154362794068) (lf 8560172056890246201400) (lf 120409073868947)) (node (lf 46734412128323) (lf 1135006070466002996) (lf 46734412128323) (lf 46734412128323)) (node (lf 8707908163813707907236) (lf 1144037459111116896) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 720654011879129102) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120682653817520134) (lf 14362001454) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140365) (lf 8043699252721969889338) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 1022418280549646358) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 7674692292762348781588) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 7674539171474529533974) (lf 1138821)) (node (lf 7046897705) (lf 12080578612) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 8265105217603160948794) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 1022407286104293408) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 16107233392) (lf 6494001599448057430048) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 126458467762266) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 125351037141070) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852433461) (lf 1044959920737026108) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 1135009369605242938) (lf 7969822193439333613606) (lf 83418980840614172431630340)) (node (lf 105016045559979) (lf 117655797940270) (lf 105016045559979) (lf 105016045559979)) (node (lf 712783) (lf 138546787582036) (lf 712783) (lf 712783)) (node (lf 141304291885280) (lf 1153024868095590412) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 2214813711) (lf 1035945571099918422) (lf 7969885255928744820796) (lf 2214813711)) (node (lf 127008023060679) (lf 8855446060660679245876) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 1022420478901846028) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473723) (lf 8560117990604973473806) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106501) (lf 3539321) (lf 855780696290361366) (lf 106501)) (node (lf 3959775243) (lf 112162668904506) (lf 3959775243) (lf 3959775243)) (node (lf 132506252353741) (lf 9372026955618059157562) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 1022424878559035428) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81605370723237347941498886) (lf 9060384814) (lf 7674674284960909033504) (lf 81605370723237347941498886)) (node (lf 9002857885867424645268) (lf 15436021862) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048106303450790821912) (lf 1080983764853276750) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783959) (lf 1044959921408114758) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910037) (lf 1135019265344110668) (lf 7674728336952530599984) (lf 1677910037)) (node (lf 16980091067) (lf 1135039055815114798) (lf 16980091067) (lf 16980091067)) (node (lf 141302345441489) (lf 1080981566367072342) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195149) (lf 6789077437138304417806) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 1135030260460388448) (lf 1153035866970128452) (lf 2885984291)) (node (lf 7047159881) (lf 100063611830326) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 1022424877082640398) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342661) (lf 1153035863346249742) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 1089543) (lf 1044939577221775382) (lf 1630343)) (node (lf 62125695688721) (lf 123158993305676) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698602707) (lf 112158239785036) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 124805710577702) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 98964972666932) (lf 1044939577892864032) (lf 9731956877)) (node (lf 135802505322647) (lf 981884780365135918) (lf 135802505322647) (lf 135802505322647)) (node (lf 137453652033690) (lf 139646433427534) (lf 137453652033690) (lf 137453652033690)) (node (lf 1007675) (lf 6051171644292049518604) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 8053702663) (lf 7674692312553558081592) (lf 14563877013)) (node (lf 175925618933792) (lf 918833285265195060) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859747) (lf 9298194960918998990938) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 693632414114856974) (lf 3178789) (lf 3178789))) (node (node (lf 125905424130211) (lf 1144040757645852679) (lf 1153049061915164752) (lf 125905424130211)) (node (lf 6107521091) (lf 9371927874227233570870) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 1022420479438716948) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211609) (lf 8560009907512451268628) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384593) (lf 13691314252) (lf 1153009475872096282) (lf 1384593)) (node (lf 3959840787) (lf 15033172052) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632852) (lf 1008918474770874444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 1022431476971077688) (lf 2056419) (lf 2056419))) (node (node (lf 3422773267) (lf 100064484245558) (lf 140748226527264) (lf 3422773267)) (node (lf 94300641405253634983526424) (lf 123151745400878) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510305359) (lf 1035951066443415636) (lf 6510305359) (lf 6510305359)) (node (lf 1139548161054703804) (lf 1153009474932572172) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805797005) (lf 131948912214021) (lf 1153030368606601272) (lf 10805797005)) (node (lf 97926090784102505085681668) (lf 1008905279020630068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 9371981942711529554020) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277107) (lf 1153011674090078222) (lf 3277107) (lf 3277107))) (node (node (lf 127005875298467) (lf 15435874350) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 9371864826031473524794) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1022431474689376278) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 882809990501924884) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 6493974572352735019030) (lf 1138823)) (node (lf 15637749927) (lf 112162400469046) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 8855419042361449857082) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 1022420480244023328) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 16912523388) (lf 1153012774809681952) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 139652607492186) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 138546787287118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138554908639412) (lf 114361960783952) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 810731505810817156) (lf 112159112200268) (lf 1153024869840420902) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 1026940568519524398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 8855419057754612645974) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 1153035863212032012) (lf 3260675) (lf 3260675))) (node (node (lf 270351) (lf 1008926172224684122) (lf 1153035866433257532) (lf 270351)) (node (lf 1035945575462789254) (lf 1135006070466347060) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642313) (lf 124803965747212) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 882809990099271694) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155205) (lf 3391869) (lf 6936804516513626652694) (lf 1155205)) (node (lf 26941189349415) (lf 119859250413626) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353681) (lf 1026932871938031692) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347153) (lf 1022435873675477028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9597698182) (lf 125353251864622) (lf 1153022670414479392) (lf 9597698182)) (node (lf 11437512781245968695318) (lf 139654083887216) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709622509721) (lf 1144037459110920270) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577650871) (lf 1044959922079203408) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797333) (lf 9060384846) (lf 1153030368069730352) (lf 2214797333)) (node (lf 12819316918) (lf 7896026217641687826484) (lf 12819316918) (lf 12819316918)) (node (lf 140752589619408) (lf 1144031961552978006) (lf 140752589619408) (lf 140752589619408)) (node (lf 3326221) (lf 7305586271203111387150) (lf 3326221) (lf 3326221))) (node (node (lf 11476967587) (lf 1080989263820882020) (lf 1153049061109858372) (lf 11476967587)) (node (lf 15638012103) (lf 1035927976699134006) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 1022435872199081998) (lf 909421) (lf 909421)) (node (lf 3293511) (lf 5682272796012252938260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335889) (lf 1089582) (lf 1153035863883120662) (lf 335889)) (node (lf 11879645328) (lf 139651667968076) (lf 11879645328) (lf 11879645328)) (node (lf 14698569875) (lf 8486466156383682871372) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 1022420481317765168) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 981883683739484212) (lf 8560172043696106668064) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 1135007169977434158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 1035945568885194836) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056379) (lf 6051198665889813790732) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 139646903238734) (lf 936853188446388280) (lf 1269787)) (node (lf 13356277955) (lf 918833288083767348) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 9372026973210245202010) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 6493974567954688507918) (lf 3309861) (lf 3309861))) (node (node (lf 1026913085091496068) (lf 1144052852743716988) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504387) (lf 1026920778652483638) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 1022431474555158548) (lf 1941707) (lf 1941707)) (node (lf 3440987) (lf 1153018271562596372) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646761) (lf 1106004) (lf 7674638252865355120666) (lf 1646761)) (node (lf 12148170915) (lf 16912449620) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1026932873280389196) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 101161714286648) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1026920779524898870) (lf 7674674287159932289060) (lf 12013707411)) (node (lf 101717040857256) (lf 8053702702) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523620439) (lf 1035953265466703956) (lf 8523620439) (lf 8523620439)) (node (lf 141304358953151) (lf 7231916387398939181068) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12684845197) (lf 8926462036) (lf 972878680756518968) (lf 12684845197)) (node (lf 125907840344261) (lf 98964100251700) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1144039658134372452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 6789194530728616263694) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981128999046) (lf 17046683694) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 112713566560397) (lf 1026922976333381690) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 1022405086678351898) (lf 8389501029) (lf 8389501029)) (node (lf 3359079) (lf 1153029266679037972) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p32300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409c0d09070a0eb41d481681a11edd4c7e8f487f4a63b153430f86b126394c6e118931aa63b07a42bd531b8c461bee36886faa633242c2788910a62f1a342ff86e58da21b9298ac32d10e14c4e01f8045086e104a988c78910854c3e05a824ca22b07a488a530d8462497a373c6d10dcd47d611891f4a617189c3265251867a4be237dc6e524a21bea3e3c81d0f8d4c260d68352a60f21243d48350a50f1b4494386e48917122c340530584da0a5a402c80526051fee3fd881d0f014c0e13582e905794c062f48650a5ff1dbc3cb52fd87664b8a3b6c61f0d6207a43b6824c8ed321343b452fb840a3962971d2e300c53d7603192e301513bb6036807104bd3b5e776803f00863b5c0658f5c9ddb00fc0218eeca5f318a43824eed818a030c77652f78c4e161297ad1872206156c8b852f38086011484990bd0ab642d2978c4470f3d4bbe40e87fa8e5f20ac3978062a5db10bc963d2c700c54b2e03192cb039d4bae34685ff0a960acc15881cb0652157c37292e98ff220cc421475190721d42969c15925a5209642088250cc91cc63988062a5cf1f5c3a3c83b0e8d4b9603180a325c71cdc39652df89c64b7a970c4890836250a632cce709e2319296fc4e909ce313a68ecd1d09ea13dc27c8cb09a3b347465f85091a513476285850f194932ce65985151a394b7669284fd1979140e27f8503194533ee96e92df18f2139467d52df89be138462c52dd9a9231bc2758cf0a5b710fc040478990661e22413c833104e19923bec8410ef91d0641c8740a5874b6c9618d22a5b7142c28a8cbaa5b31f2439bc83b0e6d4b5e1a282dca5ab056c969c0e501014b460738080a59f138c6744ca78a16143c65352cd80c60744965c7590e591cc6398811510261d2a925c06324961f62964c06308624b1e397882b0f951d6e415875aa3d747ac1a852c582ba0202961c50f195d4b0622b836707314ace36e84d909ae179c95952bf81ce06cc03e84488f371e6c3d587e4a57b1b6c35a862b0e094aee11a81cea573477c94cc0e5036549a694c8704901b175c319926910194ade074808090971eac3cd48058f161e4640e88048df7212c3c886d30df6197c18652b5888e20f2959c6730e15497e36b925ea41f1b5c0b191ed061e175490752b180fe099a957c3370dbe1bd2956d2750be915f62a6857ca55717ac33d84daa5530e342bc52a781b602ea952d1df2547089c18352a1878a0202145c6df253a0c948f38289051649f294fd24b00c54a7636f85f3047208ec8f2457f8afe16e294dc6090c954a6633a831e901f203c2eb52978c521c0a92cd2590de549ee35b870289bb1b7c33f8289051649ec26e483f8dbe20fc26b52958dbe05b426c84d70be620fe33f83268e471c8c41f5293884618da948c437081d1f7642687dc8fe318a438447258e4a1fc2262c10302651306260807d09894a3e928876884c708a412f426184c601dc13044a18dbe05b4920449b894219cc24d528d8c464a2e36986ad0df54a2636986e3250f1dc4354c6d30d52186c37d52858e1a1c12941c21f043215b2940c5530aae07ea394c729101a175a93fc5d7107a213440647e38e4a1f8a93ec3e124f70f7c019527987ba0f6401952778b1a15ea93ac5550aae00ca939c8450f8b20743e252718c1e1bd2937c635107e210440b526da3d22052935c76924d3213440a52678da61bea932c60d0be9498e2a886990c1615b23b8d25110951c9e39387708edb15ec3b688039066200a2bec38d0af949862eb87e1103a203a92fc2710619497611882710629496e0a8812aa4b319b426a45e58bce179426a525782ba0c1a92ac23104aa091a929c7dd24a3213441e476f903a1dba927c0bf017a009c03a812ca49b03ec08f41f980aa07e2925c8130e6149261438681020e0b7a923c35f07350ade0218219037a0782156c2ad0cde0ada922c055043607e2921c2cb0609490622b84d681ff040407f8680a47f09f418f523d82561afc096523b8776111291cd2392142085c85652398426085485e52378082055404052358afe0efc90f5233837a077c0ee869d056148c60de81dea45f015c917522ba456437c1d690eca1b7436c1d383a521b9436e87183ad21b548be1b28398a45b0c740e1823ca4570ed41d890dca4530ee41dd840880030034000846f06ed489e006800108e60dda90fc055243d489602a821d0101488e0bd817f1fa148861ed85f4a43f07f4018839ca1f343e431890eea43b154c36d86b50d01486e0ba8179056948660c081850569485e1e486430b751d6641d8758a4270864909521582b206ca909c055037a07f23dcc8390f7148462198080a41f198c268520d8db2182c34c86f0a4170f240405209a40a1bac903c83d0e521e44411830d0ba21992902c5c10b8e1994186882710661e52901c0750985111e42687908883110403c8446a4030ba41a9456b8aa215aa8ffc6bf0d0147f636e83db09b547ee36c860f07b61bdc33684da8f531c9c3d451f986fa00ca180c30f0cb20c028fbc84f0f2721043c951f584da0c328f9c1ad05e20d4a180c3110b8e1b9217fc30100f60bfa8f8c6850c061b928f7c68b05e21b2a8f6c6d502c60c428f5c79f23d3213442551e789b619fc19251e589b6117422f8032a3c70d941d051e18d721c2a8efc07500f6099a2dac23113f516ce2d9807f0b69) (ReplayFast.packedGroup 6 0x7ea9ebc5c70dd54f5634e8680a7a7180c52d53d18bfe2ab29e7c3750ac14f36199923ea7970ccc9dd520186624802393c2ed0d95175e39385d6a7934cdc19253c78d761a029e2c60d27871a742b553c1811a00ca3b6c0b50ed94efe0a5812aa77b1aec2c253bb84fa0c829dcc58b0b094ede05a862504954ed639a883ca76701fc03d84caa7631a149a253af84e20c3a9d6c15102614eae3c18664a75308740ff52ad8b1615b20b8c17102de0c7495653a782b6132c9d2c07903654e8e0ac8304a74301d4225539f84fa0ac29cec14d02554e6e3a3872aa73305b4145539782da47f29cac44f08e94e4e13e8680a723213c39186e2a71f17fc34686e2a71b025c05f538b87b613529c4c36307014e1e35a93858c561c0a9c1c7ab0f954e068bb8487208d4dfe2c185870bb24a0e941937f03f11dc63b886e4838307040ee47d38fa6211a9bfc1bd0ad94df61af8398a6f71b9495a830ea6f302d47cc53778c561ad41de93758796160a9b9c62b0d6a16242c1821f0b794dc60d88546a6df065482c536d8256009c05f536b820648f29b4c3770f6e018a9b3c7f31059439e87990e7090e40c21bfc60d06fe15aa9b2c2e7055d4d8e391882ea6c3040c0a7812aa6bf0574265535d845616da9adc6870b1e1b229acc22b0b754d5e1998324a6ab025405f53538b1e488e3009222a6a30cdc19f534f824a1d4438f534d812a4a9a9a5c09501754d262ef86eea68f06b487b47fd8aba11d43e987fca68b13bc975c6030dc54b4e06e80bca577183c37752a98d32182c377528584420792934c2290b6d4966081812aa4a31a2425786c6a49f126c24c845b025548ce22b84d4a4470dd42ae5209895a1b1a902c0db017947d61af839ca3cf01dc05c51e58b1e1b1a7aec71d0e3d213625486c6908300dc7ae483b8da24baa41cc223060520ce36892088173014405c48318dba4792415c0432465170e2e1920486031b44180476d8a9a1db2414c6af2551208e36e9258903b1b6c934481b8dbe479a409c6db24a1204636b91f4901f089c969480b80764aea404c053249d1ffe36d928480030ebc00047f982ee488a188c6d7062115762a5855c822700e408945798a9a15e20e8c03b03a1074e01d81d2839f00ec0e74379807a0de21bbc03d06ed0dee01e837a814f00dc05340a3806e028a052c037014902a601b80a8824b012c09241178072045a05bc049016d07b602681ec83df01340f741eb809a07aa08cc0390231045601c81148723013c1c84393809e0e4a1c7c04f071d0e5602783948af715342bd47cf90821f3a3fbc8410fed1cd6426873486bb21341ae47f3909a1ffa3c2c84d0f09005640980148f67204c3d9475d90261d7239dc8130e751ef640988088f77204c3de47b190561ec23a4c82b0e911eae41587ba8f1b1eac3c647838f561e0a3e9c7f30fa51fbe40e880e8fd3207440d47e7906620c23bfc8330efd1f4641987d08fb720cc3fc479d8f3a1fa23dbc79d0f6d1f363ce87da8f831e743e647af8f3a1f02399c7ef0e651eb63f7880a8eeb1fbc3ba47658fde1d923afc7ef0ebd1de641d87e68eef20ec3d7471d90721c723b1c8390ec5199641486648e6b208c33245d79022175a1aec7ad06b909e63bb82788e671de413c40638e6a018a396c73300c51cae39680628e3f1cac03140158e3e0052390c721002949de309854d24ed0c3636b830c862b1b5c18a430f8dae0c3a189c6d706251b8e36886e28dd71b4437546e98da21ba28f8c6d123e1134636a84d08abf152c2af45618a961582995c05726554ca60289328a4b7014c92d52f98db64be2953c051254d4bde2a992f6a627182498952c180ae4b023f8c6db0fe14a5e36d9296a4f71b6c93d523d80a648f29a1c21903f14a0e2a89282a49b0104926524780ae491a262c053098949c636c9270a4831b74920523f8dbe48fa918c219246148b604d922ca46b087c91a52178456485a0fdc05503f507f602a81fc84030154100439d80ae0e721d0c05707410e6e02b839a8733015c1cc439f80ae0e7a8f1c05723c51c1e36d87068e0b1b6c38247098db61c22381c6db0e051c2e36d870aa3c31b6c8f041ff80aa07fa0efc04303bd136636e84d889af1b7426b43278dbe0c9a26ac6dd09a9136e36e84da8de71b6437941c98aae07221b5c55506d502fe02880be8b13154c2c4412d80a604b2097c053025d04ce02981328263014c09840bd80a202f205dc051017502be01f80ae823f010408f412b80a604aa2b6c5510ad915c62a885708b0f154c2c345858aa616122c1c5530b05077602181dc83cb010c0f241e1808607820f1c04303c50e0e0228382870301141c04387808a0e1a1c2c04507090e260228388863f1b7c18f43218dbe0c82191c6df06450c9636f83248adf15442b745738aa215ca37bc6d90ded1bd636c86f48de31b6437846ef8db21bba996c05126594c8e0219322a5571b74955528180aa4a029a0c1ad215d1c7638e8014817302e404b80990be94cfe03181130e8e1cb299ecabd04aa27f299dc39d0aaa0d9c34053398d02043499953378bda08ec11c8681266b116422d8032a66717b42f5809f24e94cc6866915d069e44b2997c193031a023c057532d81ba4ca2995c36507354ca604c80baa64f146c28c8caea64b015c24d532380d2008c0f0532180a6015417250719ece)) (q (ReplayFast.packedGroup 6 0xe124b8c04f1f620a8c2488fb908fe01347be8397077e0eec1dc92131f7a3edc7d48f770a4e156c475846b1f7523ae004805900b612d41bd85818f661f62151c04d1efa013c7d892351f7a16047dc82a300fa01fc1dc812f1f5203ec797846f13021b141828f98854716047dc804f1f6201347be92351f7a04cc0e2802f01f63cbc2b4869d070a3ea4237898112e21b142ad8f9905463dda2b4c1c5009a3df4a498f990d8a2604475846f05263ea47bb8569070916060278fb102a20b4a0e2c04f1f62071424bc15109220b4e1de84c6838b07147b9814d009a3df40278fb11b8e371416984970b02526c0954497809a3df40278fb11b8e37149ce802f005a04140fe849500fe0e72169c1c51ee605340268f7d009e3ec46e38dc505aa0b6416982cd2492125409641c5809a3df40278fb11b8e37140e284951326125c16a8fa6892f013c7d88dc5038a371c0268f7d0b02526c0998495892a125c34041c5809a3df490f82d3038a51a4a0f8f98a8d30d3c9228f88a43f086c10e91f59f120d3c7cc49939f7201347be804f1f62371c6e291f51f52487c90992351eee15c47de855b12e2264c25489c2a43f487c16a82d9059a4924096521f80fa01ec1ce921f06ce0b64a345503843a07f2926c14b249954060de81dca9ff0a2411c831ea9fb15cc112856aa95f1a1ca5754fb81c203a420654f981b24d2aa7bc3db09b1137633f84dca9eb0cf48f054f38456056418354f18e1a531a32ac22303c9194e32a85d90ca553be30484370c9520a62a68828a9db053409654eba4a61342a74c6e326c61b1aa73c5790d8e0e2c252849883a308440e854e5829e04c2a71c7f31079137626d83e109b9538622b8498a9bf165436354dd8e1a1bc2a6dc22104bd536610a80cd0146097439b8772a9af52b436354d58d8e4d9c2bc54d3a4ce173418654d18efe1f9c413829908ce1b2aa67c6c9299b1f9c40c530585e24c12a65c283063d53262ca8634861717441858824a98f18a493d54c58d8a11d2a61d41324cd5306178826d104a20bc36453aba89a09ac9d554bfa7120e041af84988fc34bbc3f054bd844a0792a5dc3c5071152e61358734a5e34bc41a854b78db61ae4a5ac27b0d0152ce35e8680a4db1854350859524da499aa58c85310a24bbc3f3855f0d924d960e59364a94f529c42947f78fee205aa1fd43f10a152be2ca855ca95b1fdc41754ab82b652a607381b2a94f1fa431a54a58d220cbc372526da4da18caa51c4ed0d1e1b8aa50c2d124b5527ea4f94a114ea138c53f54a189be13b454e549f94ee2a4c2738aa6a93b0a4c0e7549b820e0414340546b82a251aa209c46f01de045a205c4130bbe102aa4cc28904720c92a4bc3a506b60454a3a8376a92b00140525493829e08741668302a92300dc067871ea91f17842f9840e80030004052548d879616e42b985bb0c0a16e2a45c69d0ae51d563d78754a91311bc1ad8376a90f043c149846f05662de23bac62b0e15164e396877504b90746026803b036a164c0f687630eae1c7c2cb81d0a90b0ddc3db873ea8ff51fc2dd548380fe5052a40c07f28ff01ec261547d8c5a09829d2c15b03654d060ad93a5268151ee2ec85e7081d51e6a3c84af095a29caa3cca7d094e2a32a3bc07d036551d63db874ea683056c26452cd8b1a34ca126c24d04aa4afe28289eaa573111c7aec79f06a5164e01d85930b1a4b32126c62d0a3e4ae41268f5d22960f1c22480e726814ae631692bf035a4ae4877852321ed4ae628f92b8a57f4514291914ea4df17ec9374f5d8a3e14a495f90ae849b03a49588448846717ec34883310dc908be1da8631048e0934117823301923d72202c69b0ded0b8e1fe84050be90b6e171867505b55116012808081af035ca22547382121a02a38c0dd017551be0778114a8db044c00580a2a8d71244096546985a61a0239ec75f0e79519e1d184caa8cb159c1c2546381e20452a30c7470229517e0f787630ead1d363af874ca8bb021405b545b811a035c05d54598cfa19c417054578cb61984a2ad26723ef47dc186545384420782937d26f0dc5514615882b5289f088c0ef544d84d60ba414b544b8d1e13b4373544981ca4852950c0452541511e1958a4aa88b02340574d459a8a33dc2718cea9a8b13b42738d44a887115c24e54418f9e20baa1fc7e70d9150f61968a8ea877466c29590c6a87316fc93354378e6a20b2a1ac271106550ce974855ca863031c06290a6a85f055414f8306a85b034c0648f5ea857055415a54299d6639542bb8ec6a84f11b408a5425859204c2a11c07700ea0c1aa10c2c9283f053c1824697a83e2e8434b8d18a83f1a243458b82a83b4cd424e541b8cea19fc24e54198462092aa0bc08d0175505603e8304a3eb0ee48fa54138fce2142a08c1b5039d503e6f282951c85503606d825ea8170cb41988a02a8131b7c14191fea80f113c39a5405829a04c2a01c0d90179500608987470ea54ffe0d08f64a7fb0a0c16f53fb8d0a1b9a191c321064619d42f48704a7f30a0c19e8320a7ef18049e753f58226028c9f9c73b0e954fc6136832b061d4fbe1e983f6a7cb048c35993e4a7db079c12653eba5b202929f4c6030dd14f9e081812ca7cb0ba413582bea7c71ae419e8704a7c317a41934301865a0c029efc23123d94f761358826a7b70cbc40853d9850a) (ReplayFast.packedGroup 6 0x56da905c2292415575e04e809b0be9112e073844aabab09fc019416f82de00caae9c60307a613a41f952d1829a4b422c0c58106ed4e4e36f9392aba30cc4178931726c64d6aae7c16902ca49d29cac4f1272957361e783f2ab97095431a55c98aaa154c33d86710932571e1dd839aab8b571465885111a49571628b850d1979570e30c824a95f718ac57d42ab8c160aaaae0c5e10ded4a8630482290c8e4a84204546f826e51baabbd573082a55daadfc14f059204aaaded29f0fb212e2addc02f073156e62ad8cdcab6f100c0575473821651caadac3ef2b630214ad855b380f601dc0d955b181860292ad7c60d0ad9561620a9584ab5b06d40f555ab807a0eb494f55a9877a0202ad3c28d05fd56961e084030701568e1f280a4ab430ae419f559f87ca0e02acec087019e4b8cac54755824a1d541c954b3805a07e40fd82872965518625b94610fad566e2b385b88b03160425a559982ba0c12acbc3c5070956561df839cab27036405d559182ba0f2c263558f877e0e629eac27b27a90d660178359025a11fc1c7558d86be0ee41c0558b819e0fb40525589819e0fbcac3c087014955de3e587c90f561cdcabb9585874e0e3aac1c22b0101560610e82fcaaff526c09642d785a20b5c340557d877a0e62165c0fb02590b1616582c50d0155ee35c8706aaf30f1c29c84c8aaef00340525575802e007c0405573874e1054215546d8e6e51b2ab8c3f1014955be03a80790995371e1e38dc6aadb013c1ad9368812708ac2dc40918122024c2fa5465878a5192a80c2192a011cc601c8730aad705449f353eb807e037c040442d875a03241f6808527d610b296fc32b102133ee34286e498cb4b7c67d8c652ad313b42778c4ca5bf4b7c67d556781e21cf6239949687fb038c1fe8093015d029e053873d28215596078829302250ade2b282b6aac706d402692caaac31d940f7555f80f201dc1c2803103c15576078814308da4b9e08a92e70969556e081925aa40701e490141d3840a06d40e947bb8456088c2b640038f764a7c001838eaab31824208537d87724df2905c0e92415376e01e83af253d37466e885771bb5555e2438dfc9ce3555c72f834f1ce1555e1a5834d1cb9555604a9274aa6f014c02a94589c6754dc7198e71052a3752aa9c0c51b7955463188e24aa9f37340a18e2699ff164467f554d87da033c054554b80d6019c26549738aa2154c4c189730b1e25d2aa4c15d2a3b0f1c2654c878aa65524a8e8375190e320e2c68c82aa9316542c78c8106ea3422a9ac10d24e954c6a988ead075a3afa97dd53525f6390aaa3c2952821551632285b2aa87051c09f8de0aa830b340fe553f819654f604380a2a8a715442ab9452aa77055c26552cd81aa031c6de4d378aa2154c69b92cd1a5d54e614a8b78aa6f54dc6eb828f1b9d54de14882931c6950ae17f942b060954d6108820b1c5d54ce01e803b1c6d54c61da83b11d4d54be0da92ca99c33384395552d8196034c6cd546d8e8e51b2670c7470231337e66f8ce0aa570a844b85529a99a18d2a93d5271cd6081c72c5527842a082c723552582ba0ef426555239bb6121c6e44d3380fa01fc1834d318aa2154c6958d330b2a34c2936c5f924d9548620a84831921547e29e86eeaa3b15442a98d111a07340c2c68d0aaa37315c629858f18a1016e241805aaa330bb45a155178aa2154c11585b900fa0c1a4b8c5510aae25c2a8ad5151ace16546b555158b1e16446b455138ab6388266fc5510aa6337c2c78cdcaa2319c433d85530aaa0e6c24f550f88e62de2a86ced11d921b147445493aa1638a4a498e26aa17542c29985311d89542e75e852f1d751ff630083750ff95426757846f1d9120162a8855507091ac6358931d03d22012a83cec91d8214cc7165505857637a2a49c52d1c4915a60208568a8d3390c6f282931d09507e3c9830ea49715442a9806b00d216da91ace85069e39aa90fce330ab639ca659ce291d020d3c7344ca581c6110a4e1c1fb05c11d8e3b1871e9303146c652497184460782475c6950ab60a5a46cc6f91a3a32ca42cce1d1c2e0a4c6e6457f9c5a3a241a78e6c87a3086c0fd43718c020dc41e883f68ad303f40479274892f1c3494b42ab8d321bda152c16b02ce00ca151c6150d42499a02cc04b00b23d220e2d24b0969016e1d98527082a0e3c9c1842a80b301347be804f1f62071402c82cd1f32016c34e84971f720a941df83b91f7a0a8c7d442a58d3a01347be804f1f62264c7d4857f1f7a0a8e36289c313023ddc23782ab1e5d016e0278fb100b6125c7dc405ba49a3cbc0268f7d00b20b347cc81c5009e3ec4151846f1f520ee402d42a3809a3df446c82931eee0adc2b28fbd0d8a260202dd24d1e5e07140278fb106be016c4c94059838a013c7d882a309223ee44b882a51e5e01647d4835f13261a7402dc5630ad23ef202cc2a51e5e25c40278fb1054612447dc847f009a3df4237885900b2236402d88eb0ab20adc7bb829329263e6202dc0530a52149c7b98fb7029a039c040922504323e641498f7680b311bc23f8009000e016402d828d022e1d2c3a787b30f9a0ddc25a83e50a3e14a42938f731f6e371e0738442854b25c40278fb1054612447dc81c5009a3df492682ab054a1a747bb8f9913263ea44e18fbd0aff087c2bf49c38d8a156c4e1499386be))) (q (q (ReplayFast.packedGroup 6 0x56fa816cfe708da11cc8b54fc99f9242127b7cf6f034e40b2b3ec34b1e7306740cf8f38acf73cdcb3d4fe59fc211ac7f2567ba042069c7b0567983ce4c0a79bc19d033e3cdab3bd06d03464082794cfc1034e3ca2772ced5034e3b923d2c70f267a1e940b696738e1e29bc2888a9ca527185c9494f35833a067c79a51e7833a40ea81bc19d206d3f761768f8183d259325f3cf81033640da3d2c70f1fba0cf45f396750f4941f619e86df05fe09f419285e10bda479c83581a503463d7c83e901ea3cf06640ce819f201a3d3483ed1e728412e7e03b807506091e963878fdd067a2f9c36f8b9f04fa0c9411685e10bda41f43878b9f0e020984b39967706ae1e943b78a6f276e27f2b3bc1a9031a046cadf8199033a4032b39d07b2ce606948508f7f036202e281ac5910c692f9e130833305fe2d2c83d8b9f2482135c22f8133034640d25cfcb4b05fe098483d9123099e2a725a5cb4b173e0ba45f34b4b85da2d2a83ecac105da28ca7eec26120fa4f2c0d18199206e49347ee567589ae136433f85f3064959ce0cc907aa21f07a48874d899b1235e66bc858f1b01360e2ca8d829ff3067c7c0440788e63fe21ffc3ff080e17d2b38c45107a613428a9d15322420d34859566f8d4e50dc93e566d8f0a20b2b2cc5f90b2a52bc3fb863485170a2c38a56198bb257062f3840885175964130828a8fc3089c182428b8516057c19b816d15662afc5618a9f08a2570434d95e714be0dd427283d3295e1f8426855c195862afc55985950bf21a4c50d82f1174227fc30c863510321f6c3f394af0d9e11ac8a6961922450a2e19b95c1066e0a2ab35c36d08110a2e34b8ab3114a228c55f8a1b05162a7cb358283064a27fc1168ba10c321b542fc854b0bae29c2b35cab30a962b0c51a966b0d4e09acb2355c184fa1a6cae08324acd72acc55f8ac324fa28d2b34c6190c695966b2c82ab0e29599e0ec82aeaccb064c070932ea3f318342b591f90ad9598e0ec803286c30d841c05661868e0c82b2fc0630f8210aab2ec56d0ae20ee41af860d07013f768988fdd214611b429d912eaca31a9425486ca97d3162c0e5856c9743594455f4b4d969a2e841748be8acb7055c08f5375898e0b4c9ba5659866e1c523f9c7f3102945d60a8812ca087410c2449174acaf16446bb4fe7a2fe3f9c237916c969b0bc41768b4cacab11442685441a8821b1a1b4c36908c120fe41f85f309b13f26843846d1f91594e6b18cd70a1234fab28c25513fd593e19b82aaa997532c2f491e0ac9b1a8c30985910af64d9c364564b87de55dab24d4cd2bf1591e41796458daa11444124b4b85e22d2ab21d4cd0d8d590618282b2a3f307648fc478b857a091c3b7878aac7f053c096563d84aa529ab1dcf99284a3d22b1cd355017e025c19256378d1a58d4a66927cac6b1654a4645cd8d5a47a422392670b9a497a0b8c3db0c1205c2b19d317107a111c8f4868d0bfe4dec188865f0b9a499ab18c5ff0d1a157a93ec5952bf10a0633f828124fa136ab17c6a10d0a1e843cf872323d250e4372548d8c325232b16d627054a135c26c845f2c570f84019562983ee0722b13c45d07be1352afcc6a72bf158960218071008201bc18282acac4750ac157562183521502b0fc11d242310e4908561da94e1a841a4943e8baf0f542eb93b6a87f1654a1f82a2ac3752640ef56199a66585e11585bca94f18542fc82a30b2a529ab0ac60714f5584e9f185e927214c762c7931cac230cb4372883d088e1ab492f85cd0ee1583e34a85952bed583622b938aabfb180452848238dea177c41154cfa99e18d2a09d41305451dc63b89266a5b710f496d54a5a94a4ad49ed4cff8b2a33faafbc2eb0d4e1b229e4c6df279105c636f8170a51717ec94555cb8bf657f2a22c045288916061d78580aaef033cabb546182865182ab6c3a52ad9029e10280a68007013c00153378dbe4cda99dc057267552ce19595f6a72b1a3c9ca548d8bf6572a2e9d28129650c2e2e9830aa8ff08aca465457879651fa2e4c5c928ad20ae10c882aabb30edcaec52d180a64b42ab2c1412ac94f562a893d4aa8f0814aa3560b827e0452a44c3a92911104e09e8412a93b083ca4e535b8d464d6a1aec54f06b958261e184c6ab370894acd55db844a576a202c339080955e60ad95788297052c1654dc78a72371aa08c205282152be2fc94ae9053187441454a1820a5282a2ec0c328b9581e11081dea8630324a18542d81aa50b2a12c14f28494f4e2fd93d2a7a317ec9e847ff8c521ffa92ec6d724b9204e35c881280b3012402c49938772264ab02c3c310091dd635a8774ac070eec9955343837a4d0a923c3b9248d48c60219230ac030cac12a95f6abff0cc412a930704654e4619e94caa5174e4494555d585025752afec771251557ee3cc87e309a157e617686c8a60b1a2c98252e782864b9aafbd2f125bd57d642588490dcd57ce2d7837e8b7f16fc2e39454abe30f2c26552c5844e4b12af7c383005602baaf6c8250f0e0af2af5c2c7248957a61e384c6abcf183c37b559b878a566aaf2c04b027a1cba9e1c1dd2786077aaf1c07f00f2097a05bc00d016d578602a803303ee04aaaefc0dd2695577611391df0609576e2b381e0a88b10dc21f94450701509e0788143284d57660a486c50975002601e87b10e5e00241bb55b781c6) (ReplayFast.packedGroup 6 0x1ea4124454f8c321a3c2fd84e70dc620f43ee845109a21754b4f422f81e2044a009c6b50b1618ac2c281e70c3209e402480c9045e1cb42a780130e661cd29f6c039007a11ea13cc62b0d6a4fb42c2424983320d5a0ddc2f10d1e17ec37188430fa221143f4876f107a1b44b1a948d04aa167c36286c30c6e11d423b873506f203cc3bb87b304f21f240dd842b01920922b4fc68f0bf61b8c12a88490f5221143b7969e80b717ec37188430fce21143f487910b221a8c2bc926f0c661b1c12d805aad4b164435186c8a7bb0a2c34785fb09ce1b8c42187e708a20bb435386cb094a5a949ee85fb0dc658844f356a18c1a15ba9eec68f0bf6139c37188430fce0bb435386cb094a570c93e82b908a21b44b50962105fe39fc9ee89e2ad4b17ec37188490f5220f43ee88450ede13442ea85cb07aa27ac12a969f86ae067c125562190921ea442287e904aa186431b8ac906ad4fe6ac6869d0ae12b2620f96208e430a2c9fc969f15925a943908a36ad4b057cb5293e185060cf49f094f4ad4b0a2c34785fb09ce5a9437156a78b225232b52c8490f522794500825506620bc41a84ac9a7f21a3c2fd84e70dc6210c15c82ff2d4a2b2450256a585720bfc34785fb09ce1b8c42188450fd22b244f182550c3218dc2118a06a7f35a7cb5396a502be0ccc13e93f9064a08b434785fb09ce1b8c422876f13ca095430c81a504955a9e34785fb09ce1b8c42187e705720bb493e95c32d425a9651b868f0bf6139c37188450fd25a8e4f382550c3218dc2118a38ad43057c34785fb09ce1b8c199827d27960c94b1286ff045a5a8413e886113ea27bc34e93c8ad4321243d488450ede095430c824b032e0d5ab4fc68f0bf6139c371883d0fba11447f384d107aa293ab4ec33d29955a5617895fe8e431a3c2fd84e70dc621243d488450fd21c8419882f1169f06641a947218bf61c82564c6a705da1b44198826b2d291c8656482550c3218dc2118b4e87cf1d94390428b87ce0a2c561462f86ea1a4c2a583d309ca17f497787c50fde488c31783f2ad3708c418855f38d3a57ca23cc69d08f159c60ca82bea99308c4a64428b87ce0a2cb3896998e262afab4bc1f72c595a56344877f0fce4c0c14c86cb08da39fab49c4570d015a3e3ee8447241d4fbe27293eeace30f9c5624287850e00ca426c68910990a2eb38828b07ce286c178960113fd59460cb83548b0f1af42c355c38d1259423c0c6890f020a6423684732b861b3a3c0c6890f011e0e30b94d08f031e043c192ef106e52bc23586cead1b0dd4a575685870a102ab38c3e70c5a1c54b3896738c1e1012b38c3e70c5a1c5419c9670a1970d241a790ca88f31a242b682b30b16043c23c56718556297c55987f714e12136352884cacdf098489155299e160fac784544180f616f223cd44108f1534621186328fef185c2ca85f906ea108ca5787f70c654eae23d80a1021e0642145c3e705162932088c7950222497a982c5f90b2a54a4b0750278ede1fa4123863503ce4ee23efc23104aa4bc4186465b88a2186411886d70bfa3f9c813865b0cc21f7a525c62b0d6a16121f3c28b07ce1c3c560870f260a292c19593ab25be27f29d5c2f10e221c3c223879f267a0d42982c70f14311f9607e811e86170caca68835104b6580413686890fc9044619594d106a2096c98286a72c0209b436b86890ba20c2c33293ab0f0e20bc3c18110a60b5804195826d0d1253449d783510f2a096c3f2c77f0f121f9c9828111853204440e847df8dae1f7c3f288271096174418a54d18d4e0cac13682f10dae1e8c3d093030f26174492f53038d1253420e8c6a72bf20744981566787860e02816c1a51f293f9e272967087cf1c4413083e69fcb40b47f28fe6ac870f54268502789ca0f4c8134f719ee2069c817561f8d120dd493e95c3a95a52ba55ec54b0dae09c4b3743e785160f9cae18abcabf72c9c2888b00ab8753dcb3954c988a2058c27283d32bf647b255eca4b0e1e2af49208a6f0a2e2a3a55ec7110e1e4cf454e870f02c642042728a5c94971c3c52543e9a9165a3c2b643e785161c3c560870f0e2259cc1f389fd07d22af28fcc58b23f10fa6b06933d02be292c11894c92b8618349c5867f0cda5834b13816b02ce0ca41f488a1113e1eec15291f903b2564490d82b52c3e1502a64c231267a590c18887970fd25322b21d33d0d1250f455894c90d4a12a42ca964287cf1c44387933d2ce627f4388870f2d0a2af4b13815f149608c41f382e707d2570e1888797088e1dbc3cf95c3033e0d521f4c69d02d60ca4450889f054a5754b3343e78462057c1f392f106210f9e11886d70c321a742a8816b0d12057c1948a5d2d1a17f4450889f062a497415295d50cc6198432f8a3303b252dc15a8457021e2a3c25486cb106a20bc3f487ef0f9e18dc1f483e708f55a16388870f157a186452e968515615a462198384ad1f0f141c0568d84aa1e5c223876f0f3e570c0cf8356a9932af44fe8ab10c3217e4a64568b805e05cab44c34d21a95a1e30c82552d0b0dd4b2c4f0da2f60fb478652218c124882b41c51119b14f7635393dcad031aec97b526180f601d412f502b81c202ba813d2612ce10a2e14587110e262b123d2c22704bd0a2e3d2828a9ecf3d9c0d39026a04740ac0d38f6c9ec73d8c0d39022acff0d3479c516b8206)) (q (ReplayFast.packedGroup 6 0x1e4430985910d465a942bc926f0c66213436382f305ea096c20a83a900061fb428e41eb8fce153430985910d465a9413c85790c6a18cc36382f304b6118c413827503d61d9c3e09572945b095430c969b2ca25062139c01305162b1c13947eb8c2640d2139c89d065a1a3c2fd86e510861e2441e844710921ea445588450fd21dd43f5827317a11fae3ba832d0d1e17ec37288430f121f9c41e844710921ea445588450f224acc0af969b0fd628b2564d68f10792b1e0098ab786120cfa54bc8490f5220f422388430f1222ae17686a704e24ebcb388352913b1a3c19685fb10ef1b9441e84470fba1756273920e8b3f1a9ca1a401380262aec0098a4700260a2c2cf92950ba921ae17882ed168d1d8e17895c28e431a3c37384e71531167e19e85d5099a28bc176816d09ae53dcb3a924109b2117c9e9832906660f84099859f05fe02fc42487a91e6e0d4a2eaca9907eb144453541ed8d4e07b20e8c4e70d1e180c371883d10921f743d481d08597180c1e983f483db09ac98140138516004c52485d5252a17540f6833d146217ec165884505d21c8446288c70e662b42390c7e90bf6095430c863702da1c84b3a842306662db2390c16d29ee59d41998b5e8bab2a6c2888a6c8af74b6421541ed83da17ec4fd889b113a095416588490f520d44194939885971a3c37282498652153a0f6ca9b0bf61a3c27384510dc620f442487a903da09243ee82cb15ba4f840af964315fd0b2e12a8a3129960ca41a84249867a28c20f6c68f09ce09243ba81ed13f5092615c85fb0dc621243d4870104c227ec12a835706a206a419491232c42479caad907c83db0ae412a826122422adc9d4910e83a309247f3405b83323f9a009c28b0bf6004c02d82e705da07440f6857b108a33ec1948a3f2c1a4e2c336867f0ce62874a05931510e60abc158962d023a0b2c2d0c1bd05c115ee3c88a3f271653dc33f86730cf628742bd877505ba079c13c8a448af70f6c36d870113ce1fa4b1a948d0b1615ec2c2922d24ca290a2bdd48d0b2229120f6c2ed0bf607b442285a083db074436182f105da07b213cc6130b221a8c2bd41ed8fd209cc2ea8775171a2f4419994ca83a317ec0e881ed108a279c3f4948d0b221fa412a8619291a162c3b78a4504f202d451c41d185da0bc42fd859f108a0744390876325291fae30985910d4615e4363884d071612940dd89ee8ec70cf44558ac711521cce19993988e4307443f482ed05e20b9cb1a948d0b221ccc3ba8a2d0d720a0c16f94f527c2179c919956b0e411cce3f4948d0b161bfc380833d145a16142c18a2b14024d0c9fc41d185da0742390c255291a0984362912e83a31fa42fd827303a21fa412a86190c6e17543ba8c69084632d22eac33d144d09ce2c8948d13e106ee35b94e080b7004c14581bb00b628fcb06827310861f9cae18a3c84e74e2c22f866d29ee58342fd8cfb28164c544398a3d2b8605ac41a87e913ce58d4a4691f91485016e02d82728b43168467d42738bf61a3c2d082730dc90746590862b29ea2b5a02dc6a70bf61a3c02d85d5108621243bf87890fce1ea436584b10e660ca41a8825b03a21b0c1998a0c8bab33ec194873280b70ae4b1b8f8100b657fc2c585d50d8705b4a7b45d5952e2a54506862b0d6a1614306869d250506ee009828b037617542fd81ed108a1fa42fd96a3146d17562fd868f0b3e09ce42188490fce1ea4b5285a106a209544f2833d0eea09ca2d0c3292d3a289c435886d2731167e34786e309e217521fccac90c6d06ee00981bb0d4e0a2c2fd868f03da210c3c487e72b865a94afc86cb0b16129451f8a3d148a1adc22b862b0b0a12740f38121058107b634786e309e228da0e8c26b03a20a5a0ddc01303761a9c14585fb0d1e1c8437188430fce570cb5295f90d96167c2d084b10d8617ec37188490f52210c3c488450f8a07b2139d295152d07b62fd873306520d4c1a8825b0c620fe40ce82bf058209cc026876303d91cce430885f273227c2390c5fb09e2175442187e72b861b0e52a84a114a5153e0b6967487f300f401b83f883770a2c347805b0b42167c12a86a70bf6147c36186e3108621243f387a92b861b2c1a884b10652153c12a868f0bf61b8c42487a906ae186442287e90c6e210c3c487d103751b0e35385fb0d1e13c42ea88432c421f9c25286ca8bab33ec194854f90ea21dc9cc8a548377034c34784230a3a1fac0ce82bf0582198c02693ed0e5d016eb24948c80270a2c28f872127ba016c2a789e705ea0bcc178868f09ce11442fd86e310861f449f683e5107a1f7442287e90ede1b44b1a948d04aa18640dd858b0b3e164436286c30c6e134423a847706da03c40098c31278a2d4a2a7c05b0a9e279a02dd3dd0e420f94145851f15f61754b4f805a87af0d3c86a405b8d1e17ec27386e3107a1f7422884d10b960f5c1ea805b0e65175617a82f305e21a3c27384510bf61b8c42187d127da0f9441e87dd108a1fa43b786d12c6a523412a86190b16167c2c886c50d8618dc23a847706da06ec268815f01e24f840098b45278a2f722e7c60d0ad506ee30c845109ce17542e783d707aa06ea57dc28b0d1e17ec27386e3107a1f7442187e708a25a942a78afb2d3f057c9f089e495f713441ea873395f653d4510454f8516153c12a828b0d1e17ec27386e31092) (ReplayFast.packedGroup 6 0x91458f825527a1091612289f0959b2e2c566859520691e2e8c186c1abe20f2ca2045c18c1e10142e08d4317122f341228b1c8b83183c20286890daa11445d386c1066e1bdc33385c08d831a245a88c27174a583c135854b0d4e591a2e0c6c1145257e441a882d0fd258842e094b88d8349942c585950b221b045ec8b29172a359c13582550c3218ac2c281e72bda17443c54ba7a4ca2e9c19b86f70cce31d25d3cb51184e2e945d3854b2c9352e44164c75a4ca31d43678835105a1fa4b1085c129722f6481a8ad8a9731a9ca5c45c18a961704a658b28ac432b3c5ca90358bf2532a63ac58b0b2a16445ec8b951ace1a9c393862b105a16143c29678903f000c40f903518ea13ec63553658dae09c435394370e4d40d681a871b14ae13ec9b296212c870ce41555365a06a1c6c52b84fb18ce590c5d793652c432d6c178960115d14d9663385f90b2a12bc344869b067209ec9b288192c414d963ed87e70abe4d9436756438bf2165425786890e4e20d43f49621a9962ba2affc27b023a0bec15855198c56160aa65c2552cd1207e001881f286953161e18388a86b2a8c9fcc4fb15314fb619582f125724b7a40fd3ed09f613ac25784270bfa207c4f853ed80064fb45494821902e205441087930ed21ea451653ed800640d4344865b93e6058c32d481f903e4f7612a93dc86170bc4b00411186560c2c088535f82c63f9a81ad35f27da28fa40fc81f0e4a40d29f6c4fb14824d7e38d83372d3a4d7a9eec6190c6d15ce02280430ae54d7e9af93c5a78a295a9e8c1ad06ad4f1627d8a5487d3598c1f4535f8e360cdc9af82ab09f62a64513961f15294ee635b8498a6bf1c6c19b82ab15464c56514961f15412e9e36786cb0b2a1a9c5d35305906e1ea4984526585e2546281ac1ad0a692ad66158c272d0e2b82393c6a70e4d11e66158ba52c3e309a145cd3326bd091612a86192609000e00182450e222b0a122d03500061c441458ab5048a10dc30483db081e102498980ab2c1a2a4423c883d088e53dc196815f262911e635284a9089e0db4196868f19f64c5c45289ff15660df42e1826904da286c93282e708f20764152803308be47f2932d5c3105e1e4cb4d815f29ed2c6e3f681eb0dcd0916001871114be0a2c0018711156a40d49e29241065a499430184f106121b441a293b909b20f341f080bf1f4a091458185171635091641e8447168a21243d4884504621fbc1229650a78b057c1458ab500061c449dcc32d24ca20f42239315ad3627fa959c5df09b54a0e21b910f8c1241f61ed840e956b000c3889035156a1b0c5264ab58516000c3889035156a499442187e7250629340b69241221e41f2941c0030e2240d41469282a55b05b4199818ea507293445188a50e424e62932d1f114bd2ad61948a4d11462ad2907c6c708d615728fcc12908b604328f3d22306ea531254bc605083e190c54b95d2a2471f4434786d10a96488c1ba88270d8211d200ac0150e95167e196859ea2431afc99b510f94360bc4561507dab862a4281ac0030e222a7c00187111f4314445384cb580b61b9a618c2ed2bf20d442c5824f0c9d2e3627884e718e12d7e207969108211ace19686d104e21acc2e192070dc90a061408b538bd61a02140c27f05012d1eaea8680968b1744330830c87f30fe41aa43798ab60de2590c03f0082062a58bc4e72ca92bee13e935695a30ed43974ac786ea573255ac8a527312a5e1b6856a913b163455c405b90921ea441e87dd00b60d4a390c3331435004e0a0847680070a2c37087150516004c0018abb0e4227e23b3c3cf0fdd1c8619682310d1e1c84373883d088e0c34330969b02be21143b386d1153253dc9e984d9079a1fbc3128a6a8e431d9c44e832d152e1dd48f085e70e4220f4223969b02be4acc54c47218e422ad4535962709b248cc05a935515160e841c68fa0952f13c43b3832d0e022a5c41e84472d36057c54c94f714b52a5e19686db19f617dc54b87950fce1c849e893d31126225c2a883db2c1a4e2cb1685f5151619b40df92ad10992a5e196969b02be1c84a7b93d2913b0cb4347889d0dce07ac517489d945e1fb619687ed152e171c67d47ed865a1a3c17686a704e2497c54b879519f61f9c2e184630d951d9e196868f09ce147628e86e68b6b18943f740038516004c00185b48bab0cb42fd86e510921ea441e84470baa21122dac89d0d1e0cb42fd86e510921ea441e8447108a175459285b502be490458b851715fd16d62da83108bab1dbc516451d85e620f2139c6c708ca52ba0f5c32d152d000e145801303d61dd400141eb84e6004c14587010d720cb434785fb0dca210c3f3883d088e21243d488450ede28b4179800304f207ac42f89f113d25834b1689ef03ee4ee442641eb8d7209e4347832d0bf61b9441e82f3108a1dbc22388490f5228b442187e725de1b6cb4681eb0a3a16142c5884d10be58b4142855313ea27bc22b92330d0217cc2b296288a3b07dc42f962c83d70cb42fd86e5108a1dbc41e844710921ea451689f080071a3c19685fb0dca20f4422876f088e21243d48a2d0a3e210c3c488ab0fd21e44368800309e207ac4fb40038d1e0cb42fd86e5107a0bcc422876f088e21243d48a2d0a3e000c4fb42f3888e1f7419685d484f3015402b858880070cb434785fb0dca211442187e70fd2)))) (q (q (q (ReplayFast.packedGroup 6 0x20f442487d1088e1ea454b835313e60664b4d4a97a5de1a2455089f323ce08c4331830c90d71c6c3c5c6290e1514762788aa685e7585c02d41d197ce428a02dcaa903a20bcc19b8b5103a22b846398c6506521a2428e82ff24ca39fc741878b00b62a5c553405ba4ca016a3c5c6891a922e245e692eb03da210a28ec1d115c20bcc1848aa717fa1e2a0e8caa9172a07445a882f30a3a584c906926505fe31cc98a886b0c52181c567917106ea2a825cacb9503a22e6634d865b8cb61bca5cac1d10d36147437941d198e631940e88b950e2e35c45cc833123492e566398c6505e62e5417f9265163a456a5cac33d163a462a0e8caa918e631945e78c29172a07440889185173e577490a914f069a43da0e8cc2918e631940e89185173e485487b834d0f4a453a5cacc7318ca2e548d24c2985da28a25e7c2f32c262e56b38811095c30ccc1794ab585464c7cb4642f3ac2e0bca3cdd20d0c0e2b3c37891950d360dd45ca475784ee09d438e8757039d196e38c86070ded0bce5548a410cb60bcc639833906522a4c3cd8a568cb70bcc28e8c73241a2b84333865b17e2125c55a4acfa9760e241e0864a8cb71474594865a8f37058c7f3879b159d2d466398a569653181c37a4ae185e614749068c730de2181c5708ab517e12b8628e86f10c0e196e639868914ae2a4c32d8aa28a3b1c3408842f398e61a2463294c906520bcc6a58c2f0a3a35c2179cae1065231cc632868905e62d446168c1d17e20bc465a42f386520bca570cbcf15c2349c5534ae18d720ca46398c650d1259e45948c2d15c21b9c42287e9252e4e1c61596a718512ca61948c73165231e2b43cacd15452ca66398c6516522a4aa64cc7318ca532461787171ae20cb48d254c9ad0e2c745e782f398e631941798c7998f23524a648b2a85e71a2417986e6ad0f5a3cb435691a00e476c23791bcad1f4ac4520568798e631948d296798e3659c663981d0acdf09f4b30c16d2cc1172636985c8acd309c419685bf8b7e58425a2c6d70f262d12b31c62324cd595641e91e905454c0e35e92f6930314644c04af78c462bda5a7ca41141e174635086d30ba119963ca8b4e8b931724332882710962d3e42894d28ba30bc4136832b169e4c0c2e4c5d10b912d3e19582f10f2a1e8c5a793f095ef188457b55f5abea2042b28cf9d033e433258ecb1d154d592612f80ad0815591e1e28804ac432aa4b0bc513152557b61e184caa86b19b425153db893a126c22c839aa7a343dc8c2834f229d4eae10d825ea6cb06947ce52b1865a2a9a8fdc33702da47ea957cb5108d22e925a1c6d724ca0bfc344844f09521a94ae18e79105e4d94412826d16854a9619b9398a3b305b49e551838b22095493750558d6e1c1a81ac0792561351e26a86730e1531d630792ae8f171be40888d470f165a5463a4d479a8e30ac273833d23653e96199961285e70bcc41e4d6b886a0e126b4c6ef0cce4a5a567d69b27e22b3a6a1c6b90e0934ce7ce81a7209d2d165a288248ec72a143b18a0e963b0cc450742f3888e0bcc5c493db1639349e19686891a4e1b9c27387ed1799349e41e81eb05e62f3263acb1d0a222bda3c5c78b17112f3e5e78c1c98e731cc1ed9233150a145c5334c7397b62a4a613c7e70fa21a2423b86cb05ea044a5fec62929e92f6e2888a6683a31c346328a930c521c3455381d129ea2ca63448a97107a0bcc5204a978dc6180c52b41d18e1a2a9c228868903a229042cf8a2883a30ccc5948a2914ae0bb434e86050c521a2430186e3108a210c3e287e7152e57e42c5864f049e0742594c6891652295c3018aa1107a1f7442187d1108a1f142288fe706ea057c9d593ee97b33e9482a819b21a92f3e2888bfc974f0f041c44b298dc64e3c3018c72963f06b48634acd84aa27ca40fd31514ad0446001881f022250d255ec3372d3921ae43586891a8e2e5c6b48bdb0daa11442a586a704d611a4a5c84a9105a349cafc935b0d6e162c6b5862b0b0a079caf641118e36183c202811105560cdc55e8acd048a0bc4b008ad789f627c2566c4fb147d2af638d860f080a283c1788acd0e360444155833714811706a3995d702e511a6b248726848b13ec50641118e36183c2028111048a11a42e084fb17160bc4b008b1e8b831c6c088824508d212bc30784050b2a13ec55e82f1065609b43c085c0957b183c2028a0c88d32af423484df152911a61308a4308d227d255ec4af0c1e101434485950bf22af417886cf0b8220d426f87e9299627c255ec60f080a2af426f8a0c957b183c20282611406278c234c33d04aa44c2122c71b0c1e10141228d4308d22e22122c71b0222091455e82f1159b58044f945c18b8234cc145961723b12af63078405141d1e2e2888b68848b183c2028245154211a6344859505e211a441a86cf0c1e10144f9859504aa1864b2c846b2cde34ccb0b92a5229911a62fc87e9299627ca122c6d516a22e5419b93910a9617e4567822d04aa18642eb8b6882231c6c307840505fe091408884af09f611a45e78b410b2a0cac13682f10f021702234ca950d121c9c41a92ef05da165455e94af08d217063c5917e82234994514811108a22a4a088c689157a04445ca42458e361a242e084af09f6183c2028245179e2b5c5a085950bf20bc436794cd299509161768727106a20dc3f487a9159a) (ReplayFast.packedGroup 6 0x32522dfc5bf01f21a9c617926693fb141c00a48aba95a39f207cc8510f1209c435382ed057a079c4fe87e708ce03e434485d12bf2162c15588ab0cce1a6c50894090b1e4bdc50948ab93fa119c07c88510fce4d4c00a82ab0d12213c353827106120ae4af386f30e2622ac751854b24fa591454c4ea38d121be452c8a952c8a13941a18ea2915727f407c88510fce4d4c00a84670dee177c379871305560bb4ae18689109e1e4c42a87a90f1248cc4558a872c3a2a2a07cc9fd08ce0aac07c868714f103e607c89fd08ce1bdc15588510fce29e493e9614a813285493e8a1081f321443c482710d4e0bb415e82bf109e1e4c4fe82c310aa1ea43f3877f0d061a6cafc872714120edc105813d01f14f5e30387130de92fc622b8bf10ded172667384ad19b503e619593f106a20d4c2e4829901f2034439853d586560a5a4fec9fd0b7f0cb42df53cf8b165a024fec51313fa21443c486a704e20bb4741ce83057d4f1e0918ce293fb2a7442787932482057c4fe53b5895a338a9cdd18522fa14c485f5353895e1a243935351835a459c86c8b9f24294d2620f864ea63f29742758a7ea62b138cab44ad9905e20b439191e915b10b0e026804b05851d9e3018766a55f1b5c31182310fdd49fe34d86f2a4f712942a15265852a11f292ec68b2bed1d863e68760a3db1a1ca6f51e78fce19928c5c425084e30fa8adc42716ad44ae535827314d1401e2638609086e0f2c1e195c129dd27f692e89fc9d07048c5474e7d8d0e18042af4d2785da0afa414c423193d16fe35385be822f4e6c08b45bf8d0a16fa2e6c5911051119e19485cd04e21a9c17686650f120afc3cf819d06a5118e344872708c6119c693829f200d397e0af941e9ae3057c26b4d67895e0052693c68905da1c9c2319184996b135c26c866d269130be3118c2e8b7f09c42df4c7998e605742a14c738a8657a42a24c2f8c422c022d5c0fd2cb50e5e2d586bb0c4e0e5c2c14c2d886e1512614c0ab07ba103a1bec60d24f20df40194c27ad1a52b4b074c178d7612721bec37d08110fa6302869d07d11c7638e94909733154c5cc4bf18cce12725f3cb950ddd2f360108bcc96871a241ba8b42979f1854ae54bcd80ce047a5d2c54b276a4e3a5ccc457278d2e5e1ed95e7172b19b426a427384e60a8a5c4c3bb08852da6a4d813296bb1e4c39193d706192d4630a928a969f08c43cc4b438b2a535ca574b2b8d124d4a57bc5910af11fee2a985b31da10a6e3fd829a9097188c1189454904f115ca0442738b2a152c35086d30d12214c42892ef0fce09cc41346f18d360ce437847578eae0dba3f1d0c1033e3e6a3ccc625079e1ca22e2c16309ce47b43cc884b0fc621242e245b587aa16d22e2c6eb0b8a2c5a2b5c6050ad52b8633f828707be136a56cd4390dc52b3e1be836a959b589cb1584d4954f47a422394d2954705ac1f084da952f16546b349f3865e57d2444c71b2579198e3318b5c910f13c4975486b8686459a143c285050d20ce1e7862524fd1d8e93d87578bce48ca331cb9708462da22a7c6b70d010bce19f905482c3181c38686ee802b00540b041eb83960a5a00ac01503d60ce419b8b4e82c3058455441eb82c200541948c730d12295c553860315521a8457b877082c30584179816d002a0cdc19981eb18e61a2452b8aa70ec613c49b192ea8a3b01140208fe483d749041794161802a0bcc344816103d60bfc932854f0982147460b844f095239f473c92ae8a3b05840f582f3002a14742a7c33b2466179c9a8836e83d7058400a833903d50fa62b983e882c30054194868902c2153c5208a85141e113c352826d168a20bc3b1454f82c2130400a8c730d120ce452b8aa7150a13c4975844f0952210c3e887e708ea21341b683750b162a8434e856b0c0a1c6c8ed437190d61c1a0b0c6b9002a0bcc36e845702c20cec26a85e70bd60dbc93d86ed0d020a14168849d0946015c1de962d00de132a0b0c2f308ae1ae400a83290dba31cc344828d06724f545208a57154e222444389f3154208c4278860325d60dd44228843107a212497787c50fa2111c3d493cf24460c441868a9706a20d4c106859b02c2198c06881ab0eae11ec395946d06e1005600a854f05e5207e22b84da8f3705b419284798be6136a00aca4108f2174400a86f91732283a24bc04300820ad223cc015092e2aa423c8a4118e60cac507869b05561bdc40f8607154511e6639883317e22e94176879b055611e23cdc70d0f36569c8ae4833906627cc5148aa305da09c43ef48338c5231cc52b870d0f3649ec146851d89822d0c5424497802a2aa46398a57092e290419589f3141e1a6c15586f71542181c1ba8aa30c322b34b2c449794820bcc24b84c1150a12a48d1870d04c220cc551449793e61ae422b849704c22a8c1858acd141e397c28e479b8c521c343cd4833959a44aa28ec69b296d005600a81eb96a22904b4781eb154e08c434484f125d620f4223925f145107ae3448b2b15b213c40f592ea86df1adc385401596a21a241b78015154e13c4975883d088e290450792df13e50dbeb478717068a463200ad68f0a3a2b3c520828d0d122a9c4448887150a27cc975844f09521a94421883d10661f44223827704ea11d4b4d8c2706de058400a4acf8a3a5a3c52086b905e61b7422b93d5154e1a2497588451086)) (q (ReplayFast.packedGroup 6 0x18b438a4c258c6a596440c846b0fce47b2410c6f900062082608cd011a22163c6844c0999fe340a5d1cd131a2e165468248218d3a1c444108c09174630442888cec98231a74388882118122e8c608851119d1304634e8711104230245d185950a2233ba604cc9b193a165464b4821904229825f4c8450fd25232410cba30e22199c2eb870b0bd24f342888ced160e30242fd94cb065a20822ebc69d0d36344c6788d050c2e1b542a585f9162209542eb822d04624f346084ba38cda199c26a85e70e152e5e37c800296e316442c68d7c96c30ef41ce4b5581ca099a4e4c3c92b05271e178868b0d9124e612a83548387070c17048ef86ea46fa374c7230dd1206e0e181f88f9f0814a97477b8786011402880db258911a6345877f0fce51345f4925c822f050c078811683db07b43e7925f066e2932135ca912c1a2a7a0f6c8ed0f9e0ca434482b905fe0bb492f826b0da23a1c234877b16aa306c0f6884323e21b9c5fb84e72c1a30923bdc2ed1d0e1b441948689143607b442186e71522139c2508a9e88d31b4434484a9089e11a450d426b91da1f3c15c82ff24be30e45d1881b04d60ca434482ed1d163a1ca5c84690ef60a642369184903711442278d65094235023e7c7cf11da0ae417f82ed22ba206c1988ac491db000c38b481b8f9e2e8c47788ed24be2d5415c82ff05da206c00a800327322e4c27391849037497c5aa88ef11da4e645b88b928f9f0ae417f82ed24be24e43e78b5511da23bc9528b9309ca206c49dc4fb0029206e00191848f9f206c15c82ff127200549a9882f106a4bbc176925f05561f3c27584af07ca1a244e3837512764554a629158938f30cc4e389c9254a13ec6a8493b86ea4994349481b92720ae417f8003241a0bb492f893b0dea1784303881b186e309c619493b80062a7c272918492730ae417f8b61127200549388a5e9273497c5cb8bf7127224ec9528c7109ee31225cbd353105e09ac34482ed24be1a9c5cb84df153e47ec5264b979cfe59145cb8a9e96c3497c5aa8b6111da23bc9529271172600545b8c4f716e149c60019270a75f149c8ab5359ac624ba49c753518b16498a971d2e32a7d39f63048e7ca60b03bc398525f81f2016c54041eb83d6498a2e3c32d0b8d1c9e3428727105e171e3c9872324be171c37247fb8aa21fea1bcc3b106f1488636e922097331b745cc46938d264fda443c68f110d488e3499222a5270a14b144be787964d624fec70f17cd206e19b816d064a19bc4fe881aa4ff0b9ca43527b8d0e52c2895c03b2ac5401e03b85bc9157163c455935a9fff18243264f81a95a4d6a5f3cf810dde2f9c33385e70e053e062ec85df0e063b0e33984d49d470f1c2214e838d6a546273ec4370ca130b621b8c2d0a7e06bc8034e5f867e1c1a435c07d10d535a69a1965c96bb0ce493f4b458e1e4aa23c0d32b2465182e3c0938e8ae7182c2b94a1186ea284258dc5a70add2ade2358ffe942701d422147818b1e1e02508c4212b9927f62ef86f68f0b16548f694cd0f0921ae03a84448fdb17ec9bd47858c2e10943194781a6c649422dfd38f29c64c7215ec711298d016e02d82710d4e16fc3c2801526a627f419682ed0f01016e15e805b057218a455b836e8f0b016c15e80f900061fc418495a08b7f016c15e859f8e1a181c6b442bd85da0c2415c82bd002a167c38b834326a1167e02d8607057a00544fe832b01f210142828b70857b16fc15e80f900061a242cf45bf8b7e0af43f6868901f22c6c6b245bf81f2000c02d82ed06120ae430386ef0d360bfc43542bd81f20cb4562800316b9016e34486a704e20ae402d82bd0b7e005438d935313fa20b419686d7061209349c38d8105e61534a038d388b7f1a2407c80030f0a16fc2cfc6a704e2167c3c98b45275e11346b8482584620c322dfc7850fda0bb407c8003057a016c3448b1b0b7e35723c2c2b9061209c402d82bd01f2000c196938705da1a9c1798a130f0320b43c28e828b7f1a249c38d571f022c9a233c51119a1118e2fe9292857b016c38a80f908c62b1202dc05b002a27f4194832b057a49c490686f30d36281c50a8a050fee284215ec05b002a27f419482ab01f24d4c2df882f095e1a2435382710dae0af423f844f098220942a58ec309d62e5c52c42bd80b600544fe832901f20bb49a985bf0656119c13886a7105a1e1415e81e7057e04841558b970f02298c5458a870fee294a3c0d62708ae1adc3ab849d09461c041de839b099651042c245bf86520cac088846788ce196a02dc05b05da1a2407c82710572000c2df8781196a397c2cf478180b61e022cfc2ed0b3d16fe19488230b7d2d76194832b0de6119e34d8a1a80b70bb407c82b9099a13ec02d84670fdb03e427d84cd00b6000c22882ed0d121a9c1388b450b3f1e8441783530e4e06a493d446780060ca4233446385da1a2413882b9065a1fb42cf8b5d230a4694417846305fd284e17686892b8657e469c85911a6927f6176930526a51e0607c800305720bb42df8329255209c419c82ff230a2a6454a8a0d0b2a1e022dfc6f30d360bfc8ae832b1419119e93886f30d360bfc8c2915d09ca0cac50240f993fa16fc23393d7142616fc35380f924ce18842338271055644aa4fec9fd142703e415186a724ce18842df8a1308ce4f5c64d4a1381f21a9c93386210a0e) (ReplayFast.packedGroup 6 0xac03c841701763eea57cc4fb0a0a32f2255c3f314be0fde1f9808915f23a1c57c8c4f07ee2fb418084ab0bfe18ac04486670e061c4462a8595065a33ec42287e9291a2b9a57cc08909560c042ff83f70cda13ec2828c3d15d314145f58ae51ae22962255c3f301121a6c62c8d7d002a141462343f787e61a6c33383f7191e316431586930d3602241fb879b18b2005427d8c6e87ef0fcc34d866d0cce0fdc463862b0f3631945748693067a0ccc04483010d3a19bc5738bab2c6e315415e8711189612ac0919639187602d47a44ae990424af2463cc5b08f22e321fbc3f314be0fdc528862b07e60224333893b0d27000c38143f7860202245288775067a1e6c5748baf05da58dc635938f10861f9c9a995c3002a0af462e43f38112231c18085ff15f2141c28d86a10d0630bc1e68cf906ea13c44438c21108a210c41e92ef0f8a1f9c8f492230d260fdc1f996630b36167401d88b3019e4bb425882f50d9533e667c8c2f079a022446383010bfe19b49c5851b0d42152c572966310a64abc684c79b17d530be5ca8cf8918f342418088c70c0233e433680890a361a842a5869b180a30bc580926710a64abc1e684d4918f33e4336938b0a36231a684c79b19f131c63508c7099f3144c66bc51b14c9333e25487d2991b139c9c74c77865a1dc23e9c375110e1f4c9ca4c71a82647b261ac58f29a93086b468c03a5d2221a5f9c59529a12be657c8b398a26146c6494af995f2146c49f893d0e662fe257ccaf9060219b41968d712c652bfe289851919b52be634d851b193d2bb62ce820f2c612b7660280f9177120a64148c5895831a6c537495797e6583460c447982da11e457d49538cda199c24c48c78d36311a43bc24f1cf91fbe34d8a7e8f870cb4522471d865a4c5a2ccc5ff294502262cc851315361664044879b0a36300a2ccc599158502262cc83010f8617fc341832d01121c7468c88771ac51c76289851b197102263e1832d0b320c042ff80890d0619b4333871d16722c3cb0892872c662b7459a815f23fa2bb4375858b25ee07dc46288c72c591c763e18301065a4c5c41e84470b3217fc368854b0d0619b4118931b2d36057c8fe8c8d0f32335a369c3cd0bbe17fc1ba86eb07e6162c9a4459994da16642828aa48d5719b49c545b5846216d2317c4e309ce33e22ccc0890b2f199c23d44ab898a5094098814b00f6586c156447b8e224a5a1aec4370a8d095e03c9476849711441ba84e508f503ce07781372801022612580890a363272044c0891582308465c40898cda4e2c125850718420c0431785ff04961a0c044847f01e62be46228845108620f41ba92ef0fd21f448f4855d0b32165c278895712a61854933865d08ea11ec0a18aff2b7a095c214863681e7308466740899842333c6108c35195a0c043178887108a4bbc349803b2446165c2cc883d10861f441ba84f10496185461085ff0da6152c341866d0d56113c9ca8ba508f612ac24181b901e613543e283cd0fde0fcc1fb835d12ae022438e4c35849614646304c218a36092a317c24b0d3618ba592c4a71a792be6180869b19aa25644aa93170e660cb46014ac18a26092a317c51b19a9092e5368ac115f2092c5608c35164a18ba560c24b0c5e19b4560938b0a223082592c66d272d2b0653e869b0c5e2b045588255016a19bc199963904c23e22125c62f0cda092c9c58af98a22356a125c7c30602185c57c80b504620cb412a9317251e092a57cc62f158319b4288938b16491f0e34d8ac08c5f1a6c5608a7d0ec218bc56187c309e2179463647c395862be431783010bfe31c465c8c6d08460dd4ae687c30fb6488c2c693871aa931c62f28ac295f318bc5618d5b0bca1d8634d8ab08c5f2b0c3178511199d18be2738301271e21149778511051a1a0c28684fb15f218bc0018c768c5f210c3e8884525de139c22886d106ea18bc349922308f611d40db85990b2e050c0e7876109712be69c38c451992163491146eb89e2488c97486ea86031a741808aae9563000c38d430186021a7453c4a59865a5a6c95a8cfa8c43171c19687a126110c0652c883d23d20c04350869d24ce1884b318af894b319b46388ab10d3a4e2c4438a5898e30c0434e8d1086030c046848c711d0f00546bec003270d340e1df82250b791b9e19686e698e31a7454ac50514d10c467f39253110d0c066818ab106221a846389663109e1c8c44387930d3a19b42898a43152a0c0452c4d0395620c443508c712cc6213c39188870d3a340c688c51315290c461888d098d3a2aca681c66d1a0511f601c803d08f9340e9cb8a5897ff17a438543119a060c4437c800312750c4637c8d03000600542578ab109da1a6c38d862918e21a743368bff04620cb4a258843107a211c42487e7088e1c943d4830d0622197c0af92510b1606b429a8355083e093c32792b315292ffe37c8d03000634243cd80150d3a14145ff479b8cde19b4199879a9a131a7454a4d03956231c434e86830cce34446be84e71a064a5c6844e7f84aa164413091509afb1a742f28a949a23330428885e51a9934262888cc29a07187c8c14cffa6aa3ef22f2c66d0cce17943814cf1ac5e0d4a180c30123f9325e2768ad926a531c634e89f498931a8c2fd859129d10c060af830095631a6c34e8ab0984b17e42ca8c249607185c30c8b02984f))) (q (q (ReplayFast.packedGroup 6 0x204c5e18c9f2c720bb49e383cc88cb0c0434d8d130bf21a745d180ad1622022434194cb10321f9c93e8bc3067a175c64f43d594ea13ec2888c94879b02d4b1d40ad87e602b454043bf8d4a4822135c61717e5092e1df839a81ef1b5c5a740ad8d360fcc5628301015a32341f98a9f060203dc18880ad262e4e3c1f9866d04d6231c125426b8cda0c04056931707e60cb49cb8a4c836f095461240ad815a03dc04488430fce21341e684ab09a203dc1e681b70112210c3f384e7109a09aa0dbc089108a1fa407b83010bfe12c431a863301aa4bbcb18820d08ca19741e686830aba0dcc01d88430fce213441e87d10da20fcc2a5828d0026160c396875f036e1ca41ea826b87e609aa0dbc20d036e073a2c1c99d2c1a1e42258c08908ca19741e680f710861f9c42687d1108a1fa497783f306020a3434185830026258423bc5ff0c6a18cc06a9631041a15741b9803b06221cbc3e5842b095e11da009c4b100261b3a2c1c3f309ce32c41f9960d197911de2ff86350c660354b18820d0aba0dcc01d83112b561cbc396874b0f961d7c21584ed039e11dc007811288cb0f3418085ff01ee1a0c42292ef0aba0dccb18803b0112210c3f387e906221b441f9828d241e1b1c3649251096211945768ba50372172c2c1926f0c66035430586c7096221343ee86692c1a26723eec6c7096219a43c8c511135519a631980d500764b2a305c42b12c24b1a2e5c08910861f9c07b83cd109a02b42554583815a03dc04488430fce0f3442684ab09a30fcc58144ab87e634ecb068d10879b0c042ff80f70d062114977855d06e658c442187e70fd21e4418880ad07e602241468c8909563214351861324ee1b1c31a8633040a12c406a912a815b03dc18083cd062202b220bc6a309da182a056c3f3015a297a1e6c0ad01ee0fcc180869b0cde323c91187f50fba0f3420b8d651fce4d7c0af93571871105e3368479015a1a6c1f9808901ee0c04647922325de20d44268d41082e11d634e8993298a254a20bc0890d060c0407b83f30d3602b4647835d002a000c1ba834523590f3634d83f301120c0407b80ad191e488c9778835109a35042f983cd246635921e6c69b07e65a0a1aed22325de20d425784eb24a219743fe42a7837e08f2056c6ab054e17cc2f4860901ee0fcc04483010d361a0c1e68d65135a17fc20b855d0fb64bbc42188352946213400a88ed1a4a10dc6af840f1cfa02b495084bf035e0d7220bc3f3054e02241b6841715f2005220bc5f30c1210dc20443cd854e17cc30480f701120c04341893b086e2e34b3585ff28663232153c60901ee0fcc04483010d0619bc336866b0cd2199c15386ab082e11d465e8c8d108a210c41e87910fce1f744268cb109a22c5c1e685cb0bea189c61786a329cd13460af8163064a301a23ac3f30d56144454f44178d360fcc3558bab19b10aa6304843708e90a9e34d83f3158a1a0c18083f301ee18242ff8329262e2114977855d06da105c21b84750552147c3169313054e1022154c4e7153d0a9e18085ff01ee1a0c1949317108a4bbc2ae836d0816516c42187e705520f9404484d10d4e0a9a268c5ff0aba0dccb18803b0d8e1b24258846f15da4004796804901924b22153c5e7011203dc1808329262e210c3f3884d107a1f7415482a707e619bc333865d0d4630bc13c8583079a2eec6588cbd2526134493c815f23f1160e33385e704f219bc28895c517ae4a4c93c817f23f111d61ed8408882f0c0407b8329262e210c3f3866b07e6022400a92510d46105c91086270a0a333220bc089002a0fcc57c43119806488a125c32d17ed03de04483010b2a0fcc07b8b8d0b06322468a841719a503de1f98683051a0c040448b8d12be160c4e984ab150213a42ff845106ea221c188884510864bbc3e287d12246574c9f7824b08ea03dc067808702864fd24e9c59d0b1e166c1468c8513ae274c687837508a213942ff88870622211442192ef0f8a1f4489195d327de092c23a80f7019e050c99f495f860202242c783f312be33345c683010112163c1f9858312be321420b8d0e92bf2c4c4af8b8d0b0612ac1f984171979257e3cd86670c4e162c13c92f7171a160c25583f30112105c4af8c0700b65a5c5dd4b138b0612ac1808b8d0bfe0fcc044854b0cda33cc3688479182632841968cfb107a2d3c589458386022e342ff80890b1e162c1f9869b0d5633e46aa858319e635643138d5f002a13b4a5188470e4a1c5c6be45839aaa182418080890b1e162c1f9869d0cce2ebc687862725ee160c4c98d71086e193c20580e127553a1e2f984089ae30c0404483f30b1635545d7858f1a1e189c74394ef19fa13dc6504baf9aaa0c04044858f07e635c43138bae9ae302242c58cf91aaa2e342738301191a211c3928d711af93a1e34d87169afb1824a77864b002a359c20f85349ae30fcc34d88ec9abf000ca774d55860202242ca83f31aa9356e2cc936326a533e667c808907e6356c0d68cfc9ab706b400a4cf9860202242ca83f319f235563558d119abe14446694cf999f2162c34e86670c12189c97b84370b06193c10d89932c9133e635583010112163c1f98c2f9ab22ebe2888ccc975714446b24b8d8d360fcc5624ac781b64eaa20bc69d060217fc278938f108a1f1456383e506ea0fcc34d88ed237a264c1c38389239a) (ReplayFast.packedGroup 6 0xbd407b83010d0619b42ca84ab08fa1fdc2c1938b17aa0f3617683cc89570f3417685111771119e0568373057a03dc1f98760836f0dcc05682bd002603dc1f9808906021a6c33381b709562ac415e8703270e18442338599267a30922ccc6a30d4e2f8a255c1b7015a0dcc15e82f5002603dc1f980890d361a0c55893870ec6355c6ae8fdd17a906de1b980ad057a03dc1f9869b156203dc27380ad06e60af417a801301120c043338703270e1d8c30884ab036e0dcc05682bd05ea02241809637153106de0db8a2e89571a8c3538bd086e70dcc18085990cce02b425580f70112356c23d80148b33004c51244ab802603dc04484ab0b6a16645e444ab895616d6180808901ee0dcc61082f50c32165400986830cda58dc12a8bad24de139c9c58bc6895719b423c8cab0a22347a23acf99208e066c85f43cd8bf2165425542f5815a199c1e69297079a0bd423a459980b6306223ac0ad01ee0224180869b0cda2cdc57e93871666163c188851115d64e2c59143cd81ee0fcc00183cd002611d4056830101ee022400a8599108a1f1427684170bfe19b42da8adb15a628449c583f68b6b0c0407b80891ab6005223ac0f701122b5c00a43cd85ea004c07b80ad01121a6c56f8b19166e016c15e8ae3002a1e6c27d8b2685eb0bd434d95fb0d3603dc17a801301120c043368adf2c3e4e2c57742f58c5a03dc05683f30d362ac42f289f1060203dc64688430fce02242ca86832bf2004c2888ad2802703dc04482f5002a004c1e684750a2227c223ac0f707e6000c2f280ac879b004c28885b5011211d407b82f5002a0fcc0018013060202b41e6833d0d3a199c2e282bd0d264e1c2ec85e70b66172c6a980b50b1e0c447de8c6b25a630a405f45cb857a17fc40f815f14b2255c522858f062117162da808908ea03dc17a801507e6000c00980ad079a0cf418085e50c4a1b442a58c151a3e08c41968629016a4c5c422876f0ece506443b8c5c8b6b004c312808908ea03dc18085ff05720a3434185952996095440c881524de596461287db0fce1da423586a30abe1b3c107930f036a517ca084477809a1f3a009c08901ee0bd400a83cd015a0cf423a801307e61a0c0018af317f608c419685c50bca328a009c0f7015a0fcc341866d0cce0af434985e700262bf46008231065a171426a8cb68027199c1f980ad01ee1a4c3088003270e022418085ff051a1a0c33685951842004c23b94cb04aa205c9378723184a4c5c35187c288ef2bd49c58ae48027165422884e7191a49bc422884304aa4bbc3f487d10fce22cc009847688eb16d405683cd067a022407b82f5002a0fcc34d86670006172c2888475270a34d223ac0f707e6000c056808906021a6c15e93871b02165423a45cb999618ac34945b5815a022407b82f5002a0fcc180869d0d3615d4351858f000616d42888caf16020af430f85b319a2095461291dc8b6b022407b82f5002a0fcc00183010b1e15d405683cd067a1a6c336866708fa11d4691938b08f6318c3fb8d3888eb02b433380f707e6000c180869d0d3619b415e86930b66179c23a8583271635745938c230bf20954a65823124d64eda2c1cc6f15de02d467f881e88eb03dc18083e506ea11d48df447d815a03dc180869d0d3619b46578cbb057a4e2c23a85b311de311a1e6c08901ee0bd400a83f30006199c38380ac86e71a6c54743558e224be217ac2f506aa02b4333878a86ab147c17a8355011203dc05683010d360f3420b888906e50f3634d8505195d0dce2828ca886ab02b428f869b06aa1c6c82a4355815a18a41b742f5815a0cf427d83cd0a0a2994180808901ee105c28f80ad0d36199c2c187010e3628e407b84ed01120c042cc884525de210c3e888490f5206b425788470e4a18b434185ff06e614d423e832d06aa0d4c12780d515da0bd42da88b30b250dce1b9859b0ab916d6196808901ee0c042cc84ed108a1f142ff86830cda29640af84db07b61b4c5744583a52e4e1c1268cc6896318a494d43cd8a0a02b434d8667079a4a5c1268cd0879b13ec1e6869b0cda32ec9c58c46879b147c34d80ad0e0206b404480f706021a74341866d0cce0dd41ae858b0b1e332c6578e830b0a264c16a849d2ade4e9c05e8f6681ef12c407b83010fde17fc1e680890b06302c0b18a591611160e27d84b194c2141425844d1865a1c9a1b8c33f06e112c607b8ce701ee325458480f7079a302c18087ef011219b431282310bfe1b442a5832d14b24c5c0af88450ece47f4627426b905e1c8c38e40f7879a28ec26880890fde12c418085ff015a152c1968cfb108a20f43b7826b0b062c1c676823101ee18a43888c4d10ee4eda2c1c667011202b43f7832d060217fc67d883d04d612c42a5866d271611ec62a80f7161909ae42287e909a202243f784b1060217fc336963504d62c1c9c58ae689a30f3418080890fde12c451d854b0da217fc1968cfb108a16d44f644b1815a199c258847b193512c618087ef0bfe0224258832d19f621143f4963515e112c61e68bf88957095430c94ce87ab1a941c6861d18690f363cd89ed079a0c0404480ad07aa0cf425584b087ab0f540568821015a3e9425583cd01120c044f684b194f658dc51144ab87aa165c0564465816a048cb1d43cd87aa0ccc05680890d3619bc3338b1108ca18a415e87110e0a)) (q (ReplayFast.packedGroup 6 0x1c5c4768537081e1354679838712a6316c274947f1d952c4e2a9866b162651fc7684b138aa2154c1e180931da12bd657a881f903e201257ac32912760b9c2a8855315ea1c5c476895315fb341c6878d1915fa4c5a57acae315de24ec17c8abf15ea1fd47684af58bd6176c2068ec11b463abc5808af4960f541c2a387dc960354246f34aef92762afca8b833b158a502c74b4ae395de24ec55f85ed0cfa2b8c1938afb0592545c5804b039f0258c2580cdfd032a385257ed36326b52bd61f68c5a95df24ec55f889d0bda19f45738333114a228c571832705922bbca8b8e2a95df19c433d867d0cee19ac0c1933901b248543d294f315bd2b9e33e85ed064a2b8e45288a32b9d2b5e7018e05069e37fa4cec6a32ba124ee571889d2a6e2b9c4ce8ad70afe19f433582b3143621640d6893b15512b5e43b85eb0bb601040c388ef19662b1456b8a9f09d24a4452f499d95ce2afc44e899d15de38ac3228e2c95df2bbc1a58e850c8a3a22575c3cb0b89267657195370ce219f43358aeb06760bd4159817d0236061c4ce933295db086c9404aeb9dda26ac5719537157e15442a9833315da2bd412f940d00f2038499980fb0b722baa57ac229249a2baa576d5370ce219f418c95cf05ba01b49d54ae78aa6155c57383d115d92bbe74b86451d312bb657380e515c654dc55f86710cfa0b7412f85ed0cfa01c411483452b9e0c9457d818315d751a450d4ae980f201dc2e24ae795ce23b45404ae7aa6e227433885e30cfa176c328864d0792039c57382e1029a06cc2e2853900e223bcae495c495cf178c2a885db0aa6194432683c9043e16e2571cabf113a178c2a885db0aae2134255864d0e2e48d47158adf8bc6176c326853d0c9d2b6e29c94aa95af2aa454f84e319652b4e2a9855509220e72563ce2f0ab63932560c4ed09de316a55fcabf0aa22aca55fc5531586163c55c4a6187822012508c551142223b46834a118aa623b44ebcd0f0b1e34624e9d307262d26b6ae783249357154c2ab83d128b1267656392d692db544c70b45cb8bd6176c2e548ef8aae155447749619ba611bc730495f8bb619ac0c286f692af391474482931bcd254e0018d1a8497154c2aa824a913b2afc4a987fb0aa622724a9c7191277000c54048ef854a4aaa44ec89d118f15442a996571afd22ce3188e6c91133394650850919e521de7388e1f1c3a0d2470d484d8aa2155cb0348479c56554470d48359d120d2c71648219c82156c755481f8bd615442ed85550782205620783868dd738846cc8e0b019604fc971400b8bfe04fc065872f253e210439c874b0dd6028c005960a9027040caaa47fd879616da3fbd56f078e11223eec7dd15491fd61e485c48fdf17842f4864c8fbb005467e47d381ca1e923e8c3c725b6132a3e7c01515491f1687b852b23a91f0e87b91db0a6647523cdc03103ee0e6a3c8c01512d91e2e298852f23a51da66b386ca8ecf0a7c17e4761850e47fa394ca390a361ca43a1c00314751ca628b85110a3628f451f876314991c9e333866d0d5d1c767dd9067033643da382cfb70836471237dc68518911bc635b84570d5d130e035806709851b4e35191e48d8f18ac35a82788d3b019c03584c68cd31a7425086688d5f014c02b84a28cd319a455f86ab8a32146c655469d8cd230dc28d8c008d371afc14286808cd31a6c3348c2b0a0a3002334c69b0df2300428b8c190cd21d8a34dc4a10d0729ac28b8a8a8cd3000c606466581f64efa32ec0572b51188e8c88ff308de468230fc1ad240102de031872f0f5e1d0c05b8390848f187c12345b58c4616d231ac2ff22cd187627492ea8c2f4a4c2b285848c231dfc332460b87760e7220bc6af082d179600986dd0bd60f845a345d78dba2d4c26d428180261b7422b86b70502207a2e5c0ab082117162a985510b7116fe00983390cb516d637d85b50cb247da2dad2670cae1bea2ccc5fb0dc9160e30386f086cb16242c283652b1d091e98681e925fe091a2bec013268607e410e82ae895708940ef447d843a50aa23cc013056a0ac411193a288cf1c3459444178c3a15f21fbc08f00650fce36e96928603359c6b784a71a7d0bd6009804300820aca0dbcd1d25b903de0098071008601040379640815b076491885891a061612044c5a726fe35a42c240138026143417a83f30d56022407b801309521a94180869b0d0602b41fb85ff0fa631042c784170d8e005441781b70e460cb437243f79996311c2c794d7165502b604480f7002612a435280ad06021a6c33383f716861f4c668847b0a0200520dbc08901ee004c25486a5015a0c0434d86830cce11ec6848b430fa606da1f9c2f514c90f561968a3e86e33fc4239918e85eb145c00941b79b020f54668401381ee022418081b7002a0bd46ad808901ee06dc00a801309f60fca009c0ad002606dc333869b0f360dc21f9c08901ee06dc00a80130a0a2ed21b9c629067e0dba17acac1011203dc0db8505002906de0568373057a004c07b83f30d36199c0db8ab11cbd06de0db846706024e3c42287e9015a0dcc15e82f5002603dc1f980890d3619b45589635270e28bc2df8cc70a2211e46a94467815a0dcc15e82f500260224180869d0d361a0c233938708fa28bc6c08d792bf24d9c98e447d8d36022400980ad06e64e1c2cc869d057a16cc33387030bce) (q (ReplayFast.packedGroup 6 0xb9c33e866b02a605346ec82b328b20a4c5a44b4381ca08a4757864504c92cde1d1895307562cae5698ea4964f03bc99f4b01851a514c71b829316012c8e5898ead0d8a2c5e754853b1d5d2c4e2a885532a8a3aba580c28f1bb2060c7464afd9b6e505c6cc4af5830a3a32577c0cf1b322bbc0648db695df17ac2ed840901ad2b9e99d8ea4958b03140688db09583087c3fa458d8b1e163455d4909921206540cb8da6853f37541a78dd2822f045c14f8a349573154c2ab821b03f927560ad929886830d0470e49099bd206846d547678082155c2aa809501fa00ca14fc29f13fd1c862a98557043e07f21a0d5051c310a7e08b85530aae080414f83411c9607a455c429f853e07a42a98ab8853f19f42f68767064a154c2ab811704020a7c72482e90e411d9e2a98557022e08043b381170aa624240f489d52b9d28466e88de493af275c758496192c2388a14fc29f022e520c40249d79d7e15dc72949619c3215dc71548c787ca0e1a3b3c3471c950a7e508829f0baf0a744b8429f9422045c14f88c70bae045c4eb876702ba2bf457347678aa21d9c6838961158237842398ec4958311bc2358de292c33764754846d1d55254e1d883b71d511d9e508811715821d9c4eb8961022e26e45638a1115821d9c4a98ac30aee0ca457a8ac48ecf05543b34ac58aa6361c1738aee9583258408b89b9158e284446385d70bc6176c2a982270c9a2b04561857717ca343c0018ac50e2e361419a925f14892b1608b82fe853f0a7c17f4ac18bc6176c2eb88c7044e193403f81171422154c2aa8ac512a60e7414f924d2a2126e62a985572a05254e50889d706520b9c57a89b915de254a4dcc96115ea015c58089b893bf154c2aa839a93732c4c477882113722b044ef4b1398ca2082580c5eb0bb6154c2aa95c708112bd608b85db080a0bfa562cafd2a49275e4eb8ac516012b0e752855b1c71275e4eb89609423258446385d7022e178c2ed8ac314222bd2583ce3f08de373a508ca110e2e2c0e2ed866b0ded28464b088c716061c4c5084b039586258446385d7022e178c2ed8af58c9a1f840aa8b0113af15442a989d71a0d2b0e46385d7022e178c2ed815d15ea2b0c57ec15d0bc6176c29b87e10c9d2bd60ae811715cf0c1403f84ca958b057446385d7022e178c2ed8ac38fc219324b0c8c70bae045c2f185db1da225840ae83050fc201fc3278abf8a6e132a4b0c117157e50544b04abf918e175c03b82271cd62afc74b834d1c562b7c90a4abf8bae3ab47638abf1bca11bc5404abf843a396402682271cd6080c1d7829f249a060c0c38dfd1c563684765813d01a20fc44204961957e175c08b8ac302aa1d9c74b8041158a02044b089e0958b01040328697162d2b0e2eb85570aa2077c55f8ec71da23ab41738de508de2b0c68d832915dd2afe2eb8ec71da2231c08b8713274638ac765852f0fb927666098bc524be3462484c90913b207a446648c78aae1544a278abf0bb619ac37b8715118d2b0e74b867d0cd60ad4a078de508de2e0a55fc8c70e2a045c19c82fe935b3b44757855b1c89262e4b68e2a918f175c2a88ed11d5e39142ad88c71af525861948ae7162522764b08e668d2f17b433e89ac8baf154c08b822b0aa250542dc41178bae176c33586ef113a175c5618ac5157e2bd408b8549879657c403d85c4822f2afc5618af5113a190c2eb85510aae12ac2aa95972a6622745618ac50fba2afc2f585db0cd61bdc20284092a160cdc34b951715fa05e40c1895f25562c0c7208e691d7a3aac7408e131d8a378c10680d5075a1524149898b022d2c0e5818d9b1d4e3aec1f8846b18b52c0e34b852d1b3a3aa41f7854918b52bf665985231c492bd644e85d7158a1f7445188a515023b2c47784df153d2b0e55f85d7113a17ac2a885db15ea1c4c32286490fba2b0c5598a810d0e0d742578a5f1d8e58142044af59232175a571c3cb127515262a4837514bd15262a485510aa635dc6bf8d5118662e7435186d508a209b4a1b9250958b1c4c2f185db0cd615fca8f86508aff178c2ed864d0ca215fc50dc22b0fe924ee11485c49233176c33586ee911336641f78ea68baf175c4448919157e3b4248cc5d7158a24ec44e85510aa6155c11595170b721fd41e589192c0e551433e866b24322c1a48cc22b0fea178c2ed86511113254c38b45d7958a24ec55f889d14360b9c2a885530bae08ac2dc87f5285e01ac5718b230bc6176c57786508baf19c42f1867b0cfa176c2a985550cd6246403f8069044e15a4327864d0e2e23b429b839b0bae126444449198bda19f4a178e97065a2b8c48c817b06492b8e2f6867d0ad20c945894a1b95c6286c1948abf12760b9c5778ed094372afc44e85e30cfa15442ed85570cd63a5c1988a1b056a581c326864f1cd61c5c29e834d1c552b8e49d822b158a0b9c2a8855315c60ca42dc87f507962bbc0c28b0695df15442a988ed15f92b8e49d8abf113a08ac17385e30cfa15442ed85530aae19aca8b87f5056a072cb03865111da341c6878b031a312b1649d85510aae2b8c57782f903be24ec5718aef05f22afc2a8855315ea50bc58b85b90fea0f1456285eb0bb610345898d971d1a3a441f68a5e9647551474c4b179d2e2b14589c32d14992bd649d8ae315de2afc2f5867b0cfa15442ed85530aaa19ac15a8af51626) (ReplayFast.packedGroup 6 0x2cc6ec85ed0cfa176c3358181030e388474683250dee149460e832d1a910b360598dd9059a05ec6cc42cd816637642f5867b09aa3aac2ed866b014210440be825d8dee3192097c0510ecd043e2a985550c15039625a8d67097102ce07280b31ce6084c1078e61109a38da072c0e5016639cc0a0810f1be603bc12e81130ee604ba12ec0b31ce615442ab828d097504be077804b1d4e02cc73981410072154c2aa87450e961d4494f83a32a620e9c752839d08fe049415c82bb0e423932087c0e51d4e02cc73981410072014c087812f0e9609741668db700921cac39b85b71c6e0a4cab281131c1603b427283f78aae155401f83f68b6f0394753825d0072043c0598e7302820b346db80490e561cdc097874b00a6155c2aa80430dd60a3408980ed01e200cc705808f09cb366457795b0859b04bc3a58053016639cc0a085510aae0b3471b80431026382c0788113051a078a166c12f0e960394753825d021e02cc739814100720a4c0898007001e4b2a12ec0c10192033c57e412f81ca1dcc0728ea7021e02cc739814100724a7c0268e4d025e01fc940412f80720394753810f016639cc0a0929f009e277c752410f87460ecc1d38b2b1d5103960598e730282043c01c867d0cd604bc1668e0b01e2039414682b3022621343a58e6104ba36dc02480c7253e0d3c7108eaf01ce14f40d9815b029a19da12ec0b3021e19f433580e5056621347308e730aa2155c06e834f1c423abc29e81b300f6077a072c0b31ce6039412e8e2081cb02cc739814101ce13940728e4d157226ac0a68971036513961668e0b01e202cc739814109ca044c3a5873b1cc216dc3d28d988b6f39840598e73030a16da375c5510aae078a2dbc3491d1913960598e730aa2155c25dc29303c638da166c0b31ce60b3471084bb052205e474644bb8166043c2f5867d0bb6155c2aa866b097616dc159886910ca0a947558411141a28242728a048b6f15442ab81e3016619f4087866b05620b343e944bb859a05dc71042cd816639cc12ec34f1d5e39843248260825f15442a98203042e084c7568e610c8e0f242db40b39d5e04bc3a98e610dd63884068813f059a097401c85510aa6485c7568215016637cc59b929f0fb21d1c7548eab08da14bc67b8cf50b1e12ea3a3c25d016637cc0a7951c81670974059874728de3aac23695491d5104be757851f0ea639843758e2101a204fc166825d0072154c90b85371d5a3aa4755821512a611b498281c50e6237cc23f80ed029e2d0c097478f810a028a375c7531cc21bac12e80b30e6e05dc6cc80cd0f1d25c629e8eae8fa705e4710478f81460214aef8db68ea71d4c12e46eb81661cdc70586eb1b321e943c78e608f4b0334a9e478f8f1e388412e81591c1602cc3a392991d5614e4a138ea88f1f382c3758d9901661cdca9f4753844e03a413386491d5d1bae70587530dd50b3602682cd137239323a9c75315ea03c4059874702260a3414a89711c6d1d4e0ac825d01c600fc0598759028604dc7548df3078e48949688e4d044638dc0c28ae68dd73884705945b0fa5097601c825d1c9a01343b9878f1cc2081c3d28e21027e27541218db728b62c043d2825d1c9a1e3c7308207009a1d4c01c86ea96031e3c730825d1c9a00e40268773040e1e94710813f13aa090c9aa8db693ab3a9c5a487530b251f4e0cb8db68f4b02cc3b987470e6e17ac2ed87a51b3205dc705895f1d5610249559427162e31923d2c0a115de02a23c7c0b30eb2097472687d30f1e388442689d51c6d1e3e3d28db71d3a1e3c0cb8df322d6382a3e9c7a51b6e1f4c0bf8e0b030a065c71047d38aae1544b038e3701661d1c74682951602023c70580f1022604fc3e98e20960317ac2ed840920552bbe4448eaa8f4b036c3d249d593aa2b9eaa38e8c93ab366405987730e6e05e47058eab1112561a3b9caef1d4d1d4e1d18772816702cc12ec21d250102ce12e8e4d0ea637cc09b8b13007201344ea872b018202cc591425d84ba366401f8e4d0ea637cc09b8b13007201344ea872b021e19ec33e878f1cc203440638e211b6e014404681772a6927562a9855507461dcc50d8ead07560e6c7524677874619c433e86770aa619ac5738ea884bb39343a98df3026e2c4c02680390ce219f433b85530cd6275412e807d02ba05647548e2101961cac573c3a92a222b9a4eac07901821cac3b980dd01ce2c023b9c5510aa62d3a12ece4d0ea637cc09b8b13009a00e44ea8e61019a1cac1d187730aa2154c0ce8e21036609743168eaf26ba14f4a9849d58ea61e3c6f947538ea62d1c73047538ea6030406680c715f91d4e72682071d3a1d4c726804d007215442a98b530e560e8c4ea4b538bda050c754955b067e2bec17f4b4f812654c25a4c5510aa618b431885b31d592d1e0a787e10ea71d4c5a1c2c91d392c8e05e8db69627081c1058e6116263ab24eacb3701263ab23a9c2b90ea637cc09b80ef13aa0492580cdb7033638824eac47f0aa6155424284891d522d84752478f834e48146db42f7809a082c39542cd809a012c72682cd1be5039607282f705720aec6f98e9d029a06cc0988347057a098217bc2f716262c8c75686c513aa3aa217bceaf1462079c4268b43168e3ab4a9980e504120b9c02686710cfa0b840d98b370a7a3a9c58082f70f1e2bbc94f4b479c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee41ba87d509692b16058853d0ee624ec766440d8fb2169406780b106da17ac2ed840d1bee3ac475d84871d7602c475e893b87e211ac62547d98aa615541d047b5821e1d961dd95108b4b363406081a3034e363c9a58d8a86f303040d941ef83de032c0628d8b25a654b20f7c1ef0fb20304a0b41ef8aae24ec2a983d1018a2b140f78a571b7202c449d83c51b86155c2a896071b5a156c0608daf0aee0de41138dc50c9209921bccdbf1b8615442a98db30d8a35ca0f7c0c5158a295c6dc80b112760f146e185570aa2581c6d6855b007e03042a983c703de369c5738daf0aee26f496289ab1b660aec5ee41ef878e02c40628ac514ae36e41ad893b078a370c2ab85512c0e36b42ad803f00c20304338855300a6054496280811b66086c6d78577198207bc3da837907ca3294222847b0f7e045c28a839283df06d4030805f0eca1d7c3d681ef03a60bac2d24ae780aa2ae496289aa95a702c41b68ac30aee2b1a562c08d254e24ea52bc5530aaa571a1e2c3c907890e3e1ad838e92772b14a2d893a8423080c10a821114ad12e62a88553097107862a88557040608340f08e4094c3190c22440b387564a7a058c0b32c0a02c252ec5510aae549cb0392fa94af15442ab81df1c61277e76382111c7d27561138264932703c439843f788da4b9caae80ed07ee38524a9c5510aa616542c889bc8977014c25d40b181662984058493b81a2032c6c948d9890e0712058c0b103521504058950b1081231e027804d1c9d22ce4a98eb4912b2e5c38a48418f9e29da40fc1451cf5204e101928125f51f6606995528f4b33dc2c78cf48ef72a9400a8b768c8f3b1caab8eb6870739941a78e76816302cc1c180b0825f14f4324871a81b734dc69885910b1e34b2058c0db0c8e02c40598dc1025e3694338867b11b214f429d8dbd0fb236fc24c87a51b7104be53089d481b702c405985510aaa36acacb8a611c56207c70b82110076154c2ab8e25076a1decb028e2701b6386c423893b01aa04bc3ad95e51bd2204c10e954090273864a08828d249904be06a87cb1c52581471385510aaa14b4463843081b7389406d80cf1b22023495340db903e2bb406d877b025e204ca0b8d90902738640268dff1c5638941da8e17042200ec2a88555010e204c39587372b460e1a409cdff010e3864b028e27027a37a445983e5249a0a34053477b9c5638941da8dcd28b636440678813108205040a18e1d0ef6389a420c81f1c2e2bb470c804d1c56084401d85510aaa1cac39b934d1bfe231cac348139c4a516c6c880cf1b9a38ac1da881f1c2e084401d8051008a178c2ed88470c9e22544c988131bd204dc2a88555118e21024c9c8951b2237346ff953d0e721cbc0a196051c4d24ee70e8e2b0d8a24ea40fce2b103e387453096051c4e1b14426893b8bc6176c423864f1575207e2a88557289d191e0588646902b08ac91b46478c8e02ca402c5e30aa2176c2a985b312761942323cdc50707516c40f40b18166154c0589247100a0f0416640b18166154405883831326388a1c1c0b314c202cc3ec881502ee069470640b181660e0c3238a61016227560c088148163591c5308ebf07560e2c7508ddf0cfa154c2ab866b01620f444eb89d51cee213471e82b305262daa4eac553129a377c022880f07863aec4ef8c9881633afc02480b10bc6176c3278e65259a08544ea96051d76050c4ef89b90e6237dc07695be93bf11b475e49d5ac0a39dc75f85510aa63aec3628cc90b1a33124dcc137260925c60a681b2878b15442a983c48c8f298471243c58c8e49a21c1c3831c520e0c1e280b292a73b142438dfa878b107c1e2881491b3095c40243c58cfa15442ab866b030a060474a8de328a215442ab81e311b239021c1c41f074e032402480b30bb606941c1881502ee06046e588b318520f1440248d9852a281a1e2c0450aa2155c2aa806b00fe0f141e1803303be385470880ed1c02050c23682110e6120562f585510bb6155440a43839bfe2364064841f0bd615442ed8555081e36441c1808507de02941e1873f1c4e1f04296842a91b31d4c0d38de8916715442aa838691133b444598ec08fb315444c947a588da5482281c50311b11dce3b98483090a37d23b9ceb3091237e23b3c14d27cd1d4e029810307ed1d1e29e8ecc859b106420d8eb0816702cc6ec87471c160b340ba8e20859b0b343b94747859a06946db42cd859a37cc02880b31bb21d9c3a342cd8f4a3a9c02880b31bb21d4c75582cd0a3e010407d9275010602346cc8889019e029439f87c12ae63a943e9c3bd15a51e963a982cd0a6e3aba3a3ce0b0e8e065471047538e8e38843d28e0b0ea6065c9698db68f4b1d1c71080b31bb204bc3b9c19f1b6d1d4e3a3854105991d1e75580b31bb217ac33d85ed0cfa176c0c081750306136c2088e0b1d1a2c0c192874711121d44267832d17dd1d46637816317e91d1e4b882cc8e4319c433d805300ae127a375ca5d262a295a12ec5eb0bb619ac12e46779a8a35b468684df1aad13962728aa484bb06040c1841104b9182e02893c08b6f055c1e384c889cb15442a99514897703ec93a44b98c8616ca166ceab059a382c26785eb0cf613540598dd90bb619ac25c86f7030638842928a92897317ac2ed84b908223aac33d84d518c912e675582cd1c16133c2f5867b09aa) (ReplayFast.packedGroup 6 0x22e2181c6090c0a22bc45f8ccf062222e42c5858f2d02230207bc68f13560c0c15c886501ee21c2181d28d0d5a0ae40378071051a0c0c44d88510fce1a3c020804505d61b2c2528fe49423144c44149b9913e0d0444749ab8d5a59a24c5d13b07da3c1249dc04b1371245e01f804512030f6caac48ff8c0a15ba3b2c043008a23fc48086050ade522c2c587650d91242619987d891d3183c01f804507b6104246dc04b269d03de13e80f68dd3180c374489d83463cca3ecc32f2c491f560d690be8f7f424c14a90b08f6b1d9447482e912051d9617682f1119d1d560b98b208e9b41bc9ff90248d330bc47f2460b8d6e510a300c9130682245a2d2c2e705e2235c2b9c27b05e9127e2ff888e892f0bc48c2440da6c61b3a1bcc6bf002609ec1f943418d3215ca197c01304f6125a165c5190a36250a097c5130a36251202ed49d0e9a5592007c1ef016219ec33e85510aae19ac007805d1bd206040bb81851bf637240868df108e60b2c6d380c7025e37b46fe96071bd648642ad9538825f017406480c71bee0f146f640ab9cd2031c6e0405f8d421a3c56c86c880bb003c0f780c100ba060402f8e250192505c6d5405f83de003c02e818100be05ec6ff89090aae1544b0380b106da06041e2898b0cfa05ec2f68187064a387c2ed866b0dee154c57682cb14ae258408d8a4517360cbc6ba405f801e01740bd81ef030219f42f68187064a19ec2f584db0bb619ac37b8e290162386c06380d51b563894165811b00be11ac71385db0cd61bdc714949f0a6e38b202fce1f141229fc1978a3a80bb003c0f780b100ba05dc0bf8dcd1c5211cc02f8e1b018e516c6d5405f83de387c6e680b106da19f42a885570cd6581c1a08e17056a0de46d5405d801e07bc33d867d021a0b2c24f867b0cfa043402f800f007e017406085eb0aa2155c335818512be136c05580c9018e180429c83c7025e581c1e28ae7243210340d08e12881b02c41b685530cee31941f285cb24ea015c5088057016203bc239949711b63a3c14a8e38825f068470140ab8596068c6d4405f801e00fc05885eb0cf619f42a885570aaa19ac02f96070682103408685a5030a257c90c84db025e36fc6d28dc11b6a36b4237829511b62dd45c0803309d202ac528412f8cfa003c02f8341081a16940c2867b0bd6136c33585570aa2581c90c895f0162032430083c5025e3b1c6f08e3f1d263b142ad82952a1d18060d08e0e825f155c00785512c0e02c40508765021e0f140978de31b9e548c6f2846b2b7104be058836d0aa211bc0978eb71d1e38e45619538825f03bc243812e8b4b07bc24fc9091bfd10362ab85512c0e02c41b6866b03de19f40bb817f1c4e373470b8dab1c3e0ad42378379852a03245bc8e25078a262a1a0c00f018219ec33e82cb2696043202fc67b0cd6003c05081ef0cfa176c02f8e1b1c4e373406380d501de36ac7128a5705961d94711810d02ce121c0bf86f7025d017e00785eb0cf619f40bb895f09b60434165805f068236fc2438378868311fc06480c71cca399c08784871cc5017e030834106f203240638e650eca017a1bccdb11b721ed496643418cf6003c05080610ce20e2c24f805f018e36940778dbf01aa04ba165c03f0aae1554305412f80ba0184058855108de525c66e92e728c2338c66d84e10c021a1c37192730595017e058836d1cce374c44e8e6901de4b9c67184e319b5003e2d280cd06f21f543b2810f001e398c6f68e67090e02c41b685eb0bb6104449d8e68801f1f541bc8765021e10340f780c101620db42a88553078a04bc00782b9157248546f48e271c56258471184871a5621344b6400f95da04bc3ea83c506f21d94087840d03de0174030805f018202c41a092151c4e38644b08e2306b6121c1c987550f7e003cab04341825e10340f780c1242a37a2097c7d5078a0de43b2810f081a07bc4d58ab9068204bc3ec8e1c825f26ac55c83c50cd61d9408785db109a2b1c569950d025e060c37b4ad38aa2154c5ef8be117962b4c32347d98aa6389c71589610d8a2f821a0c9ab15720d043ec92988ecb19c433d8765093d1f664d58ab9078a01f40a99511109a043c5638aef016219f42a8866b1bf237f46e48deb1bde1f6493f4aef95de2bd457e8e5905763a1257ec12319bd2bd60588551160e11bc6b38de52a46156c6974aef9cf60aec72a4ac7816215442a98af5160e2bbca148ac71d8d2bd633e866b056615442a98bbd177e2cf4569946895df02c42378d672a462f2a3eac379081a169406680cf03de0304058867d0cd638946fb8e651d762bb472992151cee26ac15d81b302a6377c42682b308de38f41498b3c86f31f542d280cf03de38940ad840d06f12b1e2ad8bdc8fab030420693a50fa91f66058836d0ab62b1c90f82bb1bd51f561e3840d0b4a03340f780c11c3611243248e2c881b169406680cf03de02c41b685eb0bb6154c20687d90faa14e40878de91c36388c71483c515da12241f889610822317a3eac0cf03de1f523ecc7d50ce219ec52b84a28fab389429d8ec0881b19c433d849d0b4a033405887d9081a2bbc57a87d50ee624ec6fd4af58162154c73383c515da1dcc762942907e2317a577c0b106da2b162f585db08211f5628f80cd03de017403080b10aa2154c5628e1b1c460f14576835b090e25841c98c5f1a56)) (q (ReplayFast.packedGroup 6 0xe2c3cc8e83047e07ec7bd4019884617f4020801b008601c412082430f32394474f8ddd1c7607e416382931ce9002e00388e7114e0954036807104ca005c03980bb11aa02d4288851711be2374b0688d3088a108c7c2400790ca1a64038806f060e0d0444d83310d2201c403982f1003215642ff9317108a210c42492ef0efe1f9c3d4801d0b1616e436496310aba1b3c32f86a5039a0ebc14c846f01ee4e1c322864306a6050c01a8007007e00d477d8f0b01a214cc42d81c4800f032c0058005000e028c9f9960a81ef01b400b8711057a22e405d93791281007600c82f10086011400e871125e90076178801906624c5c42187e70efe1a44037806d008200fc01a80170086011405d81b325e600748808f0f22de3fa47cb86cf039a01241d7800a803b0bc4020803f006a01142ce859b003a3f847848f8f027e032c024808525c900762cd859d05e20104021855b11d63f647ba8ed70cbe09bc09f804923de359c39840198086011400e88ff003a0bc419880f7135e22fc037806d0032005c05d81b3035a42cc1a987a12cf61e4c09592df067a244a07bc2f10c5200fc022871129de45c4788892d07e2461200ec2f100da005c18a8711057a007445f80bb26f2252a00ec0411fd601148b8806f0032007403980f7098e0e748c0846f025a4e044b24315862a0bc42c583310d220d7445a82f10c5a01bc036803f002e011405d81b3035a42d485f8ef11ec2190c05a842d216d0d766b3840d28950d06167889e865f017c465858b0b1e292c46042cf859e0cbc03780710fb2226c183886505e218548ae432f859e1a641a086e100de01b403880730e1a1f642de8265060e226c4dc885f10ca224c17882550b2a4492167c339059d0c563c889b48623095442f430f803601c495e8a4b03f20b1c2b942cf861e0b3c28e833706520c44037807309960cbc18a807100de0c1c00c801702e61ac43b288a705e21dc218ac01b00e207ec34c86b900de0c1c00c88e90ec604b4170866f04d219fc0b086ef0bbe136c356815f062a1e543f383bf06220d041ae430f859e147419b83290d320c44037807309960cbc2d2830f0f0206ea187c69900e201bc183801b03f623a438686b906220d0400c812d05c209a433f84d702be0c3c3ca87e7077e0d7645f88bb06ba23121dfc3110682226c3c8835d11c60c2c4df435d8d0e167c3da83bf06ba25922d2c06d066e0c440378019002e06cc3aa42cf8a3a0cdc34c8341003a01cc300870d0dda4dcc1cc831100de01cc265832f0d3201c41a0870d0b7a292c31585a517320b3c1b745a58d321c3435887d500be044446b89790b4a58023eac05f022222d23dac3bf12451d96037806d062206cc00b80bb0eca23844cf894705e2058c05a8f4e8ecb1d949ef8505088e23543cf91f28ecb237c17887d48d630c44552850512a918069c386988a3b0cdc34c8341003601c403981f90a3a1ad452585bd067e1ffa28ec33700e201bc18383290d320d0437080730b721474303870d0c52193412787b50ee21d94300891511a223c4522858f0d611d963da87652966233a3b8c073068201c42dc88bf118a23042c791868ecb4bc498642478462091a28ec071066e01bc183831100e6132c19787b50a3a22d44bf88d7061625e2356c23110bd1a6602f88a28b3f16542c789ca8623017c188870f00062622188c85f16ba2194776807100de2d74183889b05e20c444498255224d0c4602f859f1145017e02f83111125017e44d805f0682217cb1e888e80bf017c44f468f87de44da30ac0410086440c14a8fea88c709b442543118622017c42f889f0fb2181c4dc886511361a1c3508eed05e2598c42887e723de4d6c36488910b16189c32687131ace21f2188c05f0622227a197c07100de0c1c0208045122a234434c89108623226c42f833910ca0ca43509663109e1e4c408833710e10c0e1ba91ba8553010c02296a080bf017c440851510f1017e02f85132c1a220a02fc05f0bf6185434782a908c60c444bf86a105461dc442783290e460cbc30e830312d10c46188846385521a3c02f85fb0c2a24cc35082a30ee2213c19484630ec90c4602f8887107a47a415183108553017c35682a911e6240cb2a888685531a3c154805f0c2a010401f8bcf25160ca427884e711ee249a356c68f0552017c020803f123e23e443a8bcf0d5a0ca447bc16d03211a3e342868f12fd21d602f84e90a1e2d4447b46ad80be185447d896909e24a2a231c05f0e4608ca154c2a9115e017c45a8887107a47a435642a980be118c1548911263223c43478b508553017c2fd82a888c7017c2fd846305530cb4154446390ea017c4888887108a1fa412a8463121921d602f85fb12160aa4a5283290ecb0cbc46946ad854623122dac7230b310c0e1948041007e06440b6940a80bf017c43e42a9846216d207bc6051355017e449805f0d1e03dc45489030d42598c428884f0fce1c8c3b28887191a23cc48b88fa81ef0c0c1978329055220f48f4889b0d42598c07b430381ee0c0c41e91e92cc61a84188c51b12a90c0e154833110c90aa6443944b0f9e4c4c43a40f78a3622c202fc893142201c400d82b903f21ab43478043008a03dc462830305da325c3e782a9115e13c4301805f25122b642c588c12b8615bcb408311132126ae021804516350c466678311279e) (ReplayFast.packedGroup 6 0x4032422c12120ea06540cd8f5690773dac84e8243214d20c602a821f0101209624682e09023156c091480fa106423c3189090836f141c0db405f852a017a403c5050a0232c23ffc5071301140e68e8503036e352a3f4c16d0b4a0c9a091c1231566146c534476984fe077a091c123152a2a8437c87e88dcf115c24f45758d0a1b9a20bd2b927e10b062ba81e927523df49aa80bf017a41e4013807501b204ac84f81952065048e0918a430ed22abc9c38aab0d724a5c4fa8aad0b6639fa091c12314560a6e19e957a824729a44fa8aaf05da4e1c55581e90d460a6c55694c7150e105c09182c1100d0a6e2c8829a8fd3000c53c45e587be17923b4ca2b155e016c53c46898d121da23edc6870fb61f9c2af86c903960b9c15747d985d61a9c36546398bfa109c31c47d580fa4e822b5d2310ad6484a13cc279139d15ae2d3856a8fa300dc066929e8f8f033cac347b5ab160fb4a42479980aa06f434d479784f60aba3cac221055d1e462ec87028c3b0f4c30e84e929d516b6118832d0c3209542fd90270f2e21141f3c8250cb21662048c091015d07d60fa85ad2605081602683e704091db601b803d1e363c243628f188d2b21ac2a04561887e4dc228ec3330a390a6e12a876c807700ec01c8863111a21bc34a826d053600ec01e86950ac112eeaa382950eba1d2c0054007800e12ea3c2c0072b9d1a5e00386968ee3001c4774765800e1f42140c0070501179600385e48cbb001c32e4761800e1d823aac00725490df6003837c850f001c1434733800e2b32395c00715c11b8e00391208d63001c39946ad800e599234fc00724211a6e003962c82e3001c0b84699800e4b6a349c00725a11a3e00395e08d1b001caea4679800e4b12322c00727310a9600382a48c6f001c90544dd800e1372319c0072791189e003941c8c4b001c99a4615800e4cda300c007265d1726003880e8b4b001c94e459f800e49e22cec00724e915ce00388308abb001c9124033800e00ca040c0070101153e09e88d88a6714cc2a7914107da44e22a7c3f10d1d14ce7818f0107d63bfa1f1c09d07c514760038697077d0b9692e82e51059127e36d854e85831e3416044778cf619cc33c866d16d1111e00383c7256d0226313808882231be408841fb82b207ea216c1532531108e01d8476836f147c0db441d8d4e349a0b7c09b02dd0d962f38364881b155c34d42cf8d0e0b3a1ebc0132435002e09b800a871f0e941c74205840a56b21e8c0132bfd0f3e009939e877f004c9c9439d802652da157c013055d0ad600982b48563004c158437b80261a7a1aec01324f50d06199966e865f004c41d431580264862188c26d27a90c3e6b385c885eb1a444f942e58d1652e216fc3d722610b6e343961c859f1a84a1f42b7887a5112159c03d2ad90aa664380b08227001c1e5822925a9002e0778112800b0fb40048739014a0014006800a8533004c15b4277a1b2067c7d3427585ca0b74083963e84df065c7a2425384a6138c26f898684a725ac27689a884a311cc0778137292d090628387cf12dd08fe0338065036505be003823902dd06d6168868080bb06d402e423380260aca0fdd423036503de009807385920bfa038c5ad261501be1d7846b001101b600389c880bf156c2378b78808b0d6c1d2837a808700dc061871e8083055caf6403f85b64f6416f4035875a0ed48da401d8bf21a94256878480373d8484c82432141005e1e882e0801700f41f683ad26d1001e01a8007117e00744624007806a23141a0868d006a001c4548071003607e400b88ad065e171c41795f8800f0d0400b8035115a0cb434c800704f60bd446282e70d0a007445f9317108620f442487e7088e1ea49ad83531182002c356830d0cbe1b242c5830f0e2206b445d400b8682005c01a88ad065a001c13d82f505ce231400e88bf0016274a00ec341002e00d4456832d000e010c022948b0bee181400586ad003a33ea01ac035002e21c201ac89b007e215c01a403f8682001c02180450bee522c24f403586821a141968231000e0a34020803f006a010c67d8a59108620f4424801d0fce111c3d4825304a20c34134865f04ea09dc17a82e706a61b2436583b7028e4a7c396872b0e961d7c39b8113039e54fc76f401d800e20f442484470f520c341a8826905ce0bd200bc909000d002e1888892800f0b3c44f801d0b16001c00b86990016017c021804500da22bc498891b046617ec42287e927ba1094494806f125a15c42b7891f0cce1764349406f802e01b40038931003a1654499406d803a162c00382a91126223c2ca889a803b001c449885f00da01c4003826500160b3c02f806f04aa007418389db130a0bc45589126803b2fa41194017803a005c4588007129e1864167895b0c06002c02f823304aa21143f48637084e251c001893c803b001c036803f008a01c400e807304ca262a039c017000e253c12a88b0803b005c003894f11620954036800700e20994003806d00e60f942229144802f005c42f4019883644f200bc007059e224c44f84230bfa01b4039800707ca11140058041008601143688691002e1b94371801907e2442c14a8ffc8033010401f80431dc60a5477c4017884617f431283cf00da01cc00383e5088a1a6400b80bb0016006c0388845107a1f1c3f486370c66162c00c841d1b76))) (q (q (ReplayFast.packedGroup 6 0x964063400d80960a740bf84c113d2224c367862d13a6099c29d8537001a1b6c37c86670cea19c437e86ff056200fc4e78740807f18342b685cf10b60ffa006c17f0db600fc3808929001900fe37c803f03fe000c05b429d8d9e13044f489d30d3a14ec29b851f0df2064c423925702ba0a740098081078615c44e7895511af067c0ce8f46908f130429d853713d218b44e982670096211c37f88d6908f064c38788d706320cec19f827b05c2270c0de82328097130429d862d0316516c4f489d304ce012cac8884691c7067480a484791ce21e2025c4c10a7618b4a2d89e913a6099c29b884a801b211c00688f907fe4df4916804a9127023c05741c3867e08f414281c2813f0f7404f4769a652136a00cc0191f0910262ed85eb08110ab615887690559043633e867b021920ee34682b08e8320ec4b48741215902de44689811125012e446967b1152238c00680b7125a3d8c01c82910095252e85590c9069242ea025c8e3129e012c59348af809622ba47cc8e3129623e423990df214a18c486e49f587860d824e9c07f13a527ce13f823293d301e403a84c693b70f2c2dd89d380f6131a4e7c0031811272e422901a939340d48ef84c6937f589c49949b9a6ee3a0c5258399006207e2425c84b10f10b7e16f91629297252c87549b5a5260cfa4d7cf85034e40e24aacef521da43d44aa90e4922316542c88c7a915322a448846cf877a0e7a366c2e9176d195e36686570d9d026604c80be93570cf49fe4909a0fe24247c2499f84aa278a15fc2bf154925fe83d81a51efd20ee868897f22bd02de4c488e321da20ec85b90e31ed626a4006909d007205041d58577016d1efe3df8fcb1f9e0a3c7e84295933e0a547f78293220926a67b5841b21c5267e14a8291051e3f6a4c9c19f1f4526465b88d831ae9262e09f8992852b43fc7f1829522ad2626027804d00923de24aad02f07de25524c2c039007a00dc7704981acf60d3c79a497f869646224bcc19b1f4522be02788ae922324447e0813b1f9d198e3168663084a456a4b4d133069e45924aac4892aed00261f88008926700acb45484b90fa212c4aa86311265235e46b896512d218c40ce905292d3067482b4965a1ae18c486848df9e6a237a01ac3a7006923c647b819f11e123de47b8f6a92b71784743410d821a16724aac19f1eb11fe60bf817b0ff124ce0cc8932929f407c318902e929742ac31890f491f323e447149479ea6066c80947418c62432c3a04931833e3cc247cd22b247223e44984933833a405a475c41b22e5239e475884a91c724cc7ea400d801a239a3fcc7bf0ff1224e449825b11cd224e44988e29283066480748eb869e59ea454c13f11d5224e06390e320523f5445490ec818f18c4449400d81aa031a004c009128200f4397873907e255c4006936892831ce4a4a489391260e9c872493d8692430a499cfcd0c623f5a47cc41f112618c447c4741a14218c485e404380861d04a2e4931a45624ec814421b80aa086c040492d883e48ac1da83a726fa43923dfc7bf05220a4c84a47f98ff23f3c1478fca925359f479b492781b225c2491ced91dce0684775491fa7ce420a48dd0af1f12066c81e4917a15e065481e49159f4e43640cd90589227033c0618fb691d300e467048e39f9a425c856820b11f1238631688e111c62a92069c0d311d124460a0813f026e40823c7cf1f0f1e3eda051d54d014602147d44881aaea02ba3a6c74d11012436857912d0696449a485c90b23ae0eac8e2490b876a0e9c8e74909834240e246ec8dd1ebe030c777490383aa08ca47fc4cf09e523ee83b8f73034240c245fc87d117d23e685390ad203e0ed449d48f7834e40a2479cfb70336417a478c19d1e8123be794819f033a3c92475c14502723f0a425c87d109523a60628fb691cf50c4a168f8491c7164454b48e1857e16548c548a391463caa2f7c3c10bdd237e7af81a7203d237606580c51db123660d781b10101235e81b90a291ab420c0d1903c913b09544f845ef81c622722eec5dd0bde103a469c25513f5234612a89ea918b09544f4424f849e2312467d08903423e62465d08f21de065482f48c5a6620d341a490be918345f41a790ee917f3c9c7e3819b1f7d031e0638f6a917716ec36380809173015c1dc8080916b0ce438d48b181a2035487648af80923cfa456c0c7019a3b52092c0ef024922a61d5893a8a9f012c2a748a7a0d2066c7de48a383363f1244fc25510c12276aba95b69137155c2ed867d278608ca059c04f0165224e7eb893b205d22461f59566911f0eb4ace47b5810e0d6c3da412b85aa04aa0dad24d002606d2446c88d111e0854103911a911f2234886820b22492236104821704264442443d11d040e449a171c2e3015d220ea3a80448dc7085c56842ef85061b8a15fcabb084e1094622413d85de0afc09e86ca91034044837819b1ea11d363a68197032a3cea0dac48d036921f60cc887990f2069444e48799e96069c805486f90de21e479083eb1e3921e61f683ef237921d65ab8ae517d6580462148719f12420c0d0903c90df46dc78f83f123a921ae20c84151f612196107821321f900161d680048d7b004c2a986bd2969218e2a1853f00db0564073806c90bf0fac1d680cf08561f2c3e487b10e6e489cab8485b837e077242bc3c914c1212e7a6906b0336) (ReplayFast.packedGroup 6 0x55bcaf886c100f6055c2dd86bb01960dfe0bf837e819751ec2ee818b0ac64d2c06547418fee10343a0956f081a102c1e184cb02ae062c407d34b114d1d060bf87be8ddb00fc0cc880e881b18b43a086dd08ae1c64378875724821a6c376816d081a0cfa3a0c62d0e360cdc45a87190e8213ec2828cb90222324a3fbc62d0fed22c63b88c64800b033c00242758cfe09d2457cf391ec51bce9d486f2915b0334054487d82be21f2403c507100d049609b8124911f0f645674875829a4a62140c6f1050121ae0ce819f1e89217e87b819d20cd216e1a2827690975884422c50715f120ae7fc90a29023094c4b789b709ce26823c8c66728690ef61de839a8e832a943e78b0918160c2c5bb46ed8dda1c6a39fd1bf10b644ea28ad045034e3e520cbc03f101e065c8fa404b9222012a287d6530a2a143c2858cac8a2b32e428a8d2085bb54a41f783f122d10706a8081c105b91c1612a89ee8de74d0c100827f055d0ab62fc812283cb0ab40f2460d8c1a41dc0d190308c1b066445644459dee0fc4870404b990631fa006c845001900d661d8c3d09ce311a006c4c10096055c0068035030231ca01ac4c1001a012c0ab8c730096055c26383c3001a18b49c389db2bd213043678175029600d2214c6f30dea199c3c840358a3e500c1ff8741101e021c01a40a5814a47021e8c17d049d0a1e306914c84df20ac87b404b80960544af4826f001a012c0a893ad0d721c0cb04961884df012c0a895e9001a0a1c025917504de009c06f80ae809751f402542c9833e06747a4404b87a20f1c006826f08520b249c3862d0d9e516c22288df07ca276c201829d05360854068804a87a300341378429270e18b42a2945728b6229a025c04b02fe59fc14d404b809622fc43e887907a204fc4718473056510a613780df0c5a10a44ea800d04de037c9c3862d08522f9c9d2853902ee516c45888d50c623ef40d39068885318b44e48428887321ac382442984de037c0ad8177274a147c29c800d270e18b44ed826f28b600349c386cf0ae20ffc458842908e6131c1e191bf0c6244ea214c5711162203c07888d5085218c41099186885300e4457890b109622c421c84290e6110e6435965f05a7032406a8f888593480c071854484df0b240a8881104dd0b2642282c9001a09bc260818b0a8a10e49a58c7911be59ec1a7829a859309bc0ad9579111d0a7646b8f70853740c40d38f7284df2114316826f078e27a4222426f84de202400693870c5a276c006829b04de27a49a587be850f1514260426f853600349c3862d0d9e0a740a8956b275a5824abd82c9130a0b544c489db007e15c409f826f050d0a7600693870c5a276c00688a7053718b44e49403001a55e4316938713b64d040ad84c707860b4c28f829b032255ac42f429baaf20034316938713b64d042b889d3053a056c26383c305a6147c0bc880f01e2217ca769405020e0a6cabd82c9073a1cfc437886b188a2d5c178887490bf0ffc2b88741116221bc435885f188a31042c891be91831ae419f48b1a0be069c7db4847a3260fb478a47f984aa237a3e0c84711b91cfe437917d200647548e291b702821cf2052c41b1f6500d63fc874111620fbc052873f0f8200d4435842a915b067480e4811898e57a4456460da1f6204489c45c18d1a0ad22b1c40b0c1a158c83e85c0915b0f0c20548a7807e229c48d86311159032e18c8914818b03140658edc9163033c06a80c91db122b647990ee911f5824205485b8c6246da425c1370282411a137c26f04b20d3c7889171111e4222137c26f2225211e06888ac908b18b44e4482b869a46923fec4e115391fe67db908f0342417a127c24f12191efe01f880f032a232c047863120d1173e2e790d88e833c1479186311e3d173e9b7908c8ae33f7c8048631200515b60cb8fa687ff47548a7863123b90f468388947032e065479e437fa8b6031a1b2d14f1fbe11cc89d40c791f6031c7ad819b20390a1e01f8287101d0a7631685530aa21ff44444287832e3eda137c04d130a3c1489d91272106082444740c7832e06547a440bda07642040d08f86816f23048a2408f922e420a025c9cb108a09bc83a403fa1f242ba006c62d0982147c29b853b0d3a274c4f48267001a055c04082d30796052c01f817d02f64d2c46f967f11ee18c44aa403f829618b413380bd1095003626089d30d3a27a4006815101020f0c387853b0a6e55ac096813127c2009c083803f015e0634204839d067500fe006956b098214ec0c5400d93d2012c9a5804b098227a431689d304ce1a7429d800d0796564445d89db0c561ad401f817f011e02dc4d583d1137e55f414385891056237c063899e816f13044e9862d001a0f2c2de89e90096099c4ed803f11261714ac8869d0a7614dc05b40c782fe24a43fc40b78c1a023c0bf86b50c561dd436d833f063a05941ff85f506fa237c1b2922f037a096c49488af2cf6084c4548f291ede436c3df893d08e623a201fc6b50c561dd44e983cb0b8a1a74387853b0db6064c18c833b137e004cabe94730b1200fc35e81f70d36118201fc77503260c6419f400d8096274c0068e8326ee18ac35a937507320574b138933135626e2006c04b098227a431689d304ce1a7429d85370df21b3c14e889302fe003492b815d002602041bf89cf0006237c47888b12cfe)) (q (ReplayFast.packedGroup 6 0x384a4fdce951d020d24734405f816219f42a885572c0e060418a8e4100be378a4f9c46b1d91153e235854e93b7154409149b3936602c24eac0b11c6a156c74b49cf81620db42a88ecb1042048a4e5c0b1074a0eb475849c9830e2b1239ecdcd0e7a388a09fc13f028a37524e1caed118d081e10482071cb926e6765852f1d8d26ce23584731bc126c6058836d0bb6155c11193c2932b07bc71280d51c3524960588551124a259c1ba89948bdb17b433e8325249a25bc70381a31be125bea0594471431207e4b7881f1c4d26b605883ad075e3aea4d5d5432a9d26a675e852b1c51264611282ae92df05240a38e1c8f4b2a9400a87a492af181ca6e456b802601542b5868d055d25562bb8996928f2a944d8858f1365242e03580690b8922fe45f8e1d027637a245fc139028a37ba0fcd34313e607e2209c41328ea5222153c2a713e608f2257c8bf095d221e4858886813302642fa4391874e0e449c1842e920335ac480403f807e003249bc6bf05c124ce914839a8d971a84a6186ca8167082c05948d3aade1e2a038c07103f122e62f0930080e301c410045238a4a148c85b4899893a123c33f86328edb25bca1d46cd91a62aea313c49b00ae189a247c6670cda12721dcc93712ae2dfa1bec0572b1a0ee41af88b9248e0e141be85a903ae56ba245c48f091502963b680a48d77251c35d86cc8edb105420c8fac881b10344d4442b8eda22621dac42b07660ed20ffc20103fe00a403b80ba852b0a5429389551265261e5018a09142e016c5004985883210547c143b5875a0ed48dc49818b221654596496f8a52149c8624969933e28524abc2ed167925567f88293220d253e59f82ed1709251e35d8b6c927b14848bc493785d20bc45e04933a75e4562498c2e905e22f2a496c6a105e209b45538f5c917f129c45f47d98d161f62495c483091241322a6c54d16820bb45c8461d82be1872494c6850d222e12490c4370c12103a2a6c2f10a991df621b8c308ddf000c65046b38b2a048a2a6cb9105d22f4a240cc4501f22ea222ac6070e261bba229d3672d4908ce13d8232862726446c442358d0a08d214bcadd19a908d6138823509a108de8cb8485209508d635985c709021e1c20e42058b221a8c2a686d70d160bc413689c712425934417845308aa1e4c3be8313052e08dc11a820492431a2ca604917890a120c82e4289a62e048a024c23905120722021c049008524462ef85e70c95211e423919c921b232c83744af992212bc65647fd8a421ff2485c2090426444a481c0c501863dca47dc01310f22da247cc8f9095e2c923eac7d5295123e69da8d16917f32742568c908f8722fc27584ef19c612b43e148bf917e312c2578c6091e723cc25784a7170923ce5b984ad16fd16c61e78933107516be2d885af010123c61e0938886c30f041b0408b810e022c76e48e981ce4852473c8e7130e239c275893691cf13b4277892091c70ea41db91ae91bb4584869834f225d235e32491de91ab067480848cb8346409245fc4ad094e315a444c8892181188e07e803286e30dc431147ff8ffe34a428b8cbe86bb16541ae437186e211ac2368fec880f101c8d448a788e64012449c02d023d1ff68a3852921551bae98a87fd0dd521f603c900690f3004ca5a486f90de14a429090d490df46c429290d29037038c449436b87820eec1b547c3991613ac68b465b843a206a180cecd1d9214bc71641b790820c040db464590f222fa180c6450601140e43788ca8603140c32d80130a0e140460d8b8719ca0cac1808b1e8f171e2c3e1486b90d6229a281c5030c8a21f446a87cf1815235628188d510fa4ac246ac69b00520d1405f87e29197468429490c890fb21f438b9346917f22fc294852b23a122fe878852721d522d621d8435010122c603e8a12914f43dc29491da9113454c1a490a28f171e2c879852d21dd21f638b886a90f31484292852321d10246071809090df148429290c690d7148429290f28e5718ec395480f8bbe179c328480581620db47228e5b12ae26b40e947f784fe240a3e2c0b107e20fac6cd47bf8f7e33bc2708c568f7f137c2758c6c8e83178c2ed88050c951cfe350826d23ce47ba395c63f0be90b8e07182e28ddb0f2c1e3864e8d830f2c1e386528d7b02c41d883a51d6d1aee17682f11675198e4b789b106ea24aa2eec4df09d631aa2b8c61b18ed158e63483751a99112e225840e807f00fc3168475a3be40d4265444b87b25a12206c419082a3da21ffc7c50a46149487743c390d63dba1bfc1a51ec906867d3905903424232164caa5002a313a15fc7b907250a6e43e8879033a24c2123caa30e55032e12a8246807f18b4206803f0196222492580b106da10240cbc91911623b32065c03f01620db4206862d078e032c0c28ac50895032e3168ecd1c5a1fec29284e4816f0b2414d403f816e0544065840d274e57c426583ff007e0f0c2928aa5002a1bb40bf840b10de313a065c0b702a2547205bd3a70ac60f2c0cb80cb0fee1034316956f2be201ec0ab815d0b760dfc05b818b27a218b463286dd08ae1d8c0b6934b057e245423a82f106861af433145638fee10343df956f101d065e06587f7081a18b495486c1081a0ce4145856302fe035c0cb45638f7e05f42b892a9298a0ffc39f886f08e62942065d3a70c5a10343a083cb0fee) (q (ReplayFast.packedGroup 6 0x19c4357890b00a637f46e192e11d6d036e485805700a6147c05885510cd61c8404980db086e0044492864712e613c41ba84551389036e049890b00ae015402980b10ce2178c3ac8a5d01b6284c4a9846b285209e206dc6bd001e02c401e8ec71bfa153c75b40938e42242c02b805500a6154c7658e571d6a22cc4aa4083800e147c338867b002e00d6357869c802f02c41b684091216015c35e8053001e015401e8721124a22cc00883eb14ba3aec758854f1bed004602b805312161c84492864700aa154c49a892f0bfe12a4a14400781620db42a885db0aa619ac00386f71232115438785b3022e004429b8017006a284c4d980831392012a041ca13136602c423583f1030e367201ac0b11d8e11ac52b85eb0cf61354338849915fd005e338867b0bb6273406d810f093a10149264011800e19ac22a85db0dee15040088017142602c41b6840900960fac3e28473030e377a00bc5530aa216cc058836d08123afc2a98555077a02c41f585530aa216cc75b8415149d0046058836d0812154c2a8866b08aa16cc75e8ecb00960fb46cf80d71b82106415485510aa6330466285911985001e1da80110a6e38b40498011076a00d40038a570a6e176c2f1864d0cf210fc33887030cf60f1c00b95e9109a086c251883505ee3a64926817d0a3a286200bc6710cfa154c2ab815702a2213400b8ab905ed001e2f585db0aa615540418933010614dc33880b106da19ec51584731bce055caf484a30b96001a041c5370bd619ec26a808281c3012c3fd40938022154c2a885b3076a14dc571857e806b0ed400885371d9900461da85530aaa0ef4008839101620db420485510aa600d47158e251c460fac20a8c41187e163c622404b8aa615440258c7d0b1a320201ac5eb0bc619ec26a854500220e44058836d08120ed433885510bb6154c2ab80350eee1c44327811701261f141f580e12c0e38f42ad8145097e12f4251821b0ea6275c70784cf1a9905169618ca709e233a2049c5db0bc600442f5867b09aa0e44058836d081200d43bb864f0aa2154c049884d1c7a2bb42ad89d718f504fe2b1858f18cd024e058836d08120e4400880350bb6178c2f5867b09aa1ddc32789c30c5a07bca98851f007a175c3e5884d102606ac39740358bd619ec26a80b106da102475f8eb707d6105401a40838eee1fea008c39101620db420483b50a3e00f42f185eb0cf615442ed855315c616cc1e58651132a18b438880930b8a045c101821f09aa00447128e19075a0fac2eb804d0f961eac39788bf0fa6388c1ad84152b0a142c61e401184960ed41e585c5043e080c03d85e30aa615442d985db15c619443888117012618b41c8851f118e272c33d8995016219c426384a310ee0044239829f030e001c3e28083070602c401e84310f961f243978737028a562c6ca401190ee02c41b684090ce219ec2a885530022061c92687c50a3a315c62c8c5118a62fb435186852bfa15c2008c995016200f409f829f00c61cc44c587b700222b5c1bb87530f890e461da8e2903de11c42a283910fa606746fd439181623af41d6851f1d6a0d6c20a83910c5a1c4421781170f961eac28c958487233af420a8ecb01620db420484a50a3e15442a983130722012c6048375198a1bec660439181620d6c2a88abb0722163c66144718aa2154c57183cb1cd2024c1a78e80876b02c42a183b50e2215e42a084b9086e192452b95c908e2389c7118e2b08d6120c66f44718bd619ec26a8117016215442a986a90ee611c42358e67069e143c96186cb09ce186c2b1477393e6337c0a587728d5326cc4f9851919bd17fe2a885532a3517b66fe819b1b85175e1f584308af3150c1da8711022e18b4058803d06da17ac33d8e291d8a07bc1d781470a8212e432484d51d96295cae48e690a1e4b0c75a834d196608549fd804f1d2a1cb441e85d70f5a47a441086a90b450ed61da8a57148a290c058836d0bd615442ed85550af22d7c2e5817b030e167408d85ec8af317ac33d84d50aa615442d980b10eee3b1c23589f2876b29142a985510b6602c41b68409076a0e2c53087771c563b1c75f846b07d631646288c5318aa315c34285ff0d46184c2bc880110061c8c40c86e5069a1faa530c5eb0aa6155491983a0876b02c41b68409148a154c2a885b30a3e1dc43bb8e2b1d8e3afc75b83b508d6051c1f5835b08fe16023bbc5510aa60c4c50982a909e2139c63343b581620db4a9884090aa638ac7638ebf1d6e07bc23583eb06b6314c6258377071a1ddc3e483b481b7154c2a885b31d963b14338867b09323ad424180da948b150c2a985510b663b2c44a8a129487154c2a885b30a3e02c44d589cd1366284c763854114ae3adc4f9835b09060f942c049f38bd619ec26a8ec70ce2126475b84831896336c2748ce2939b154c2a885b301623b147658de308de284a4e0c0b11d9a27cc515480594263b423acc7211216015c02985510aa626644e089cd0b1a191a17bc0b1007a38b47688e5b100a07bc09f83b10eb20bda33cc0e9078e19e2103c2071c8e084c72449b18cfa15442ab89b103c528ae50987fa94330d140cc8e08942715442a98c09142526c64d882b0942715442a98c1091cf1c8402b805301621544492866311ce22ca508c3eb1d812756058855113aa543c6eb405d9d02395c7208de300ba) (ReplayFast.packedGroup 6 0x86c103408381623b1c6f28e151d6e050cab3405f801e0004058836d081204fc02f405d801e00d44d98001000e02c41b685eb0bb6284c02f805d12be10443ea405d80ba000438d405f806a0054763800f1366000475f852d14ed017601a8015001e26cc40240358ee2003c000800701620db412e40158aa615442d98771001e000400381a901620db42f585db0cd626cc00a86f71232101419b895f02c229dc19484b908221f1408b87bf16b224b45f64015801e26cc3b88001000e02c41b6867d0aa2155c6328409158a12ac50d8185062a38cc3bd8b8109c62dd2007c001001e0054003815b0bc6176c26592990dd900562a48ecb09ca001c0ad80b106da154426583c708123af402582a9084e1084661400f800e02c41b6803508122b140c08177002a003a01ac001000e00d4765805d030610b4041952b13f5017600080351d9602c476283af1bc6273423785ff00ba367c1f68ebd1d9a19247348211019a24ec6fd8007029a0004a54405d800e06144d889ce807b0534a5440359d8a001c058803d030606046cf805d1d7a0fb401a405d878a286c4fd403d8b163b1405885510bb6154c6f1846f028600f46cf8ecd0972551475e8e6907da001462881e1041a10149ac8c58807b001c0c28ecd0aa61544aa289fb15d2485400340358a4e0b2200aca1b0fea2b04112805c801f3b2c058836d158a10241f28ec5000e17ac2ed85530aaa378c4e6846f028624cc75a8ecd0c9206ac055808d2b25000600380b10bc6176c0708001002a00040708771000e02c42ed866b001e00d401e846b136636740c1817507e21bdc34b810c807b038400380b100be17fa01ac58b000e06bc070867d0aa2154c2ab895f030206143bb89b315be581c18a92a31c662dec5bc858f16fd003e00080b1001e3b1c23580351b420fc40708a50806b0004058800f1d8e11ac1d780e10a3e001c4af81811bca00f41fb83eb08fe3afc08789f2801f00040708771000e02c42a885530cd616cc22a8035010e03b40c181750d2e003c235810d9c223a4c3a8832d09ce2fba076c0010cd6154c2a885b308aa00d404389b30079021e00380b100bf0fc43e2853d1b4500f607086710cf619f42a8855318a6314462b8c590d461a1c4ce8b59065e14741738bed04d61b2201ac00101c2001c3b8866b0aa615442d98455016219f40c08177030a26cc34b800f07d600d429e8a1b1d320ac44b74035800e05dc0c085530a3e15544d68ebb1bbe383caae847f2b2a120c758400f97da3164626832d02c6381a000c04701c2147c00380b11d8a0ebc0008ecb001e18b456f805f1b3e00f40ba8e13010e00d41f680cf2b164b64218405f800e061402f8e94801f000476580070bb619ac4e68a1303061bdc44a8ecc800302c476283af0a3e001c2a885530b66003c3168ebd01da367c1f680cf08621f2c3e487b10e6e0002076c55301623b141d780070a3e15540c081771bc6384c23780f125ce11fcaca84831d69038600380b106da102429e8539086e270200ac53b0a7200543258a1101c1011e003853b1d9900f676280070162378c23785ff07da00d63a38ebc802b154c2a885b3000e14ec29c83cb0e810006000958b1bc6021c0ba8e12801f1d1c003c0b106da15442a98557002a01a402a80571216001c4b08e2b137a077c4b64007802a242c033806900d6001c058836d0aa2176c2a98557006a251c007852f2786132c485805700aa02c42a885531c7e50a42ad89bc801f00540038093001e11fc2614035802a242c02980510bd9003e48580570d7a014c0078055008e02c401e8dfb1cae3ad4765813904160d6c2bb82bf0e3d005600380b106da15442ed8557002a00d40768409078e54ec08693b30996373457593c302ba11cc715889b12da21645bc410d81da02c41b685cb002a10241e38ac5006a001c2ed85570cd6065c9d984cb0b164f0c0ae8151113604343c2817f0dee38cc4b789d4832f4ecc2658aeb02a206746fe40ed806a001c076813f8aa2154c09f87a481db00d400a80072ade4ecc5758e2b01da3a8c75f40ed81620fac29882c8810702c41b6882113b500d671481ef002a001c2a88553098255bc9d9847f15d63b2c3d2803501020f1c4d4403581622bac76583b1007a154c2ab813502ae05740a88de31d0237ec077821711b60ae415d81fd1cad005600380b106da15442ed85530cd600d43d28197158a020c00a84ed09be26cc2b492ab01da061c37b40ed8aa2154c6b086770b1e353a00ac08301620db40cb8ac507ca001c2a98551006a1e94a4980150bb6155c2aa866b142610d41cd821f0dee10142e5818703c616744d580ed049607bc2978eb313be0aca125c73d0161087e04180070aa6154401a87a5040e1dc433b821b8b1e4b3c68242079a2e18bc3b88cee835702c450982b30c9208547344197800e154c2a880350f4a020c09fc13f09d613840cb877119d2163c675413f816215442a985ff09be065c3b8813e832f1dc43df4083800e154c2a880350f4a38a42948ec4806b005400380b11d9638ac76389b908d629da00ac00701620db42a885530aaa16cc01a83e5081210d425c83c514362b041cd8301103e081c552801519ee325475c835b05660e340f785811c4d00d600380350972065a01ac00729262102003c6710cf6001c041803501b5051602b80510cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc249848d0422004c9268fdf028201cc8934061812a01848a58539228a0f4481e8119092244fc20a83a7009e453c28f8291210605d4aad8fdf007253e4169913522d60b5444380d72cbd0a461e8903d00c2452c08c8491227e11fc29c9145229e147c0d28f892c96087ea2d8f0482330f4481e8767210653b401381a52b263e22030c3d1207a01847ef814b00c23f7c04a84a5092a11fc28f8119096a0ebc245411982ea12548a79083099e147c3eb877909e6060478283f10915018604a8061229e12941e8903d00a6147c29f886322a20edc08c847f2aba420c8b59134823345441db914f07a240f428f876721065574241913f077656eca764061a29e11b48938061284e420c04a8119052205e489640d787de127a030c095224e12cc782914f08da147c3a787cd2bb245443a5875d07a240f40a680df00c2035c1e486931062080c112911321fa013414981d31bb6156489d84032bdd035e03083d1207a053489384b31e0a453c236851f0e9e1f34aec91510e9600e47379145076610d423f94ed0262516c02c929f110e219416a829905b2087a030d12709663c141e8903d229e11b428f874f0f9a1e74030843508fe1d9c841914f0a3e23fc1f280d7034a3e22259d14f08da147c3a787cd2bb21d2c3ae84b322a20f4481e808f215e0f240a680e70d2620c4112911321fa0a4ca0844b38e9e1f343a5873b094a453c1e8903d0a3e45142a383b307de053421a87c708fe247a1e8c09507a212a6a7c81a71f11127e0bb8f04892b453c8a5846b091744ec737808f215e054c245903d01f6199491e924d05ee060c22c853f226a0f0434995bf03b70e140ed87968917023c857817507a3068c8414095a15e023e04a81a912364d540474095835202540cc9083226a040cadf83d1229614a40d48fdf229e150c2368a76890b56d48a744818f9e4b9a04ad135090205440cf81991f12420c08193e728d61234a2d913f08fe067c7c48199210602540d48f05049e06b418c817309aa453c996964b2289120689a916b0332420a051c9130f1e244c051447188e23e4420a8f9288e310644754465890a410a229c52b0a5245e221ac46d096910c6244848320c509ee17b827b104910b67be82bb1e911086125925a88230f1c55f440980a64c92200c60708090eb6099810507590f9e3c9872307cd00069c6800087f7152c2ca880c87ef3c1c77e834f1de50fce13582fe81db03b451743ed8a1a2c521e5c3cb0b1a2ccc2ca8b3487972cc44c08b2e878b10041fd821a877f012c9b680a086af0d5c30643bda09e067486643b58a2e32da0cbd5c5032e144cae243b18026588a1d6c66529ca0ac21d1d2612c0e1f84157439d8c0a16bc3254393866228321c8c5b90c950e0e3018a5486ff0ccc1e743798a1a144464843778666004c13e82790c66113430e4375913a2a621b6c8c514b50d8612a89ec86b747ac1514237925608da1abd34b016d0cbe2408bea841b115c21e86bf29c212741cd8127041902ae28c80aa832f146c0cb4099abbe02da000c00101310c56000848a85af000416b4313800223ea048c00101210c06000872a85ef000443c42e380020b8a166c0012afd06d600081b48593000437342c58002127a160c00106f10afe0008760857300041f942b38002209a154c0012bad0a7e000922084f300041df4275800251ca135c00105890976000849484970004a4d424780020e7205cc001017103fe00080fe843f0004924421b800217d2108c0010d0108360fa8698840f0d6c1c941fd8bc217a432541ef826604c401380750175078e015803107be15ca0f0c10326d6538409641ab91da27620cbc519194505862628914828b09541ab413f88a61a8c08b413d9562344a08bc61315ed043eb3d829d0d8a0436811819f033a3d0a076c2ed1575038614e88df12ca18c44c940db8bce0f843478584819b000c672404b8096235448640b19562345a055c51b19590286050837f20dd02860cc819f1ea1024e498894e80e34914038408d865624b2043c4a50ff9020e28f86ea80bf19fc123405d8e1e5a62025c1991195011e0508902806b0cac39f40178c32495200ac67304e900461fd8360801f0ae4160400988fe1192003c6a702790006000806b00ce002426580090002001c058836d0bd615442ed866b0126003c37b895f030605e420889b32556004433184e112d5003e00080930012001c058836d11ce2044562817725550026000890b00ae014400385e30bd619ec2a885db0aa60384004853b0a72011c26a81451232192c6e2831300960b3427489448013147c00080db002d000600380b106da17ac2ed866b0002003c004815b002a017401a86f712be060c0bc84112ade4ecc265813f0cba1d941d18de51d7e368475b8e1508e61ed201ac0070012056c000951d006901763b88009001e000400380b106da176c335805d081200d437b891912be1c643e2803f0592177462a405d800e00240ad80012a3900d63b8800f000202c41b6840918c90056003800902b60004af84009801e000400380b106da17ac2a885db0aae1dc401a89b3002a017402f8083123210144af864903c6104409f88411d8e390c7358da10f7e0ebc25980cd041a0022041c035002a003c4d987710002001c058836d0bd615442ed85530aaa319433b83e5158a05dc49980830f4a) (ReplayFast.packedGroup 6 0x194034871100d622ec10f84151f5e08bc12084090a7606742064241933216444cd421f80ae0154028821f1ef615dc7d5422f80a2014c117841b082a3d02117c05700a2014c82d84191e7d081e37c8003127d077605281dd00a2014c103895d129208fc14d822f121e05b44a284e3078508be029805105362524010801f061205cc37885011285081e05285110a0a26843788517131d074e05a88bc814b077405289e10a36081a052c87f03ba081c02b805103a613b405241d38f9e0774103851b03a5082e02b80530942115cb068873094624d407c86bf11e9081e4b1895d040e252410589450596014402984092c1a14ec48e893f09e20f0a105c963099a04ba103c963040e147c033806b099610220eec1dd041608bc38689bb0a0a258a117c05700ce0194029806900d608bc4b1894912a21b1c45d894d12b21644aa5849b128612b421891c8845f1c64420806700ca01a403588bb09fa13dc117824b0482266c37889a68497266437889a4848310942c8821e845f1b1c4cb86f11345087e02b80512386106c7da420b83ba0902103c4ff1285077638781d30a3621ea0e9c003131906d602880530535061e0c785ab0325060e7b3819f033a3cf20a9c51b175505263879386827759dc0ce8940827309845d0804c826f169c525412585da0ba450b40e381c602ba08cd1430a4e4522043c087228e149485441158e06199c95d40fb865a1f7c1a886590b6a1e8207ad4812b3103ce02b81e3074103be26c84d70bce19cc38140d3a2ee122482340c78c520a7a062d66d27c902ce388847b015323043f840a7a1a225e482940a3835a4fb2047d0d90ada4232045c18d0322037c0d94047a73a501435b824a808b108424993ac806f040c9ce400b80163e740298f49006e05e40c3403780a602da005c045065a00dc0238f7300163eec0c08f2f02ee015c7d880531e92019c032806900d6220443983e515f6094412f8fa9009a227c2f788b9112d011601b8b5d114100de0238f730016060479780551efa014c7a4802300d212ec0da400b80162f3476e80471ee6002c7dd80451f520fc40ba8f5b011600dc7cc80551efa0a3415080a71eed01160238f73001605d47ad808b1dba00dc7cc80551efa00940358045051a0a847bb838107ca029a022cbcd00173b7419480371f32015c7d880551efa014c7a4806700463cbc25d8f77008a002c99195db241a3ef42bb88390b0e239419889d08017009403583851e5e014c7a4828d00161d2c3de80551efa12ec7bb8137008e3dcc02b8fb100d201642ac85671f7a082c2bb83ab0fa2168c026862d16a901160298f4900aa3df425d80471ee6023c1468044811f014c7a480551efa12ec7bb80a92645011602b8fb11f520e940298f49026e3b7401b800b0e8a1d2c3a787b90e761ecc3e680a3011e3ee4243846f082612dc10388ab0089023e02b8fb100a63d2409b80ef011e525c1f28dc681533ea40298f49026e03bc02b8fb10ab2023c4418114808f011c0548f7700d2008c0ee40a980aa3df402380531e9212ec092404780ae3ec40298f4900ce0194034806b008e3cbc05480c501a617bc44083e51f5209447dd40a9851a014c7a480471e5e002c3a587b3007204e402b8fb100aa3df401280b31f7a02a47bb94651f52031c2ac808f0089031e011806903bd02a614680531e92011c797800b0e961d7402a94111ef9011e14680531e9204e401b8f9900ae3ec402a8f7d004a01ac1508f77018e011c76e941108461d6c1d287391f52567c054404780a606a402340c78352014c062804782f6031a01bc05500a63d24216814902a600dc0798f2e806f060c76e80370292015c7d88067004a01a403581d31ee6011c07a83ab074a0e9c1d48fbd1f523edc7dc838128ca565c1f28f770ab2046415b95f081eb052402a80531efa3d2409d80fb01ea0d2c7ad817d1f39074e0298f4902ea061e0d18f5a830706040c381831ee5054e0118069051a054c0dac1dd1eed060e1a58f9c82a7014c149828f1e5e3e740c1817d018d05260298f4900ae3ec42438fb908fe1a72092cbcd1e5d046602a8f7d00a63d240328069085a04647978bcd051a074c3ad8739115a09940264119852603ce079812481f7082415d88da811f11cc7dd406187660524396404d81f6018404790af0232013443880d902a606ca08cc08f215e013407d8871043e3f7c04790af009a03ec841887101b201849d2914f2296509c3a592d30e7656248a240fb811e42bc02684a92079035e06f93a48183055caad956b26d606d204ac1570296199407d924d247a123417b4073a2d6093a026c04d1fbe0534030892700b23e2489a89712b6652a406f9421228a3c14893814100e6420c92c914f05aa221c04a956f229501ce0a68061124e25c4a5491451f12037c78280730e721212039c04d1fbe44d403095b32842449c0a08971029a52a48a280c1124e016401c87490dc65594a31822f22a243f414683650ace557a026c073224e39bc07d814d226a53b4332923d030206d416a8f052296453c88988870292013406b4095818600dc04a40d7806e053403089712952030406c91451f12025697e95b480e703ec04a406187a240f403080732296050c7ef80fb0292449c04ad5bf226901ce89a806107a240f4a508073029650947ef8141224d01ce03083d1207a)) (q (ReplayFast.packedGroup 6 0xd64bb897b16fa340401a8c0c856f114c85c8527216d07b65eb81ed1ac50a960e5826685431afc17b4293894e3482132d3a703f645fa045c1cd0e1e022a0e6c62d0399022e5288a770c5a0d84130808b010e13ec260960d14e9022e53b93a7011605e4a7b84fb14e9022eb39860f2bce0aac336808b2716123c0d9c37914e9022e926814d011606cc0bb94a900f2112a0e6c36104a5051e22c83e2811b1a14132400985da002201ac6870d420cac13682f1011a00d42318aa704ce051c3cf882d039a0d444e380d10b36164a148ca2301f229f2147c32d07cd01b645c806d0fdd09d619893e5262247c209fc5fb0d0a17341c68801100604fc39188190b320d243f5426784da0cac308831084cb0bb4310425384c2013206ec5e90bc202e606e80b884a30954026424b89821912005c00b06ed0906005839c841b002c10641e38016078a036c00b00d908fe0058898847b002c2d741b7801606da02fc00b00bd08be005883a844b002c2e0421f80162362105c00b0fd105be005816e840f002c22341138016044a0f9c00b10290776005876483a7002c2f241b580160afa0bdc00b0d6105ce005875482e3002c1f4412f80161cca087c00b05dd03fe005869e81fb002c34d40f580161a62054c00b0d19029600593ea8137002c1524089801618da040c00b09b901c6005863280d7002c312406980161852033c00b0b91019600585a480ab002c91b4033801600ca028c00b01010106028871117fa015403280412906019c035806927b501ae9d9959880d3002c0288bfd0082015413c806704fa1b6c009845b0c52182430a821b0b3e1c444208b9f0172485403280690b125a0418a8857021a14a4086852711ed01a613e8013268607cc03440678c52015438586db17fa0144020871100ca019a034c3332855019e3048b9f242a02e40338279002601a413a8afa80cf0c7414d404180ca0154314870b00a21c4436d804104f2004c304800106fe03fc034831d00ce0d8c08e895b29520a6a034c609053e0da410d4067801609f4009823b04720c5c01980ff05610106005806500aa18a413c8bfd00a21c4413e80130c121b6c30a845904360f740208089072e0e1457d833306fe05ec2b5840b0c865a02020c84106fe01049ed849b00f201f41dd81b30c890106005827d002618540ab804115f605ec208840a80cb0154314870b04f22ff433281072b7e0dfa02ac0510dfe4f3402887110d6e210426080550dfe18242f9840f0c8a05dc9e540558016014437f86730e2210ec02a93cd0be608ec26a93cb02f205d490a85b080ab014438886ff0d6e1304029c86f108101461998053298e0142029d4c70c5239f4304864d0ca209f49f1805300aa08ac9d1805790d6210202ac00b04fa0ac41578225023a22d2029c0f50b6e0ac2028c00b04fa18a49f1860900a25264192807124c20e8c2f987e1026e0abc110825f116a53ecacd864a80a3002c028827d0026182431486db063a05c410d83d900a61ad490e827508c1014e36d86290c120c7410d83d9055209f49f1800b0c1249843f082b1055e03f4110803304be22d40ec80790721014613e862927c64be495e8323103a53fc339809b00160e8c93095f30fc20e7c158888f0c4500960ce8f64804718a410d401f81c6062a005c01f1116141c005401f80ae0144029801f081214e4010c537016d007e165800a80372d2c1dc84e70a99002e452800b00ae006c010853d003e0194028805300d20994001897d0ff222da010c251003f1c4402b863b00ca007c011806b0042110c11e829e8043019c0328021003e06cc0b981b480371b6c005805700ce008c0348207014a006c13e833300aa1b84128863f0c9218ec321830507624f0c199806700ca06cc02b802500d656941c083c5255a063c408831d05bd0156103805700ca01ac224806700ca06cc363805500d21c344db89070416277418282ed035a426200dc207003606a4054820700d2019c17e805100a6077443482eb2cf502a60d688fc8037015c128820700d2019c17e864910da01540288861024a08fc00d40a580a6014400580570a7a01a438886c700d616ec1038067060a14dc001810f1305002e00580a5025e087c0e9847b02da02a210fc0ef03a72214288887a801702940e980510016087c117895c843f015c032806b089218a422186c700d24aa42dc825f1ffd074e10f80510016074c4a4421f80ae087c120896709da092a120c6e100a2019c02986f104a6090210fc47f043e0144005893f016a22da128c05700ca01ac224424b80a2015c0338053048352a438e421f894e13b426191da814b087c4b14057814a015c097c24100ca01a4133812e84832544028800b016a230a105c8c913a207a448342078d720cf4103412f913e013202bc0a500a2015c21c824112ba002c029824b127e094415e8963025e069c10584f120cd0946033806b098e14fa125c05700a210e44ac806700ae014c035893f0996359c24d9065239612244a1424180ae014421c800b00ce014c035893f12b209042658d67034e4192120c06700d614fc22a8727098d08be05a88c8843f014400580b51199081e141932083bb01a4033830500a2014c48281252cf5029605286f90d8e0774103800312e9081e05281dd040e08bc0d380a503ba081c28b805100ae02940ee820700ce) (ReplayFast.packedGroup 6 0x18a402086df064a17840aa87ef01220f241278b9f03e60622015c0230d7209f423c8175023a0c94a4c94a902aa0c842f0806d0fde05644c8821e80471b7c009827d042200ac22e92972cea05bc31f84d3004500ae02086df002609f410888f100aa00ac2f086050c7e190431e83252722042c230803106ce01ac07f8069049d01ae0ef83b080d301541d68041103609f4060822301fe01a4017804d069a439c2228a5280d309bc143402b80aa004c36f802b00d2053c16640698056004c4ab80410dbe18a423d8c6511d202e41e1402b8dbe004c13e82110082255c02a83cf020211841b4802b00460554071806908f63192034c06908f622c4a54818e80d30c740ba82de80ab09f4009806b00820b1416486b708b201a4038805507c6008a02ac27d002601ac16280410d6e01c4034939100de01541e78175037a18fc1274055973e088ca4193a300aa1802037c27d00260abc23e814680d7043c09c827d010a0c9403780c10dbe0a84103820903aa01aa104c0f52952015a103c6df054209f4192923f058e051e0e4806b82d201aa09cc0850271043e36f8085060209f4192923f0026043c21b834705420acc0a3410f8c7e004c102408582aa004c08783470109056603f83c907824f0c92182ae810b4eec11d823900d617cc037827d02ca00cc1b5808501ce03fc0284085847608e49dd816d00de004c087925900c609f42be80c1109610dc071862d0a86190c0e8967f010a0a7207fc17507ae088c1584085a1463d9484d8ef3010a03fa0aac27d01d2076c12f406f82aa03040ae815900de150c425415580ea01f4060827d0c76190c31f815d02aa066c15a8139029e01ec11c865b27864ef4923849a840b1bdc38b415d823a0f3a060c27d01820ac40ae82b504460772060c15703ba09f40ab8205018210443f7822b132103060ab83c70182082c26340c184fa0c9436f923f018205d4103807702ae08141e38347033608242648537049d082e15e84ca8413066c49b4207843a08641574205840e076e1138794837b03a4a6d419b85f20bec02841919eae069c80d417d8a9a11c461e8ca3197232ec5da827516cd053635d85110a99050e00181b282831be4090c00314a1044e01b86650325008e36d802281e303c4b4841078506082a07fc24329b103ee3a680e502fa11cc18840f188da2ada072d0511f3e066c86740dfacce0e041e0853e81bb1c4425840d78e2239f206ac2290ac2097a067c33b12de00ba064c5892b1e1612061d4bb174e194a052c7051515025612a80fa81131afc13d407382421192037c2c10681019e34386d2808f1b6c02340638be2037202cc32b0409013e480910e8087044c044853e80733b6c0d38ee8805f00e4017904f1a66068ca7c908a80730ef4017c02f219a59440cc918d21164814039402f8072467c017841928063e72017c04302ea422c01791a30072467c1d985270302469478b83ef019e15ecac34043805e00e429f802f23463fd40a18039233e0ecc293820908fe03943eb87370086422c0bb94f91e2e3e74ada91a48087468c7fa847f233e0ecc29380f1090100e601e820908fe00bc8d1814d234a010c845817526d63fd40bb8039028611b478b804f14a20fc48ca83c1297d013e8d2851f07ca03fc219820329f201647ce95b101861ce403781c5232a0edc1d481bd070a469c8cc85a90735010e104815f24824694267802f2346010c7fa804f14ea469401791a31d3611ac8ca83c127120882027c02f234608248d280431fea057c92084cf029a3a6c07f8433249a29d423582210cca46541b182f903b5010e0af924108da0c5a017d1a5005e1d9c84584cf029a53b40a581071fea135c53a84732c124652017c02f0a72467c28f814d08fe12f42489199074e10540218067009a035402780df014a1574115911f234e18c42bb842f27060e52021d15d0922466401784bd08fe469429c919f0a3e053474d80951fea05040278177014a010c845404fa34a592c78b4043840601dc74d80951fea00e420a88912c96465478b80430192505c7ce4043874e013c38f965f0f720f941ac9666805f2b6c10484912332467c20a83a70086013c23f814d1d36496c022866500263fd401c8875009a0354af69195071e1ebc0fd915d005e0504031404381ae3c5c1078191041e3fd41048129092246640a694f91f3a106c8c695bf05aa21d48ae911f009a221c0a0824328ce010a107ce9b012908260a6812d0ece422c013959326c900be8ae82090426085c107911f225a469c01791088443052c33282a1249906f61d483af23320d7c8ca402f837a0884017915d2bd64632110c29904423a6c08085d2805f0b9c013802f045e540218bc4cf14e90c5682481a71f350c464518fd2860b0c140d281a31e750c167a881a720210bf616b833e822f1a8c2fe8591022e1fcc3c142f7927a45ea177c7dd09ee29c2175c735105a1a22116c1f1039104e61a3923e8117022c53d8139150229d419b93d709f229da09cc08b066e119c53d408b8116593c091408b96722a040458a770e1e0732045cb390a3e18b404587190271022e0458a7514fa165434385f90daa109c1e9836113da18e430c881907f61f9c11695f914460cdc9c842d9866a09f43ed42d38e1a0442165d35314e90b1e1638796857f18b412a83ca8577237cb3d8349115d))) (q (q (ReplayFast.packedGroup 6 0x309c20287e5068618b400282ab0c02061c43e945b01c1001603880950162150425f92412466177cb0684a10a8a12f40038c27080a1f9417f88a9068627d42f386dd02fe0004075805104060f0c01c80e5014e03ec00240b180e248cc2ef9627248205ac250862d02ea05e4058853b005e1bd44b780a908f102c6305809117e21c5204ac0710c5a583404a81b10a7248ec24d4095a4664cb4038962700420222048d62708ae305c24d95c70a7d022622b8c170936571c2a040718c5a018eb069241006e556c34a9258808f00dcaad8542806b02940264017800e1c5402e85131532001c92f8a2f002e0b0438a86ab00b9005e003871500ba1a841848a1506561a2c178826d0ba22a9c1338035105a072c9a889c6801b1afc15c400b865a1a1436b85c3240e33ea003c6f90006002c51d870f0df2000c00680071786005c3428711145e175456a4007802e1be400187110e1e147c53f82710d4e0bb4342832d046a13442e387870f4220bc20e800705860d441a995f9042a03441db81c5032a1fb44bb40178df2000c006800b0e221c3c55d8bc1181e02c400b8b0f0196342c31586b50b59011653f832d1475005e607832d0161003600580450e221c3c37c8017027a005c00686f900061c44023860314a2583464d851114e9011e38880170df2000c5868711002e2aec00686f90006018c52c4017801a1be4001870f00e2005c04485fb294a011c50b40898e1e1be4001800d0e2201c400b8b81061602c200bc70f0df2000c00680710db60b0453a80170a22327a00bc32d0bf60a3c04a876b0f42205c173801712724f740f381a9083e02242a0407180e20b0453a851115e101c65658b110d2217ec136832b26f6018e0af8163248229d2023c6850ba900363888071008e1be4001870f001a338c28b8c9e801b003419685fb00c60a3c12a86190f42205c1fc40638d722c3c5828af10a2204fc53a8b0b01fa589c31581f70191011e00580458df21d0a013c2e706520d2c444400b804e4f84b4e81790e22002c1309355020e0302013c00b017a009c025800b252a4d54388800b04c202f401380470121009e013800b008a13143ab86b70e1617a49e6814c808b009c005883f008a0c9c13e814c808b02f400586db0bd21c2c33380450a82018c05040bd8016039c0058027017a4a54076814c817b500c18240278016038c9e580bd01c6009c076c33302ea03fa013c02701c702f407193e102f25a72071c0bd0016038c073d39d280a00dc08286b717fe0c9a071c0bd05fe002c29d853d0e22039c41f940301da17a437e83270cfe127407140ed907e1c2c35b80e281cf53e40ba8775252a05a40bb817929fe080407680f7248e3f9453a80e706f103de24d807308e232a488a8bb281db03b424d807308e22bca076c38b248e102c7f28af1161a2c2c587811714a1039e35b8626817b002c94a8711017a0984060c82b06ea20ac28888d114d502f6005935527c24b4c2a080bd097e0efa05ed3ad009501ce039904309064102048c71100e32e5c53d40478e221c3c0e8837506c22f64273933c804f0cccb4e400b867a0244005802700e20ccc023407185fe01c4332818b28b602147a7819f20d902160d281991ec101c617f813a808f063c0c6945b0cca0a6a013c0910dfe1be4013801304fa0ccc0bd80710285009e19e80e68017500c29e8091067a1bfc388870f008e002c013801304fa0ccc13c817b15f611e403894990476046c0c0803306c61c4437c812104c20304299402784c20bfc4bf933d0d9a0db404284e909e20dd425080a506c2282413a8a2e80170cf437c800b004e05ec00183b8804f1be40018a748017011c19e86ff0e221c3c013933d0d9a0db4342850d014a002c073409f834606947a240278e22011c19e8027013e03b2013c71104c206c40d7853b0a7a0cf437f939d280a009c92780af2b1a14cc0a0409f867a039c048871104c214f448482e7008e1c3c37c837f0302000c4148909124602f41f784e714a1011e29d853d01220cf437f87110e1e027c332804701ee004c13094f7029a25fc99e837507ea0d847e484e72059027ea7b833d013e06140c0823f01fe0bfc0a680e281ff09f423c40e384c225fc060c0ff06e9027e13094f7036206bca47809f15f60bfc071851512fe4cf41ba84e7018200b431380ff8a1a0292071d48f15f653dc0a64091867a05b40b4831906360594048853d02ea14ec0bb81af036253e401b847901c6039e5cb83b881c70bfc38786f90a2a000c0608a5114ea13a453f40c18816030424d81b281834df4247837c81232e5c36d87110e020cf40b4831d063202449aa826111be0d8453d40918226556c1718540810f1a1c35383cc810b40b4843406fa97a4a14326406d9f422a7a035c2af04560ec2034c02b00d20ffc42040698056151202ac26b2b3100ae015806b005609f402a843d043e076c07f83250fde01b44c8405581ce52a490a815c805700ac324805500d20f3c0a592d3057501a60118055032e01a413e843f087a066c011966080d3008c02a802b018206da015c63f0046004c29e82048047008c015806f0dfe05b4034406fa3b200ae01186b904fa00ac37f93bb00de05d423c406f804600ac37f86490e22010400989570182210463280872d12140a015c02b00d703042a1805680d3008c35c802b04fa) (ReplayFast.packedGroup 6 0x164b39808917162e4c06c801d171e1c343148114803b00745b34089ace602c202cc0d10032016404480ad0183006454d80110e32006406540ad8032004438685bf17250226068847f0032004406080e10b0602245c58b5b14ea02b4260830281c3006401d40c181a2030202cc28d00b10366b398a1681a3034400c8a9a81a34aa400c80cb007a0064b218b9281970b4c53a40c1851a02c600c8058804f22248a98027069e44a2056c01900220c3c1498a74814729b427e8a8c811700f453e40198032022c01f803d0a0a29b201fc505140d006620084050bbe135422b867309b2176407e827f005a0044b3984412c4e590c1c38841098202c4ad9803f29da0f5ca7c817716aa16f41cc80ad014614cc4d780190232238462140bd900e1ffa058c0110495028e00880a50a025a1a045c011154a00f4507407b89de13b452840718c5a0172036c011108100f6008803d108100fe0088256807b06b4178806d00f600f41468011007e01c46b3808b0c5a0044b06860b248203043ab844122d6109c17b408b94ea022c0588a3a807f01ec01e862d00da004401f93a708ea13ec008828d05160aac4a5818700b2148c1fe923280e301ec01e862d00da1a2c14680a30f461e9c3bf87e70e4a5a948f786570fb2197c2c580bd018213ec2c5868b051a016403881ea818358340dd860b24821d5cac6924d14a245ac7f240bd80da01ec35b803d084e13ec29a850509d629d4919860b2c4e2ec464c8129024e036a051c03d0c5a01b414680a3028a279c19b817309f601649068111011501ee280807a8173109451c40a386560d4a03dc07b02e628f405189ee80f713ec541403d80da0a3400882f1035a00f40fd828b00f6133405880b921e643c438684df14f502e60088d67011628ea03dc06d00f600446b38a7b29e251e203dc06d007a0a3400881fb051606b4879870d017201ec02c964f183d02e605189f880f705cc3868a46807b01b401e870d035a0bc4345828d002229ec6b380b909d6137c54c8a5b02e6583452384c115161b5c1368e790d4a01ea05cc01104ca42ea01ec1ad05e201b400890bf274e46046b380bd14f6004401e90470db2181c3148b29017205e446740bd802246149cd917d0a5a4e9c8c0406d817a141c0b9806c817b141c52680a313fd02c61958163082d01ee22782ea80b3016451f807b014f0044043c507108101ee03d8abd153d01ee03d833708ce27c454c81231536021c513407b83da2a02030c50514c9016603d8011802201844fe80a7007601641fa40a982ae57a2053c0610b2e115202cc0610c5a2d140088b5d13fa098401d81cd029210a402686d508a216cc19b82bf0d9a25a48ee8ecf05ca133c12a801710ba01644fb409da112133c8c2406180c23e842898060812303c4b4888a723750186048806100222d7404e833718ea4f5c53a8a9b014e2e2c5c98a05156a2e3a053c123153e0bc41678a98813b024451f8091153602440088b5d153e29d42e88a0c80670f842f9866f000212fc07a81f52c061e44094822d0065010e2a2853f101e24440ad8042812302440088cb502f2208a04ac2dd1e1a45b2048c0110a86024403a815106ad0246008854502e631cc919932d10b502261c495e30185018600892a8807709841ba804c802f279c009c26104a100460098003000e2a02006d24100220032009c0130a3629b2009c0130e26005c5238a6b02e6144454c40178e26005c009c0610556004c151885325de048c2ca8687055a157c0e582cf05ce0c24350803b06ba1e5c1348273052100ee09182db0075004e03082ab0246022403082ab0246165415686a10026579c15194a710a6214446292ef05b25a3451d406186720cdc0308713002e291a030c337065200ec1518853109e21543b787930f5201845018a2d13c5018615188510fce1a84178868b138e0d6c2c5825524c60a944f3403b82460ab4343859500760a8ca53926d18e20b3c429884f04b6096417892ef0f26280c433855f00c21d7c40581cf03720c32044c2a310a21f9c3508595294e271c4cf407b95362a4c05189f080e30ca41558a990d662a6a031c1531976144c66c4019930a006202dc05b14e9017638a80070e3501461608000806f19cc9c540118cfe0a14084812e800b433c0cf8f9e8003001400084a124660bcc920932d008e024429c834304ed001600080070a7a14dc91992412c4e0224996936109420d0c00880052166067c7c64011800214f429b9233265a589c04480630c92490400384a10686583438981ab0c86496409a807b00224d84332809d0dba147c23f801301520ac40fc825d02fe2624446842b0f8200dc46e88e3038900de28d832f052e13c416f4001800200dc2a0955b248100de01b92408003000402e8051000e1c540b9834280a31d8c028405d80020af4028c4a1068500e606c94f90ed100165a6851b0d75000600092332482589c04e94f902ea001401c81790be6177c117831500a2506c5f8831f12dd014625e821e807349040ba94f92466177c25080fd02f21fdc18a896f17e214ec37a4005a7460bfc1118179044900062a0960d0dba48cc3ab85450bbe179c4fa8005094206ac00083c3014e039428d83eb065d0016002805d0e2628bc0028abb01f219a2002c62d04c201c491985df2c1a49042508095016215042a284bf000e)) (q (ReplayFast.packedGroup 6 0x294a00ed3d32c1a00d200bc0170116210200bc841000e02cc3b1801713d6145c4f7401780261a0a005c00b00c22a4a005ca9b002e001c4f8801b067a28fc1188a6500121b4400e803b048e0af42268a830d4a002c330804114aa0e0c41991f080830af43148007086e01ac06b84b104be27a406a40178046005c5068a9b009a2a4c003801d0076023c314804115050136174800926121e8c3f382ca80831a9c348800927ca09d404987890f1a295425687a3106e18243be8a92802f008c00b8a3f00b62a6a00bc009066600bc54d800715260024176805d261201043d08a5501061ba2004c329002e0224026809907262a6c13e809f000e006c19e808f13e2008c532963900122a0a04fc0890132027666b8a9e8133144c2888a71009a005c007847b0131023e15e8098809b02244258841009a005c044832909f62a6c9d888430fce5a741658022809b013404493c4809b005c0478089013a010402e82610076013427d9686813b0224425408f81120cc412281048113092400bc32d002e1ca45204017802e0cb42838a4c802f0cb40448a41002e140451e4017865a022452080172816023c27d83d4811f0b041b94017802e0cb45234089865a1ca200bc32d0c5a02245208007002d0226044832d0171022601e85fb0c5a0cb44f393dd0026205c003872329462902036c09f0321019e98b936300cd00ae00380ee8037001c82a802b0c520d546a1801b10124d54a0185ce80570224047800720aa01b40154089811e0224003808f014602748d984e7193502760039055011e0fb40039055011e02d404e81631f4e4d5484640a38a22039204ecc010a123062047c00720aa01b4130809c8037001c82a80a32366023c036867502f205d423c801b0c6901b6003806c813b013401d80a50a12234204cc089000e022c130803b0a2223440264089800e022c5358511007500ae1da8d1e801f1adc35c8089000e003c2a193ad0a8a0264306400f81c21ae435b94050112003c35a808b013a10f429c839f01a60ccc01540d385fe0534039409d8d721adca028089000e003c35a809d29f203b417f853f0d9e10e435d80d2813b02240d8808b01c2001c35c86b50d6e19d4075832515f6061417f853f00862484a0186cf022210e435d809c81d722e413181fc81c302240458089000e003c286803a811f058404740c5824a008a051c08f280a0682049c0c523dd02264208501001f022400786b71509003e35b86b50d72001c5128a8d05da289454489ef03d2298c05a800f223a07fc7cc40898d6e038404486b7014624a435c80930cce03ac98487a30f421c8c37282890bee2a342348a0a81d70cc450540898d720222051c6b90d6a1adc51283330de606b428f80a301e203ac07c82ed03d2046cad993412746042c88b40a38146294c020803580ba00d2051c4ef06661bcc0d6851f01460bb42828af3023a046cad993a3223104760f48a888237426c37f909e801b003400041198232245c8304119922e12248e3411794a6146452f4115912603f2089c0fb005d03fe07f8252804b069c0124101819e00f203dc1011479018e03d80ac802300440314111802205f200dc0110035043e00893268217004447c410980221f0a041c0110105041e008896e820b004458e4101802250f207fc011267903ee008871681f3004458c40f7802232ba078c0111a7903ae0088d3481cf00446a040e580223342071c01119b103860088a8e81bb004453740d980222e02068c01106f5033e06780d1235611b47fb40d188de11ac7fd40cf880e46c2065c8392b020722060d19b23420fbc789405d80220172058c011153902b6008931e814f0a142d0407180e6126c529406d8e121c1c2f38ec280d710dc31480d704520372034c6b908f5011e0038762804702245148a2300e228bc03480030022008c0448a29008e28cc51184f1185a287a034c0470a322892023c0111466008c0448a290002289c2738a2280472884011851b1469008e0088023143a28cc19680891452001c0568069144e03bc023817910bd01a60088023143a28cc1968a31159215d2011c011011228a40038a3300da008c05380ad066228040768068804700440368629011228a40038a33014e52640568331140201a413e8afb004606bc0d881fd048212ac03540ad811228a4003802e814f022451480070666280451882ff092d01b60448a29000e01b2045c00702da03ba044c505144101c6316806d002201c2036ca2f00262792022c6db0536028423b86ff062500f60088044803b004406740198a360044000924100a212844b7962708ae1afcb0686f90dba006400e803d09321274106958d044215040d4817906e232745b182f119e100f607e802d09420144b06965b007a14ec02c86010d5a508c1a2802680b3004419d403d8022014425080ce803b004402884a112de017419d802e803300446028b6f193e174466a401181120074008884129e200f400c93f8807b00f4045806c807b01b401e801900b213ec54d406d80da00445078019048901b63168b5d0182004427d8840803b022400e8011150a029c5458a7300da2a32053c01d01121c342c18a0b007a2a32044c0111082022427c8089003200442838a928113006454f801105dd00d6130803480db0064169824c80b300443e7401d80da029c27a801901a2) (q (ReplayFast.packedGroup 6 0x2406280cb00464df4238807300e203dc2788c908013001407e81af2c4e006c94a817b0d8605b426c84d70cda00342ef8673005a1284a768081002a07dc004804d0a2e016a00ac04905c20c1c3dd8654801b179c2ef804301be021ca7e834700de07c40244009822e00c405585190a36180c34280091951002e7d381a720b1001e006923301fa115c0348000800b001c0029233001a589c25080fd008e583400086bf08ae0144068800b249a00542a0801f24ae041c02c809b068a070200fc0770075005600085370165001e002800d2c4e48cc07e85450a8612fc068803303ae024a002c00501fa00a400a9471004a0a6c0b6801f0a86001c1a2401f81fa00a400a9471000a008200ac545000e03f40148005017e0a6c0698024800b052c00280fd005a45d42a08543000e0d1407e802902da1b0c00f4005829603f4016812d026645d40a785410a8600a403a80bb014201f4b1388d7005600549c58381000a033c528802705be05fc1f883f680574a543cc8233020e01643f1400f8036003c009c0131082037427b80b08037001c066801a80473f9404a8a508037001c041833f0035003e03186db001e006c00380410046023c01f86670cea19cc01c854313a627a402a802b275a589c06f8545269602a4b3d88ef03060f0c0628473056229440bf80348073018c00780410ce619d4333803f011e5014015817502f211e4045801b0db6031408383f3207e069c01c8f8a806b0fc4772819d033e3b4a007c0db00c6210400781e3006a012c02293e100be014c14d82d500c2115c9dc8281058a041c06880b52b8e01643b6406180c6003c01a804b008a014c14d82d50d7253dc0f1884101b61b6c06480f300c222c4166866d09ad01860d6840d095e3db40d2907280a7036c0228083006a210436d80610c89011600780351082036c0228281018a0bfc02982b725a60212022c063001e00d402594f71082036c033829b284a04c4458878b056e01140624067801e00d442080db0db6019c066817b00c2031417f82b680cf018c19f804b86de478402581ef014101869969471012e0272029d0850a5241b201ac00f01b6135c26c94f72482117c1f094ed1082564c0368109006a40640d38f54806b068c0d28f42801f036c03180350e16478433a800f00c2019c029817529f211e4083831480cf21040bc86452bbe0092030c03500c6351c2f980e11082036c0818767025a02243224035806a01ac0ba816d02d603f40bc8061037e071c06382b503f501860358177006a05b40b580e3014a05e4ad9817501c2210406d806103f648549d1824700f24e249608067007a01ec08c84ed0159019e1b882370a0a3242030c06b02ee00d40b6816702d6038c052817901fa56cc0ba962701c2210406d80630db608bc08380610436134c01c8067005e1bfc05380c501a9019e14a89872526035c8f1823680c3041cb13806103ca0e1c4da829506e2285c47980d916f2019c5bd40e380c652a44748089018f17cc76181c281130224458406b806a210406d864525a6043429083c2806b038442080db00c61b6c3b3814b284a4f9c262807d00ea53d4041864500d60aa422180c7054e041c01a40e181b6018c36d836f08ae182c9dc810301c201e403a925902560b5c06880b50f010386031836f01b6182c22b93b910821b6c4b880e102da2e5417e40e187b62e2432240db8982115c031836f0d6e55bc06d8089274e038407180e507c2074c057818681cb48cc26040e3898248cc18c84c108ae074c02c40e1a482130206dc4c108ae17cc26a40d78a0a2d9201dc0590c0100c6018810f0075020e35c8082813f4cb404f4025804a3cec0cf902481ab3e2c0cf81a721624e7481f40d382da0d1204dc3df07b617cc0c9818d0c02516c0b3809b00ea22bc3f1955b02560b440e440cd801e020a034c00b01a100fe034803e80df01bc01f4043808600fa019c033007d031e063803e8187030c01f40b9a50600fa05ac137007d02ce106803e814b443c01f404f809e00fa051c23d007d027e407803e813b0c0401f40998d8200fa049c1dd007d023e15e803e811b05c401f4089853e00fa043c0f5007d020e94b803e80d718fc01f40638c5200fa030c605007d0176325803e80b7001c066404d800e1bba004c009250d01060038702807f000c02e80fe8077145c073403781d2234a018c10f01c5008e00380370e05007692389f503c1005e2f9802d00624a4c2b280da8017179c2f986bf0946127425e932b0f36185a001c003010e005a001c0170006002c00c851914e5005e001800b002e2a02001c01d0006002c00b850514e1000e00e800b002e00245548003005e008c02884a100b1008e00e800b002e2a4428b8a70803b002c28d85190a0e299c00c8a6280170074005809c803b002c2898fa08027002cb1088450017004c0058bdb09f6002a009c00b000e00741fa80130a2227aa00ec2bd001600742868a62803b1444005c00b002f008c00e8017001206b401d845705824e2c01f8a3709de4fa442487a900820d4a01fc03f00c60bd495f404194060bc4524403b802e14042828a62806b01642814023803a0cfc0118017003a1d5c2808a3d011a2a3200ec01702f600fc0b6801d067a20fa00ec69102da005c00480230c3e1e8c3d087890e464f949a286e500ca0074314829f2482) (ReplayFast.packedGroup 4 0x60014000800f002100160098007000a490400780bc800b003c07d816d02d605e40ba8177137e044c07e810704fe0f5c11793a7000a0764a248091009e030a003c00f002603ec004827701a6003c07d8009016e004c42094f7000e22c40a8878a800f003c00980fb1082003401b94f7001202dc00584db0bbe179c003878b088601fc12f4007801e57c47518006801b003c07d8009016e00340a880990995003600780fb00ad002e36e866d0ce6115c1664009801e004c07d9205013e002426d845701790026420934b2bbe234a003c0fb00b9001601e802e80031b7400280fd036206bcb138029005a006c00480150016000402884570d7e06d49199241020e047c00380d10bbe05e40bb8017014600742b781d7043e021c18384bd00460dc452880c1108e1b1400c8d188017002400d800501fa00a4ac9802d29da00341a2800a801b003400ac005017205dca7b400d800a14ec07e802d29da002400d80292b26589c006808d070e0d141828179068a0c1418a81750201003600280fd005a53b4004801b0052564c083800d02f20d14182400d868a0c52004c01b000a03f40149593005a589c0d781b109424a540b6817b0d86020403294ed015e135c26c806d022a19b4006853b0a7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32300 : (runProg 6 (evenMask 217) (s32300,get4 s32300 0) p32300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h47 h64 h78 h86 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R Z7159 u110 110),(R u1 Z4 1)⟩,⟨(R Z969 u87 87),(R (R Z5073 u22 22) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1962,(R Z5538 u103 103),Z1962,Z1962⟩,⟨(R u53 Z2759 53),Z6238,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4154 u22 22) u86 86),(R Z7339 u110 110),(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5156 u22 22) u86 86) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,Z5698,Z2193,Z2193⟩,⟨(R u121 Z2945 121),(R Z6518 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4354,Z7520,(R u65 Z422 65)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5266 u87 87) u103 103),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z5775 u106 106),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3246,Z6823,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4579 u106 106) u124 124),(R Z7726 u64 64),(R u78 Z689 78)⟩,⟨(R Z1760 u106 106),(R Z5380 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,Z5864,Z2659,Z2659⟩,⟨Z3568,(R Z6973 u31 31),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3832,Z7191,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5091 u22 22) u86 86) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,(R Z5563 u124 124),Z2032,Z2032⟩,⟨(R u53 Z2820 53),Z6318,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z228,(R (R Z4184 u22 22) u86 86),Z7423,Z228⟩,⟨Z1328,(R (R Z5172 u22 22) u86 86),Z1328,Z1328⟩,⟨(R Z2240 u111 111),(R (R Z5716 u103 103) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3000 57),(R Z6578 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,(R Z4476 u106 106),(R Z7634 u31 31),Z493⟩,⟨Z1496,(R Z5287 u87 87),Z1496,Z1496⟩,⟨(R u47 Z2455 47),(R Z5793 u124 124),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3325,(R (R Z6880 u64 64) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z716 15),Z4624,(R Z7759 u110 110),(R u15 Z716 15)⟩,⟨(R Z1817 u103 103),(R Z5416 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2684,Z6022,Z2684,Z2684⟩,⟨Z3615,(R Z7002 u31 31),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,Z7241,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1132,(R (R Z5108 u22 22) u86 86),Z1132,Z1132⟩,⟨(R Z2077 u103 103),(R Z5658 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2901,(R Z6386 u110 110),Z2901,Z2901⟩⟩,⟨⟨Z334,(R Z4234 u87 87),(R Z7444 u31 31),Z334⟩,⟨(R Z1366 u31 31),(R (R (R Z5190 u22 22) u86 86) u124 124),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5738 u103 103),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3060,(R Z6670 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u4 Z560 4),(R Z4518 u103 103),(R Z7674 u110 110),(R u4 Z560 4)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5319,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2502 u110 110) u111 111),Z5816,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3382,Z6911,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),Z4680,(R Z7819 u110 110),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R (R Z5470 u106 106) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),(R Z6086 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,Z7038,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4124 u22 22) u86 86) u87 87),(R Z7283 u110 110),(R u4 Z154 4)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R (R Z5138 u22 22) u86 86) u103 103) u106 106),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R Z2131 u106 106),(R Z5677 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),Z6462,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4286,(R Z7467 u64 64),(R u68 Z372 68)⟩,⟨Z1391,(R Z5228 u87 87),Z1391,Z1391⟩,⟨Z2350,(R (R Z5758 u106 106) u124 124),Z2350,Z2350⟩,⟨Z3158,Z6740,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z613 15),(R Z4551 u103 103),(R Z7700 u31 31),(R u15 Z613 15)⟩,⟨(R u65 Z1692 65),Z5362,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z5835 u124 124),Z2585,Z2585⟩,⟨Z3496,Z6935,Z3496,Z3496⟩⟩,⟨⟨Z914,Z4732,Z914,Z914⟩,⟨(R u117 Z1917 117),(R Z5500 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z6150,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3738,Z7120,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3797,(R Z7172 u64 64),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5078 u22 22) u86 86) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1971 u110 110),(R Z5543 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2782 117),(R Z6258 u31 31),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4163 u22 22) u86 86),(R Z7352 u64 64),(R u1 Z181 1)⟩,⟨(R u121 Z1279 121),(R (R Z5160 u22 22) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2207 47),Z5704,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2949 57),(R Z6530 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4368,(R Z7530 u64 64),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5270 u87 87) u106 106),Z1447,Z1447⟩,⟨(R u47 Z2412 47),(R Z5779 u106 106),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3261 u111 111),Z6831,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4586 u106 106),(R Z7735 u31 31),(R u78 Z699 78)⟩,⟨(R Z1764 u106 106),Z5390,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,(R Z5869 u124 124),Z2665,Z2665⟩,⟨Z3575,(R Z6981 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,Z7196,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R Z5095 u22 22) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2046,Z5567,Z2046,Z2046⟩,⟨(R u117 Z2834 117),(R Z6334 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4194 u87 87),Z7429,(R (R Z254 u14 14) u22 22)⟩,⟨Z1333,(R (R Z5177 u22 22) u86 86),Z1333,Z1333⟩,⟨Z2245,(R Z5720 u103 103),Z2245,Z2245⟩,⟨(R u57 Z3010 57),Z6610,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z535,Z4486,(R Z7643 u31 31),Z535⟩,⟨Z1500,(R Z5292 u87 87),Z1500,Z1500⟩,⟨(R u47 Z2461 47),Z5801,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3341,Z6886,Z3341,Z3341⟩⟩,⟨⟨Z758,Z4644,(R Z7771 u31 31),Z758⟩,⟨(R u4 Z1827 4),(R Z5443 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2696,Z6038,Z2696,Z2696⟩,⟨Z3619,(R Z7015 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3879,(R Z7248 u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1152,(R (R (R Z5112 u22 22) u86 86) u124 124),Z1152,Z1152⟩,⟨(R Z2081 u103 103),(R Z5662 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2905,Z6406,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z341 4),(R Z4248 u87 87),(R Z7449 u110 110),(R u4 Z341 4)⟩,⟨Z1373,(R Z5194 u87 87),Z1373,Z1373⟩,⟨(R Z2293 u124 124),(R (R Z5744 u103 103) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3074 u64 64),(R Z6686 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4528 u103 103),Z7680,(R u4 Z566 4)⟩,⟨(R u32 Z1617 32),(R Z5324 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2507,Z5821,Z2507,Z2507⟩,⟨Z3415,(R Z6916 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z859,Z4692,Z7825,Z859⟩,⟨(R u68 Z1863 68),Z5477,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),Z6102,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3690,Z7057,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4128 u22 22) u86 86),(R Z7292 u64 64),(R u68 Z162 68)⟩,⟨Z1235,(R (R (R Z5142 u22 22) u86 86) u103 103),Z1235,Z1235⟩,⟨Z2141,Z5682,Z2141,Z2141⟩,⟨(R u121 Z2931 121),(R Z6478 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4302 u124 124),Z7474,(R u68 Z379 68)⟩,⟨(R u32 Z1395 32),(R Z5250 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2356,(R Z5762 u106 106),Z2356,Z2356⟩,⟨(R Z3182 u64 64),(R Z6755 u31 31),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4558 u106 106),Z7706,(R u78 Z633 78)⟩,⟨(R u65 Z1703 65),(R Z5366 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2606,Z5839,Z2606,Z2606⟩,⟨Z3536,Z6939,Z3536,Z3536⟩⟩,⟨⟨Z935,(R (R (R Z5061 u22 22) u86 86) u87 87),Z935,Z935⟩,⟨Z1926,(R Z5507 u124 124),Z1926,Z1926⟩,⟨(R u117 Z2745 117),Z6174,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3749,Z7126,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R Z7179 u31 31),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R (R Z5082 u22 22) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1975 u110 110),(R Z5549 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2806,Z6274,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4170 u22 22) u86 86),(R Z7397 u64 64),(R u65 Z207 65)⟩,⟨Z1300,(R (R Z5164 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2224,(R (R Z5708 u103 103) u106 106),Z2224,Z2224⟩,⟨(R u57 Z2953 57),Z6546,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z456,(R Z4382 u106 106),Z7576,Z456⟩,⟨(R Z1471 u31 31),(R (R Z5275 u87 87) u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R (R Z5783 u106 106) u124 124),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3298,(R Z6838 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4598,(R Z7744 u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1788,(R Z5394 u124 124),Z1788,Z1788⟩,⟨Z2671,Z5970,Z2671,Z2671⟩,⟨Z3589,Z6985,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R Z7201 u64 64),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5099 u22 22) u86 86) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2056,Z5572,Z2056,Z2056⟩,⟨Z2878,Z6354,Z2878,Z2878⟩⟩,⟨⟨Z281,(R (R Z4210 u87 87) u103 103),Z7434,Z281⟩,⟨Z1337,(R (R Z5181 u22 22) u86 86),Z1337,Z1337⟩,⟨Z2258,(R Z5724 u103 103),Z2258,Z2258⟩,⟨(R u57 Z3014 57),Z6630,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4498,(R (R Z7656 u31 31) u110 110),(R Z544 u79 79)⟩,⟨(R u32 Z1513 32),(R (R Z5300 u87 87) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2469,Z5807,Z2469,Z2469⟩,⟨Z3355,Z6901,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z799 78),Z4652,(R (R Z7787 u31 31) u110 110),(R u78 Z799 78)⟩,⟨(R u4 Z1834 4),(R (R Z5454 u103 103) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,Z6054,Z2705,Z2705⟩,⟨Z3635,(R Z7021 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,(R Z7257 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1187 32),(R (R (R Z5128 u22 22) u86 86) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2089 57),(R Z5666 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2909,Z6425,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z351 4),Z4258,(R Z7455 u31 31),(R u4 Z351 4)⟩,⟨Z1379,(R (R Z5205 u87 87) u124 124),Z1379,Z1379⟩,⟨Z2320,(R Z5748 u103 103),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4540 u103 103),(R Z7687 u64 64),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5333,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5827,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z6923 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R Z887 u22 22),Z4704,(R Z7833 u110 110),(R Z887 u22 22)⟩,⟨(R u53 Z1877 53),Z5483,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2732 53),Z6118,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,Z7072,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4134 u22 22) u86 86),Z7299,(R u68 Z166 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5147 u22 22) u86 86) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2153,Z5686,Z2153,Z2153⟩,⟨(R u121 Z2936 121),Z6494,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4314,(R Z7479 u110 110),(R u1 Z392 1)⟩,⟨(R u32 Z1407 32),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2365,(R Z5766 u106 106),Z2365,Z2365⟩,⟨Z3206,Z6782,Z3206,Z3206⟩⟩,⟨⟨Z645,(R Z4567 u106 106),(R Z7711 u64 64),Z645⟩,⟨Z1718,(R Z5372 u103 103),Z1718,Z1718⟩,⟨Z2610,Z5852,Z2610,Z2610⟩,⟨Z3543,Z6944,Z3543,Z3543⟩⟩,⟨⟨Z945,(R (R (R Z5065 u22 22) u86 86) u87 87),Z945,Z945⟩,⟨Z1942,Z5525,Z1942,Z1942⟩,⟨(R u117 Z2750 117),Z6194,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3762,Z7132,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,Z7183,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z5086 u22 22) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z1986 47),Z5555,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2810 53),Z6298,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4177 u22 22) u86 86) u124 124),Z7412,(R u65 Z214 65)⟩,⟨Z1311,(R (R Z5168 u22 22) u86 86),Z1311,Z1311⟩,⟨(R Z2236 u111 111),(R (R Z5712 u103 103) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2977 121),(R Z6566 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4420,(R Z7584 u110 110),(R Z466 u14 14)⟩,⟨Z1476,(R Z5283 u87 87),Z1476,Z1476⟩,⟨(R u47 (R u15 Z2420 15) 47),(R (R Z5787 u106 106) u124 124),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨(R (R Z3315 u96 96) u124 124),Z6858,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4608,(R Z7753 u64 64),(R u47 (R u15 Z709 15) 47)⟩,⟨(R Z1813 u103 103),Z5402,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2679,Z5998,Z2679,Z2679⟩,⟨Z3595,(R Z6991 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,Z7232,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5104 u22 22) u86 86) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2071,Z5586,Z2071,Z2071⟩,⟨(R Z2885 u64 64),Z6374,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4218 u87 87),Z7439,(R (R Z328 u79 79) u87 87)⟩,⟨Z1341,(R (R Z5186 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2267,(R (R Z5729 u103 103) u124 124),Z2267,Z2267⟩,⟨(R u121 Z3038 121),(R Z6650 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4510,(R Z7663 u110 110),(R u4 Z551 4)⟩,⟨(R u78 Z1545 78),(R (R Z5311 u87 87) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2498,Z5812,Z2498,Z2498⟩,⟨Z3375,Z6907,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z819 1),Z4670,Z7810,(R u1 Z819 1)⟩,⟨(R u68 Z1848 68),(R Z5462 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2716 u124 124),Z6074,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3642,(R Z7030 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3935 u106 106),(R (R Z7264 u31 31) u64 64),(R u4 Z145 4)⟩,⟨(R u32 Z1200 32),(R (R Z5132 u22 22) u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2123 121),(R Z5670 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z6442,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4275 u106 106),(R (R Z7460 u31 31) u64 64),(R u68 Z365 68)⟩,⟨Z1387,(R Z5215 u87 87),Z1387,Z1387⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5752 u103 103),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6719,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4544 u103 103) u124 124),Z7692,(R u68 Z589 68)⟩,⟨Z1659,(R Z5353 u106 106),Z1659,Z1659⟩,⟨Z2560,Z5831,Z2560,Z2560⟩,⟨Z3489,Z6930,Z3489,Z3489⟩⟩,⟨⟨Z899,Z4708,(R Z7844 u110 110),Z899⟩,⟨(R u117 Z1903 117),Z5488,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z6138,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,Z7084,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4146 u22 22) u86 86) u103 103),(R Z7331 u64 64),(R u68 Z170 68)⟩,⟨Z1256,(R (R (R Z5151 u22 22) u86 86) u106 106),Z1256,Z1256⟩,⟨Z2160,Z5691,Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z6513,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4330 u106 106),(R Z7488 u64 64),(R u1 Z405 1)⟩,⟨Z1422,(R (R Z5262 u87 87) u103 103),Z1422,Z1422⟩,⟨(R u47 Z2404 47),(R (R Z5771 u106 106) u124 124),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3211,Z6800,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z681 78),(R Z4574 u106 106),Z7718,(R u78 Z681 78)⟩,⟨Z1735,(R Z5376 u106 106),Z1735,Z1735⟩,⟨Z2634,Z5858,Z2634,Z2634⟩,⟨Z3560,Z6964,Z3560,Z3560⟩⟩,⟨⟨(R Z964 u87 87),(R (R (R Z5069 u22 22) u86 86) u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1950,(R (R Z5532 u103 103) u106 106),Z1950,Z1950⟩,⟨(R u53 Z2754 53),Z6214,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3778,(R Z7140 u31 31),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R Z7162 u64 64),(R u1 Z7 1)⟩,⟨Z970,(R (R Z5074 u22 22) u86 86),Z970,Z970⟩,⟨Z1963,(R (R Z5539 u103 103) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z6246,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z175,(R (R Z4158 u22 22) u86 86),(R Z7342 u64 64),Z175⟩,⟨(R u121 Z1274 121),(R (R Z5157 u22 22) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2194 47),(R Z5699 u124 124),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z2946,(R Z6519 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),(R Z4358 u124 124),(R Z7521 u64 64),(R u65 Z424 65)⟩,⟨(R Z1444 u124 124),(R (R Z5267 u87 87) u103 103),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u47 Z2409 47),(R (R Z5776 u106 106) u124 124),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3258 u111 111),(R Z6825 u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4580 u106 106) u124 124),(R Z7728 u110 110),(R u78 Z690 78)⟩,⟨Z1761,(R Z5381 u106 106),Z1761,Z1761⟩,⟨Z2660,(R Z5866 u124 124),Z2660,Z2660⟩,⟨Z3570,Z6975,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,Z7192,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5092 u22 22) u86 86) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2033,Z5564,Z2033,Z2033⟩,⟨(R u53 Z2821 53),Z6322,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4186 u22 22) u86 86),(R Z7425 u31 31),(R (R Z249 u14 14) u22 22)⟩,⟨Z1329,(R (R Z5174 u22 22) u86 86),Z1329,Z1329⟩,⟨(R Z2241 u111 111),(R Z5717 u103 103),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3001 57),(R (R Z6585 u31 31) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4478,(R Z7639 u110 110),(R u15 Z512 15)⟩,⟨Z1497,(R Z5288 u87 87),Z1497,Z1497⟩,⟨(R u47 Z2456 47),Z5794,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3331,(R Z6883 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4632,(R Z7762 u64 64),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨Z2689,(R Z6026 u64 64),Z2689,Z2689⟩,⟨Z3616,(R Z7003 u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,Z7243,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,(R (R Z5109 u22 22) u86 86),Z1135,Z1135⟩,⟨(R Z2078 u103 103),(R Z5659 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2902,Z6394,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z335 4),(R Z4240 u87 87),Z7445,(R u4 Z335 4)⟩,⟨(R Z1367 u31 31),(R (R (R Z5191 u22 22) u86 86) u124 124),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2290 u106 106),(R Z5739 u103 103),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3061,(R Z6673 u110 110),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z561 4),(R Z4520 u103 103),Z7676,(R u4 Z561 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5320,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2503 u110 110) u111 111),Z5817,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3385,Z6912,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R Z4683 u124 124),Z7821,(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R Z5471 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2723 53),Z6094,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3674,Z7042,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4125 u22 22) u86 86),Z7285,(R u4 Z158 4)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z5139 u22 22) u86 86) u103 103),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2137,Z5678,Z2137,Z2137⟩,⟨(R u57 Z2928 57),Z6466,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4290,Z7468,(R u68 Z373 68)⟩,⟨Z1392,(R Z5233 u87 87),Z1392,Z1392⟩,⟨Z2351,(R Z5759 u106 106),Z2351,Z2351⟩,⟨(R Z3179 u64 64),Z6742,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4552 u103 103),(R (R Z7701 u31 31) u110 110),(R u15 Z615 15)⟩,⟨(R u65 Z1694 65),(R (R Z5363 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2600,(R Z5836 u124 124),Z2600,Z2600⟩,⟨Z3498,Z6936,Z3498,Z3498⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z5057 u22 22) u86 86) u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1919 u103 103),Z5501,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2742 117),(R Z6154 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3739,Z7122,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,Z7173,(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R Z5079 u22 22) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1972 u110 110),(R Z5544 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2784 117),Z6262,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4164 u22 22) u86 86),(R Z7361 u64 64),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),(R (R Z5161 u22 22) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z5705 u124 124),Z2217,Z2217⟩,⟨(R u57 Z2950 57),(R Z6531 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4374,Z7540,(R u65 Z431 65)⟩,⟨Z1464,(R (R Z5272 u87 87) u106 106),Z1464,Z1464⟩,⟨(R u47 Z2413 47),(R (R Z5780 u106 106) u124 124),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3263 u111 111),Z6833,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4587 u106 106),(R (R Z7737 u31 31) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1765,Z5391,Z1765,Z1765⟩,⟨Z2666,Z5954,Z2666,Z2666⟩,⟨Z3577,Z6982,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z7197,(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R Z5096 u22 22) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2052,Z5568,Z2052,Z2052⟩,⟨(R u117 Z2843 117),Z6342,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4196 u87 87),(R Z7430 u110 110),(R u78 Z263 78)⟩,⟨Z1334,(R (R Z5178 u22 22) u86 86),Z1334,Z1334⟩,⟨Z2246,(R Z5721 u103 103),Z2246,Z2246⟩,⟨(R u57 Z3011 57),(R Z6614 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4488,Z7647,(R Z540 u79 79)⟩,⟨(R u32 Z1501 32),(R Z5296 u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u47 Z2463 47),Z5802,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3351,(R Z6892 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4647,(R (R Z7772 u31 31) u110 110),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u4 Z1828 4),(R Z5444 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,Z6042,Z2698,Z2698⟩,⟨Z3620,Z7016,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,Z7250,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1153 u31 31),(R (R Z5113 u22 22) u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2082,(R Z5663 u106 106),Z2082,Z2082⟩,⟨Z2906,(R Z6414 u31 31),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z345 4),(R Z4250 u87 87),Z7451,(R u4 Z345 4)⟩,⟨Z1374,(R (R Z5198 u87 87) u106 106),Z1374,Z1374⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5745 u103 103),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3075 u64 64),(R Z6694 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4530 u103 103),(R Z7681 u64 64),(R u68 Z574 68)⟩,⟨(R u32 Z1618 32),Z5325,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5822,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,Z6917,Z3417,Z3417⟩⟩,⟨⟨Z864,Z4694,(R Z7826 u64 64),Z864⟩,⟨(R u68 Z1864 68),(R Z5478 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z6106,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,Z7068,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4130 u22 22) u86 86),Z7295,(R u68 Z163 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5144 u22 22) u86 86) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2147,Z5683,Z2147,Z2147⟩,⟨(R u121 Z2932 121),Z6486,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,(R Z4303 u124 124),(R Z7475 u110 110),Z384⟩,⟨Z1398,(R Z5254 u87 87),Z1398,Z1398⟩,⟨Z2359,(R Z5763 u106 106),Z2359,Z2359⟩,⟨Z3183,Z6767,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z634 78),(R Z4560 u106 106),Z7707,(R u78 Z634 78)⟩,⟨Z1706,(R Z5368 u103 103),Z1706,Z1706⟩,⟨Z2607,Z5843,Z2607,Z2607⟩,⟨Z3538,Z6940,Z3538,Z3538⟩⟩,⟨⟨Z938,(R (R (R (R Z5062 u22 22) u86 86) u87 87) u103 103),Z938,Z938⟩,⟨Z1935,(R Z5521 u103 103),Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z6178,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3753,(R Z7127 u64 64),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,Z7180,(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R Z5083 u22 22) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1976 u110 110),(R Z5550 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2807 53),(R Z6278 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4174 u22 22) u86 86),Z7400,(R u65 Z208 65)⟩,⟨Z1302,(R (R Z5165 u22 22) u86 86),Z1302,Z1302⟩,⟨Z2225,(R (R Z5709 u103 103) u106 106),Z2225,Z2225⟩,⟨(R u57 Z2954 57),Z6550,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4398,(R Z7577 u64 64),(R Z461 u14 14)⟩,⟨Z1472,(R (R Z5276 u87 87) u106 106),Z1472,Z1472⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z5784 u106 106),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3304,Z6843,Z3304,Z3304⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4599,Z7746,(R (R u78 Z704 78) u110 110)⟩,⟨Z1789,Z5396,Z1789,Z1789⟩,⟨Z2672,Z5982,Z2672,Z2672⟩,⟨Z3591,Z6986,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R Z7226 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),(R (R Z5100 u22 22) u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2067,Z5576,Z2067,Z2067⟩,⟨(R Z2880 u64 64),Z6358,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4211 u87 87) u103 103),(R Z7435 u31 31),(R u15 Z289 15)⟩,⟨Z1338,(R (R Z5182 u22 22) u86 86),Z1338,Z1338⟩,⟨Z2261,(R Z5725 u103 103),Z2261,Z2261⟩,⟨(R u57 Z3015 57),Z6634,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4502 u124 124),(R Z7658 u31 31),(R Z545 u79 79)⟩,⟨(R u78 Z1532 78),(R Z5303 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2472,(R Z5808 u124 124),Z2472,Z2472⟩,⟨Z3357,Z6902,Z3357,Z3357⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4656,(R (R (R Z7793 u31 31) u64 64) u110 110),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1836 4),(R Z5455 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2713 u124 124),Z6058,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3637,(R Z7023 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R Z7259 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1190 32),(R (R Z5129 u22 22) u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2100 57),(R Z5667 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2910,Z6426,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z352 4),Z4266,(R Z7456 u31 31),(R u4 Z352 4)⟩,⟨Z1381,(R (R Z5211 u87 87) u103 103),Z1381,Z1381⟩,⟨Z2339,(R Z5749 u103 103),Z2339,Z2339⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6714,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4541 u103 103) u124 124),(R Z7688 u31 31),(R u68 Z583 68)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5335,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5828,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,Z6924,Z3424,Z3424⟩⟩,⟨⟨Z888,Z4705,(R Z7836 u64 64),Z888⟩,⟨(R u53 Z1879 53),(R Z5485 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2734 53),Z6122,(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3713,(R Z7073 u31 31),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4136 u22 22) u86 86),Z7302,(R u68 Z167 68)⟩,⟨(R u57 Z1250 57),(R (R (R Z5148 u22 22) u86 86) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2154,Z5687,Z2154,Z2154⟩,⟨(R u121 Z2937 121),Z6502,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4322,(R Z7482 u64 64),(R u1 Z395 1)⟩,⟨(R u32 Z1412 32),(R (R Z5259 u87 87) u103 103),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2370 u14 14),(R Z5767 u106 106),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R Z3207 u110 110),(R Z6784 u31 31),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4568 u106 106),Z7712,(R Z651 u79 79)⟩,⟨Z1726,(R Z5373 u106 106),Z1726,Z1726⟩,⟨Z2611,(R Z5854 u124 124),Z2611,Z2611⟩,⟨Z3546,(R Z6945 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z947,(R (R (R Z5066 u22 22) u86 86) u87 87),Z947,Z947⟩,⟨Z1945,Z5528,Z1945,Z1945⟩,⟨(R u117 Z2751 117),Z6202,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,(R Z7133 u110 110),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R Z7184 u110 110),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R Z5087 u22 22) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u47 Z1995 47),Z5558,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2817 53),Z6302,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4178 u22 22) u86 86) u124 124),(R Z7414 u31 31),(R u65 Z218 65)⟩,⟨Z1313,(R (R (R Z5169 u22 22) u86 86) u124 124),Z1313,Z1313⟩,⟨(R Z2237 u111 111),(R (R Z5713 u103 103) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2979 121),(R Z6568 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4470 u103 103),Z7586,(R u78 Z472 78)⟩,⟨Z1485,(R Z5284 u87 87),Z1485,Z1485⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z5788 u106 106),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6861,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4612 u124 124),Z7754,(R u15 Z710 15)⟩,⟨(R Z1814 u103 103),Z5403,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2680,Z6006,Z2680,Z2680⟩,⟨Z3596,(R Z6992 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R Z7234 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5105 u22 22) u86 86) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2072,(R (R Z5653 u103 103) u106 106),Z2072,Z2072⟩,⟨Z2893,Z6377,Z2893,Z2893⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4226 u87 87),(R Z7440 u110 110),(R (R Z329 u79 79) u103 103)⟩,⟨Z1349,(R (R (R Z5187 u22 22) u86 86) u124 124),Z1349,Z1349⟩,⟨Z2268,(R Z5730 u103 103),Z2268,Z2268⟩,⟨(R u121 Z3039 121),Z6654,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4512,(R Z7666 u64 64),(R u4 Z554 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5316 u103 103),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2499,Z5813,Z2499,Z2499⟩,⟨Z3376,(R Z6908 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z825 1),Z4672,(R Z7811 u64 64),(R u1 Z825 1)⟩,⟨(R u68 Z1851 68),(R Z5463 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2717 u124 124),Z6077,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3645,(R (R Z7033 u64 64) u110 110),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3947,Z7272,(R u4 Z147 4)⟩,⟨(R u32 Z1202 32),(R (R Z5134 u22 22) u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),(R Z5671 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),(R Z6446 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4276 u106 106),Z7461,(R u68 Z366 68)⟩,⟨Z1388,(R Z5217 u87 87),Z1388,Z1388⟩,⟨(R Z2346 u110 110),(R Z5753 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6722 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4546 u103 103),(R Z7693 u110 110),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),Z5355,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z5832 u124 124),Z2576,Z2576⟩,⟨Z3491,(R Z6931 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z905,(R Z4722 u124 124),(R (R Z7845 u64 64) u110 110),Z905⟩,⟨(R u117 Z1905 117),Z5490,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),Z6142,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,Z7089,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4148 u22 22) u86 86) u103 103),Z7332,(R u68 Z171 68)⟩,⟨(R u121 Z1265 121),(R (R (R Z5153 u22 22) u86 86) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2161,Z5693,Z2161,Z2161⟩,⟨(R u121 Z2942 121),Z6514,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4338,(R Z7508 u110 110),(R u65 Z415 65)⟩,⟨Z1423,(R (R Z5263 u87 87) u103 103),Z1423,Z1423⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z5772 u106 106),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6818,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4575 u106 106),(R Z7719 u110 110),(R u78 Z683 78)⟩,⟨Z1736,(R Z5377 u106 106),Z1736,Z1736⟩,⟨Z2635,Z5859,Z2635,Z2635⟩,⟨Z3563,Z6965,Z3563,Z3563⟩⟩,⟨⟨(R Z966 u87 87),(R (R (R (R Z5070 u22 22) u86 86) u87 87) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1951,(R Z5533 u103 103),Z1951,Z1951⟩,⟨(R u53 Z2755 53),(R Z6218 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3780,(R (R Z7141 u31 31) u110 110),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R Z7166 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R (R Z5076 u22 22) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,(R Z5540 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2780 117),Z6250,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4160 u22 22) u86 86),Z7348,(R u1 Z176 1)⟩,⟨(R u121 Z1276 121),(R (R Z5158 u22 22) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2196 47),Z5701,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2947 57),Z6526,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4360 u124 124),Z7525,(R u65 Z427 65)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5268 u87 87) u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z5777 u106 106),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3259,(R Z6828 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z692 78),(R Z4582 u106 106),(R (R Z7729 u64 64) u110 110),(R u78 Z692 78)⟩,⟨(R Z1762 u106 106),(R Z5387 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R Z5867 u124 124),Z2661,Z2661⟩,⟨Z3572,Z6976,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R Z7193 u31 31),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R (R Z5093 u22 22) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2038,Z5565,Z2038,Z2038⟩,⟨(R u53 Z2822 53),Z6326,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4188 u22 22) u86 86),Z7426,(R Z250 u14 14)⟩,⟨Z1330,(R (R (R Z5175 u22 22) u86 86) u124 124),Z1330,Z1330⟩,⟨Z2242,(R Z5718 u103 103),Z2242,Z2242⟩,⟨(R u57 Z3002 57),Z6602,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z517,Z4480,Z7641,Z517⟩,⟨Z1498,(R (R Z5289 u87 87) u124 124),Z1498,Z1498⟩,⟨(R u47 Z2458 47),Z5795,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3337,Z6884,Z3337,Z3337⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4636,(R (R Z7765 u64 64) u110 110),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u4 Z1822 4),Z5424,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z6030,Z2690,Z2690⟩,⟨Z3617,(R (R Z7005 u31 31) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R Z7244 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1139,(R (R Z5110 u22 22) u86 86),Z1139,Z1139⟩,⟨(R Z2079 u103 103),(R (R Z5660 u103 103) u124 124),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2903,(R Z6398 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4242 u87 87) u124 124),Z7447,(R u4 Z339 4)⟩,⟨Z1368,(R (R Z5192 u22 22) u86 86),Z1368,Z1368⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5740 u103 103) u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3072,(R Z6674 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z563 4),(R Z4524 u103 103),(R Z7677 u64 64),(R u4 Z563 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5322,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2504 u110 110) u111 111),Z5818,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3412,(R Z6913 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),Z4688,(R Z7822 u64 64),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z5472 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),(R Z6098 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,(R Z7044 u31 31),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4126 u22 22) u86 86),(R Z7286 u64 64),(R u68 Z160 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5140 u22 22) u86 86) u103 103),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2138,Z5680,Z2138,Z2138⟩,⟨(R u57 Z2929 57),Z6470,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4296,Z7472,(R u68 Z377 68)⟩,⟨Z1393,(R (R Z5247 u87 87) u103 103),Z1393,Z1393⟩,⟨Z2353,(R Z5760 u106 106),Z2353,Z2353⟩,⟨(R Z3180 u64 64),Z6749,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4554 u106 106),(R Z7703 u31 31),(R u78 Z631 78)⟩,⟨(R u65 Z1698 65),(R Z5364 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,Z5837,Z2601,Z2601⟩,⟨Z3505,(R Z6937 u31 31),Z3505,Z3505⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5058 u22 22) u86 86) u87 87),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1924,Z5502,Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z6162,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3741,Z7123,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z7176,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z5080 u22 22) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,(R Z5547 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2785 117),Z6266,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4165 u22 22) u86 86),(R (R Z7369 u31 31) u64 64),(R u65 Z202 65)⟩,⟨Z1288,(R (R (R Z5162 u22 22) u86 86) u124 124),Z1288,Z1288⟩,⟨Z2219,(R Z5706 u124 124),Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z6538,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z436,(R Z4378 u103 103),Z7567,Z436⟩,⟨(R Z1469 u31 31),(R (R Z5273 u87 87) u106 106),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z5781 u106 106),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3292,(R Z6835 u110 110),Z3292,Z3292⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4588 u106 106),(R (R Z7740 u31 31) u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨Z1782,Z5392,Z1782,Z1782⟩,⟨Z2667,Z5962,Z2667,Z2667⟩,⟨Z3579,(R Z6983 u31 31),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7198 u110 110),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5097 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2053,Z5570,Z2053,Z2053⟩,⟨Z2859,(R Z6346 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z269 78),(R Z4198 u87 87),Z7432,(R u78 Z269 78)⟩,⟨Z1335,(R (R Z5179 u22 22) u86 86),Z1335,Z1335⟩,⟨Z2248,(R (R Z5722 u103 103) u124 124),Z2248,Z2248⟩,⟨(R u57 Z3012 57),Z6622,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4490,(R Z7651 u64 64),(R Z541 u79 79)⟩,⟨(R u32 Z1504 32),(R Z5298 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2465,Z5803,Z2465,Z2465⟩,⟨Z3352,(R Z6897 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4648,(R (R Z7775 u31 31) u64 64),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u4 Z1831 4),Z5445,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2699,Z6046,Z2699,Z2699⟩,⟨Z3621,(R Z7018 u110 110),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,Z7252,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1154 u31 31),(R (R Z5114 u22 22) u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2083,(R Z5664 u106 106),Z2083,Z2083⟩,⟨Z2907,Z6418,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z346 4),(R Z4252 u87 87),(R Z7452 u64 64),(R u4 Z346 4)⟩,⟨Z1375,(R Z5200 u87 87),Z1375,Z1375⟩,⟨Z2295,(R Z5746 u103 103),Z2295,Z2295⟩,⟨(R Z3077 u64 64),(R (R Z6698 u64 64) u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4536 u103 103),(R Z7683 u110 110),(R u68 Z577 68)⟩,⟨(R u32 Z1620 32),Z5326,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5823,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z6920,Z3418,Z3418⟩⟩,⟨⟨Z879,Z4696,(R (R Z7829 u64 64) u110 110),Z879⟩,⟨Z1871,Z5481,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6110,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3696,Z7070,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4132 u22 22) u86 86),Z7296,(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5145 u22 22) u86 86) u103 103) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2149,(R Z5684 u124 124),Z2149,Z2149⟩,⟨(R u121 Z2933 121),(R Z6490 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,Z4310,Z7477,Z387⟩,⟨(R u32 Z1401 32),(R (R Z5255 u87 87) u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2360,(R Z5764 u106 106),Z2360,Z2360⟩,⟨Z3197,Z6779,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z635 78),(R Z4562 u106 106),(R Z7708 u110 110),(R u78 Z635 78)⟩,⟨Z1712,(R (R Z5370 u103 103) u124 124),Z1712,Z1712⟩,⟨Z2608,Z5845,Z2608,Z2608⟩,⟨Z3539,Z6941,Z3539,Z3539⟩⟩,⟨⟨Z940,(R (R (R (R Z5063 u22 22) u86 86) u87 87) u106 106),Z940,Z940⟩,⟨Z1937,(R Z5522 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z6186,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3754,Z7129,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7181,(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R Z5084 u22 22) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z1982 47),Z5551,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2808 53),Z6286,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4175 u22 22) u86 86),Z7401,(R u65 Z212 65)⟩,⟨Z1305,(R (R Z5166 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2230,(R (R Z5710 u103 103) u106 106),Z2230,Z2230⟩,⟨(R u57 Z2955 57),(R Z6554 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4410 u124 124),(R Z7579 u31 31),(R Z462 u14 14)⟩,⟨(R Z1473 u31 31),(R Z5281 u87 87),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u47 Z2418 47),(R Z5785 u106 106),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R (R Z3312 u96 96) u124 124),Z6846,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z706 15),Z4600,(R Z7747 u64 64),(R u15 Z706 15)⟩,⟨Z1790,Z5397,Z1790,Z1790⟩,⟨Z2677,Z5986,Z2677,Z2677⟩,⟨Z3593,(R Z6988 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z7227,Z35⟩,⟨(R u53 Z1041 53),(R (R Z5101 u22 22) u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2068,(R Z5581 u124 124),Z2068,Z2068⟩,⟨(R Z2881 u64 64),Z6362,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4214 u87 87) u106 106),Z7436,(R u15 Z301 15)⟩,⟨Z1339,(R (R Z5183 u22 22) u86 86),Z1339,Z1339⟩,⟨Z2264,(R Z5727 u103 103),Z2264,Z2264⟩,⟨(R u121 Z3036 121),(R Z6638 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,(R Z4504 u124 124),(R (R Z7659 u31 31) u64 64),Z546⟩,⟨Z1533,(R (R Z5304 u87 87) u124 124),Z1533,Z1533⟩,⟨(R Z2480 u64 64),Z5809,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3359,Z6905,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R Z4662 u124 124),Z7801,(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5456 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2714 u124 124),Z6062,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3639,Z7025,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R (R Z7261 u31 31) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1191 32),(R (R Z5130 u22 22) u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2102 57),(R Z5668 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2911,Z6430,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z353 4),(R Z4270 u103 103),(R (R Z7457 u31 31) u110 110),(R u4 Z353 4)⟩,⟨Z1384,(R (R Z5212 u87 87) u106 106),Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z5750 u103 103) u124 124),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6716,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4542 u103 103) u124 124),Z7689,(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5339,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5829 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,Z6927,Z3430,Z3430⟩⟩,⟨⟨Z892,Z4706,(R (R Z7839 u64 64) u110 110),Z892⟩,⟨(R u53 Z1885 53),Z5486,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6126,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3725,Z7076,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4142 u22 22) u86 86),(R Z7303 u110 110),(R u68 Z168 68)⟩,⟨(R u57 Z1253 57),(R (R (R Z5149 u22 22) u86 86) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2157,Z5689,Z2157,Z2157⟩,⟨(R u121 Z2938 121),Z6509,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4324,(R Z7484 u110 110),(R u1 Z398 1)⟩,⟨(R u32 Z1413 32),(R (R Z5260 u87 87) u103 103),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 Z2402 47),(R Z5768 u106 106),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3208 u110 110),Z6791,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4572 u106 106),Z7713,(R u78 Z679 78)⟩,⟨Z1729,(R Z5374 u106 106),Z1729,Z1729⟩,⟨Z2613,Z5855,Z2613,Z2613⟩,⟨Z3550,Z6948,Z3550,Z3550⟩⟩,⟨⟨Z952,(R (R (R Z5067 u22 22) u86 86) u87 87),Z952,Z952⟩,⟨Z1948,Z5530,Z1948,Z1948⟩,⟨(R u117 Z2752 117),Z6206,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,(R Z7136 u64 64),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7187 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R Z5088 u22 22) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2000,Z5559,Z2000,Z2000⟩,⟨(R u53 Z2818 53),Z6306,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4180 u22 22) u86 86) u124 124),Z7417,(R u65 Z219 65)⟩,⟨Z1325,(R (R Z5170 u22 22) u86 86),Z1325,Z1325⟩,⟨(R Z2238 u111 111),(R (R (R Z5714 u103 103) u106 106) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2981 121),(R Z6570 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4472 u103 103),(R Z7587 u64 64),(R u78 Z478 78)⟩,⟨Z1487,(R Z5285 u87 87),Z1487,Z1487⟩,⟨(R u47 Z2422 47),Z5789,(R u47 Z2422 47),(R u47 Z2422 47)⟩,⟨Z3317,(R Z6862 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4619,Z7757,(R u47 (R u15 Z712 15) 47)⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨Z2681,Z6010,Z2681,Z2681⟩,⟨Z3613,(R Z7000 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R Z7237 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5106 u22 22) u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2073,(R Z5655 u103 103),Z2073,Z2073⟩,⟨Z2897,Z6378,Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4228 u87 87),Z7442,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1363 u31 31),(R (R Z5188 u22 22) u86 86),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2273,(R Z5731 u103 103),Z2273,Z2273⟩,⟨(R u121 Z3040 121),(R Z6658 u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4514 u103 103) u106 106),Z7667,(R u4 Z555 4)⟩,⟨Z1592,(R Z5317 u106 106),Z1592,Z1592⟩,⟨Z2500,(R Z5814 u124 124),Z2500,Z2500⟩,⟨Z3378,Z6909,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z840 65),Z4676,(R (R Z7814 u64 64) u110 110),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z5467 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2718 u124 124),Z6078,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3647,(R Z7036 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4121 u22 22) u86 86) u87 87),(R Z7274 u110 110),(R u4 Z152 4)⟩,⟨(R Z1205 u22 22),(R (R Z5136 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2126 121),Z5672,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),Z6450,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4278,Z7462,(R u68 Z367 68)⟩,⟨Z1389,(R (R Z5219 u87 87) u124 124),Z1389,Z1389⟩,⟨(R Z2347 u111 111),(R Z5755 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6730 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4548 u103 103),(R Z7696 u64 64),(R u68 Z592 68)⟩,⟨Z1680,Z5356,Z1680,Z1680⟩,⟨Z2581,Z5833,Z2581,Z2581⟩,⟨Z3493,Z6932,Z3493,Z3493⟩⟩,⟨⟨(R Z911 u86 86),(R Z4724 u124 124),(R (R Z7851 u64 64) u110 110),(R Z911 u86 86)⟩,⟨(R u117 Z1907 117),Z5494,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),Z6145,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,(R Z7109 u31 31),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4150 u22 22) u86 86) u106 106),(R Z7334 u31 31),(R u68 Z172 68)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5154 u22 22) u86 86) u106 106) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2162,Z5694,Z2162,Z2162⟩,⟨(R u121 Z2943 121),Z6515,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4344,(R Z7511 u64 64),(R u65 Z418 65)⟩,⟨(R Z1441 u96 96),(R (R Z5264 u87 87) u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u47 Z2406 47),(R Z5773 u106 106),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3242,(R Z6820 u31 31),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z684 78),(R Z4576 u106 106),(R Z7722 u64 64),(R u78 Z684 78)⟩,⟨Z1744,(R Z5378 u106 106),Z1744,Z1744⟩,⟨Z2639,(R Z5860 u124 124),Z2639,Z2639⟩,⟨Z3564,(R Z6970 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z967,(R (R (R Z5071 u22 22) u86 86) u87 87),Z967,Z967⟩,⟨Z1954,(R Z5535 u103 103),Z1954,Z1954⟩,⟨(R u53 Z2756 53),Z6226,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3782,Z7146,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3792,(R (R Z7169 u64 64) u110 110),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5077 u22 22) u86 86) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1969,(R Z5541 u103 103),Z1969,Z1969⟩,⟨(R u117 Z2781 117),Z6254,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4161 u22 22) u86 86),(R Z7349 u110 110),(R u1 Z180 1)⟩,⟨(R u121 Z1277 121),(R (R Z5159 u22 22) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z5702 u124 124),Z2198,Z2198⟩,⟨(R u57 Z2948 57),(R Z6529 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4364,Z7526,(R u65 Z428 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5269 u87 87) u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z5778 u106 106),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨(R Z3260 u111 111),(R Z6830 u31 31),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4584 u106 106),(R Z7732 u64 64),(R u78 Z695 78)⟩,⟨(R Z1763 u106 106),Z5389,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,Z5868,Z2663,Z2663⟩,⟨Z3574,(R Z6978 u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,Z7194,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R (R Z5094 u22 22) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2044,Z5566,Z2044,Z2044⟩,⟨(R u117 Z2833 117),Z6330,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4190 u87 87),Z7428,(R (R Z253 u14 14) u22 22)⟩,⟨Z1332,(R (R Z5176 u22 22) u86 86),Z1332,Z1332⟩,⟨Z2243,(R Z5719 u103 103),Z2243,Z2243⟩,⟨(R u57 Z3003 57),Z6606,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z529,Z4482,(R Z7642 u64 64),Z529⟩,⟨Z1499,(R Z5290 u87 87),Z1499,Z1499⟩,⟨(R u47 Z2459 47),Z5798,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3339,Z6885,Z3339,Z3339⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4640 u124 124),(R Z7768 u64 64),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u4 Z1825 4),Z5425,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2693,Z6034,Z2693,Z2693⟩,⟨Z3618,(R (R Z7008 u31 31) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7247 u64 64),Z88⟩,⟨(R Z1151 u31 31),(R (R Z5111 u22 22) u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2080 u103 103),(R Z5661 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2904,Z6402,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4244 u87 87) u124 124),Z7448,(R u4 Z340 4)⟩,⟨Z1372,(R Z5193 u87 87),Z1372,Z1372⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5743 u103 103),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3073 u64 64),Z6682,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4526 u103 103),(R Z7678 u110 110),(R u4 Z564 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5323,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R Z2506 u110 110),Z5819,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3413,Z6915,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),Z4690,(R Z7823 u110 110),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),Z5473,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),(R Z6100 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3684,Z7053,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4127 u22 22) u86 86),(R (R Z7289 u64 64) u110 110),(R u68 Z161 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R Z5141 u22 22) u86 86) u103 103),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2140,Z5681,Z2140,Z2140⟩,⟨(R u121 Z2930 121),Z6474,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4298,(R Z7473 u64 64),(R u68 Z378 68)⟩,⟨Z1394,(R (R Z5248 u87 87) u106 106),Z1394,Z1394⟩,⟨Z2354,(R Z5761 u106 106),Z2354,Z2354⟩,⟨(R Z3181 u64 64),Z6752,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4556 u106 106),(R (R Z7704 u31 31) u64 64),(R u78 Z632 78)⟩,⟨(R u65 Z1700 65),(R Z5365 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z5838,Z2602,Z2602⟩,⟨Z3506,Z6938,Z3506,Z3506⟩⟩,⟨⟨Z917,(R (R (R Z5059 u22 22) u86 86) u87 87),Z917,Z917⟩,⟨Z1925,(R Z5506 u124 124),Z1925,Z1925⟩,⟨(R u117 Z2744 117),(R Z6166 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3743,(R Z7124 u110 110),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,Z7177,(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z5081 u22 22) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1974 u110 110),(R (R Z5548 u106 106) u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2787 117),Z6270,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4166 u22 22) u86 86),(R Z7387 u64 64),(R u65 Z206 65)⟩,⟨Z1299,(R (R Z5163 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2223,Z5707,Z2223,Z2223⟩,⟨(R u57 Z2952 57),Z6542,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z440,(R Z4380 u103 103),(R Z7569 u31 31),Z440⟩,⟨(R Z1470 u31 31),(R (R (R Z5274 u87 87) u106 106) u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u47 Z2415 47),(R Z5782 u106 106),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3293,Z6837,Z3293,Z3293⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4596,Z7743,(R (R u78 Z702 78) u110 110)⟩,⟨Z1787,Z5393,Z1787,Z1787⟩,⟨Z2668,Z5966,Z2668,Z2668⟩,⟨Z3585,Z6984,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7200,(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),(R (R Z5098 u22 22) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2055,Z5571,Z2055,Z2055⟩,⟨Z2865,Z6350,Z2865,Z2865⟩⟩,⟨⟨(R Z277 u86 86),(R Z4206 u87 87),(R Z7433 u64 64),(R Z277 u86 86)⟩,⟨Z1336,(R (R (R Z5180 u22 22) u86 86) u124 124),Z1336,Z1336⟩,⟨Z2254,(R Z5723 u103 103),Z2254,Z2254⟩,⟨(R u57 Z3013 57),(R Z6626 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z543,Z4496,(R Z7655 u31 31),Z543⟩,⟨Z1507,(R Z5299 u87 87),Z1507,Z1507⟩,⟨Z2467,(R Z5804 u124 124),Z2467,Z2467⟩,⟨Z3353,(R Z6900 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z797 78),Z4650,(R Z7780 u31 31),(R u78 Z797 78)⟩,⟨(R u4 Z1833 4),Z5446,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,Z6050,Z2704,Z2704⟩,⟨Z3633,Z7020,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,(R Z7256 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,(R (R (R Z5127 u22 22) u86 86) u103 103),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5665 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,Z6422,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z347 4),Z4254,(R Z7453 u31 31),(R u4 Z347 4)⟩,⟨Z1378,(R Z5201 u87 87),Z1378,Z1378⟩,⟨(R u47 Z2299 47),(R (R Z5747 u103 103) u124 124),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3078 u64 64),(R Z6709 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4538 u103 103),(R (R Z7684 u64 64) u110 110),(R u68 Z580 68)⟩,⟨(R u32 Z1623 32),(R Z5329 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5826,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,Z6921,Z3420,Z3420⟩⟩,⟨⟨(R Z885 u22 22),(R Z4700 u124 124),(R Z7832 u64 64),(R Z885 u22 22)⟩,⟨(R u53 Z1874 53),Z5482,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),Z6114,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3708,Z7071,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4133 u22 22) u86 86),(R Z7298 u31 31),(R u68 Z165 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z5146 u22 22) u86 86) u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,Z5685,Z2151,Z2151⟩,⟨(R u121 Z2934 121),(R Z6492 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4312,(R Z7478 u64 64),(R u1 Z389 1)⟩,⟨Z1404,(R Z5256 u87 87),Z1404,Z1404⟩,⟨Z2362,(R (R Z5765 u106 106) u124 124),Z2362,Z2362⟩,⟨(R Z3205 u110 110),Z6781,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z644,(R Z4564 u106 106),Z7710,Z644⟩,⟨Z1717,(R Z5371 u103 103),Z1717,Z1717⟩,⟨Z2609,(R Z5851 u124 124),Z2609,Z2609⟩,⟨Z3540,(R Z6942 u110 110),Z3540,Z3540⟩⟩,⟨⟨Z941,(R (R (R Z5064 u22 22) u86 86) u87 87),Z941,Z941⟩,⟨Z1939,Z5524,Z1939,Z1939⟩,⟨(R u117 Z2749 117),Z6190,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3756,Z7131,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z7182,(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5085 u22 22) u86 86) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z5552,Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z6294,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4176 u22 22) u86 86),Z7411,(R u65 Z213 65)⟩,⟨Z1310,(R (R Z5167 u22 22) u86 86),Z1310,Z1310⟩,⟨Z2235,(R (R Z5711 u103 103) u106 106),Z2235,Z2235⟩,⟨(R u57 Z2956 57),Z6562,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z464,Z4414,Z7583,Z464⟩,⟨Z1475,(R (R Z5282 u87 87) u124 124),Z1475,Z1475⟩,⟨(R u47 (R u15 Z2419 15) 47),(R (R Z5786 u106 106) u124 124),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6847 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z707 15),Z4604,Z7749,(R u15 Z707 15)⟩,⟨Z1799,Z5399,Z1799,Z1799⟩,⟨Z2678,Z5990,Z2678,Z2678⟩,⟨Z3594,Z6990,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3864,(R Z7229 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5103 u22 22) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2070,Z5583,Z2070,Z2070⟩,⟨(R Z2883 u64 64),Z6370,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z304,(R (R Z4216 u87 87) u106 106),Z7438,Z304⟩,⟨Z1340,(R (R (R Z5184 u22 22) u86 86) u124 124),Z1340,Z1340⟩,⟨Z2266,(R Z5728 u103 103),Z2266,Z2266⟩,⟨(R u121 Z3037 121),Z6646,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4508,Z7661,(R u4 Z548 4)⟩,⟨(R u78 Z1536 78),(R Z5308 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2497,(R Z5811 u124 124),Z2497,Z2497⟩,⟨Z3373,Z6906,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),Z4668,(R Z7807 u64 64),(R u1 Z817 1)⟩,⟨(R u4 Z1838 4),(R (R Z5461 u103 103) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,Z6070,Z2715,Z2715⟩,⟨Z3641,(R Z7026 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3903 u22 22) u86 86),(R Z7263 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1192,(R (R Z5131 u22 22) u86 86),Z1192,Z1192⟩,⟨(R u121 Z2121 121),(R (R Z5669 u106 106) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R Z6434 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4274 u106 106),(R Z7459 u31 31),(R u68 Z361 68)⟩,⟨Z1386,(R Z5214 u87 87),Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z5751 u103 103) u124 124),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6717,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4543 u103 103) u124 124),Z7691,(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5352 u103 103),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5830,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,(R Z6928 u110 110),Z3488,Z3488⟩⟩,⟨⟨Z894,Z4707,(R Z7842 u64 64),Z894⟩,⟨(R u53 Z1888 53),Z5487,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),Z6130,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3726,Z7080,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4144 u22 22) u86 86),(R Z7306 u64 64),(R u68 Z169 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5150 u22 22) u86 86) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2159,(R Z5690 u124 124),Z2159,Z2159⟩,⟨(R u121 Z2939 121),Z6510,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4326 u103 103),(R (R Z7485 u64 64) u110 110),(R u1 Z404 1)⟩,⟨Z1418,(R (R Z5261 u87 87) u103 103),Z1418,Z1418⟩,⟨(R u47 Z2403 47),(R Z5769 u106 106),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3209 u110 110),(R Z6792 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4573 u106 106),(R Z7717 u64 64),(R u78 Z680 78)⟩,⟨Z1734,(R Z5375 u106 106),Z1734,Z1734⟩,⟨Z2623,Z5856,Z2623,Z2623⟩,⟨Z3559,(R Z6958 u64 64),Z3559,Z3559⟩⟩,⟨⟨Z958,(R (R (R Z5068 u22 22) u86 86) u87 87),Z958,Z958⟩,⟨Z1949,Z5531,Z1949,Z1949⟩,⟨Z2753,Z6210,Z2753,Z2753⟩,⟨Z3776,(R Z7137 u31 31),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,Z7190,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z5090 u22 22) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z5562,Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z6310,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z225,(R (R Z4182 u22 22) u86 86),(R Z7422 u64 64),Z225⟩,⟨Z1326,(R (R Z5171 u22 22) u86 86),Z1326,Z1326⟩,⟨Z2239,(R (R Z5715 u103 103) u106 106),Z2239,Z2239⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6577 u31 31),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4474 u106 106),(R Z7596 u64 64),(R Z490 u106 106)⟩,⟨Z1495,(R Z5286 u87 87),Z1495,Z1495⟩,⟨Z2454,Z5792,Z2454,Z2454⟩,⟨Z3323,(R Z6873 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4622,(R Z7758 u64 64),(R u47 (R u15 Z714 15) 47)⟩,⟨(R Z1816 u103 103),(R Z5415 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2683,(R Z6014 u110 110),Z2683,Z2683⟩,⟨Z3614,(R Z7001 u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,Z7238,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1130,(R (R Z5107 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2076,(R Z5657 u103 103),Z2076,Z2076⟩,⟨Z2899,Z6382,Z2899,Z2899⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4230 u87 87),(R Z7443 u64 64),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1364 u31 31),(R (R Z5189 u22 22) u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2275,(R Z5737 u103 103),Z2275,Z2275⟩,⟨(R u121 Z3041 121),Z6666,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4516 u103 103) u106 106),(R Z7672 u64 64),(R u4 Z557 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5318,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5815 u124 124),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3380,Z6910,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z843 65),Z4678,(R Z7817 u64 64),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z5468 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z6082,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3649,Z7037,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4122 u22 22) u86 86) u87 87),(R Z7282 u64 64),(R u4 Z153 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z5137 u22 22) u86 86),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2128 121),Z5675,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),Z6454,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4282,Z7466,(R u68 Z371 68)⟩,⟨Z1390,(R Z5220 u87 87),Z1390,Z1390⟩,⟨Z2349,(R Z5756 u106 106),Z2349,Z2349⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6734,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z599,(R Z4550 u103 103),(R Z7699 u31 31),Z599⟩,⟨(R u65 Z1689 65),(R Z5360 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z5834,Z2582,Z2582⟩,⟨Z3495,Z6934,Z3495,Z3495⟩⟩,⟨⟨(R Z913 u86 86),Z4730,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1914 117),(R Z5496 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6146,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3737,(R Z7117 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4152 u22 22) u86 86) u106 106),Z7337,(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5155 u22 22) u86 86) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z5695 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2944 121),(R Z6517 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4346,Z7516,(R u65 Z421 65)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5265 u87 87) u103 103) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u47 Z2407 47),(R Z5774 u106 106),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3244,Z6821,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4578 u106 106) u124 124),(R Z7723 u110 110),(R u78 Z686 78)⟩,⟨Z1750,(R (R Z5379 u106 106) u124 124),Z1750,Z1750⟩,⟨Z2649,(R Z5861 u124 124),Z2649,Z2649⟩,⟨Z3566,Z6971,Z3566,Z3566⟩⟩,⟨⟨(R Z968 u87 87),(R (R (R Z5072 u22 22) u86 86) u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1957,(R Z5536 u103 103),Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z6234,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3784,(R Z7151 u64 64),Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32300 ok32300)
