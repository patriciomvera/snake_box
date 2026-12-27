import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s31793 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490127) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 927843783054671900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 1022425976460066828) (lf 13893198019) (lf 13893198019)) (node (lf 136904835899593) (lf 14765162516) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1646745) (lf 3473785) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 1035930175722176556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192721) (lf 1022431475360464928) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 990895282852429856) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 138547525812268) (lf 1543675923) (lf 1543675923)) (node (lf 16711622825) (lf 9298185929530488422446) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 15235416144) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 114361021104176) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478020865789331144716) (lf 138547525812308) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 1117005965339295822) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 7305586271203111387150) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277077) (lf 15571075176) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 113255335444508) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 1022425976594284558) (lf 114912724033677) (lf 114912724033677)) (node (lf 909355) (lf 7674674279463350894614) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 138546787287084) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 1022425978204897318) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 7305658340891777351716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 1135002772669693998) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 8265069188806141919290) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048106303450790821912) (lf 990869992742436876) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1121531563521933496) (lf 7231979464182001549372) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966513807) (lf 1080987063388209159) (lf 14966513807) (lf 14966513807)) (node (lf 56630687948871) (lf 1008923970718318676) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 96766553096206) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244321))) (node (node (node (lf 122887) (lf 3506533) (lf 122887) (lf 122887)) (node (lf 26941055131685) (lf 1026938369496236060) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920481182758551622) (lf 15234924564) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056395) (lf 14765178902) (lf 2056395) (lf 2056395))) (node (node (lf 9961593105863934074886) (lf 123154362794012) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12685090981) (lf 7600896323561772761134) (lf 12685090981) (lf 12685090981)) (node (lf 14430134419) (lf 16845766704) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 6936804525309719674918) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 1135009369000722437) (lf 2214797333) (lf 2214797333)) (node (lf 12819325103) (lf 8855401027962940342330) (lf 12819325103) (lf 12819325103)) (node (lf 23220338762) (lf 999887087601975308) (lf 23220338762) (lf 23220338762)) (node (lf 1139548161054572732) (lf 990900782423916606) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319065) (lf 1135033558256893959) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 1117024657037197396) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 14899331086) (lf 135805324288167) (lf 135805324288167)) (lf 3260721))) (node (node (node (lf 598033) (lf 3408241) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 1117024657037197340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 1022420479841370138) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980517101) (lf 990896381961420826) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 113258623778860) (lf 5435957261) (lf 5435957261)) (node (lf 4228325415) (lf 9298086850338686091310) (lf 4228325415) (lf 4228325415)) (node (lf 122610110882003) (lf 124809335259198) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 122060555993126) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1135020364855738446) (lf 1269787) (lf 1269787)) (node (lf 104466222612640) (lf 9298276008120105762874) (lf 104466222612640) (lf 104466222612640)) (node (lf 123160269340878) (lf 990896381021896716) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761))) (node (node (lf 55528357404707) (lf 123151745122332) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564270277) (lf 9150621013826612281444) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 990883187419037716) (lf 66527500738601) (lf 66527500738601)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 1026922976333217820) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 122055186735116) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 84672461881366) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 112155823800364) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 1044959918857977888) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911023) (lf 999903581618815008) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 927837189810274350) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399003) (lf 9298276001523035996206) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 15235481688) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 14899609648) (lf 2039929) (lf 2039929))) (node (node (lf 14966595739) (lf 1026938369496236039) (lf 14966595739) (lf 14966595739)) (node (lf 97926681079912863791333380) (lf 8855401038958056620110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 7674566188674247294990) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 1035941170838618140) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 15234875406) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164704931299370) (lf 7010609507207108591638) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 80999653353768227677749252) (lf 2953019397) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 483379) (lf 1026943867054456876) (lf 483379) (lf 483379)) (node (lf 8265082710607389065360) (lf 1044959919260631078) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506789224625) (lf 999902482375606308) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981046451145187332) (lf 102263641767994) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723570860077) (lf 9150512904345811009594) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930391) (lf 6936642381429482881036) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121530463204868280) (lf 107764756545596) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 999887088542466190) (lf 1035953267547095140) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 118210990497987) (lf 1135024762163740756) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307766132901) (lf 990895281644470286) (lf 130307766132901) (lf 130307766132901)) (lf 3227943))) (node (node (node (lf 1171591) (lf 3457383) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 1135024762163740700) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300559) (lf 1022418280549646358) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 990879889286758426) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 136348368306204) (lf 11745222795) (lf 11745222795)) (node (lf 16443187365) (lf 8412553062806469427246) (lf 16443187365) (lf 16443187365)) (node (lf 12544182333624451366932) (lf 1022435875017654328) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007267) (lf 101166210285606) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 112159112200268) (lf 5972959257) (lf 5972959257)) (node (lf 12819341497) (lf 8486511182484352008250) (lf 12819341497) (lf 12819341497)) (node (lf 190221015138330) (lf 6936723446222775697420) (lf 190221015138330) (lf 190221015138330)) (node (lf 25636487230) (lf 990910678028714046) (lf 25636487230) (lf 25636487230))) (node (node (lf 1843361) (lf 1135039055815114759) (lf 1843361) (lf 1843361)) (node (lf 7047028807) (lf 9298167937122211463254) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394310) (lf 990874391325884436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473719))) (node (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 105015240155307) (lf 95663149137964) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 124809334964250) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 14765211674) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956877) (lf 5637505031) (lf 9731956877) (lf 9731956877)) (node (lf 4228276247) (lf 1035923578652622894) (lf 4228276247) (lf 4228276247)) (node (lf 135804653084887) (lf 16845881406) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131109) (lf 8560118009296671146032) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627467) (lf 125353251864660) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 1035940071327039564) (lf 1597507) (lf 1597507)) (node (lf 193520556769312) (lf 107761535320076) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293449) (lf 14899789894) (lf 3293449) (lf 3293449))) (node (node (lf 15369314469) (lf 138546786959388) (lf 15369314469) (lf 15369314469)) (node (lf 15638143177) (lf 9298240003512342544486) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205353373736) (lf 101165002326036) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1135009369000722460) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 15234859020) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052579047833768) (lf 90170020102166) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672337) (lf 1080977167783411756) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573321) (lf 1022418281489170468) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 7674737335355692335136) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 1008901983103090734) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455803985946) (lf 8265060181606887161914) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426882133) (lf 1859804) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988130136120) (lf 103366441533496) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 12819112079) (lf 1117010363385823237) (lf 12819112079) (lf 12819112079)) (node (lf 125907840344261) (lf 8855446074954330406990) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 90169483231246) (lf 1876195) (lf 1876195)) (lf 3162395))) (node (node (node (lf 106501) (lf 3408225) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 117653516222492) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 1022418280415428628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 990896381692985366) (lf 1941707) (lf 1941707))) (node (node (lf 112709673787531) (lf 102258473926661) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824099) (lf 1135030259721961516) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609772716176) (lf 1022418282294476848) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919390896) (lf 107763145932836) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14429659287) (lf 1026922976333217799) (lf 14429659287) (lf 14429659287)) (node (lf 16980091067) (lf 1026922976333430842) (lf 16980091067) (lf 16980091067)) (node (lf 136904298930377) (lf 82472767504396) (lf 136904298930377) (lf 136904298930377)) (node (lf 208915598835820) (lf 990910677894496316) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 999903581216882830) (lf 1080989263955099748) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 127007486173379) (lf 1135030259721961556) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003056068993060733092) (lf 999906878945787918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506477))) (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651596) (lf 1135030259721961500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606508239) (lf 124809334931478) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194605) (lf 990883187821690906) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842263877932630150) (lf 138546786828295) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520901284) (lf 9297996778346138517550) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 12544308436063486509076) (lf 1044959920468590648) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023651) (lf 7674701309857208188966) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 1135019264605519879) (lf 12416393367) (lf 12416393367)) (node (lf 12819308705) (lf 8486529196882861523002) (lf 12819308705) (lf 12819308705)) (node (lf 16913268957) (lf 999895883695128588) (lf 16913268957) (lf 16913268957)) (node (lf 3162371) (lf 14765506622) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1135043453861691399) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 9150621006130030886998) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 990876590349172756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309881))) (node (node (node (lf 1187973) (lf 3506547) (lf 1187973) (lf 1187973)) (node (lf 131403519221927) (lf 1116988373152940076) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412361) (lf 1022407286104293408) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 990883188224344096) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 126452763508780) (lf 10805715085) (lf 10805715085)) (node (lf 1396149972701069334) (lf 9150548926545760272430) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 135804250415255) (lf 124809469542470) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564565) (lf 999902483180912688) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537319477275) (lf 126452897726548) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624713411) (lf 8486466156383682871372) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 118756651761676) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162383) (lf 14899871824) (lf 3162383) (lf 3162383))) (node (node (lf 3154436131) (lf 963865983540641820) (lf 3154436131) (lf 3154436131)) (node (lf 630859) (lf 1022398488668962828) (lf 630859) (lf 630859)) (node (lf 136905372803303) (lf 990896381558767636) (lf 136905372803303) (lf 136905372803303)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1026932871938015260) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 1022405085873045518) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 91269531746326) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 132503030849705) (lf 123151745450028) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085556937) (lf 16845668388) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992432) (lf 122060555943968) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 1080959577141149742) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 9150503897146556252218) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769429) (lf 2056414) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238745) (lf 118759604551736) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14966546583) (lf 1135024762902249558) (lf 14966546583) (lf 14966546583)) (node (lf 1026932878448541828) (lf 9150621001731984375886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 91268994875406) (lf 1876069) (lf 1876069)) (lf 3440925))) (node (node (node (lf 1155205) (lf 3375461) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 131948912214044) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 1022435872601735188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 108861718052886) (lf 1958091) (lf 1958091))) (node (node (lf 112159850864772) (lf 113258757996572) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416606357) (lf 1080990361923141676) (lf 12416606357) (lf 12416606357)) (node (lf 5704933395) (lf 124809469362224) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 990888686185218086) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 1080966174076698682) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 1135009369000935482) (lf 4228341807) (lf 4228341807)) (node (lf 1117015867454570648) (lf 84671790792716) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1711436585663037500) (lf 14899707964) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1297089471455658008) (lf 1135032459483644004) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 8486430125394151096454) (lf 1135032458745249876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208364209916567371846) (lf 114358739402766) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3522863))) (node (node (node (lf 598023) (lf 3506539) (lf 598023) (lf 598023)) (node (lf 34637904994343) (lf 1135032458745249820) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491847) (lf 15234940950) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389501005) (lf 101165404979226) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 102258474057733) (lf 3288473615) (lf 3288473615)) (node (lf 1098981675520786580) (lf 927837186387722286) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1540279456911474758) (lf 1044959920737026108) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 2056403) (lf 107763280150566) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 1080977169327194190) (lf 14563877013) (lf 14563877013)) (node (lf 12685025441) (lf 9150620990736868098106) (lf 12685025441) (lf 12685025441)) (node (lf 123710025162959) (lf 7231970430594467725324) (lf 123710025162959) (lf 123710025162959)) (node (lf 3482023) (lf 999913479639531588) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 112155286667292) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 9298276023513268551766) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 990879888884105236) (lf 57731273498665) (lf 57731273498665)) (lf 3473723))) (node (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 96218744414351) (lf 102260219002924) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 1022420480244023328) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927727) (lf 999895885037305888) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 136348368306220) (lf 14027071633) (lf 14027071633)) (node (lf 1405189058262794264) (lf 8855446057362144362542) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804653068487) (lf 1022435876628267088) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040053) (lf 7969876242132420296752) (lf 2040053) (lf 2040053))) (node (node (lf 18143888187405) (lf 136347495596039) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 9150611993433217990732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 127552744914956) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326223) (lf 14899937368) (lf 3326223) (lf 3326223))) (node (node (lf 783718705347707014) (lf 1080959575597105180) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 614411) (lf 1022407284762116108) (lf 614411) (lf 614411)) (node (lf 136904835915945) (lf 999907978860085268) (lf 136904835915945) (lf 136904835915945)) (lf 3391821))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 102260219002908) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 14899380244) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1646761) (lf 3506553) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1080966172666970156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553310987325458780586000) (lf 1022435873407041568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194319) (lf 999902482107170848) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 837765197128482862) (lf 1812111379) (lf 1812111379)) (node (lf 16711622809) (lf 8855473078959908634670) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 124809335472216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 118759067680816) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805797015) (lf 1008923970718318597) (lf 10805797015) (lf 10805797015)) (node (lf 55531042054213) (lf 1135020364117213262) (lf 55531042054213) (lf 55531042054213)) (node (lf 8302034753247350751392) (lf 82472901722126) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326229))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 963883575726948380) (lf 12416524453) (lf 12416524453)) (node (lf 130306960662733) (lf 1022431474152505358) (lf 130306960662733) (lf 130306960662733)) (node (lf 811083) (lf 990893083158052886) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 8925708295) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 1008923970718318636) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353737) (lf 1022431475763118118) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 96768029491236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182728842672787832836) (lf 918836587625283642) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 8412643141396086767674) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297584074776) (lf 78074720927756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521802424) (lf 990896384243122236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14966841495) (lf 1117015860944044039) (lf 14966841495) (lf 14966841495)) (node (lf 98530627489893313900199942) (lf 1026938369496236116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 7305739393590442262542) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277089))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 33538124898317) (lf 1035945568885194780) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920481182758551566) (lf 16845537300) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056363) (lf 14899396630) (lf 2056363) (lf 2056363))) (node (node (lf 9961593105863866925062) (lf 125353386082332) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12685090965) (lf 837765193840148526) (lf 12685090965) (lf 12685090965)) (node (lf 48933972369477) (lf 1022421581366280248) (lf 48933972369477) (lf 48933972369477)) (node (lf 1666395640378834994) (lf 7674674288259443916838) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 1564859) (lf 9150548933142830039098) (lf 1564859) (lf 1564859)) (node (lf 23220338714) (lf 87970325725196) (lf 23220338714) (lf 23220338714)) (node (lf 1139548160517701820) (lf 108864402407486) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15100813465) (lf 1135033558995271782) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 1135039055815114836) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 127552879132686) (lf 128108608413863) (lf 128108608413863)) (lf 3309873))) (node (node (node (lf 598057) (lf 3441009) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169870) (lf 1135039055815114780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 1022425977399590938) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177933) (lf 104463939911706) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 113258757996588) (lf 3288604689) (lf 3288604689)) (node (lf 4228325399) (lf 963865983540953134) (lf 4228325399) (lf 4228325399)) (node (lf 119311441748167) (lf 138003474792510) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056518695862450) (lf 14765309990) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3959660571) (lf 117653516222471) (lf 3959660571) (lf 3959660571)) (node (lf 104466222547104) (lf 9150512914241415659596) (lf 104466222547104) (lf 104466222547104)) (node (lf 1843297) (lf 999903580276637708) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 990910678565584966) (lf 3211529) (lf 3211529))) (node (node (lf 10773096719422698307588) (lf 125351036813340) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012101) (lf 9298194966416557129828) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 91269397528596) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3424597) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 1035930175722176540) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 124809469067276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052579048063144) (lf 6789122477532624715798) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 26941189365801) (lf 1026932871938015276) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573325) (lf 15235022880) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 104464342564896) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422773267) (lf 95666437783598) (lf 3422773267) (lf 3422773267)) (node (lf 34638576050203) (lf 7600977394952135344186) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 16846094424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 127555160834096) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805764239) (lf 1026938371845161046) (lf 10805764239) (lf 10805764239)) (node (lf 97926681115941660810297348) (lf 9150548944137946316878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013430876934635680) (lf 990879888481452046) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 1080977167783411740) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 16845488142) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 990895282181341206) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 9060057116) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1532083) (lf 1035951066443415596) (lf 1532083) (lf 1532083)) (node (lf 8855378520966094717072) (lf 11140882470) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919587536) (lf 103365099356196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83572884127876) (lf 963872583899070522) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570860061) (lf 9298086856935755857978) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622509721) (lf 990873291277369356) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072827) (lf 990900782289698876) (lf 2072827) (lf 2072827))) (node (node (lf 999903581619568790) (lf 1035953267681312868) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 118211393167559) (lf 1035951066443415636) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 103363622961166) (lf 128108474179749) (lf 128108474179749)) (lf 3309863))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 1026943867054456860) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945543) (lf 1022425977131155478) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194661) (lf 87971265249306) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706443) (lf 136347495137287) (lf 13892706443) (lf 13892706443)) (node (lf 16443187349) (lf 8486340039101441851438) (lf 16443187349) (lf 16443187349)) (node (lf 12544308436063486623764) (lf 124809335210040) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007251) (lf 7010609516003201613862) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 1035940071326973957) (lf 5973155865) (lf 5973155865)) (node (lf 12819341489) (lf 8855446063959214129210) (lf 12819341489) (lf 12819341489)) (node (lf 139103322218701) (lf 7010510422517748121612) (lf 139103322218701) (lf 139103322218701)) (node (lf 3129406) (lf 118760007204926) (lf 3129406) (lf 3129406))) (node (node (lf 15100813465) (lf 1135039056553410672) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 8486529212276024311894) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394278) (lf 82473304375316) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178809))) (node (node (node (lf 1253511) (lf 3391859) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 1008901980485435436) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523156041) (lf 124809469181978) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 14899429402) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 123154362794028) (lf 10805715087) (lf 10805715087)) (node (lf 3422871575) (lf 1080959575597416494) (lf 3422871575) (lf 3422871575)) (node (lf 122610110881943) (lf 15235317828) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131093) (lf 101166881374256) (lf 8121131093) (lf 8121131093))) (node (node (lf 102264984453258) (lf 125351037140999) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 1080976068271833164) (lf 4765294659) (lf 4765294659)) (node (lf 193520556703776) (lf 108861046964236) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326217) (lf 127556637229126) (lf 3326217) (lf 3326217))) (node (node (lf 1026913085091496068) (lf 837765192095219740) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 9298276032309361573990) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 990895282047123476) (lf 132506789404901) (lf 132506789404901)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 927853678659469340) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531337228) (lf 16845471756) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150666052578913616040) (lf 6936723451720333836310) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 1117005965339246636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178595529) (lf 1022431475628900388) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 990900780410650656) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 1026916381478387758) (lf 14161191059) (lf 14161191059)) (node (lf 11584825526706189451290) (lf 8412634134196832010298) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332287348809) (lf 2056412) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496542763149099064) (lf 7674701319752812838968) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14966595727) (lf 1117010363385823239) (lf 14966595727) (lf 14966595727)) (node (lf 918844288368394372) (lf 8486529207877977800782) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 7305658328797149446158) (lf 1892579) (lf 1892579)) (lf 3195163))) (node (node (node (lf 172037) (lf 3473761) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 123151745450012) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 1022420479438716948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 104463671476246) (lf 1941675) (lf 1941675))) (node (node (lf 79174300680324) (lf 102263507337244) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 1080989262411497516) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1022431476434206768) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 14765293604) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14429642899) (lf 1026922978682372154) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 1035930175722389562) (lf 16980091067) (lf 16980091067)) (node (lf 136904298930329) (lf 5903651734897633214476) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436585663037500) (lf 118759872987196) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1318945) (lf 1117018060839911524) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 1035953265466703956) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 107761669537806) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408175))) (node (node (node (lf 139271) (lf 3359083) (lf 139271) (lf 139271)) (node (lf 90673421238057828838834188) (lf 1035953265466703900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609573945487) (lf 138003474464790) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501029) (lf 91269800181786) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 138547525812252) (lf 1187857) (lf 1187857)) (node (lf 1098981675520901268) (lf 918829987132964910) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1761367) (lf 15235219512) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 7969849215037097885734) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 113258623828046) (lf 14563877015) (lf 14563877015)) (node (lf 12819243169) (lf 9150611983537613340730) (lf 12819243169) (lf 12819243169)) (node (lf 138553499295948) (lf 96766418878476) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195139) (lf 14899724350) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 1135043454599921784) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 9298194958719975735382) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 84672327663636) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3539315) (lf 1253509) (lf 1253509)) (node (lf 105015240155279) (lf 1135002771930857516) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 1022408385615937568) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584210991) (lf 91270202834976) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 126452897726508) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 9298122879135705120814) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 1044959921408114758) (lf 122609976631495) (lf 122609976631495)) (node (lf 13724936103172250566740) (lf 103365904662576) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 15944730714125) (lf 131950321729620) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 9150548943038434689100) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 122060555780108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211535) (lf 127557308317776) (lf 3211535) (lf 3211535))) (node (node (lf 6912598055) (lf 1008901980485435420) (lf 6912598055) (lf 6912598055)) (node (lf 5167996939) (lf 1022399588180606988) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 999903580813508628) (lf 132506789404873) (lf 132506789404873)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 1080976068271767580) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 1022408384407977998) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 6789194535126662774806) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 125351037141036) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579145) (lf 1022413883576811558) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 14765260832) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 1116988374025961518) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 9298077849736501100602) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865737) (lf 15571116136) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641107641) (lf 122060556140600) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12819062927) (lf 1026943867054456837) (lf 12819062927) (lf 12819062927)) (node (lf 1026932878649892996) (lf 9150666037728258162766) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 64328477483077) (lf 7674638246268285353998) (lf 64328477483077) (lf 64328477483077)) (lf 3490077))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 136347495596060) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 124809334915092) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 114359276273686) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 8926167068) (lf 1171471) (lf 1171471)) (node (lf 12685041829) (lf 1135039055815114796) (lf 12685041829) (lf 12685041829)) (node (lf 712787) (lf 1044959919931719728) (lf 712787) (lf 712787)) (node (lf 958515) (lf 999895885439959078) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 1080966174210916410) (lf 2214797335) (lf 2214797335)) (node (lf 516155) (lf 8265105217603160948794) (lf 516155) (lf 516155)) (node (lf 1117012018962432152) (lf 6493974566855176880140) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104127525053) (lf 127555966140476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1297089471455658000) (lf 1080990363466727526) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8486466154191170060422) (lf 1080990361923141716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208364209916567371814) (lf 999917874062229518) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3178801))) (node (node (node (lf 139269) (lf 3539307) (lf 139269) (lf 139269)) (node (lf 26941189316623) (lf 1080990361923141660) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 16845553686) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 990895282449776666) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 102263507337260) (lf 5435957263) (lf 5435957263)) (node (lf 4228325427) (lf 7896134300734210031662) (lf 4228325427) (lf 4228325427)) (node (lf 1540279456911474710) (lf 15235252284) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 2056371) (lf 108862791794726) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 1117005966346223694) (lf 12416458905) (lf 12416458905)) (node (lf 12416589985) (lf 9298194943326812946490) (lf 12416589985) (lf 12416589985)) (node (lf 15101321431) (lf 990895281510252556) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 14765555780) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 113254932512796) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 8855464099248444571744) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 87970862596116) (lf 66528037642343) (lf 66528037642343)) (lf 3506491))) (node (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 131403384938639) (lf 963872580610506796) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 1022421579755667488) (lf 62128917192781) (lf 62128917192781)) (node (lf 909391) (lf 96767761055776) (lf 909391) (lf 909391))) (node (node (lf 14027202705) (lf 136348502523948) (lf 14027202705) (lf 14027202705)) (node (lf 1515689) (lf 9150593962542034059310) (lf 1515689) (lf 1515689)) (node (lf 122609976533143) (lf 124809335406672) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 107763951239216) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477269) (lf 138546787287045) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 9298239989218691383372) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 990873291411587086) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 127558248792168) (lf 3178773) (lf 3178773))) (node (node (lf 8486285992611741450374) (lf 1116988373152940060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 1022408384273760268) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 999913476418306068) (lf 136905372803301) (lf 136905372803301)) (lf 3457357))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 963872580610506780) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1022435872064864268) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 127553281785876) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 1116994970222805036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901283135817486237712) (lf 124809335013408) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194287) (lf 103364830920736) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 837765197262700590) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 124809469689944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 122060556075056) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797007) (lf 1008923970718318599) (lf 10805797007) (lf 10805797007)) (node (lf 55531042086981) (lf 8412679181188222074958) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764448) (lf 84671925010446) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162391))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 1008919572671741980) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 1022435872199081998) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 8560117995003019984918) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 136348368306183) (lf 1155085) (lf 1155085)) (node (lf 1080961229026295952) (lf 1117010363385823276) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353681) (lf 1022435873809694758) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 7231970443788607258660) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83418980732527781374738436) (lf 927843786880041018) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 8486430117691059191866) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297449857048) (lf 5682263784414951669772) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9187586568371679461560) (lf 104466221613116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966841487) (lf 1135030259721961477) (lf 14966841487) (lf 14966841487)) (node (lf 98531217785703672605851654) (lf 1080981565829988436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 7674674275065304383502) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 1080981565829988380) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300615) (lf 1022401787874983958) (lf 114912858300615) (lf 114912858300615)) (node (lf 1663147) (lf 127553416003606) (lf 1663147) (lf 1663147))) (node (node (lf 11745239183) (lf 126450682527749) (lf 11745239183) (lf 11745239183)) (node (lf 16443220153) (lf 7896044228741662457902) (lf 16443220153) (lf 16443220153)) (node (lf 48933972254741) (lf 1022425979412856888) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 990893084231794726) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 1135009369739460666) (lf 5972893717) (lf 5972893717)) (node (lf 1564847) (lf 9298122885732774887482) (lf 1564847) (lf 1564847)) (node (lf 23220273178) (lf 7231862344203410636812) (lf 23220273178) (lf 23220273178)) (node (lf 9335178535360133824700) (lf 990906279982137406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319057) (lf 1135039055815114757) (lf 1319057) (lf 1319057)) (node (lf 5436416071) (lf 1135043453861691476) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 5903633724897170210836) (lf 131407143297191) (lf 131407143297191)) (lf 3408183))) (node (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 1135043453861691420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125265038) (lf 1022431474957811738) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 114359544709146) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436088337) (lf 5637505029) (lf 5436088337) (lf 5436088337)) (node (lf 3825524759) (lf 1008901980485746734) (lf 3825524759) (lf 3825524759)) (node (lf 119311441748119) (lf 12751495230) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 14899527718) (lf 2007157) (lf 2007157))) (node (node (lf 10404224881745549475850) (lf 123151745449991) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 104465954111648) (lf 963882476215369804) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332287299617) (lf 104463000387596) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 999917877820325958) (lf 3227913) (lf 3227913))) (node (node (lf 10773348921001831055364) (lf 131948911886364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564335817) (lf 9298240002412830916708) (lf 14564335817) (lf 14564335817)) (node (lf 108807751456828358694338600) (lf 96766955749396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3473749) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 1080966172666970140) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 1044959917515800588) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8855486620552901755048) (lf 990879889018322966) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5033271307) (lf 3416479) (lf 5033271307) (lf 5033271307)) (node (lf 26941189365777) (lf 1117004865827602476) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595533) (lf 1022408385884373028) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 990899680899006496) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 95666572001326) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455804051498) (lf 918836584202731578) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777753) (lf 14899970147) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 7010609525898806263864) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12819112087) (lf 1035945571099918422) (lf 12819112087) (lf 12819112087)) (node (lf 112713432342723) (lf 9298122896727891165262) (lf 112713432342723) (lf 112713432342723)) (node (lf 827491) (lf 87970459942926) (lf 827491) (lf 827491)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1117005965339246620) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 1022401787740766228) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 103364159832086) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 95666437472284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 1080987063388209196) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966672) (lf 15235072038) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919587504) (lf 990896382632509476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 1008908580172857402) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 963872580610719802) (lf 68723570745373) (lf 68723570745373)) (node (lf 136903762043081) (lf 81373255860236) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056379) (lf 108864268189756) (lf 2056379) (lf 2056379))) (node (node (lf 999903581619568782) (lf 1080989263820882020) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 127008023060679) (lf 1080987063388209236) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 990896381156114446) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375405))) (node (node (node (lf 1368199) (lf 3228009) (lf 1368199) (lf 1368199)) (node (lf 59927477723149) (lf 1080987063388209180) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405666967751) (lf 1022431474689376278) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389533805) (lf 90170288537626) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198697611) (lf 136348502523932) (lf 113811198697611) (lf 113811198697611)) (node (lf 12684927125) (lf 8855274920576303972398) (lf 12684927125) (lf 12684927125)) (node (lf 102762974708232082422267924) (lf 138003474743352) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007219) (lf 990895283255083046) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 1117004866700378188) (lf 10268893333) (lf 10268893333)) (node (lf 12819341473) (lf 9150593969139103825978) (lf 12819341473) (lf 12819341473)) (node (lf 138553499295948) (lf 990883186882166796) (lf 138553499295948) (lf 138553499295948)) (node (lf 25636487230) (lf 122060556189758) (lf 25636487230) (lf 25636487230))) (node (node (lf 15100813457) (lf 1135043453861691397) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 9150611998930776129622) (lf 5973286981) (lf 5973286981)) (node (lf 8781695141208057757862) (lf 5903651739295679725588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227961))) (node (node (node (lf 1384583) (lf 3424627) (lf 1384583) (lf 1384583)) (node (lf 105015240155303) (lf 1026916379263352876) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 1044959918455324698) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 127553684439066) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 125353251864620) (lf 11879456911) (lf 11879456911)) (node (lf 4228177943) (lf 1116988373153251374) (lf 4228177943) (lf 4228177943)) (node (lf 135804250415303) (lf 1022431477910601798) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566565) (lf 7231970450385677025328) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236565) (lf 125353386082388) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1117004865827668044) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212121) (lf 114358605185036) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 999917878491414608) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 918829986595848220) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 9298276037806919712880) (lf 5302231115) (lf 5302231115)) (node (lf 136904835916005) (lf 999902481301864468) (lf 136904835916005) (lf 136904835916005)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 112155823800348) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301387) (lf 1022398488803180558) (lf 121510062301387) (lf 121510062301387)) (node (lf 909421) (lf 7674593214670058078230) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 1135020364117164076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353743) (lf 1044959919126413348) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 114359947362336) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 1035923578652311557) (lf 10403111059) (lf 10403111059)) (node (lf 11584834533905444192282) (lf 8486421110491804434490) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769431) (lf 127558584352872) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 104465953177656) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966841505) (lf 1117010364392734806) (lf 14966841505) (lf 14966841505)) (node (lf 8412634141899923931268) (lf 9150611994532729618510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 990883187016384526) (lf 1859779) (lf 1859779)) (lf 3277083))) (node (node (node (lf 303109) (lf 3490145) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 125351037141020) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 1022425976996937748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 107762206408726) (lf 1958115) (lf 1958115))) (node (node (lf 918813498284261508) (lf 102263641554972) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12685090995) (lf 1117018059967332396) (lf 12685090995) (lf 12685090995)) (node (lf 5839167571) (lf 124809335144496) (lf 5839167571) (lf 5839167571)) (node (lf 1085497268139327664) (lf 14899511332) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963853893275631750) (lf 1035930177802911802) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2072765) (lf 1080966172667183162) (lf 2072765) (lf 2072765)) (node (lf 1117015867454570696) (lf 6936669403027247153164) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 208915598835772) (lf 122060556173372) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1297054836503805968) (lf 1117018059967332359) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 127008023109831) (lf 1080989262411497556) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 990900779202691086) (lf 1892455) (lf 1892455)) (lf 3440943))) (node (node (node (lf 204807) (lf 3391851) (lf 204807) (lf 204807)) (node (lf 1433647) (lf 1080989262411497500) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 124809469149206) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693645) (lf 96767358402586) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 95666437472300) (lf 1140973581) (lf 1140973581)) (node (lf 1098979476094877844) (lf 7896125293534955274286) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 48934106587159) (lf 1022435875286089788) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023603) (lf 990896382766727206) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 963883579015348302) (lf 10805780629) (lf 10805780629)) (node (lf 12685090993) (lf 9298185936127558189114) (lf 12685090993) (lf 12685090993)) (node (lf 16913244364) (lf 990893082486964236) (lf 16913244364) (lf 16913244364)) (node (lf 3260675) (lf 127556100358206) (lf 3260675) (lf 3260675))) (node (node (lf 3422855203) (lf 95660598984732) (lf 3422855203) (lf 3422855203)) (node (lf 7047159881) (lf 9150666042126304673878) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 6789122476433113088020) (lf 62129454243941) (lf 62129454243941)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3195253) (lf 1384581) (lf 1384581)) (node (lf 131404458762415) (lf 918836583665713196) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 1022413883174158368) (lf 62128917192783) (lf 62128917192783)) (node (lf 909415) (lf 7674638256163890004000) (lf 909415) (lf 909415))) (node (node (lf 14026940557) (lf 131950321729580) (lf 14026940557) (lf 14026940557)) (node (lf 8120639529) (lf 8412724199592309817390) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 15235334214) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 990896383437815856) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025429) (lf 131950455947348) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624729795) (lf 9298122895628379537484) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 14765096972) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244303) (lf 122060556402776) (lf 3244303) (lf 3244303))) (node (node (lf 88859811084653856798556166) (lf 1026916379263352860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 647243) (lf 1022401787203895308) (lf 647243) (lf 647243)) (node (lf 132506789404841) (lf 104463537258516) (lf 132506789404841) (lf 132506789404841)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 1117004865827602460) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 1022413881966198798) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 96767089967126) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 131948912214060) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353741) (lf 1022418281623388198) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 14899478560) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 1116988374160179246) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 927843783457488954) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426865689) (lf 5903597691702104670220) (lf 66526426865689) (lf 66526426865689)) (node (lf 136904835801273) (lf 14765457464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966546575) (lf 1035951068658057312) (lf 14966546575) (lf 14966546575)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 64328477483045) (lf 990888684574605326) (lf 64328477483045) (lf 64328477483045)) (lf 3178785))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 138546787287068) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 124809469132820) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 118757322850326) (lf 1859787) (lf 1859787))) (node (node (lf 9961448974183116652550) (lf 9060384796) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12685041813) (lf 1135043453861691436) (lf 12685041813) (lf 12685041813)) (node (lf 680003) (lf 11811971120) (lf 680003) (lf 680003)) (node (lf 811091) (lf 8560081975002093977638) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 1116994971095728186) (lf 3825410071) (lf 3825410071)) (node (lf 4228341807) (lf 8412679170193105797178) (lf 4228341807) (lf 4228341807)) (node (lf 9150593986187843141784) (lf 6936696424625011425292) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703836) (lf 990899682912272446) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297089471455625232) (lf 1135033558256893957) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466157489772093574) (lf 1117019159478976596) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208364209366475784230) (lf 118756785979406) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3211569))) (node (node (node (lf 204817) (lf 3285391) (lf 204817) (lf 204817)) (node (lf 34637904994319) (lf 1117019159478976540) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297862) (lf 1022405086678351898) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 999902481704517658) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 102263641554988) (lf 2214731789) (lf 2214731789)) (node (lf 3825623079) (lf 8265069182209072152622) (lf 3825623079) (lf 3825623079)) (node (lf 1540279456911376406) (lf 16845865020) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 1859795) (lf 114360350015526) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 1135020364721520718) (lf 14563942553) (lf 14563942553)) (node (lf 855787295642878112) (lf 9150666026733141884986) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101321423) (lf 999902480764993548) (lf 15101321423) (lf 15101321423)) (node (lf 3547567) (lf 14899773508) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 5637505052) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 9298240000213807661152) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 90169885884436) (lf 66528037642341) (lf 66528037642341)) (lf 3522875))) (node (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 1008908577555300396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 1022424878290599968) (lf 62127843418129) (lf 62127843418129)) (node (lf 909359) (lf 990893083829141536) (lf 909359) (lf 909359))) (node (node (lf 7674638256168252850316) (lf 138546786959365) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515673) (lf 9298167915131978907694) (lf 1515673) (lf 1515673)) (node (lf 135804653068439) (lf 124809469624400) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072821) (lf 108863462883376) (lf 2072821) (lf 2072821))) (node (node (lf 33537319477261) (lf 138547391594580) (lf 33537319477261) (lf 33537319477261)) (node (lf 55530505150531) (lf 9298276018015710412876) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890896033) (lf 999880490666328078) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195157) (lf 1818844) (lf 3195157) (lf 3195157))) (node (node (lf 1035920284480454790) (lf 1135002771930857500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 1022418279878557708) (lf 13758980291) (lf 13758980291)) (node (lf 132506789388489) (lf 114359142055956) (lf 132506789388489) (lf 132506789388489)) (lf 3490125))))) (node (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 3288670247) (lf 1008908577555300380) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 124809334849548) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803241) (lf 990876590483390486) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1135009369000722476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298454544) (lf 124809469231136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 990896382364074016) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 918829990421299246) (lf 5570207763) (lf 5570207763)) (node (lf 34638710399019) (lf 9298239972726016966702) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076770979996205891734) (lf 1044959922616074328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136356019618006) (lf 14765391920) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 12819112091) (lf 1008923973335646294) (lf 12819112091) (lf 12819112091)) (node (lf 97926090784102505085681668) (lf 8486466157483194499150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714698912) (lf 6493974567954688507918) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211543))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 1026933971449659420) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 124809334865934) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 101165136543766) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 138547525812229) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1135024762163740716) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 124809469280294) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057660081) (lf 990895283120865316) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981044251920580612) (lf 102263507550266) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064438813) (lf 8855364999165921312826) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622509769) (lf 5903624713299868942348) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531562716496056) (lf 8560172059089269456956) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 855771900466610318) (lf 1035953265466703877) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 98531217821732469624815622) (lf 1117010363385823316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132933) (lf 101164599672846) (lf 130307766132933) (lf 130307766132933)) (lf 3227941))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1117010363385823260) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945547) (lf 1022405086409916438) (lf 122609573945547) (lf 122609573945547)) (node (lf 9224444023323630321834) (lf 6936696432321592819738) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13892722831) (lf 126452897726492) (lf 13892722831) (lf 13892722831)) (node (lf 12416491669) (lf 8264979110216524578862) (lf 12416491669) (lf 12416491669)) (node (lf 12544308436063486623812) (lf 1022431476971077688) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056437) (lf 8560118003799113007142) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 927853682484691020) (lf 3825475609) (lf 3825475609)) (node (lf 12819325103) (lf 8412724206189379584058) (lf 12819325103) (lf 12819325103)) (node (lf 190221015138330) (lf 90169349013516) (lf 190221015138330) (lf 190221015138330)) (node (lf 3129454) (lf 114361960628286) (lf 3129454) (lf 3129454))) (node (node (lf 15100813457) (lf 1135039056419192944) (lf 15100813457) (lf 15100813457)) (node (lf 5973286983) (lf 8855446079352376918102) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 6789077440436839301140) (lf 135805189808295) (lf 135805189808295)) (lf 3424567))) (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 837765192095219756) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092016033906830) (lf 1022435873004388378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 122060555894810) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 8926167084) (lf 5436219409) (lf 5436219409)) (node (lf 4228276263) (lf 1026916379263664174) (lf 4228276263) (lf 4228276263)) (node (lf 122610110881991) (lf 15235268670) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389599349) (lf 127554489745446) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627475) (lf 123154362794068) (lf 12550627475) (lf 12550627475)) (node (lf 103366442483872) (lf 1026932871938080844) (lf 103366442483872) (lf 103366442483872)) (node (lf 193520556769360) (lf 8560172032700990390284) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260681) (lf 14765572166) (lf 3260681) (lf 3260681))) (node (node (lf 15369281699) (lf 136347495268380) (lf 15369281699) (lf 15369281699)) (node (lf 15638077641) (lf 9298276031209849946212) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205487591464) (lf 990893083023835156) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 1116994970222805020) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 9396051980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150634525732254580904) (lf 87970996813846) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812062219) (lf 3441021) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688749) (lf 963883575726948396) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858316945) (lf 1022413883442593828) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856716849) (lf 107762877497376) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 963865986829303854) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051482) (lf 7896125300132025040954) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287348821) (lf 1802339) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988130267192) (lf 990895284463042616) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 14966595735) (lf 1080981567373705302) (lf 14966595735) (lf 14966595735)) (node (lf 125907840311491) (lf 8486511193479468286030) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 6125057700878335901710) (lf 843875) (lf 843875)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1135020364117164060) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1022405086275698708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 7674701301061115166742) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136398098436) (lf 95666571690012) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466515) (lf 1117015860944044076) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906933904) (lf 16845684774) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 104464611000356) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777027746147745798) (lf 1026922978548154426) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548475) (lf 1008908577555513402) (lf 1548475) (lf 1548475)) (node (lf 136903762043033) (lf 990874390789013516) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072701) (lf 114361826410556) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619536014) (lf 1080989262411497479) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 118211393151171) (lf 1117015860944044116) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 104463134605326) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 1117015860944044060) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912858267791) (lf 1022435872735952918) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 6789149501329412243482) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892968591) (lf 138546786828293) (lf 13892968591) (lf 13892968591)) (node (lf 846777896962130068) (lf 9150422825756193669166) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12544308434414017740820) (lf 124809469427768) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 103365233573926) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 1135019265209892940) (lf 10805780631) (lf 10805780631)) (node (lf 12819308721) (lf 9298167921729048674362) (lf 12819308721) (lf 12819308721)) (node (lf 15034196172) (lf 91268860657676) (lf 15034196172) (lf 15034196172)) (node (lf 25636487230) (lf 1044956072580546622) (lf 25636487230) (lf 25636487230))) (node (node (lf 1335331) (lf 1135043454465704056) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 8855473100950141190230) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 6936669407425293664276) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277113))) (node (node (node (lf 1646727) (lf 3473779) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 1080959575597105196) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 15234973722) (lf 62127843434573) (lf 62127843434573)) (node (lf 925807) (lf 6789149504627947126816) (lf 925807) (lf 925807))) (node (node (lf 14026940559) (lf 126450682658821) (lf 14026940559) (lf 14026940559)) (node (lf 1396149973103820838) (lf 1135002771931168814) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 119311441649815) (lf 1022435875957178438) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 990895283926171696) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236557) (lf 126450682986501) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 1135019264605585484) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 999917873928011788) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244301) (lf 14765654096) (lf 3244301) (lf 3244301))) (node (node (lf 3154452519) (lf 95663149137948) (lf 3154452519) (lf 3154452519)) (node (lf 5167996995) (lf 1022395190134030348) (lf 5167996995) (lf 5167996995)) (node (lf 128108608659657) (lf 103364025614356) (lf 128108608659657) (lf 128108608659657)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 1008918473160097820) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 1022399588314824718) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 990883187553255446) (lf 893027) (lf 893027))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 11879702697) (lf 117653516222508) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573265) (lf 15235055652) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 118757993938976) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 1080959577006932014) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 8855355991966666555450) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348761) (lf 1859806) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775325369) (lf 114361557975096) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12819062935) (lf 1135024762163740679) (lf 12819062935) (lf 12819062935)) (node (lf 1026930679425286276) (lf 8855473096552094679118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 999890386271125518) (lf 1859747) (lf 1859747)) (lf 3375389))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 126450682986524) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 1022431474555158548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 990900779739562006) (lf 2056431) (lf 2056431))) (node (node (lf 112159649513604) (lf 112159246352412) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416606373) (lf 1135032458745249836) (lf 12416606373) (lf 12416606373)) (node (lf 696403) (lf 138003474677808) (lf 696403) (lf 696403)) (node (lf 958563) (lf 6789194543922755797030) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 1035930177937129530) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1116994970223018042) (lf 1564735) (lf 1564735)) (node (lf 1008925627905540248) (lf 990876589812301836) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208915598770236) (lf 14765490236) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10625756950164750401552) (lf 1135032459349426276) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7896134315035445444742) (lf 1117018059967332436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 108861181181966) (lf 57731273252903) (lf 57731273252903)) (lf 3457327))) (node (node (node (lf 335879) (lf 3457387) (lf 335879) (lf 335879)) (node (lf 26941189349391) (lf 1117018059967332380) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439695047) (lf 1044959918186889238) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693613) (lf 990893083426488346) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 95666571690028) (lf 2214731791) (lf 2214731791)) (node (lf 1098981675118133396) (lf 9298077843139431333934) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 48934106488855) (lf 124809335242812) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 104464745218086) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 1080977169192976462) (lf 12416393365) (lf 12416393365)) (node (lf 12685090977) (lf 8855473085556978401338) (lf 12685090977) (lf 12685090977)) (node (lf 138553499295948) (lf 101164465455116) (lf 138553499295948) (lf 138553499295948)) (node (lf 3416479) (lf 999907982081310788) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 102258474057756) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 9298239994716249522262) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 6936696429023057936404) (lf 66527500755045) (lf 66527500755045)) (lf 3440955))) (node (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 927843783054671916) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434513) (lf 1022418281220735008) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 990888685782564896) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 131950455947308) (lf 11879587985) (lf 11879587985)) (node (lf 8120639513) (lf 8486511175887282241582) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 16845946950) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 104465416306736) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025421) (lf 136348368306260) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161600707) (lf 8855446073854818779212) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 14899314700) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260687) (lf 14765719640) (lf 3260687) (lf 3260687))) (node (node (lf 127005338427555) (lf 1035923578652311580) (lf 127005338427555) (lf 127005338427555)) (node (lf 614467) (lf 1022405085738827788) (lf 614467) (lf 614467)) (node (lf 136904835915977) (lf 107762072190996) (lf 136904835915977) (lf 136904835915977)) (lf 3375437)))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 1135019264605519900) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323589) (lf 1022418280012775438) (lf 130306155323589) (lf 130306155323589)) (node (lf 909387) (lf 6936804516513626652694) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849681) (lf 136347495596076) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085556881) (lf 1022424878693253158) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 127554087092256) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 1135002772535476270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 7896134307331279798330) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103971162662587912732344344) (lf 6493893502061884063756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933528) (lf 14899675192) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14966841499) (lf 1080987063388209157) (lf 14966841499) (lf 14966841499)) (node (lf 47834058006599) (lf 9298276019115222040654) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 999895883829346318) (lf 57731139018789) (lf 57731139018789)) (lf 3211553))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (node (lf 837765199679471754) (lf 1008923970718318620) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 43435743043599) (lf 1044959918052671508) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859755) (lf 122060555862038) (lf 1859755) (lf 1859755))) (node (node (lf 9961593089371192508422) (lf 117656804573212) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12013838485) (lf 7527109347266800336942) (lf 12013838485) (lf 12013838485)) (node (lf 14430134467) (lf 15235153968) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 96768163708966) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 1116994971229945914) (lf 5972893719) (lf 5972893719)) (node (lf 516143) (lf 8486466146488078221370) (lf 516143) (lf 516143)) (node (lf 1117015867454455960) (lf 990879888347234316) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1139548161054703804) (lf 999906882167013438) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10625756950164750401552) (lf 1135033558861054054) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466157489704943750) (lf 1135033558256894036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 14765113358) (lf 131407277777095) (lf 131407277777095)) (lf 3244337))) (node (node (node (lf 335889) (lf 3375473) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 1135033558256893980) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 1022418280818081818) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 103364428267546) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 112159112134700) (lf 3288473613) (lf 3288473613)) (node (lf 3825623063) (lf 9150512897748741242926) (lf 3825623063) (lf 3825623063)) (node (lf 1540278906820018198) (lf 972881979761164350) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1859763) (lf 118758396592166) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 1135020364117164039) (lf 14564139161) (lf 14564139161)) (node (lf 104466222612656) (lf 9298239979323086733370) (lf 104466222612656) (lf 104466222612656)) (node (lf 14967038159) (lf 103363488743436) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 117653515894812) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9298276029010826690656) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 6789149498030877360148) (lf 66527500738633) (lf 66527500738633)) (lf 3350935))) (node (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 1026922976333217836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 1022425977802244128) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 101165807632416) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 138547391594540) (lf 1204243) (lf 1204243)) (node (lf 2039993) (lf 9150611976940543574062) (lf 2039993) (lf 2039993)) (node (lf 135804116066455) (lf 1044959922079203408) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007269) (lf 990906279042613296) (lf 2007269) (lf 2007269))) (node (node (lf 33537050976269) (lf 138546787287047) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042021443) (lf 1080977167783460942) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709622460577) (lf 81373390077966) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227925) (lf 15571058792) (lf 3227925) (lf 3227925))) (node (node (lf 1035923583082487942) (lf 918836583665713180) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980235) (lf 1022420478901846028) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 122060555845652) (lf 132506789388457) (lf 132506789388457)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p31793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9e43b87a6a1a703bc04250d182be0212414c4bb0a8620a441b87db113e0c44867c6210e9d433615182a10109432e3428282a1933e2c37786190e61152618890c50a91431e15982b120ad43163ee87e11055430e19d874a9f0b3e14410481390fe204a860c66f20d942fe0af8227217b03ec0424fe582c63f9285dc7e10fb942e64338848a0530cec81450b7876a172285acfcf111142ce4468830a063163c818475790461d5c44c874aa16319d43a350af8dda194c19b9078a15b0e842dc50ab82c23f0e41a8fc28e7f198439f50a9814e0e1420850a7891a1182852c3e30109428e1fa90a1897615023c8c8850f21427e3d1909d8ece019284dc7a10f9b21dc3e647d1905a1f4284cc4bb09b5425e33186aaa12b1d7c3a350938d0a1ac242bc8570c5122563ab888a8ebf225444c875f0eae2224411902ba056186439b509187e23e2a81dc3f10cb240ea847c72d046e0d0418f508d906a224c8338fc2a117033c2315089906a1d1a83ed07d1025421e44b8820a10b187c3a350838cf61d3241ac89511321d7c3ab88891046420a3adc75b1069404e032901305f1420e2a285430c321ae439850818cde1d1a826cee505ca390a81bc5531ef914e632d90368a6b14d404085388a131cb482645038a121b4c281507f8cfa0cfc3a4507d90fe226a83dc403080200ba83cc73120ef1ecc83ac6750e9116f62c785bca0e7164c34383b50e0a1742838c21f043216ba837c5930b2e07ea836cf8f0e8d214e3af88530c5141ae2ad85888f631ff441b87b0a0d30a741b150678eb620a2832c65920c7417439890619112417e3af88951f7141761fa867b0d721d1c82dc4ad0a8141664468822a0af0ffc1fe802ea0ab1d1c256c4ad1045414e2ea85baa0a3211c44d504f8b2a165c017504d86860c8a3fdc8670ff5412e2a586690e854126328846f07da029c20750478ebe411644a8748a0871bb439950418d32222c4468860a07f3e1c42f503d8dda1cc281dc8990eae208c44a875f11121cc435c8540a07319bc3a450378e6e3e46444875f112a1d1a3eace8b1bea05e46b247b9819e08dc1a382828f67406c44a47598b1e3e42132c58f0faa1f643ab87590f66211442b82650b7a10fc314475d8eba1ee2423c87f108d40d61198260a06708bc147826090ab21543145031874216f240ac84910ce205280cc74f20320982817c545205b18a4413886710ad3e667cc874ea057150435c8734a0530aa418642578c36189c34d82570885409e119902585520c52811c4b509b140862a0840f203f208444b87f6a03b208480dc89711111ede43387b6a0331edc433889ca02f07e434481fca02b01340fc86891fd9404e3e7876790ba1d9a16cc36f07710b3e16786cd05b14046026821b04da07e2807c1410206048c0dc900d8efa402e443879ea01303740da411182260444371500785560c6a802c6d50dc21402270c4e109d21b8a748c3c707a23a42801c03b02ae02123dec5c307ba1ef2800c1d703d61bfc1694fff83ae07aa7fec04f06ea0fec1db445788ae0dd41db4ffb8c163fec1de83bb08960dbc2174ffb87ae0f64217460b88ae182a7fcc15f07d2002a7fbc68707f6191a3dec04d1fed002e026821d01090006106800b000209140f187bd05253fde0fe802d077513ce27c84f30dc53fd61ec844b095d3fce02783dd01093fc674f86951d2902ce01c80b29fdf0d441ad8ef68f7b1ef43d2c8870f493fae0268fea9fdb086402681d703f93fae0fe801701093fa6026821b03fd000e0068003000201941d187610fdf22143f747398ebe222439c4fe78fa61f6c3af875b111220a42a185450d72186439c4fe586263f8e36085469fc31cac33286fb0e7d3f7e180830301093f761f380849fb71bbc25a8fd99fb21ce4444875f0fa621a418686250d853f6630b861b0d860c347ebc86d10fe1f5a7eac0790a6d3f4e25a850f09b13f4634584669f9f225c3e94fcd85520c547e5cfad0e913ec67d985669f0b225c41744ad8eae2262253c4a700fa12b25cbc3af005d2c0e52d8b030ebe22245cb816102c62d5c1a1872d15723e145f486fd06621cfc319831e972f2e5c7d88b569f931f543ed87570eb622644148fc38e8e187c2a24fa78cba3e9a7cccfad06212e5e52d8b030ebe22247cc86fd1f86208c3ab8899172e3f16396833106861cfc319831a9f63296c0b18fc310521d6c3ed8fb105523f127e3c6690a9d3f1619d830e9f87150c25b8bba96072254410874b0e8e0cdc30f8b030a8a058c5ab4fc185560b5a7dfc50f0acd3ef62c885ac9f771e2443b87749f7319ec3a34fb785fe0b4a7dac3e10e3d3ece7c3882e8e831cac3a04fb1864e2ae27d7c38f005d3ea6444875f1f513eb644c8fab911a1f527d4c8950e953e9e05382529f4b1cac39f4fa385520c3a7d0c46d0acd3e7e1f186109f3b2084411875f0eae222444c8f9b8e6218543a34b038e5a1d1c5cb861f0cfa15145818161046e0c8a7cccbe91f0a2ae27cbc771110a200a7cac74b11321d5c41183f10cba3e4c35e85409f2719f41178f918e923e3e314889910ab223442a4f8d856207f27c5c4b70a813e261b783d70dee0e5a7c3c89711293e1632d8737065a296a5cbc2b113761d2c3a38337067e19ac33d8b03172e08dc06782870506086c0fe4f838eb6227a305c375077d182630480830c15) (ReplayFast.packedGroup 6 0x21a4361462990b618a23b4c8590c5101963b580648ec71da403247618ec601923aac76100c900463aa80108ea71d4c0084f99867a19f40b182331f31414e336858f20a5208e44c888d1046151a2d1c58d0b4516962c685a486eb013c1ba50ed8b2a43b26fcc48d1bf110fe331843ea1bb1cac86e473f8e561cfa80ac2192029405e0269016a28f03cc05950718b2241c216cc04f05b11ee634587b8a0971cac82550078e5a401a305c04f0c15115e02784569fff08647ff47bd843e1ef28a2c093016507e602681f883f701340fd41fd809a07f2100c04d04010eee02783ba877f013c1df43b9809e0ee21dbc04f076d0ef602783bc83ff01340ff41eb807a07aa7c6c04d1f190c8e3968322816f00e405b43798b2a0de2095c03b0255034602480d08ba3164c2e84135809604d205ac039016902e601c80b88b5f16442d745b18b2216c22e7c5930b9d17362c985cc8b97164c2e545c98b2617221cac03f07290e4e01f8392873300fc1cc4397807e0e5a1cdc03f07350c6e396831a863b1cb418e431f8e5a0c7a190c72d064116ce2c885b28e8b1cac3a247438e561d0a39ec72b0e79441e32f9106a0df01348374f89807e3e228a1c249048a351a3a8c7510021027604e8646a2831c3443d888b911a222c398513f8dc6047c400513d8c7e08f411d86e3227712fc260802e9f073a1479785651e65200631f863d0146413a223c4470ade12a23a7c6750b75111633d84430e9e3e0c4004375888a0dd41dc51398d921b4438f51378092013414051358dee17ec38f50b78e061a0c2c985f1216d44ae0278502a24f36bc12d8ed68b5b1bdc7da85aca22b39540b78d52a21f37a40b68e588e5304c429787030a0614141ec837707711c9e39386c50e5144366b08df102f23a1a882c4030196028a876c3db07c20de283bc53121d9410e0b681791a6d37ee29985889bf31a0c1fd84629afb14bc28147d39bfe05e46b947399bf635f421e8df8887f1a0c24686b0802f00f401d8017064a01ce17f82ce802f01dc03a807100e6005c3ac85f10e7210fc01f91070fa6410c49789a90fc308c43eec33b20521f743f09114a087196c821823120521bb4886504380ee01d403880730e7224d4478c6750a711f4e01f910711e2236c47686ed0fa53fae7c388388fa70cec83b803f220e449c4764739853a1a1411b83411fd609fa00bc43f007e441c01d8067002e00f403a912b0df20bfc88282cf054e1b540fc83250e42363c2e987d310920cec39c484991aa0ce446d47d3a21e196c39c8231061a1f4c3ec889710ce222442491352086244a89ad043135244be2c78679225d1ce632d892f120624d42c686ed03e619e42dd87391085443e47888d511b6163c33c81f30466443a896c33d225942ce859888aa26707241b251318462444a897c1f30b7544b633e901aa2571be41559104a2531bb4893c6530e65363e2c98d8e8f5f219c3d7512587ea3e2a737c17318b9393e341849508c9363e2f887011b1d377e7278ddf02da39ba891c28904c144866ed8d4302e6392a88fc683092a1ac288ec5f1222f1a0435650458976150a80dc7331c8f406c82247ff90ce1ffa69ecd351a7a05cc7234d3582da05e469a5113861a443639c87d289c7138c3715105807600f4882443f887e17c4889910d0d0a0a744df867500e601c401d803d00ea01dc88b82ff059e3fac192832f04fe250c116911ba0520cec7e5511984660ce4186511786a200ec01e834d059d44564509074a227443414e82ff22230d141b2510d887e17c44df891f0cf2174c01f9107136e163401d803d0df20bfc16782d5064a0cbc15381f311fe250c2dd822f06724432887c5bb221b43ac186510b8c761ac2884c7b70fb13f5e7eb86c2887f10fc01e8c97087e00fc88389b719d6167c68d4ea1840a32a26c7c6810b9510fe01f9107136e10fc4ae86830d5611a42468d8e9043208444b882f0acd363e4a7865512fa0e141f88f8b203e102a6a4c7030a521c7a21fc43f0eb31a1414e86ac887f00fc88389b700ce005c03a88ff087e26fc380868103f2172a21fc657002610ec033807101a2247c00b80750b6a07ec3ac8077003210ec03385b5077208bc33d8039007a0cfc0f9843f203209141238d488eb3195c48f822f0cf60c9419f81f304ca40a41978942887f19ec19f81f31b1e3a8421f8758a20f164437b85fb0b59441617f82d4907f219c41f51038aba1622880c6750b711d9643b876500c9435e86b8064a1b3019486c81e2a1ff20f443f888ea1fb054404250fb90321e164428784a1db14cc04250e582b64392435c88d10d61b0a685c1b719ef43b43c4490f9a16330436c86cf0c8618dc0258049009a013c62d8c2b195e0a0467b850704b6135c487481b90361df6443877ca1f31e840df50f798b60b94657500b820204ba3b6d00b0ed943d62528084a1e70cec19f8ad08f8f21fc3e3486d90fe21b4361481d90ee2072878c79d0ee322143b850ef836e2074876c8770f4143ae85c87d8902b136440a85b8a1d3221c3b650e782ba439607b8084a1c70bfc39050e18656278a86ec6c70d9e0bfc39086050e464374870852921b5438629b8d130ada346286fc5790aa1437636386cf05fe1c8c29990db8aa2344a86cc7a50ec51f167d587c48a4b14943b3c0650ece207a86bc76510ee201286ac3550d59)) (q (ReplayFast.packedGroup 6 0x4d2944c4d30a6d4a1e087812aa50b112c27d83b6a507024c05a4773811202fc05590e90ee54a06091924d025d49fe35f927d8e9249ee7d6830c972f04cc5cb5041a0821cc293cc22303d549de09d926902121dd43c4812ea14b00fc85252758b560e6a939c83d0e1d49c628a84d8a4df18543a4526d8ed621e2935d0ff0b4139d606c80d71ce949a604780bea4cf039406d8d869df30f441e58ef8a4cb0f4467f526399de32942db8d06a4c31d8c41685e8a4bf41d48288866a4bb1b543708504a4b708cc131488d87ae223292cc83d1135495e7de839111193ece3a68fb30ad5495619692538cb61cda928c7b30e6d493e07880b8a49b1df43c3524b86f200ba924c0e90171491e33e8748a48b1bf419982ab1f4a18cc190524384224272920c6e70e6948fe196923d8dde45aa911c655244548ee1f8841097ab48ec5d2851917a948ee28a850f178148e6593846d162d48de1998fa4a46b01e409552338cfa4062918c6870e0a0ed42e4522f8dde1cd2916c6fd1f4948ae37e9229866a3e92913c6530cb62aca912c4b70a85488e1c285a4a27b0aac89e9006a4432e741da8be8a43f3ea4398430f8656058c187504da09a3c7a90ec4b72381486e2949206a433122c90bc3fb23971a1c8e552158cce484e37f8fbca3571bdc8d552118c461502907c091005d483632d8730a35b1bdc8d6520b86760cac414c163105148263809200a3d70d048f552078e064802902c51109b5480e32c916ca4031be48ffc2ff0e4547f67ce8fc2a3f7058c19d91f0a3f3414489751f78e0a172a8fac58f10d947ce155831ca3e320d43a551ef847a0c7a8f6c5d30b9547ae11b91c8a3d31b9c3778bc0a13f427c0da51e783e63b5a26ec39d09b9479637391569f6f1be47db51e3897612dc5d251e18a1e4262187cfe7061d477e0788432a3bb08740ff51dba03a15128ecc0790961475e15582d2a32312d48c851d58dde455c80e9090a3a70aac37151d184620c4a86bd0b30ad1121686b84849117222c44c503d8ca640f28e7c095016547362a58f7ca10b12dc84251ab8e0246aa8e5c3b508b93e6e7cd8568a3930cbc80351c78bda1c7a8e2c373072545d61a09174a38712ec8e0c6e7237f3e742a086190c3e46f67c88730a10b1bbc8648f9d0a82226484251bb8a2a15a27cdc831105e22547c38f9aa3733e1c8428540a36f209c41f85a0a36b174c1ce85c8a35717b48d551b3a0ce150a8d5c5c90b9e18ac3449071235607e28d8c7b30e6546be34485c8a35b1c042f6871f0e42143418084d9073a17242e7862b202e46ae0eb85aea3530dbc1db51a7870a131c205880d8ff620328d2c6e9097614448c051638a96458a8d1c3db07d217228d0c86d104a15028cfc5310bee1c7a8cec65320c5466e3f28388a333087c0fc5197898a380a8cac6ef22ad464e1c387df00c9464628884d8a31f199437d873ca31b1c348c5c84310f1462617f87268b5b18042d643918cce0e447de51878e9246164358898a30708dc14351658cca45928c0c385200145fe44a887aa2fb125c2c4517b845618328bcc6e90bae1c3a8bbc283050a08d40fe5175846e0c6a3e1c7630f860a528b9c5d71f9b19547e65001a00242428b8c48b0a96161a8b7c89920b2424244bc8971f0145b680e8732a2d7196c39950c9a0b222548645169870a143c25a86f1098d459e3a98772a2cb1bec7de51638cd21cf28b0c48b07f611728aec89d22ba226a8afc29b052e02128aed0b91026219c26c85d30a1a1c9a8adc5a1098e203c42051598a9e1cf28abc6590e61455637386592292454e80e8730a16b42d4188444387ea110c7c551518cd23e928a7c5151ef1453628c8566a297139c29e5149897644061f885408887209c3ff8442a1cb15a419b903383660d92813c6f50e41403e114860ca0170fd42a05001898e3fee40588249fcb1bac28c870c9f9b0e142d04f9384660c5269ac2290c21117e31c845e912f3c7c3858f78911b0dbc1dd488787e2215a442c3f11f2521fe288870c84cb19fc13242578cfe095a394c06b0e5120562c7881490fb0fc47f2487782da403a43ac03d200116b62c885ac90e7013c7fd487186763f32223c415088d1d3e2c7874e90df05ec69a48698086402a433c58f2201219611390e490bb19cc819484d8672409a2d0c58d0b41048e01981228b73163c2dc41e5806a07920f1c03503c50e2601b8388870f00dc1c3438b806e0e2a056c031015902a601880a8815700c405540af806202ba097c043025d049e0198126817b010405e40bf808202fa061c0410185030602080c083eb01140fa4129806604a2092c03302490e9602383a4874f011c1d343a3808e0e8a2ddc58f0b751fe644687f89077223441d476b912e1daa421c8971085204644b88108023217400847e990ba1fa23e0c85d0f811dde42e87768fe721743f9483790ee21323f3c8770fcd1ea643b87a88f1321dc3c4477f90ee1dfa3f8c8770fe1205e41b8816901f20dc40747fd906e1ff23cdc8370f35215e433885690a3219c432483d90fe21f2405c87f10151fb643f883c8fbf1f7c3f6484f8fbe2142403c7df100d1fd63ef87f4905b20b442747c3905a1f0a3d5c82d0f551bce44386f28ea7221c3a947e5910e1f923c9c8870f251d4644287508de721d437946c390e61b0a42dc8710d85216643786c28ed7) (ReplayFast.packedGroup 6 0x363222bc1191b7a011c6db80451b321ef46e18457026a053c0a681511afe369c393870b12f2264c262850f1b6636fc4d1836f23520e4c2ae841d0b11115e029802b021a35fc37c86ff072e36cc262897912d61c2c2cf8da70592364208cc0471b6e014c0a983db0df214ea029c0451b32011c6db8c2b1852014c0a984ef07b604d401581190b8e0eea029c0471b6e01640228d9908ae087410f87271b4e36f46e1870b12f2014c6c689930392143c4c24457985230ac0238db7008a36640298d8d029e13dc6d38457026a00a408c85c703f9115e0228d99029e011c6db8c2b1852115c0ee81fd03060eb46c281c506ae0ae40058dab1afe05d445144f780a636340e280531b1a053c0228d99008e36dc6158c2909ee07f401481dd08ae04d227bcdbd008a36640238db7009630ac61485c30b8e17146e181190e1604d445283ad0109115e27b84ff0dc5014e02980471b6e016627d8dc080af1e7c3be812280a736f40228d99008e36dc4c485b50b86171c2e280531b8501563d081bc80a730a4615811908ae011c6db805300aa016402b89b51b4e1c2c4bc8135010205346bf81bd098a1e846d9883706de17942cc8396936b054496b49899b7a01146cc80471b6e22346d993491fda1ef46c885b11b86167c4b589890a2226d29a4c7bd269205443935349826a1ef40148727250b08740fe49859b7a01146cc80471b6e26144b28511134617144468db3098a35fc6dcc10d029a04d22e2c5c30b8e1c7a22bc0451b32011c6db8c2b1852158c2b28db91b820f64225928509f6115c1de802b005a170c2e2813500fe01e40fc8ff50952198c3568267266949c625d9270a68f0ac411d831aa68b17448cc85c8a68716cc1128fbca5eb1ba497a4ef181f203ec1b14ea99aba3aa41238ef0a3bf03e48ef53418cc6126c1c68432a66b1a9c3508646a5db012c02481b0a46f1acc1ad872693fb3f7c04286070e4d27e62aa858693ef0fec24691ca93db142c0a9853e93ab1c1489e48ad93da27e497688ad13fa198491b48ad93aa4cd44f892ed115a22bc858874b13ee0cdc382832f22794bb637e92ed13f94cfe34085f10d5527569828899112a48344ea533d8cc248b6199922ca67721e43885339897646fa99bc34323e5480e9019148a36346c43a35335a60a12ec8df89fd13da27e4999c66124554cc699887270a6214cc35ad0cd0d671ad431586b2a66312942b984a31fbe1c9a997c663093a1aaa856c58f21594cb637a873ea6571cc480e900a904320848054f859f0a4532994d17f0e194c5e98b8696a64f0e74234845ca64b45fc388484390862222985c3b50e0a140287cc76521f146f6144836693db27b44f9884113fa1934337884113fa4c148de52eda10a27ba4fac5dd0e1927b63378747113a226444f8851112a1d6c97689fd261627ec37a83311f4a3f84324866913ea27b423d85670d2e14342e985d50e3e1c044fb530b8cde1d1c44c889525da27f4198866f0e8e226c41e93250bba4c2a992c84113e64c14386851913dd4c8e049831e9fef164c7fb51979eba465c7bc5321913620f4386531fa5e61c32420c6fd10814c7625b876aa6371d24310830ca6331c3c98bc83d10c54c5638285c8a62711a435552298bd61a043554841908227e43309228a36f070c2958588908321044fd916313da4c1432783351fc227d42ee89ef070a12dc1f891b68f5b214c3d64841908248a28bec1c722f947168e2839306de1402420d16313da0fc44f784b7260a1924332866113ea27e41c288410e0227dc2ea91b7a36e1502988c83f104d21064f79163262227b23fec5a108161ff442053118cca27d41c284b7260a480428690009f6b0e6c1f18fb4a60b4c144fa86f113dd4c3e2f68724a61b0dec205481587422052985cfe113e94c1e19a8740a60b4c144fe8665260d4c26337864f08f61a5a983d305245627f2982c6ef13dd4c0e334922aa5c719bc2ee92e30e914c062ae8586a5ff1b5416852fd8c9a1cda977d2ef11394bee1558fc105a2055c09552f98c9a1cdc398832d0dde29a297bc83b10c149ce939889aa5eb17742d052f3907621ea978c32b0e6d4bbe4288698a5db1934970873713de0cb453452eb8c9a1cc2974d03f0e8d4b9e2db8f7ea5cb0cb4533513d8e5a44f2971d03f0d2d4b863778730802f181c00b8084a5bf129c25880ef08cd4b7625785f107794b6e38c87150dc54b6606b81b4a5af04d408cc119022e1b8a96ac09101d202ca3bcc7f50ef14b4e26284398202049a218c62b0c7210ca216c4390c6210c220dc42d0836191a968c2b104760c82967c3c306d604949578386a59b055409552cb8b6e07d22d3c03101c21d5220fc5a7083e0e52964c6330c8a10d2963c029004a05aa962c10302da0492953c71d254e4b0e32f860ea58315e435852bf8dfe16ca3c7c7f50f1d1196262836b070d117e22f8464a57b15947bc52bb81f612c295cc0790a794ade21284b0a56b03d425752b387ba0ef2958c62b0c7210d2957c7df0f054ab60ae853ca5571a547c052a9810601ec25752a78e3a1842952c12b0a7e4a8e37c8110a083193482052a187921d9294fc2fb06b94a7620b84270c8d4a6e1078035008604f484e5299804e02d242cd0b910b14a5e1b78392a52b046c371529382020492948c5790a6d4a3e10c81f8a51b16ac309528b89de))) (q (q (ReplayFast.packedGroup 6 0x4dfa856c677215948a632f9228a8c308840f54e7581b639d2933c0e724cd489e326922690d304e4434535d81b20a543ddd35d0f7527ae45689eaa8bf0554943409b81da026a028c04100a1014e1eb8052a6d303a49b4545d87c24ada8d4c3d723510dd61ec8374a02b075c80a42d987ae0b627ffc03d1ffd516e7e59028a8b308c419d830ca8af222c3a45417855e505aa2ac5fd0721514e0b18544a8a3192454c865b24562ec2a27c545289b12b43a4544b8c2a186c93e529987d214fa868c22721a10e5694c8394a8930f9c35482290c250b2e0ab82caa7f70e4c9fd8396a88f0f440738754a88b03d405c47458cd21d12a21c3d908960ef2165c2cb05915106041808103f200a409a543f808604fc3b25213a42607aaa1ec6f70b5d50ee07680d10136027213dc23904f60272a1cc6830d5e18c423154378a52140aa1ac68b08c149d61f19274a867085ca18c14b0ec950be7ff86ff072150b69f1812aa85703cc8a24f979f2e120aa14c63b0c8a119aa13c76d2011509607a84252505508e1a2827ca5bb112c27392dd0a7950863cf81b4a7eb05649fa812aa83f1f043d14fdd84523f72a0ec0a1013e191aa0dc0fb04521aa4152541981f212c2226c5bf089a0ee269ac6a91a69505e156802ea51f075c947541588a6504e07784a8a8231a0c1fd86630c8d1f1615482f10f8a0c328e9c72d23a5503e1f6840aa81b1464388540b8dea458a95cc3d907710a1603e92b884fb0a1431d827c84c719cc13144ff8cca13faa04c6330e89501e155832f1f6d50161948a068b4b224441f85a4a1970a74865540381e245127b6c6e723613d9611988709b7736ec7b6843d1ec9500634085c8a52704e494953ffa13a207c29152958cbe16ba08ec11d25294ff604480d501554fee33385aea7f30dac9e453f7806e0f2c84e53f5803a00540ac83e501094d6e9ad80aaa7e715940de53f187b602129cec08f27394fbe0b7803101ca4ebe09d93ae82231c5c38d8110a7db011c87c481b87b2113c1db4521824a206c290537581ea4dd29f5d2a10eea49a28bfd17f0e254fa60ae853ea7cf1e3c1d353e58b6a07f29f1c02301654f862e181fc80af015c0db53df82e64f2a9eec3e3072d4f6e21480b4a7b3057c38e83e90a754f5e07880b4a01b048c80681b4a7ab03c405953d386de0f5c1c953d1884212a29e7c3e10a6d4f36070840901554f2e04580aaa7930f141d14d0b8276342c09747d1845602123c6c7d10f194f1e3188466a78b022406a80bea78717ec9e0c65f0d594efe1ed83b6a77b045409a53bb821a04629dcc3e50afe14f29dbc10f27214a8602392a0a76b005400e8084a767004c00d8084a5474a8c09542c9822204aa15bc2c9056e1b8a9d8c07900fa14fa9d7c043213d211643588450b794eb62148392a7571c0c38083baa327011c1b59192a75308ac30753a785720b2c37153a5892e41da962c14125894e8e04a80970c8d4e861f2815309d614da9cfc25f01794e7621e80bea737096c05e4c618066318222ac36b0b6e0e92056c089081202b2224c03901e2021213bc44908aa191a135c26b04ee191a9ccc4d7025d4e5e07a8417012e02d29cac10302454e4e03f80810b861842946c3e32519490e01a813f00860f54921539182b204aa7eac07d1fa9081610281d103c9258e07189628137026c13580d0a71f0f5c22d91a89fbb03ec7ee538d806e0f3484e4d25811e02f2437c86f1a4a05c46944bff97fe05f40b88bf498af135c62b538b8132413a93bc0d724ed4e26633856518c9208625b8820a70f1594664538581ae308a4c2c4c513094dce617814519052ece2ed8bb29d43050c0914c95a6e63a8464a53838292050461c4c61a13a1e040924bff98c205bc5ff5381a13a1c2c3e782f8a6ff037404580a8a6fb056429f537b81ce03646115379829a0434095537781de02449bac42501694dce108820b19194dc69b8817b02e230b29b8cc3302da31829b7c0dd01ca300a9b6c429073132ee0bd8cbaa6d733fc2b28d06a6d302440684cbb82fa2fc264dcc9b1976081c6544c9b842a082c64d4db787b636da9b3ccfd0aca34129b2cc390aca30da9b1c9931a354b8e32592e2932716442c98992977b2edc2ea8bbc94b704bc87d851e9327264c52d93618bb61774529535f81aa42729aec77101794d6e3b681b6a6b3008c05a4c7d8b3e31f29abc13b025d312e023804318954d5636886dd0b261654283850508960ee29a9cd1b1a121c2c6694a5b8b22164c52d85d714a94d460638462a69f164c2cb81fca69b0c4c9a5c6270a8d456e32a838522b54d2667584c51a114ade2c88595072d4a2e1f48cf09b7b20b43b14db78b26165427383ba9b6743a40544cf19a1234042b28c8a985710744dac3df0729268e1728c46914700ec45149938b22164c4c4ca5714c2175452e49858b22164c51c8a370baa28d24bcc3df01ea1084258496b980e05e461d496581ea4ada4b1c76500a9229607a84a887df33c468284d718a90df632a837d07de1042451c10f0126413a3b3c5910b26020403f860c8b8f0fd42a244ff8df61d12028c04300a2360a27bc7670a3d115e3158633050504660a9928a80b30f6c29d405386de0e5a028c0471b6e016402980471b6e014408c8dbd08ae02041eb81351b6604540868d851afe1be4262897912c614544b281c910ee) (ReplayFast.packedGroup 6 0x560e0b19224ab0350740b5557f8e8e550e44d95431131523e246948ea9a30c9c118865129a155f67d69038aaf7164c3048d1aaa2b12d4a8a53d781264f5aabcc683091a544c029842eaaef0a74849550b91321d22266c511096a1bac405883d2a16133293ec33d0cfa08cc93e550baa1621fa977c28f25dd55d633e95509ff7132c7fd8540aa0717742c686eb113a226c41f883d2a0621b2ab9c645050517ae2f586acaa0b0fd4a825571853a09f2ab7c0cf035d55b610b909eaad7196c33e8f6caad3197c7de526fa4de1cc2ab3c38f06f116f633a85bca25b0ca432d912caacb0cf49235563a10e449285ad0b50e6955861958734aabf144425a8813107a13648da887eaabb031413e555b89261172aacd44529621ac2aabc6610e79079e1c981e6aaab1ddc05e5553807a00ec16b5551a0aa42427f5d0391fd653b2aa7c5eb246155368339090aa9738047bb84c51eb5552625691248c4b12dc312554783e616f2aa2c4692115550e4369059242155060678df8aa271234a8994d2a8cb19bca32553f8cfa391a93fc4ad2015189631286c310da42ec44d931aa31741d4a6d88988c4b189493f51798bae45e48c5874eaa7b12b4912553b908a2262a9cc1af0356026406855378aa23d42a9acf331e5213146f75533a43a2d3aa98c3e10a7d54be1ee8502aa5b3a6c70081791ae9454e8a991248a93058c2a4548b891a522aa95c5eb0d5d534e331848d29a554a60b09224aa4f12341fd8432aa4b0f7c1cd5523a07a2d1aa90d41d29c934ce0bf8d3295730ecc9a24ab39566175c55c4f8588ea3e14892551f904e4492a70d29907d25382419c8511065547637d951b8cca16ca98fc6eb29da177498f4393807e00f42d941e783ce0e4aa8cc1530a15545e2e99230a30312dc8c054d7896a535aa7bc16d29ed481625a9204aa2b144443f950b098d544e96a8460aa234e8c05b550f85523f6aa68d4d1062552ce2ae94b2aa1b167c1c4540f870a503aa85c5d306f63ef2a59c48b2965542638085c8aa0f199ca1e55058cfe215aa60c1632981540e38684c325e95406026804f0ba153fe4478734a9fb0fc420754fb83e621722ddc66d0bb616ea9adc08b01ba05bc9ad54f98cce3ef2a7bc1030282015aa7ac033006e133aa79c5db0e1d53c65608ac524622b2aa41d4830b9553be06280fc90ff1bac43f549b8dd6526aa6dc6eb29b5537633894dca9db0e1497a54eb812605aaa74c3970859539e0b194b6a69b421c7e7934ca9cb04740b554e38102538603f8612a9bf192c2ee8696a9bb11bc34b46238fae151c311886ca3db1edc42882610d3207b48f654db8b1e2112a6cc4b70ce608cc32794b7257e1afca6554d78a22132aa65c825105621b485d862506294afe1f894ca880f101c34d4393a57e0e4c2d754d586e60e4e1f18392a9a70fec21a52f7870a4bdaa68c6bf10ad533e96a81ac84a3029c32e8250a99b03cc05a54cba05a52daa64cdeb1ab605e474054c78cba215aa62c17f1d01530e0ab9286a98312dca5fc3f50a8d52f611b831e9f5f1bfc7d754bb97da52e65f285d717d110ae2ee8bea883310642158646a96f12dc1f88546a96b4e8c05a52f78c96177497a92f70d3152ce1fd908aa96303cc05c54af8c5618e421754ad86e20e62a55c37b085d5026a048320a95319cc34c54a78bda529638085ca9f5f199c7de8faf0b5d079e0f3802ea9470dc41c954a1868e5202a4fd3a3228d52760328807090516c62d785b107ae0dbc3338392a937144438843b3809e0ecc0175499a05a151aa4bc0f52289525605080930869524e0258049035d3e7e9e98fbd07ba216e9a186111f79211625b886a902f41c42d78f9f0b65137e2c783a1108a216c176881709bd52462ae80cf03593ebe0f38faea91f198c34183fb1bf2117496a80530865422e345908aa91b08dc1a38322a9170fec3318df925aa10d243ec3f10c52215c85d882710f9416e3a384bb20b53f1637e82ab1f89522604980b68e8b152c3a25279855652240878fc124f20b4aa44c2ab25f607ac03f822302560b4a3e4c2ef04c21edc3e454879d5e092c6b252ff8d8a4bfaa42c83f10a2168c1228698a907174c34c5481846e401aa3fc0c708bd51f62e982890d6551ee32986ed0b4551e609681a8a3b70fc48ed903ca8ef0cac19489dca8eb1774a39d273207151c637486ed17894bbe337864b20721774977546f966a058c51c546d8bae44ba7f1c67d04660cf442b87d9104e3f8c18a47ad851e08bc3d68250a6330d8c1b0828905e64c6434c5323816e0254991546ba4b240e287ac4a321e951a60e4834506c52ece2ee8bb2908b163c42240178c0a005aa33c64d28ad5196326901aa5bb15cc96e4521828a14828c9c3c3232540861f89020a8670f54a194d0b8212342a9cdc08f2735518e0a392d8a4af199c92b529787be4a5a93fc61d24fd400625b9000a3031bc48c04877806621da43ac21910e951661549458a85f00f4a174129828604a29cac14327294e7606d939c88ab0f3c22a5399827e4e62056c0db01591dce06a877288cb0f1c23252d3827e4b4a965c20b25954a9e1f492a6a36f156c8db517d8aba45f28cfc701233d107e1f3841e889b0f742264d3587ce34d29dcc15d27714e862b993a0a51b089494653e1843e4f829d6c3e127594d061fe9340a5eb192c97a537f82de)) (q (ReplayFast.packedGroup 6 0x5e43b9552b84420d9aa8bc5930d02527c35753078dfa4c1aa88c80b107a121a3a1c54b0cd21d0a1c9c665072545ce2eb917325e74bcc7f254f3819e3f423a1c3350e85537e33884750d2d531e1bd85d322c9521e8de86b2a2330aa488c528182024a02a3bc23306194d2e338847529bd3e8e38295c491cb3eac82c934a85ef14545d441e1a18607847d188991f560bdc472530b88ea1a6a971c47b0c9e1a6a953cb6f26122f0a937c66f0d2d472e06e909ea09719eca634fc982ea132a7d1d5d305ee51da554c6812a55296e43d8879112a3e1c9374a1b88d2159a50cc33b2b2523a609f8a5a91cb2a84a998a3c910b19aca884877977e51b457748418dfa1d0223ec55f261507860f0837c88f30aa40b18fc923950bde37595a283c33e8c19d856320963f840f0866f2072226c41e884110ee277454488e911ca2a6c0b186e928ea4b8c4fa958505ee0bd423c847d09ed21de34686512bcd210619d9039113241647d18fe120960aa4a79884113c6539c545484186760aa4a7986eb207222647d5866f1f461944a998a1923160fc49538a5320b6289c0e48a412a2e2aa20f0d33303c2189654e8a39060a51bc7e4953283c30cec15486252b9a07844f246258dd63e8c7f0904b06760aa4118922b0c92571c312904b0ac60cec0e495e928d20d14a588f25290e0d8474582c710ee37d2312c625064e295450d88410b1a2212af4c2310676397c7318871064e0d1433e8840ab8f0cec15481612b8e0c524fac6e913e9579e7d1833b055208c4af3866f2072446c44e8327146a56ee37495baabcf28e4193927d1e4a57961a28aeaa89f49f45755301892a4c020f0c6eb096e0782953c67b210649fc953889ca2df45bc3a4527fa4fe420a8e5c3150c42189ca27511f892a16241b3911f0d6618c48e552a78d7a56328e5d1cb04564a9aaf1c3f528a557867d69028aba31a2cae84fa3864a574c19a8fa32185577e1ea87648c4707243114fa391323eac7d155dd853a576e1a29132abb342ec45087db20ce12ec3a495d78c3e151a7d1c32528b23e8c4f45579893a55e2aeac34504fd574e3739456aba3033c14055cf8cc2447aae6c16313c9572eae39458ab9311ec97155c7a176228486155c5876a142a84bc683212d570e3308758ab2308c4ac8545b8466516aae0c4b710d93e8e19d8fa2aa2b19f4a8a545785520ceca2b55b19bde376c0b8817d1ba64a0c69655918cde446aabcc6632aed550e0bb8d42aa2b19ec57054cb893a1aca90cc55b237a486424e852b0aaa161290cc2a121ea46f62ad91b70b12149c8664fa78be61c1434083ad0b913d9624e8586968f0a74a344aa9a0722274428866f28e61a6417991bc949706a40d5834526d1268633e8f649007156490c46c38c860a0a25cc66720ae12e40174623868a524225cc38f085d121e375951483cf197c37f81e687e70fecabc437d866a1bf49158fc70e810786a6586232b2106ee0dd83432a8657045a3922b055206ec19b86eb0c9219943348aa914960c9ca9982310fb242ec41f87fb0f5e228481c899f13422ddc5ed95b11f4e09442c68fcd0bbe0e141be81e10d86104c20884b901ce0fb41f987511006121a98ac68926292d1eae0954303760cdc5a59039113a20fc91586eb0cca19a45a38b110bba3f327d1c1631f455706999954383760d0c25b86eb210a550c5a755bf8f6640f2a2bd44b2036188488945eb8d0217aa435c4b710d6185c30e9456ab7b08cc53555bb8bba5212adcc3b30ba1535e37594d6ab6f18ac958843707be12baadac227200556ce03c82a4ab5b0aac16b810f25f506ee0dd958f2b5956c655680a714990e3624d838d085d56be17e82fb219a021425086b0aa771634a9d55ad837647ac19785511e6e3d4419f88ad15fa0cb453555ab875e0de2ad4c04b0092069aad3c53f0a0d5696332922a83771bac0dd95a3896e550e1549542aa934de42815533864e5162554caad29e62aa2525ca4d149653cea8190389da708c488d44cd83e61f5c3e382ee837706ec5a484cd2a661bac9998b4b19be226c8404cdf8bb6211c41e85bb05c21c3a2d7c661053a1a1435686b12a6e56641f380cf095106ee266833f158e54cc66f8b210b5e2cec0dd93331695337ead28b4b10eb552484041bb896a420444d8813107a06ea266c6eb2b4a2d2c81c889d1136226485c883d099a2d242c794f30b760b7442244cda072226c266889920b254cc3758705224a2c843439231076a16bc2e985d1268a4a3ca3981dd05e61bf419a82d08b5f157c06795a2899b20f4a9987090a6a2cec288949b19be21fc17982dd054e174c2ee8ed3168e1bf419a86650b5e13340908874ab4b4ccca99553780f603148bb5533aa6e0ceca9941bb8a22526c17184da837306e402e81ba89bf19dc26f5097891a425a421c843225d568e3459231076a3f44a14845f07f60a0c1f3829d257556860989298ab3f2134875d0eb225d5676195950eab371d64accc27d043e45daacbc151026917ae32f85eaab2b0f9c25455938cde519a66fc6eb19bd56460b1934ba6960c52aa1d54321854846447888910da421c908558f8666401c319922cab1b08c4a63c3ed298d337e25a851119be21b2ac5c67b2a921d228b9c6eb22e556260f985ba90d721ac4368899111e49ba2dcc5db0b71561e33e9585a0aa41123b4c6570ed1) (q (ReplayFast.packedGroup 6 0x15741a191c9203e4d1c31d823d02c2059c017845d17760ebc5ec51fda3d62c24aba8bc4973716345cd8bc517da461e25b866f06760aa48c34b9b94322f0425b833b05523f641958a6097032b9c37c86fd17022b9c8fe865324e6418c37c86e514322e6a939d1fd15ce194c37c9063165247ac81e930d15bd47f6573858d0df21bf45f68b9f0c9619c41fa91fd16c20d0c8e4822d205a44928fec6f90dfa47f490cd067113e430a8fed4c114c92e065e2919d1701098e1478262a3cf194c8a95069a3d62cda806c0fb09553fce2878f029f7f040c5dec14120192ede1a28ff320d12b9e57386ff0df22edc8428bbc95cf3efc37f91e715ce2ef4372907f113222549068a9aa3cf1bfc7df81e123d62cc28e6c1e1164544d60b09134a38b1934970518da46211f4ad08fa2a26b52dc80e9194a19319f419e8e472ac142fe02380450b79408619f91e6a03f0cbc18e4ff3858a0a748994fbfa43a2ef27aec32f24320d8a747d18d0e9d2f9e32685db22812ef637e86ff177a2c0433e86f917ce2ee43668747113241640f08b551b7b0d0c197952906392ef637f86f90dfa2f9c0f091eb16a92eeea269044976b49cc8404bb3976a2f042eb8bba972f2ecc5de4b5797862f142ee8bb896a3176c2ea8be696932ce45aa918116352cfe2fd86b2964b36f42f34b1588f63ec2540d0912622488a505c45d11170f6c1dd48858e061c922d6c65f0bf64f0c89a85ad0d5642fc39047f98dce47f23e8c43d1c751d361f387d08b5f0fc482d439b96661d345a4839b0aba222c1fa8b2487371fe43a68b490736473458a439b8b5e2cfc20283f1111622145a8838520b63d74335867b0cde22341cd94ad164a556c5ab488587e2222c3fc84050e5616bc59f85910cca282c54080a720b622146bb488b8e9a2d242d78b3f0aba222c5924b598cde416a406c80d098d2b2e32e80a720411d362d78b3f172e3a3c5928fbf0d0612ec8a483f120b6209483390870cfa204c44f882f15961d2c06783370e9a13642b3839d08d257dc322829d05051d362d78b3f1d1e2c945cb91491f7e0fc482d8a81104e1ebc30a862109761a0c3fc86610a2a2d6437a8fa514160c9405382510e9a40827dfcb57172e16bc59f8f8ba2923d7e833889f21013a3e5cb85af167e4524843882f166611b47df4d359faa3e2a5cbcb1526061fe65ad8b9711121fe25cbc5af167e421c7c387470c3e428249bc4750c9a159c8598730926b0fd4445c67b20b516be59985af172e415489247f996661bbc3fc48538c9a1b9c398883b91123e1c84047f9a41a2a023a6c46905121ac22d7cb33164a157c2d781c90e9a214c24a91c526011d3659985af03922c942af8b97126a24dc8b88b1507e21d345ab864f1d1e222c5ac8ff30b1211a42488d350ff2218444c86970e9241fc2e9833715963d7c34580cf27a650a414147f996b22d5c32787f91076102ca76837b16a2199437d885a9a6b11a45ac864f051234d434d8f5f203e21823a6c1c9092a46f4ae745af964a12dc2af8b970e9a42145ad90c90a82419c44f874921020cfc5ab8acb2a8216ba864d08516b60fc49818b148e9b0cdc8b78b150e9a4c0c5ad474d8e9a432444c485390a62d5a8e2cff30b11465e1f2845e9fe72ccc7f98b150a9642145ad4ff38a522d647f98b330a4e14ac375850d126a24dc25b9575159647048c090010d0a2d6c5a8837b0cc21bec9a195f925813fce5998ff3162a2e5caa84ff396ae152c429cb5b0c9a214a7afd16516a217741c28f5e9d1f214c395855b16ae2e5c49a89370e061bd4294940b262e2ccc38f8723162a08ac5058e8f0b1246dc0e390a51fe650dc9bc91969d1f0fc425b822b0ba611a42be83e70d2e471430688610b2241643fc82cb0a8e103c0b78e8ea62f1c0c37a8529231e160438f872307ce45ea445c8530ab62d5c5cb81c9231e16142c38b510a1a14a42348b5913ea177498b485390a60cdc5ab8b5b172e519ca1c8b5a90a72d6c4458acb10a650e6373943890a7156c5cb8935126e1cc444490870392418c59280cf0d1652cc31181af162a058409883f10a8e1af4429822d0506457c24883ab08bd222e5ad888b2873486c5ac530d91123e1c83f488ba0fe1b9c445501f8ff24c325cbcb970cde2d5a5cbcb970cfa2b2a5cbcb97258e2e5c33d8b25019e157c6fc8b15203e50e40fe867b164a033c2af866b08c6191414e95d0a8732e5c33d8b25019e157c6fc8b150cd650e480fc46902c2187c30a8a811416029c2a2901f29f950e614c80cf08c650e4322821f2ba157e614f8084972f19ec592866b126a24dc2af80cf053a0d14141827d0362076c11c8b97285157de0678460abeb086c0ed826703f157ce43f92590e8d57c604480bcabdf1bd439e55ed87c200fc02480ed21a157ae7818de5098a3bea747ce8f1d2e13146ed547b8f02049a87fd47b21fe40f2ae9c6632ba50e361fe838caaf71644abd55618dde5582a86c3cf2a1953160bc94c4a73703649cd546382e2518a554c65f1551488e3789222aa4f198ca934fcd8de23f32a38c6f128e157a67f980850092117aae3c2fb2b8d579ea9c80ed035d1f4e3e98e98899b0aa42669118a0d30d148344f8b87ca12a230bc4b724221ccc30b861910da20947c5532f893a10d421692b107fa4f7499755d3893a1ac2ae6c48d08b9571e11282ceab8b) (ReplayFast.packedGroup 6 0x2e745eb94b30aba200c2808b0717d20e7419f925e89971774a5c8b9d0d0e200ca598bd7160e557c33e889b0e8d131e25b81bb03aa36f426d89c9138a202441788790996131c8a685691fca0e0c072814115d913de26184b70216101408f8ae70dfa1b94363868d0cc613dc38981bb03aa154426d8809105e21e4a7a84cb098e45342b48a1b1fca0dec1c180e5028210b42e985d70bc2545c4e084848e27042c08f86fd03922e6c24e896112ba46f40f082c506862caa27bc10b0986047c37c86fd0dca1b3427b81bb173655e45708b8d145e5454389833f17751c4e0b0816316560d0c80f44f78cc612dc2b185190a6a154426d8f75101220bc2b084c714360feca5544dba10e46e2162c1c9058a44ca261d12505d712b47dc410b8ea2047c90e810b0986274408f86fd05d62b5c0f08ad106860cbc99188ad0aaa29cc0538d7485d7047c0f0875109ee12d408f85110cfa042c26189d103922b9c2c686e50d8a0cfc3a4889d1136253c409883d10da136c8c882df05d60e7438985d3121a50041cd490d8dfa1b141a1832f23924d1c1b085550c764d148ee8ed489ef0cfc37e811f0ea2078433e84f722de2dd227bc6fd15ce047c33e8749113a253c261810b121a13da4a7d0b928d913de0e48b5b137e270c27b490d8986156c3a8810b03921bf436286812a0224344a784f716352436340867d0e92227441f8ae70b1a1bfc37e86c5070a3f342e992310b92014c79f8343150e2cac117904a8ea3042c26189d1023e1bf43a8890d15de2b8c8aa8ad2921b19f408f8ae70dfa1b3448689508ea3042c26189d1023e2b9c37e86cd12a21d4433e890dab7e1d1a3a8c1c9121a242c0f08ac309ef0d0c7ae44c3823e2b9c37c86fd0d9a1b2c261875112a240f44448f8721621d1c33d867d15d247ac27b918d03c22cca574cad9231a2ba24a8c58d16de19540f08b39068647ac577867d07e22c923a8c4c302161d4408f86fd17622ea428a8b6f0df214d437286c50a9a3dd48a483f10ac2209482d8683102620f433a92710e1a46d45df47518986047c57386e5207a22247c387470cfa4ce457191eb03c22cb227bc11f0e8e19ec0f08b1c8987421408f81d515ce460437e811f03aa1bfc36684c303c22d22261c34323d6407c56b81612a7a41fa1bfc1e11655042e08f8ae70dfa042c1bf84c303aa13dc8c08b7a89ef47f4261c37f023e1bf45b58bc323ca22247c3874720fa47ac1fcc1e116690dfe37e810b023e2b9c37290810c9617746de8bb5113a22640a5883f112a168c10781d510a2177481e92a709ed075628c81ba8217047c57386fd0dca158c0e4903b2102192c33785dd1b7a2ed444e8899029620fc428905925ea168c34b8699006e083c5c084f72a063f341bf84c303aa25442a08543288e0fe4085875089ef19bc32585dd10a21a5c34c80e7107e4bd41e6803716de25fc2d784f6a0772b9c91091fd16d640ec83291db0e961d1c5bf8161066e524483e5221823e2b9c37e86cb0d8a2f0c5bd9181234a55442868bd70cea19ec2ad92210a01492e33d867d158145b61968329140541f6337867d15d541a68f588ac9b7b420492c89f495db1784242411f823e2b9c83e8aed207a222484381631f852bb68b68dbd023e2b9c81e88891f0e1be4834907f15d941a637c90689b7b047c573903d1112421c3668dbca2db1be408f9085166d41f636686f9023e2b9c83e91291112421c8b6931724961b94ad18a3aa62f42aca46524b8df2283a8c6c55f231945b608f8ae720fa44a44448f870df2136283ed07d0df2283c08f83290df2279a83ec6f91476047c573865325c222247c3902fa3d641fc4564eed8ca64b825efc2471dd92ede194945697371bfc2ae948e964b472480f822d02c240ba540c33b159d27460e48bb6939b08bc42a44d9a0fe27ea208c2332a09095e8b69124823f1be437e8b9b16120cfc37e86f915ce2f1498b8b9b161219f45408b9f04ae104437f948f0df21bf44e68b6115ce2f1498b8b9b161219f45408b9f04ae1b243638411282208ec11e83fb096e273c4e986e50d9a1b2c2ae855f17be2f6428787491776226c0b0880b1026274426591e109b20dec090812d073a047c9254a818b1a0fd4a8f88570cae2af24e8c4b51501273637e86f917362c245e28ae70dca41fc154953a88231be437e8ae7178a4c5c5be825713a2273434686e508212a0628784c6899f41f43a4441187e212dc32a83850b1a2a048489181104e209441f87fb10ae202c7e68411081619d4267821107a603840a28b24a62f1bf437c8abd04622d8411791eb16113f5e1548fd7205149cea998aa497db143c5ec42c5858a0d8a55cc63b1571095e37c825717da42145e04bed84ae2e06573883b2079095e5c08ae70b1a1be437e8bc517da2f7c325866f24e62e7c1fa8475224a416c413906717b21ffc4288857113e1104a6f825721620e742e98b09262a2faa939c6f917021bf45f68ae70dfe49cc3048beb0baa15447bf52738df21bf45f6866f15ce192c362868717362c2455e828f045e41fc19f9233113a07b4428948297371bf437c8bc50dca47acad18b6097032b9c37c86fd0dca2e6c5c09273178241a45769311867e564a939cb8123fb12dc37291be97031b9437e86f915ce2e045cd86cd17da2d8433791eb16120cfc8fe8b7d07f6122c19789cf13a6))))) (q (q (q (ReplayFast.packedGroup 6 0x44f610f81fa9cdf39bc6174c8f841e084c64751098b26165c150829d03f5327e36886c90e453236646859f193d31f663e8c70a1b3325c65f82471821434e10f906ea19f16442c9807d00f61832389c5930b2a1c4a85fc695197d42ae2c8859728c1429e39183e9201d428608a938aa1371b442c885930d92182410f872321330fa4306507da762412e1f284aea0770f9c4e250318c6618ec356501f82163f2eaa9913c9f870f9c2c44f9d87ca434a7bac64d20c53d760dd87da9e7f150c80e922e9d2f3a6c7bb85651edd393e37581d509b64cea5dac1d50e2124ce0e294ee924718143038084905f1b143658b4c90432ed4417892d104201a4027804900de248ca0586f5126624945d78ca7895615e4aab49338dea117c2bc873d0c564f1a491c93f1252248c261892492472ed4417892d1042013c024850d08be393c5f385791276248c8c7931f12652ed66538049009e2084417892d176a2f9c5d78924994f20bc496857910423df25f3c48b08bd2ed65da894497831b9c5f34bb5976a24ec491882f125a2084034804f009201bc5e0892508be15e47be4bc1887611bc2558f70976b248c024804f104220bc4968e4f20ca24925d7cf711ed210f46e0482f8ac601bc035853710422ebc4a2882f0cd21cac2b1801b0092012c5da8b4d0d961b74a7281b103520d347d24bb580d601bc418c7030a7d20be4918821009614345da8831105e2e6c82c8f87124a440485884b31f460e6a5dac04f0092159c7d0846908be24925d7d08512512e6e82f882e96f701bc0358536926f1a0c027804907f6429a410c821124a2dec035806f0abe14da410c821128a24dc37789289703416485148218e562e045cd86f70b222dec496806b00de143429b892909d2138441086f708ea24ec2fd8721056a3f8249bcb9b17022dec496850d116a24dc49d910706f624a4ab18809105e2224268856902f61cd25cdcb7b17352e064998b81128a1bb48f38928973701ac037853e97030df45bdcb7b0aba24925bdc55b126a24aa5bac3f520b52d761ed83e508b92d6e2f89508939b196c4e64b5787b60464277802b076d2d36025804f0a15255e4ac8957005d2d26897839a849b09340544b3389ae390a592c04f27e12bee07980fb25912bb6155901e94c32c945308afb16ba058c5764b2595f648645ae4afb95f61d2c44c905915da2c161a1832f02c247ca57dd1eb067e2c12576d22517812ba644f874a95cf165c1008ca692bf19e44af4ad7865208c419e8ab98cfa26fa557c3d90955293e11382a494370584ac249f58cb60cb439948e58676543a18ac4bb2bb2239418a8899219d275625d94be93a341d4828874e93930f641dd48ad9f5a420a065c4030196119a3edc8ad169a1f6c8338a4f2b062eba209c8890e6d10362098619081927162c985910c1d270684d81be937f406c3a486bb24f5265e194945892fb0cec81c47db949e22b45a68aaf064e265c3ed88ad12fa2d324cbc8ad05522d324bfc64d0e6525f6557816323a11da62c682310ed125ee35d873292bf0ce488c81f322120982456c8ad12bb0cbc99b495182164a3c0fc821d05a1253e11281ea85630ac411d8322915b22b43a5889920b205849128bae921b3e1c84384bb2bae1d1a33bc677206122b68f5833f15f521fe049802e90ef1b0419e8fcb1f2521560d58099035d2016085803d00760b523f2c48f26a11efe08582ab2aa627523d3c10b05a20b2c16b42df85be42622efc3fb2b99001e10682930f7e1e9c3b2800703c50e0e1c185df0b411d4634093448e270f741dc42418b46090434c46ffa5e63f3237ec1d9047d1be6329926b207917262a88f7c8a3b02548a3451b865e0d0c1b044f78d561ab407d84a88997191421744c79df6167c75144bd9d2e05f46b84477a8d627d21fbc5552601074e32d833f065a406a08fc1e1165d042e085811f07ee074c57386e5207a3e744448f8721021d1c33d867d08ee41f48f5946f1f8511de5cd957915b1047e0e98ae7233a047c0e98ae7207a22247c387470c3e0fdc3728653243e078485883371f3a1be436686cb08ee42ac80f447787362c748c690a116590fde08f921d03a50b162ee8bb483a7047c573858d0dfe1be437e86e5098e25fc4bd83f7170619ec1fa82c516ae2f0c840864b1b7a2ed444e889910aa052c41f885125ea168c34b8699079a083c12081d308ee4362162c4c70dfa0fdc5c183f512fa042c08f8ae70d9a1b1425e8fb9113a226485c9059058a2ec428a8ba903c22ce41a191eb203e472411e823b10ee059c55c42c58dfa26044be82c51672514c51e42c58392198c3668343065e407c8e4823d04760b141b08167285618ec01793412b5d12f60858663098e1bf41fb8b8307ea19ec08f8ae70dca1b147dc889d11361ffc41e870d0ba6175c5df86810b920e74989844087ef1bf4263897b12fe042c202811f15ce1bfc37c86e509962d5c5e190810c9619bc6de8bb5113a22640a5883f10a2416497a85a30d2e1a641e6820f01ce1d843f28387097a0fdc2a044cb82161bfc37e8b9b0cc615441f944c789ee1b9437e8ae7023e042c20284c3098e158c25b86ff0d8a136c41c880910be21e4a7a84cb10fe1c34286851b0a3a1c4c840864b0cde1a5c34c889d0b46083407390b9090620143b290bf12be270440189968e27042c37e86cb0d8a) (ReplayFast.packedGroup 6 0x121406e80310da21b24392938519d6344461592210b22165400485e518724adc1cc80530102101467792872542319c3b7816f03c5179624280dd006233ac2c8870b119605bc0be80530fb630ac2c88595256e0e6404084050a963094292804718964de461a45258b22164c0328525100e213c24484830d22328c2f28beb28e2454a651cb5104af1bbc12b4c25986e4a1c63248cb8e16232c242400997a2121406e80310da21b24392938519d63444615922102f22e14004870b1197232c87c4009801233ba5e8c485270a33ac6888c2b244216449b58c2526ca2f44664800900a633ba004c217090a05e406e803119d6011c950876f00621d843be85910b2a0e6420280ab0012048a5e8c48519d63444615936b184a4d940bc936701ba00c436886c90e4a4e14910803f0dba164c2b28cc70e16085c649938719da011c95087610ede1df49c4850f1d224adc611806f010642849a7850719462f429c4d293033231329c3cb8519d5324e242817919d6344461580dd2712324c5c28cec9927022c01885910b2a4a843b791390155309624280dd00624e146758d11185616442ca92b70732014c0408405250e4e24045816f01561dbc61292a119de15946764c259926085c9c340af8eda02ba0f1c0ab27fa022c61281e318cd50de5fc82c717f9324e10b8211198e0b1c6494c3b98d205b461d4cd798d205c466b541f837e507c1495431808e01146505385829241be0a38cc89987080c8378c94993b03949c24c579a0e315c6794c49993a3124661540183c228129f8c10911d144e62028398890b121489c8c8aa00708ac8015139a27230a2940c5711a2d44e60c98d16a17f012486645d98d564d8a242c4850bb233ac95b83df0b2610ec16c85950b224f7485f945d0da21b24a1c871f132542fe67f843d19e5403e45a81e11199289e09c92809003479c4c645d9890a200467593f119d616442ca93dd017618d431e900f08c233cc31a85910c5a164c51485d9144d403e31a863d0c5a164c16c84631b6e1aac89c9362900333ac40093f11a013a462c88595073233ec202842927fa300a5cac5910b262e52682c3c728612e56354900e90030e7424280bb0c6a18f42348461100233ac1ce85910b2a4f742c98a290b22289c31a862d191248642ea8a2b26261aba400cceb280233ac242863d073a18d405d846908c22004a2e81890da21b74280818307de288a400cceb073a18f431a80bb08d2118445c803f10022e5436880bb0dba1b2445c86df007e1b5c89f85910b2a4f74a2e8a21031e14045118d050a221c7c5164b95873a1b4436e85910b2a5174086850714460fbc5ca85710732288451284050a1e1dcc6024b959a06135c62845d98baa1aac515448599d62e5424285d9190a2e1e2c8859526d9176662e804101761b4431a863d0b2216543648bf7006239bc06a817728ba321463c8c8318562e141618e911902118463f839927ba31dc392843d080a32240a5870b0bb112165ca8ceb0b221654a1b8d1128ba30ac5c28485170e4f74a1c90bf19b605dc60850bf8da21b2416183590e4631ae9a98a61188b346c85f8d00970f33ac05d8d11170a12145c3863d185618d42308c450ae21582622cc3d02e6302a5c3cb8528ba1b4436e8501031e141a5c2c59100a512165fa80d5006233ac6888c2b18ca010405d86350c7a1184631843d090a4adc675803f0da21b7436f86d70d9201bc89f818f18d512166318c2b18ca517463383d10da21b742c885930b2a0e649ee9379080a31b42838c45027e135c5c28485170d50e631a862d0d5550de675940181e2344421480b8a30318d42c8862d0b2618248c086b0972b2e5468b46f98dda1be29f8c3df256d2e560c48c8a8bb316442c98b99172a12162ea85d909094f1e08792b72717020409553518da21b749a4c04b009e141a907c049241d327e1ab8c9ea5eb09749ae499b87ca4df22d2c5a5133527260ac83e50a791dae316876a90ff02cc219476b8d921cf21c1c0f5084a02e20f1c04925e904a62c985951391041e28f81d50a4504162cb8595007221fa007c21b04de41ba002c7a10f9a1e7c3d2877d028600cc107812902460be4002800f020e0414375876503c607943b5865710720e0a3fec6550ff94bce08192f2a68b01141058760a68702448a352f38282048a884c28726260a0a869c6350c5a442497990d30d594bce979862d0eb255dc99dc21f20754bce36886c923fa4bca84dc6d10d92426c39053398bae175453052f3a5e61c8299bc049009a0a1a624c2ed18914c5e36886c90e421c8c0ac89228823104444850a78da216442c986c9214e1c82989c5930b2e086c0fe49a3934631da97ac03b0b2e165404c810f005d4bce2c98597254f087c0fe528b8f3a06d293dc6df24d716442cb86c928c20b42932c6350c7e57524d1c9a318e5497e316922a9947328c6765219a43231fa910d22107aa0f4c67c5221a4ca341a615c5910b2a30aa651ccff0b6e328a90ccc730b6e32228f3d1e71a35169632986ed0b4a40f28fec5930b2e4a128f3ccad0b6e33d28edcd1b19d6167c64b504f82ce05a482751d1833e0c828dec0f323734ecc05951b5a51646028cec3e9230139be737817902de30b28c6c22b2075460611489c4a2ab18d431683550d61435631a862d21a945369a48c4098e32fdc63a824718e1)) (q (ReplayFast.packedGroup 6 0x7848f59333066a24e4309866f0bba4bdc6b382491e4d2fee5fe8393136726cc8f58bfa983b25dc60dc1e1183347ac4934c178cf655425fec9cf23d62ff260acfb90f6647925cdcb9b1f41303614e87b898170cd40394c059a52375c0b78dce98070b9ca6d4c0183c224e25fec1e112852fee0f08bf9925e0e4c4a14bf58ca6196c4764bf38cb644c25f8c5290b092fbe378915a97a3193483c43938df60e4a5e6c04d0092191431c828697970dac03287f525120e8a5cac0ef07b2113c2554b87806201049af4b8581b64fda5b8c10b0591296e67b81b4900b3d74519451f83c22992094c5351eed01867ac843d1ead017662c851f00c22f44030805d25aa51142128a5b00ba0184a22842501a602cc00d914525aa2dc428f80390b22165ca30848526262e142928129100a332a5c2c4850da21b241f2815d219a0d4c39084af0362157c9dc4b7180ba0184a22842525aa147c1ad8a5b996a036461340618a3e01740698a5b27c61b7c2c885970d9201845b8946106b20b4252dc51f00ba296c030835b16e34dec60e80db1965296e02e80d327c5290e3778a5b0e1d2066225869080c300e42cb8595241d0176608805d01be035460e839918ea064c65c405d80c201742928129182203541cc800306f616442c9848510324c4c1ad8c471832320c6448c73243231fc17684d718f62f2c63e819b058e39bc521481987324c4c4d18b7118b20b9465648058da21b24392881910092dc6989835318912066001837b0b220b946508ca9191a135c3858bcc8a4b1b4436e85250a0d201666482e5194901860308c1080bb30440708d0100ba304406f80d501a60f9428f815d100a30740248b85103212bc5c38b7100ea004c9a7926501a12e1e36886dd255a064c2854b718c6a18b449186ac9033201460880df01aa30742298cb8900b147c02e8c1101aa20145c28c28900b1b7c989835b10322014024848502ba0f9436886dd0d92439c39092ad0a1642fc22992a89033305c60d82e5183d147e1cc8c8a80bb30441cc805d00c215fc2bc8c8480c30384680405d9822038436886dd00ba141c28285590d22340202ecc1107322e1c5ca80610a3e0174623857d18a1147e641857d1a050186001837b0c7a18b421b857d191501762b180df01aa0e6402e8061000616442c98bd1183231d463f8485001e0dac26b9219074e2dc45e587ef070a206428f4bd18afa34425cacc1101c20e646408cfb0ae233f25c3cc1101aa03842c9859502520efc611845b19f914961ec93548733018400180dd01ae0e64292936f17de12140078c0d17f62e14600836b0b6e2e1c5f98bf917ea04245ca8bd1074e1e3c9ab4bd1970a300426984d7181630142b983e502b214da5cac52501ba2e1c5f9806126de035c5f78399001e2fec2428c0d170a30042db8b9500060dac02480d317e22f4426b8c0507ca43441728bfc97f306746054bd1a7ce21a25cac0030b22164c01e89a90b3e2fe25c3c52501ba035c5f781a11815149606b852518512e162278690909f0aa418a46918b26165495c4525a6860e62242c3e71729120e1b583a28733038c65f400399d6517400141e387924272001cceb0b2216549ee8002801316442cb8c9b28c23252001c003040600242c8859703d647f464a4003801233ac6888c2b244212142c88595000633e40f1936d02ae30149438c6727de4de462741e380064e1c67781e3090a33ac6888c2b19f2039468385910b2a4e0c61c803325421e841cc8429090630120f1cceb1a2230ac24281b319e1000e6758d11185612142928485000600246758d11185648849c3869103c605242c88595109e00cc3b090e9073233ac6888c2b090a15949b38149080a10a4601817919264ff40ce8c22909f12140018565001233ac6888c2b24424e1c348814905e616442ca936526da055c1cc8c25109e300c20289918ec243a4465400399d616442ca913919d6344461584850a4a34446758c2b244200249c380030d2212140a482f313222e144278c110ec243a44658b87186a530c6314b8798562e1c0ab928718dd2e1e61b8c2d087a30540ce8c3c970b2e1c67549919a2233ac615922100124e1c3488485029216442ca80330eca1e84241936d1821120e2428179037d000e348848502920bcc6758c2b007e16442ca92b7073201bc040842926de213c3b0806521d2201c2418ced1806232c6128c6502f202ac9fe80031846135c8508c4c919705bc9e5484f806600d4018943717e11a468fe94308bcb05b4348452581a632749b7809127b5078e675859100a612146758d11185633fc072936b0292488467980470a4a303401881e321f114966758b871a2100266758d110b2216542f280090a4a4db4606469182063182292cceb1a22179400486d10d921c942429385185648842c885950732014c2028429180230146018bfd008e1c2c2b280e50fb6152c348937917e200cc4658cbb0a491a466008047180a1b4436e850717e6135c4c893fe8bcb16442cb82030bca085c10881eb1921179610185930b2e334410481fd195100265e88485270a33ac6888c2b244200240f1848501ba00c4675859100a64fb467941e3890a33ac0bc816f187e4f1c6364009890a33ac00481e302f205bc61893c718bd078e6758d11185600245e8848501ba00c49c29221170a4fb4662400997a2) (ReplayFast.packedGroup 6 0x4c0424a958cfa2eea33bc1f30ced29de1e18bca93b729dc54a832b13b5091e6af82471d552a0619f8a808cef19dc828908298a307fc8ee821f0e4d313e0e18dfa989b004c1f290bc9897158c7274c498ab2447a623c6572b751eb633987ac8b5b16b494748ff828e23fa61cc0471a0930de155901e986b1954a07411f8376047a605c66f2be52e163418c0a930b26140014917a8ba245a065c55f019524ce0208b8485370a6c4994ae78b262b9a43bc67d10ed1f961fd87e4899b0ce42664c318dd251d2554c13915512536081894c89070f0c2414c2d82da4bca066c403019904661ed81189857035c6924c27897e56aa612c0d52be10e36331838c9847042c8eb4c1f8216474a168c10b05a10b5e08582d685a7042c1694c1d821649e23d6c6510f59306e32594849833198c997486b8dde21aa606c6392b6d302e1fd951287e7198c1f94c018dd650325fcc10b2b592fd61f392dc96e300dc8c94b5b82164bea55cc01307d208a487349638426258a554c1010245286620488ca939f05dc0be817f1cc63a2ca2f8df4909321246b249c7865642d24dfc069003602ca4d9c6f500d6013c025806f0d8a1b2cad349ad8c5618c423049a98d8a1b2c28349918e06141a4bbc88d2a4d25ce41d91c492d3451c55445ad80261a147f687011ffe042c2d6495f82b24df44af87030a6d257e0ac92a4929b05d475042d582160b524a1d0ef020d22ee33183931b1e164c86e911d267e22ecafa8ffd266924f62fa91169273004c7ef474d80261d32422c66f06762114a85492f806226421d1cd571af21c2c6b8400d8eee1fcc05f800d07450e2e1b583c30715249e01880e10ec5247e1e5803701ca051c3b0491b825600ac03d808303d250b4a74491782b20f8429f85370e361c5c38e93a7058e12fc9fd434780fa01ec3084133819e1a2c1a391828197004c3458705076a1744a7980cb03ee41ec89d81330a15232e06e88ca922705645b8425b84ba096c76a490b9b3a365412c8dac920f37bc0bc8d5e9207009c015816a91ff05bc80448f9879a0e1a476c0130daa1b845a695ab005d15260b7854880af0514072856502f6015a473c10b055e0b5a470c13f025d033611c80cd0145134623d846f1641132626886b90991236e009808521a208a439048d58026012c87e411989de046401583ba91933d146b084091e7922ee3318681093622ce2f986aa9093493ca5883628a9300c406e93ae89b71b9c82040758f5e224439b4071912a4b82033c4e70a6d01867798d5304963a8a01fc23312bd00f60f98676807701846d84039867a08cc2a4401389b600e401d806700260cfc0f0893911b64bbc5fc40398072136c4d980670cfa23e449e88c91da500e64248039007600fc038803d00ea0a947514849802600ec4e3884900cd00e6009803b138e019c01c8849851e23fa01cc01300ce00e44248d5311fe08bc12588b300cd2126038803b007e01d4152403ba66621241928013007600f408582cf1f820bfc4a181e1139d21269998067109208bc459c67d0026136c88d89429093004c99988fe8dcb08cc88d4067802600fc48f933300ce00fc009891f122e19bc46a884906661b92424c03f11aa245c3378067021600ec01e8fc10dcb3b4c48140678216004c01f891f007600f41928fc1120607844d9891a8027136c42486e5002600fc0338a191205019e26d80668dcb1b9437786ed180225a2424c4db002600fc03389071216240c32cd19503cf22247c3897c80cf004c033892700ef1bbc98840678026193419e8015065622ec00980198dde564a00ac33d12ed004e009908512e5004e4248405007e004c26d80151226235200ac849080a004c26d86590cfa0054476892f045e0ca44a640159092101400984db00ee1bb48968015065a22ca00ad30d2251004e0338015002600640f34849a10a238447343938d022d6a03bc03f09b60e4c192807717ea2354424897784662ae21c9c03b007a0b3c17f839291c34214470494d867a26fa489c913120625263768bb691eb0ca44df48e1821600fc4858949180225a437684db225a249a26dc03b007a042c1978fc08727042c01d803d11f2078403b8fc111b501de19788da807f00fc84284da807f47ac03b803f1366250a039c89d10a249ba01fc073181a0cec03b8325007e516485d88a111c225dc1c989ad129a41d44d448e1864a51643eb82a909b6163437895c091bf042c871403f981a0cec26d8039007e23fc60c88f52b86174c60588391f9a237ca93958b11c13036606807380ee00ec01e8072981b0c943378c0d1da6306647f839311d9303626d86f12b45302e26d86f10b1a0aa498e4c01807a00fc33385b297fb19bc34c4bfb8cc257ba5efc65d215126de37692028ed3419c3b449b3807600f46054977807e26dc88389c692a705bc0b68d2c929b17c4ae144db89b622647d58c1911ce54cc45d44dba1861d1c84089270cf625cc6068952858b136c4444077858a306c162921d00ed184e32691b0858b01dc842897680ef2ff41c980771366184c19a86e9007600f416782c5266647ac60042c585e60b12309d303129901de01d803d17fa30745fd838500ee23e48f58335127a0b3c19d861311930c9c4644613807200f401f8ea51e4235641a78bde80ef01dc0f091eb11b501de60e8385072600e401f807500ee))) (q (q (ReplayFast.packedGroup 6 0x199434491af01960ecc1ce8a01019208e49d1941d08ea028c1f5844090c30aac19d90e1141a01c450783370d9a21847acc853142121862e98a0d141e19bc19a91512b4a3e944ff8a090c921ba498c81c91eb117b644d883d1fca280a038c2ab06764384506860d1422193433782ff066e0ab436a86cd0e42174c2f682890d3221840388a028bdb183450888b506be0d9419281c10bda282437691b0a1c30cec868c2ab2666433650890c7a10a280a862c60907ba0b6442d45ed8c0217b430192a72aba021285fc5531e6d42f617f83609ff314c47fc506b8a5241aa4bdc0f3149d0c3619482310cb625ec186440b8c9e21443fd840b298e1a5a3a6c15b01f21d3280ed225203a48f247ac23111e93f3e7e78f8705520cec98d50b58cde42ca56bc65b15ad42ce1188329223542a68fc907e998b012466250a182120f449f881d50a4541ee31e863508c10e9621e939d0ef20e92801c04f07ba400a83cc421288941de07a83df27a1415e2d58ffea0a3057429b504f8d12529a813c07f2b652fbe25b8beea04b0a241b2501f8cde0cec8b74fb18a1e3ec48404b158a1e2c548404ffd8d1657da18ac16306293fe62998fdf98fa576a7eec33b20e93f363378ab69dab1a2c76a431382c60c4c86290449f8f0cec6824fc183ba07f27ddc16d1c053ebe0d381ab019e1582659d47f19653e8607680849f3b39fc78c85651e2d3d665038a0d261240fc8404f5787f61a1c230468fa5da06c40d580eb0109183619a860c881f029c328823107e2539c0b1882710561fec3d790bb081e094434794d09e4f013410f80849e43380c0b68e9c9dab033c8bb4ea99e5254947974963828e258a752c1631cbd3a8611890249d23066c0c283629d17125c24880849d0718c43158049009e119a256c4ad210539be95e8f709cdb067c1b04e4f88f611b45154a259cd63ce450bc1771aed27065268a1708de28923a0c217028e270417c460d85fe1bd47d2862d1fc21d04999872b1bae39b41698e4f24121c9c4a782250c1a00a49c54e6d8daa0ab44a790269c9f375c9c8891302b200a438181eb176a020c6fdc57b0a6d375e17f92ff059e244c9004dcf867e27aa6d8cd5d1bda05e47414dad8ae23ce22cfc24b0b3e21226cac07d01060a926b8cea922863c22268c4d124722d2a268c4d1162211d45854d6b9caa399434a8e6c9acf033c22b4d5982d64bb243ec32710f93516381952f0e3d34a6319862b266d341619f8a669a0700dc01a80311a8933f619d833f158d2ade0b19584956b4ecc9da816a9537020c03f853695174ed49d9816b2b5129fe85d88a12ac921f6118865d10f929b62cf83cf24c126f608582ab06665022424c9bd14fe0d0c42449bd90920cdc55b834514da0784154927d156a0c9437a9151151626f454d4cfba0ce440255bcd03156d278e0e081c51245212667d8a7f1536212455b86ef21c2515a4e7c2ad03d5212667e86f519f629fc19d89e31a0a0c944e791511091341667d8a7f06760cd47924d03a3f6278a67ecab503c229fc67dd58f156e421454d49fd8a1a2f020e5c1cd039627f449185310afe1ad24fec1cd039627f449184a3246d0c46119833d062115ae2b590b30e6d1e9e3d3810b00fe088c16482d2976b07ac17d952a863b05ec6a142b38566059c18e46798cf2551a3f6c6eb1769168e37487ed107a168c38781df05e60b4267bc08123b11eee112822b05a90f8e225856085270f8c1b983968003091406c820d04ba0a4c00087ba99d70b4415681f899a304047504ccb827e0f1c26b8106880f193c428840710ad148e09f852321f623823f0c5111b79187e33884750fc1187630f861d234130de504832914b1271e8d98ae8937b553457449a7865e30da4b7c159279d252e1af894184420b4248ac7010bda1bdc39048fd87b2113ca0948ef9f8e3e9246cd32d0cc21c042f8911d06aa409a462c163138d22a633086b090673eec9e245c18b823fb23f0c56710661a5a3eec1c5038202123cdc28f2951094e015812a830302dc05c8023246901d61978253066a0c9403a89410fc223f203ac075115223640c087dc8c431934185d2512101060601880330c361cdc44488931f0e1e6c83a830b030101d603a86210a7101d632d8031006a01d20e3cd311ae2135c6b541c38386071c0424815a15a41447dc47998cea20523cbc0f305491aee37b85fb299651546328533199519de19f867684a7231412989bd0d761e5c1cd88ef23d6563c9818915066e3e544a54797864e23ba35dc253137a1e644b786f1134e199435d922d07351aee35d86b9006200cc0b18181269a1e5a3ccc031006633440c08799101625bc25b94f499a305840b1895d0735332e181872684a725bc12986ef096e53d440594fe84a7231419688ee80eb01d41294cc982120592663c1ff0402020c01683b88027004c98b4cc580263e7265dc013209d248e0098922964b004c5924cb98026521a35ac0130d6932ce00995e8995b004cadc44b9802612e21d9c013076532960098fae9947004c87a4ca18026505a64ec01321a1326e00993a4992b004c7ee49fd802627f2649c013266131fe009913a98fb004c8af4c7b802644fa639c01320ed31b600990e690cb004c4324c678026431a632c0132199318e009907a98c3004c82b400b8026002a62fc0131ff100be009802e810b) (ReplayFast.packedGroup 6 0x34e28f7c13b028e389a6cdcebf0b6e3bf26c4cd9b1b1147967198e1905c2389a8ecc2ff05a1475e2a69176a3a71dcc6ba51c59e6e39a40bb8d74a3671c748bb51af9d363cdc0b88e6891b703cc46d51a1804e222a34acd531af21a546b6519580de01ac29e4dfd9bca381434a8dfca327383c73f8e7385ca39ca6d9c13b1aea36cc6df51838426427a8bbcf6f1e0e1a547bf51659a22244a8afc4c71e15452e1f284b0a213042c39050e781da236a83dcde50d2a3812829c9151fd9410e74a8dfd02da3992809cff11cf5187630e8e9a9deb380474d816d1cd13ae66b58fc102da37f2485c5f90109096e12d890b1d723bd27f8cde502da39527e0cff11cf5106e8e7841a9a7f008c69f4f13a8ba3b4269fd0e7035134de69f8d371ab605bc72d4d3782e234da71bcfed1f820b526bdc0431c6d34866908d7a9da318b431e842e886f18b431e8436939f273c1694b21a68e0acc59049cf939e0b3a761c63f22113ae612f8eb89c9332841694dd1a68e00ba6e6c179138136060218d809a670f84a514d2b855a0b52437c07d00f214ea30ed0431ba205bc69545ed90de17b430e8d331b9934de0be8d369a7f3a0469f81771c913b0669781791b9102be05790089c9f2ffc642425b84b6242a6dbcdb720f5371e10b8147202537166e38dc51bb1371ea64817d02f634aa6e2d4c51a7d262634689889427371c6e249c18d1a27047278475142526269b08988877b0f6c1de4d2182f23482750d3bd035d387e70f8f0d05da3b02435c86b0fb538be0a0909e96a3054c9de442b96a210ac5f14e0b8736414c5aa45e5828217926c9c047008a01046c94dd5a2ca0fa48af4d81808e36026e2ce0b1b8a04f46ea4e25840607fc7504e1ba2ee04ec0a38e1b0d2a3892710c3db2295385670a8f131c5e0b947684e159d8638841708e149d870b8c1768ec29d8b0b8c1768ec4899718cc26551778276051c7105175811e43ea8afc6110c120894a8d515b81ca0f4c87c513f806e039489f4d9b81c6366a6c4cd891b35369607280d71b49454e071941e9b8f05046e34d8981ce36226d9c089201202f43cf828f1b6544fe1e590f8a27711fc84e511f809a086c042494788f611d44a350f18c6608d49094fa1842e43c22d9c0e101ca350a15bc10b0c5618dc15b85b29ee7447c63e4e0b8286050409c8e0a9ed701247d04a199caa354c50c8efa9ec301340424d879b0e3dcc1e48f609b0f0f4c1e28f6a9a77088411382ce9a3f347c6c380d51a75371e0a3813b1b8d39d602480e90109366e73a92671b3544e6110822705a9347e06e80d71a3d44c64d08920a25b0fa429e462f8c5e190421a511f8d12540204ec239013a0a026c4c0d91b11445e7e08fed05ad44160a081b49b0301046c04d1d81b2037c68e50fd82a24ef287dc0bf0ee24a2a87ac1892851078e02381e2a1e30f549c050ef81ea12c2873c1530269247e3be891ea1c31bdc7de50d18eb20a7422b501190d249349494f8d87b613bc0a9853c9eb3135c4c64ee982ba4f3a4a5c2fb12953b1e6b88fc68ef318b431e8432890710f49ce877909053af607087550eca1dc43b793c508da02aa75bc10b057e1b8a750cea11d6e08541038ec69d6f3a8475b820b1dd13a86104821704263af269ec1d72021349e94e80b4817b06d487880bc87174abc1c54c61821e5602625d4b10166199c9d1451f8a3e2842602cb2507d246ba5c7c21b03f12c868f7802e95bb12dc62548b5896e271a437c5ed02fa21ba435ca6108f611d45b14861867e2be2422c0a724751d161a193468d731ee48ba80cb02660a5c7c6461d82ea05dc69345ed9a7a301227fcb8f1642133456e440d9ede35d42048f5a8577368421e8efc848f083c1098ea280c301848a18246819b0fac99980cd03bf07843068a60819b18341f581e10c3a22647d5889d10a21fec41f866f0576077c15686cd13ce1944a2c86b90fb617b433281e9019a287423d93090d36174c124840d2425033615d85ed09fe19941f581e10c3a22744f3807111323eac75081610ca20aac807905910a21edc99986db0daa1b7c37082b7055a0abc6308a3b224a28b406685d3251a49bc5fe879b08d20a244fd8433068a1a2c9d193d506b903360f489e7242632942149105019a18ec4fd928f0b9653ec52e45ed87d607841538a570b1a17b235cc745143a3f8451d922314ad18764be83ea8bdb28ec3788844881b0dec20644dd8c3a55fa1f5c2ab07d6284426e93331419137615585ed140e137450783eb142201c498195a513fe572450445ed8556434450684dd141e0fac50880710d9a458c4ff95a514123fac50144dd85560fac3068a1087d70aac03882a710d6280a1d9d0a9073503260f98ee48147196c11783f50cfe028c42b88271122402c35c920c81471af435b932a80e30cec6e782ab067601c450780a30dd6280a051c33b05561b348708a0d00e2283c0518a050192281c1d991c314210ece19a8745140656944ff8511263e2822064c33b0556028c5028071141e438450686d50a2a420444d85ed102620f466f85d30e220e6c17184dd235d028e155833b00e2283c8708a0d1eb22184155833b21c228340388a0f0cde1b3419a80a3140e1d1450194692b4a27fc14492f71411028e155833b21c2283433788b5055a0abc36f86d50db6420444e85ed0ffe17742ed8a090736)) (q (ReplayFast.packedGroup 6 0x5e46bb4dcd8aa23bd26e1c34b03551cee39d95809b6f449c12c825d1b3136d670e8db385c63bda1d2c3c5074936766fa8d6502e6398a6c9ca2d1af707845004005800a35e619a85509a3b3eec7354d0f86d60f0c1d34ccd878a427a656c1791aad329e91b8de4980f301c74f4c53a5aa45140d84c2790d200343c54c079af23814ae28dc295eb04ec0da4a778c1a15424f6c10926ad24be373901a91ff38044348e40855b4774156479b8ca21e6a2d6c04d0b5910e609c84388ed703c495e46939b6e4cda339c6351d850ff61fe95668bbf1a0c2ef45d58802309a2a4c67323d9142e8b18ca6800f00d400344ef81ba24ba239c705195911262758f7c886f0e6c2ea8b5480a705bc6034005800a0b0c002815f086e001402980490a5a24e430680ef0e3a41ea029c00506ae014c002815f0a92014c8d9800480a70014224949700a5113e0d79493022a00ba224c00502be0f9429f871b0e2e014c224844f032e1394a968f511a26344498e444f869206ba224c1991b65014e1a49364800b00140ac8053086f4a6429f83e522ed014e47f8005800a4b5421b4005800a014c21b93590d1a11249aa868d26b210dc002847308930f9495a853f02ba1a4a002c43725aa001421b834d00a603c4297852d089241ec7938f1d1ea20b847714449800a10dc1a693590a5e14b4346897921de4a4c213843b0abe4bb40d8844909de080ca1486411fee01d44f68e011e3a3c1c6df8f670ed63d6a002c43726b2113c53b852d0a5e39d477a8e9b22ee380478e8d0f0a1649e41128005036929de9ac844f08e73bd46c48e9b26361e743b880511ede380478e8f0724f229dc019821308e6427a227c43725aa1a342968437256a157c21d90ef084e25e407a87030a5e4d640d4804b09de0214a1486411fee113a53bce6924d236fa227c075089e44224f6c047008236d2227c2031e4e08946c9844f1bb239f46c58e771d1a3a4c3b5c14301b229da227cd9d1dea4c6c7008f1d1a1e0012029c76b0e5610dc30693b100a6057429f83e507c2473c059924f295e0ffc334864680a718348c784370d1a2bd492486690e7a1b14365844f22224da42af83fb085e0f8402989ec889f0f9495a844f0a7e157ca8c4af58d1a463c30694e126b241f4349c55f26be06a2285c0e301ca3bfa21bc693086e142c0ac833523ae4a6447fc7030f1b344c8b2476d808e35ea349c4370a160564269842d07c24adc29f87030d2510de28593590d1a0f9421b94192296129c077855f26f206a2320c6370c82119a21bc50b07ca0564269853f0e0610dc349c70902b24de409580ff15ea244c6298ccd027a04bc109878d05f110dea2e84368c3f279c0f089d68a934a648bb450ba6c223fc9ac8d1d0a161524933929902ba37322a4c42d07c214fc0ae81530c3a201474d8f6f1e3a3c1c6ba8e691c8211fc10985488a1723fc9ac8f890a5e14b430f88ff26b210b434981910326062c285868e8d27187c1b281a51ef9187e47f93590c3e3e24202842d0eda0f849f4461f91fe4d647c488ff22ee4ac49ac84050eda14b4964852f0a1a0d340e282831e4e096c8bb85d31ede3c1c93291d30d26187c4f946038dee180c3904d1d91fe1a348c7860d1a393e267b7926513813476a70917691ff4d649b088fe8a171c0c7c487210c060a4c28548ff8d1a4dac82584a7080a1db668e8e691d36380478e8d7527be1db447f536b87ca4d9e07c84aea6cb069c27581ac92ff1b9c4bf53599efa06249ac53618abe3df29afc55f026213bc8cb853e8a17014c285507da0fa45da08fc11f0fb54d660cf8364a6ab057494c907a906735d47008dbf106639029a7cf1d1c820b947714833906621a26d9cd1d1b653e2638186cb1f12142a6d9d52d1d3636cc783534d9dee38741718eea998f170c663504b81de412a99bc63d0c6a118a998c3db07714cbe2af845ea65713a427881aea63b01c4371531ba20a06d40a38de6a63321a43c2879d2209385e17182e11c2d4c5e7698ac2a6230fa438a853aa61b3c7472082e31ea14aae7b892ab1e114bee7218f1f05c63d4a8e9d1d31b7d4bce34595732869367606b80e31b3922c60f088b0a07f40e481f8bfc941716542c9863d0c6a282a13fc62b0c6609fa977c1470276388a733ce671bfe05b474c40cd859e033416942ada51e080415682d0a5d30fec4d6842e996f50ac6e24cb58cde4ba434d4af5996e32d44894aab95ea0a3c55552e1804a02ca18fd1cf063d4b7674d8d7502de39a295ed35925994ae6049810f02d54a9e17f8366a54b1bd47d2529387ca15fc95a524d81b6039c6d051f981be03847804907920e3a1268fd24d1f81254e890895323f2374a68ecd1d1a3d4a367ea904aa51705f40bd8d2ca51315e42534db39b66390293cc141028e37a2933c68d094e475a932ce691c0205cc6ba4dcd8d1a129c6e6526187ca10b2555c8490baa2aaa928c19f06c5493634a81791bf933b600190f9227e0f0c676523d82be14da91dca9b054948e606b80dd1a452bd657b85d515e948de0bc8d52a46b50ac1b24dcd9d3635d47b78dcd1c0139ce7398e0ea45b076c0fc4005800a3aca911c16d02f6397a6cdcd9b1e1541ee2a891769d733f046b58eb902da41ea30bc6ef0c2d31ee36486df0dba31ea910d02706cd34760718d1ca43305cc0ba8d5ea41f4b540d351f982f2) (q (ReplayFast.packedGroup 6 0x561c57e4e3188a6069422d8f451cc23d247188f4109ae428280dc33d13e53fee5e48b4f109f058c4274faf868a3eba7fbca5113c2281c85a8a4c9faf2944a0289e09f7719bc43848418a1e291a419c83314750036420800c9de300c47014bb9842e4a82419c51514610f8e07a8832801b3df474b8bb907c6068c00680fb06c205441138db911aa46bc1ef813505660bfc28f8f372a963582746c07105a52ee61f181a306c50f8e7be800d07c6069c2b084531d2d20cea2291cf25390f8e74b856107c6069421d800d1d1a3ddc72084d71ecd12e63538bb8801b00340cc8f7c801b3df474b8833097215840ce819f07c610ec1b08ef106c656d41e08f3f001912e6087809302d61d14a4b948909723072419cf7d0ac2067421d8833080a3e846e291d29f43525c74b48339d2e3e842b0843b033a0f8c7bb8e411ece135c4194fa19bc23a5a7c9c4d7184d02be06e80ae801b3a6c7bb8dbf1c823d9c0a480d7036a135c00687a29f130cf47c94f5b941a298c19489e49e7f3cdc74d817d1ae93bfe74d817b1c013b06a008a469ccf0cec4eb4e478c9a19444f4407380e640e2706c0d721f5380e0a58fa09bc303d494149699b2a4aea1a0c2370682432a439c67707350fce331868307e62e149d1896910e5362e90086d51f6d35868b689dc9aa30f7c1ec83788faf196c3eb428183ee0a02693c21d2459348628a8b4499e70ca430f4bf39ab630946d44b7d963607845be4aff9592078457f470f8dd21c3a588cb1116962cbc5f2c66f2aa12f8e3379584973714645cd44a18942126c0424bc383b208849094a6d842229b25dfc0d722e92ee607a94b490470fd441190828eaf1d5c8a44b838b1a192c8604b0183c22d3a577c6310c721ac2284c63f0dbe32ec2844097a5aa02dca22809708c52ab654e8a608fa71f4c8a28e6681fb128407e4aa19d82383254ec1e114192a467358d7702e6380a545cd211b1529fe94e86b094d335346f081791ce1271e6f88e6102e635823a8c7050ea126e60f08b4a93030d0c0d549758c6a18b48c086aa89bb12dc26e497181ea349a4b6ce391c8a16dc70c48ff8d0a566a421c3e907ca1aba3e5c0e301ba35423b4c1592a611cd61f483e50d651afe1f092608d3b000c1e783c319e5195e55e945916c110c6331843084af183412b85511a211686024804f08bd112625b8ffa853f3d9c9738ee284af0cbc12b429985320a7c0424265a16e0e6a12bc25704ca14bc296835906960a8c63282a11515095e30682650a5e14b4002825717862cd44ba8c7d15d62b5c54e425784ca14bc2968005064a0d641a584490abe095c4e58c7d0d39095e29787030a5a168432b816126ca3a7c37b922704ad1a7677f958b17391126132852d0a5e0d2c1ac949318fa1c0c00283250d3a05849b2810b1d3d095e12b84488d3b12dc9129067112648bc77f89c68caf12dc79f4617a30a42c2218c4310d61104689486530821180e82e90610e69168635f861684af12dc37785a104ae2edc54845a18c363f5a224c257164d099619787030c064374489860d04ca155c17f870909a63c1c7008f1d0426050c17c87cb0f0a112447f42658c0614bc381852d0cc644742d0810b05fe1c8430385fb04ca195cabb84a1198a248c793827d12e242bc4b6465784ca1c0c30185a102160bfc39085d30cc6447486e89130a5e14b419286570d3a1ac433587690dca4c5c5344769873642a45614657940627bc56b89dc84cb180c38185a102160bfc39085fb0cc6447421f860d064a2a8459c8b83177e2ee43b482310cae1284abb8aef067609922d0c6030cc614bc381852d02160bfc39086070b4255dc2508cc51e4e508a2d0c5a11302180c381810b05fe1c842fd85d30dde198c88e90dd122614bc29683250d3a1ac433589b919fa210c1548bf32b7a2fcc3eb911290870e6c53e8ac7108648fa4dcc50d245e22244498f870eb643943a4469d8c0e198c86e84a10d3a248c8dc93b3003e08fc32384152a4249924c0c6030e06042c17f87210bf616843778663087e437429783251302248c25086b10c7219ac4dc833700e20d9496d829323bd26e6723922e930322e4461867b0ca646c22d0c6030cc618342978703064a042c17f87210b422a1c4808923094255dc539883984665784ab245a18c061c0c306810b05fe1c842fd85d30cc6447421f83250ed21284abb85a116aa2f8c58090eb28b1168638187210de2195c33184a10d6219ac034860d0ba6278c1b283370aa252bc1bd85a1208e20e23b4c52f0ed109960f9826528b11f5e32988488c070cbc00283250a1a180c3eb81b314fe260451c8a9d0cb64bc47e7888893031bbc4c089b894ff2cd45a58981a1ae48ba3ebc2ff06ca0cdc3eb8981153a2b5caf249b9976e2ab24c0c6ef28ad1f5e59a8fa9245d180e306852f0a5a00141928bc31576260430689cb16be1c0c17f810b0e42071404286030bf20aa4a2c8be516061f5c37884b723e92606306800515762d7c17f832506ca18341a28b0714fe51623b4c5fb124625844dc890113022084892867b07ea1da277fcb5f067a2c1a4d5d1e7135532b66568de89d8750ac9074dd99bb23a72002c33500093a7e02490e69d27154c96e4e8d9b7e390473492771d350ebe1d7802e9cef0b8c6f44005800a0d541a585c909d638162a8930c9a3b34748904dd99c06) (ReplayFast.packedGroup 6 0x3a1c7a78f451e7a3ab407292ef14d91d1661d8c8480a732140298c688e374dc463c47179bde3a140b68e5e86330c64352c1bd12b90c66306855115363f540de825b06321a944b7815927ea50b421646a584b606f46e6431994fa154458880b9063218749bc8fae8d2b405c1414693a22a39ea284c6d525ad0c660b1871a837b004c0de88c10d261424503872d19761584519908514a24cb45fd83192822153a284c693037a2304009819f02c2096c154850913e63f5414e87168d2706f451f86a5149906f6009819d033e096c5bd8fd50ac210ec34993b70332183438b8551196e0d54a158a13221a2a2c5508745037a4f12349c69314ee004c2b093b71faa06640ce819f02c2096c30691451b8a44345458aa10d2a09543dc835514261d1461281bd81aa1dc43ce81bd05c639f23a2c2e31aa91a5634a88608d2705843068f490d2a1a4a38dcfd70d2b2f8c34a471786ca1cd449c46cf8c2a1cda352c16117c51a7e19787448d2b19bc8448bc88a1355947d68f88877b1c5c1b242779e4239aa04dceff1e6d004e12d860d01360cdc1a1827721ba0ef41a7834b05463d245bd86950a121a7c2f6896f02b204ac00991071bae00a45da469fa5aa34fc8a3469594a228fc503950f146514263068f49276e0a8c8a2834b1b610ef613b809b0686183412d8735077a1a5429b815302b21a7c284860d20951a7e0d48a4b087e492234ac325254d0ef613b873501360d0c306825b16f63f5449c8367064a0ef4284ca51147e281c4728a32877b096c7ea93b70c1a15443e9427781360d1413b8fd5247509de12d82770e3a0d9c04d8343068a0cdc1928fd70c1a3fdc7fd83018c9a1cdc4448f87207109de04d834304b609dc180860d0aa246bc7fb430195363f5413b809b06860d14306825b064a15447eb917727ea3bd47fb4277a76e026c0cd827704b60ef41b3815f06023f5429b8b25232d0ef6306809b068a0d0c0b089a10336065c13b843b04b60c941a48fd515361a4c0858721228a1c0468f81ff22961014a968c072326108c20e8ca721c22aaa13bd28d05fe026c1a183450c1a096c13b83bd14963fdc08587210e022be427fcd6b1f8205bc34a43bd84ee026c1a183450e12096c0cd8d8906ce0c9408587210e0238941de8af91f82386c0de87a10f9a0be45d784fe84ef026c1a183450c1a096c0cb8db91fee042c75c8b910e41026e12d9493178e026c38c871507d21c7438d829d0d524374352869f18ca054c0d595e71416146ca9040d19d4206b204dcbc704b6524c306809b0e360a7486e909701a2054c0af81ab035e0d8436786a710aa33f4284831904ed21562ab8f4c8d9f096ca498bc701361c6c068815f02a621540d580810d064374505863908ba146c0b5890302164eac08e46c78d8e1b3c390471b81362f1c12d8b5d02be1c5c38d8c551d3e033c6ca4b5d81362f1c12d8b5d01362f1c12d8e29035a033c6ca853696bb054cab7902681a30a846268b5c81370bfc5e3825b0c1a38a40d581ad02a604d46dc80ed0136008c08b832301a20a7496a8ff72097154430e4e2996a24bea62ac1ad21fa06ba5e3c2ff04b60d924d0c9f31342281a12dc53505fe096c1a18e2897231c0457ccbc715f22e4433b8b0295cf333c62a82e515cd38a629a860d04b60d340ca8e28861f0aa41874ebb84ba097c75d4b5d8d06168431c8b5d0d6918e631886390d55411e1f49050a03742545a74fd7949a2d2c7cc8af89e1b042c1698ee98daa1c8212dc25b0a6938a67a48f3884b7096c464c60d0b91096e464825a99c738cc78a82e51dad271e22b909284b714d42b0825b0312064c0c78aed0c1a338c2a98f49138d338e30690511dd215441ed92e896ef3c3471482e51d95271e7918f0f05c638aa12dc25b11930f948284693978e2f745d688e51695096e12d840d94ee14d212dc25b0ac20d640c992f307b6414212dc5611fae096c4b7842d06b2064c0ae8693138e2324956912d0e6a45dc2068b7691931c5435988c8938f244c3968cfd19c52326216871522ee2be45bb833f1191096e2b081891fae0d640c9901b04b614d438a86b322ee293457c833f138d096e12d91a320a1406e1ac868704b7096c54d81fe84b7096c93289f29faf15840c98fd701e2057492783fb08c22a6c5924fd78ac2064c22c924f1dd24ba27a0c21d222d2fb691c80d51b191de61ee93931e4d1466001837b0ef10bde17b851917d90bde17b8bc49e632a1428a8a7a9e57020403c84ae9d032cdc28a8b2c9cdf39bc74e45ff8bfe17f404241d983b25182718c08b011e348a4dac08f25e905162468683278226d2091c145024512e635084b899974cd4253400d801a3df2060ca51210a28ca006c0c11f8a00340608bf38c1a047a060c00d018225745f992d51a6e281c2b081a1019e406c7184bf39e923a0479881491cb636a406b81bd0f3a1dc493484cb88761582060c19d02c200340cc819f09961d142b0843b17e63cc47408e2b1b523c8c0a480d705da0b8c0de8ecd1e1e1e7410e877103f209540604bf397e647ac551cf41065a2a8cac38a6a97e728fc8f5958713e5132e0cf81991e923cc47408e2b1b523c8c0a480d7037a1e743d08771103a332c7958cfd04aa03045f9843b291250aca4b91a9099652bc1414f499fae29f67a4832d065629f27a4cab1064e2d3a7a0cbc915fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8846dc8dc31bad0c4e1b384ff064a0c4c5eb46578cae117a35dc0c728fe195e08c81a88c4f0ce42ae85890a6216840b08903109a222c3ec916117ce51fc3db866b0176066c49c902524b517e634387012a0215740e48619092e122c24889390aaa16142fc8c9a8c3315740e486870e0254042c385890aaa14c43f2893918e617e62fc91088be706bc6dc910c8bbf0aa44f98af2802f1a0c2ae87e50cc612542d08c4f002e425a18ec039063a004c24a855d03924c042aa85478bbe523c6fc922925aa25da2a0c9390e450c7601c8013063a151c5a08541159a52cc58b8a83065a2cd437792028a832d040e4855d0cfa0cfc59a86ef096a2a543a4916f1136226458b880b20b2225424585410b1218642868fc90e65151e2a3833b05520cac5d286ef23c63f622a3c1c90aba151c06794b3068a188c0d78db9277a01e42aa87d28a8f0cec19582a92b3a513a18ec0130072268418e8b2d00320cfc56294b30c4644d4587431d839219bc2ae862115165612051c6ef0dce2cda01cc547002600e4051831d168a2cac25d8945053a5774abc834505fa0bec58d8ca3220255dc35989c7104e09fc2e980c521723c9c85685f307350c765a395dd064a0bfc1bf95e3105642ec0f0865681470c745a3829d2bba55e41a2832505fe0bf4160810b0146189c3018b1e8c4f470c55589b716a50c7690581630656577417f831d0f663f9c939431d83c22e2a051c6850cbe17ac94a953711fe01242ff4039814600e45a284bb15a2215459542618b1a0c7201cc0a302c609845c68af307ea21dc01c8327154d0986130876d20ce227c19d908284c32b845508f988147098431386bb163e2b140518a7a8d77492c8e18b751651189e19586030c4e2e2c56d86e704660cf446246278656470c7cc8ade84c3004c2a391fb2496098458f8ac507ea0cfc841927f11321af44e68a7a84c347ec13084bb214649fc41390670ff6224c19f862715921bb44fa8d048c4f241488386bb14ce0dec55f865b108909869258ac109760cfc3a4889d11321edc85c9059229215045858627093a22ec1cd81f3225e51f41304af983c22f1257bc1e116112ac60f08bd895572c643d98b0a954707845b147b39f721ecc9204a7d810a319449e464b83c22b7a2a3c5470c962a8c5c68bd314fa2d12551c5470c962a8c5a08f75163d2a8e4d08b89179e29f6af19067113e3f722a3ca7d0a8e2e7433d8b5f20aa1db22a3ca7d0cde151c5ba8b2a8a8f19bc3a3889920b2151c3b68aa1864e276a2a3c7471132416425d81630a8e189c88d4a7d8c96482c1cd86750e8e226482c90a30e8e1d7c19689da8c97192c53e8b8d0cf62d1419d874911324164a608ba894fb29f45a08b890656180a53ec64d1342418c58f491583c22e9a427c1e116e5192e325801286ff0dfc5cf464b8c960cdc53e884f165624548414a8b82e23a7253ec345066e29f49258749113241645458337068a29f492587491132416400c90a316392a2e8518b2694fb0aa41958fdb0656513c535c32b0c9a40e400a8899112a4be2325c64b14fa29ac49a8b2a94fb47ec8e189351651104e7e7944b082529ae15489f386760c5248acb811131215619f927e88231634208464b90aa192c17f89148c971c040e4810b217a0bfc904919f0e420c941b285330ba60a247b989f316aa2d7c568864b067e40fa4f9c2a913e60aa433d833b24fa3b4ca25903f14dd27ce93e8ae090ab0724380810b217a0bfc904919f064a24541b28533244e3dcc42a8a6b14fa41844f94a7d8dde1bb45984a6b963a2c9c03b8ac090ab0aa419d801510aa3f6c5754a4daa4e22342ef4543897625740b08542818306ec5d640138026030450dc60d1009261e1e9898693ab1a1ca5240c1802603024dcc1612b0d243636a8722863b0fd481690a28027004c999831d068647ac5768161154626e44ea890d17912756846925293732ac4535867d21292436486888924a62bf24c3c0db1f2e49a2009c31d1f8a0c7400989b9130e2e847ae8551068627524dcc9b9063a19bc46049d585560cbc7db82b3259a00324dccbdd210a2eb2460ca1b12b90c765f9831c8edb058c4ea468f819e359c47f431d863a2d3c8428b2e863b0c743b646138d0a0a749e1431d8c260c7400983451181184e52689b90c26004c18e829d0d0a0bfc39383650c0a181cacc81c10316064c0c2868e949b004c904831d863a1f6a4f9d1290e66196c42449b9802623040f087da91830cac90488c115ee19d47698a6a91830cac00a90c928a10c4619e957d0621184e46087db137223043ed861310a62d3a309c8c10fb62c0446087db0dce0cac30948c191822d2c3378a7d2035230646089f317ba2c0c1958675212928fe44a832b25f923060098a3f16962d3c8408899112a2304a914a3f802627cc5ee832b28ae1bb44608bda93e71db44d0c66f10c21d1a460c10b0e02471a430c32b0ebd216625a885890ab3f3c44492fc8edb0cec7fd46138cde184a37bc7010dee4c3a352c6e7265249021f9c639085d0c760f08b3b23862d3a009c0130a690c660ac8e2084b705fc18e40138c1a004c06041bd855221b2009c6a50c1a004c2b083190aa243740de94d3091a3c4c1f941bd84b606f454d8fd516f61a3438480b90c3a34dc9bc896f02b24fd416682c31f5e14dc4918b251a061cd43b68cfd0696) (ReplayFast.packedGroup 6 0x5dc73247a782e2374a3bcc5510e8d1db60c192fa8e8f380473481751e6d0c76955831c8e0f1c1c780473b87063bd2325c64b15811cae6db8ef71d7e097c6d046bb8d763c6a383cefd1b423bec2418e54840308040fc46cf8c66442a2fac6810bea47da100c93d040117e67d485f88d8f37440b546c59c3e0b8c1708e128d7b170c89e46bb9c7e0b9477046739d8a385c71146699bfe05fc6b946198c32395a32bcf0f1cae05dc6aa45f98fb6490458045f58e0a3e9ca8085f50fb9168610985f8875f16841d7845e8c4f1b1436585048a23356c2888e5a8c473c3c6f381751cad186670382e51ca1185e334948889db0f441e28f6289c713b427145fd8ef2170c1a345f9840e377a02ac81d00a917de2fb890a8be72ffc63c45df887a309a2e8c21d202d17362b290a086e70dcc71545afa68e4b1a2a3c3d9095d150672e8ded02e6357220dc0f3083514460b98dea89ff37a472c81731aad133e1ec9418895b158479c449783c22c32231caf91671103e25d921087630ec4162c4bb0589100657b8ad0877742145d243b18d9e4252120c18f04810dde7158f0f06e70b94766435d8662005a120c18b08c5031e009801704820d0c2ae81c929260cbc15991c9047a08ec01790bd0c8a18fc31d8633055625748f5872d12a2031c3838c1f0f4e0dcc1bb8bf908ba484c24a84910c21031ea4983b10ba21734233845d0da6031ca0d8379253e0d7417e90a4812f1a0c96a8df9012d0c7644b8a60862300b41dd4241802e47ac120801700260c741888b8d15e60fd44ae81610a8a0cfc2564311aa2a0aac0e4834323920cbc4ae851b06c618cc31d823b1296058417e8bbb0622319465186ab0bfa307218ed51508022e34579831d17ad1006a8a88c0863b2a9c328833f045e0fd493f86bd1f1e420a188c33f1241090600b91eb04810b7e37392ea8483005c00981c906864724197895d217a08b40b082df04820bae17585c684832b6c54782412ad62e2a16fc4bb238641148338893113e0b7c1fa867b21060cfc538865b13ea1adca4c42dfab0e2b7a130c377277d096e24e866308690946344950884832e341968a8e83bf1a2414140178026005c01c81df04a24ccc5a0866f14f6098458780a70c1a096c5a18ac5051e2cb412092f701720fc459e8c0f1fc20c943d642618aba07248b842518026005c01c825104b71a2c067855d0e5607241a286232ade03443398b51022a05442c2873b06c1094600980170072077c999855d039245c43068241017209445668b35162e2a0c1f890910cfa08bc053865d181240b2128c0b90c1a072413083352b4a0b7c0538d4304b6357c12881711a710b7e5868b190fc22c4a130c66f14ea554453c41df8072005c009933304c2077c2ae81c922e219bc55b860d03c22a942008b7284c3077c337855d039245c4306824101722adc5b28a97014e303c43e4251a9864a1c1b08367068a409a120c86f22f900e601c82510482130c58f42418026005c01c82410c1a094449a8b2716521d0c33084b7161646948808b23104a1beca884251965a24d458e42418026005c01c825104822c7c43a8b2c848309842a5866f0e8e226482c82df07ea449459b8241231e2cc2120c66f0e8e2274428883f048229e216fc66f0e8e226c41e881309762c7459486eb0a22526c16f957e84c319bc1308b5907ea0fc4585425184a219bca0583f520b609865969551161d0946337940b163e16bc58542418ca21ba42ee8241170500e600b8013062200e4306866f24560cd498195a50c9251a414484cf063a103c193823104a2213c0f0826116f1103e42486f1092e0fb42378385186a1ff43fb85dd210e1db4552431d863a0c9c2078aa2899f3f3448a449783c22a3218ec1e11525094618e825088030c9c20743398b1e185a01cc03906231834999833880731d0c30683110cde00e42008f5f29cd100656c8ae307da416a18ec7b120910c463378311063a193c192833d04663f84200816329b21adc95f4401867a058c1f88fe3152a16345d1431d867a058c54a884e8623058c1884039956e2b5200bc31d002e00e4009840129662c6c5a2855d03920d143118a872ade04544a292c70976318caa28aca88030c7400b801300722b442ae8497091610042a38b5e88032d14267839b08022d842ed90a888030e6c24581c9168a25142ae8589067e07cc54a840102c244bc70586bb0ba6199c63981e92879133e2458b390cfa15743439161073a0cfc30c8b61099e464224bcad1167255d458d440190961d74a7d8a8685033a146af816f1cbd005e01c8013002e072420094b3019e15742aa8345288a0cec2f94235846a0a0212dd5b104b6241a227c10b0a811006067855d2116100420181c9068a188c963844e885735d479b817f1c01005e00b831d0676058c57b867d17762ac219cc1e114c10c4e21594ba802f004c01c831d0aba17e400b84970916155419d82a90bbe0c4c11981f30672314477143398afe14cc19c84ff025600a401182011ca239c40b780b51a9913fe8d7861d064a4924a3c87c486734b1c6f09287040229a200bc01300720c740e485f9002e177a189c31517a5005e1198339055215742c38555002e16242988a0b0b42189c35d893918e6195c18982290ba60d9c19291190fb242e4897882917a50c4e363810b0e424b5436a83132272)) (q (ReplayFast.packedGroup 6 0x164c2ca85630a5215b44459431000600dc6438ccf187a050c676490791fe164c2ca884b04ae222c38e82c100a6000c1bd859123fa479c8ed8a5291ff212c426c56d1a2d003e426800f28610e661cc8c7501be2fda462c00306f618b42cb8223242523061cc8c8101ce31d245bc8c3117a0e1445b484f909e000a44bccd519b2261461940938126323c1068c9086930d248378c82909b011c0208c208e8b000c1e583cd19f11c7e9c193728deb000c1bd914d21b22772029c6f50e8a014c17f86d10c6a18fc364871f0e42278c242804b226e0d7c0ca8ae68e8b014c37a86d10dbe16442cb86c90e8a0d6c390894f05a11d1631686350d620bfc38fc05310961b4436f85910b261b2444b872080a71bd4425805304ae1b443648357208e1c8237ac84b0e3e230442688c10e3e1bd44258383276e1d12460c71f1096056437a83e500a622ee12b8536909b4edc2f946f58dea1b4436490e28deb2134425871d00a6000c1bd863d0c5a230421988c50dea095c2ab88bb1c9d2316425884d02b20fa402985369183212c0ac83e90e3a014c36886350dbe164431685930d921c4c29b88db04ae1ac444bc2d1044a4262426c84b0e3a18d436f85910c5a164c3dd82d5213242ac358448389ae120a3a2ccd719091c7e38f889711821d1238fc60d00a615421a4c14b029231da049cc8f1961014e68b884d0126212c2b688c500a5024e049856d1a21024e049863f11e21b7c19086c90da21c8c1a483228127213447f809326ea1b24368871f0c6a18b4a1586b1219e451238dc71b26e231740ba8c2e91ff1b4431a85910b261b2438f858b0e460f9c2428de12ba645ea2f9cbff0be62fdc0bb8c5c91e3158c2ad8016918b225c45dc6d10d924edca618722909b15d4425c6c90da247fa3d9c06f00d212c23b4cfa50aa11c4e00e806b0255106e079841b01710c4e050810b0e7e15440508313235d1a46999855086270c4ca1580a124a119ce29a800c86270284085873f0aa23cfc050c313031e0282292c0f1285902860508313069a0d5c29245f98c6a18b42fc86ac89c301bc03689c4891b322c620816d02f231bca158c108627028436f84e106260d54855937905a90c4e270848d066a028419283131a220e0c0cc88ba89c3028427083550696149662c8cd305c6339a270c48d066a028419284e1062716442c98609188a55ec5308b03062623c455944e1814216442c9848d066a165c19284e125521a440f581fd0b22164c304800306f655ec8ed91e706262e4c3d98be089c31234050844b08a610ec02e8003006e3164645957b197e33d46148d110276085495083830eea4f14608448d866a0284246819909c11236246855f01421da436886350dba1b7c316867321560b54389899b0a491c4e355919d0e26141a270d379109912362b0801301421da4270832f066a18d436f862d0ce642ac14e82d5091a46d4355448d890a12344e493530aa62a046704769a2aa463486a46738142138431a862d0d5a0d942fcd18d0d61138605086df0c5a18d41a586ad0d6240ec3dd83e700fe13849bc853f0a4913862b080a10c6a18b41a5843f2ab2067c45d4465a51e34ac0fc40a1866a1544050818f06ae0c661a6930c857b00a40954285a5a64abc23240a181420cd486d40a19af20af4050828525ba4b549bc81a6857b0cd42a88337118a0a1415e832f066a0c9433988ff25aa17e418c8e9701ea212c795942c8633042c3b4890709c20c64974856091ff028496e467386960cdc46280a1050a0af416188ff065e0cd4192810b0cc619cc96e8a7f0d0a068c2fc8e9701ea02cc0128201269d23160508285066a154c0c092dc8ce7056439a84e10a79177e3398f5081430a14197819d057a0b0c47f83350bbe436c050482985421282050c551014113b68f282e3105102860cf8365246a0284216876912d5028608789a102d602840858907118a5604333944900a23a6c91c84ec9343198c0b595810d4252522efc199033e0a1416183350aa64c32279c13d028e383a276cd751e3a3ddc7788f7e850b35e44d092d502163bd4689819f03324514a4b923501a60ad414284d309e613847b78f671b7e380472084ed0bbd0a161428012934335e4a964977a51e34ac8cc48ff866a154447f45098216142247fc63b0c8623fc1f191cf065e4ec44b5ce97023d245627e8db88bff0a8c31d863318ca17fc35583df2ad1242e25086ce91ff35e447f92dc920f13844e448ffaa5a18ec3218633065e31823e0c6fd1a5608fa14ac7cf0f820a52142c2851d2d231607d8451181a332a460c00306f65224a4b8ed091773044645816f18dd05ce1718d311c1205cc6e5489792d632123f0c0f705491e9e07c8ff48e2f1c5c3f087a71bb5224e1ef84a890fb109425340c194c22f540604877884a229242ac6b325861ac2427c3c3079a33ba412c6b10c1f1acc340860e85032094140484d8aa21d12425c45107c500be5908169005d21166f981791d11082e10581e285331a1414c92c0907f03bc557482b806600dc6fb46f58e061bd495282570e4520a61768ec8904b2094aa18e4a904b05c40be8d38903b1acc35883dd0d020ee23fec0e527ed1fee8e8831a8fef1fdca158cad1cfd1fde8878e7e8fcb50943d846c58d8a2dda3f0d22302ea392a3e9d42b0f63241c9458d4302fe376a3d6cf2f1ada) (ReplayFast.packedGroup 6 0x401c0b385af02d20ff231ac663267d0e9e1b583a687fb00bc63f8c1d0c660ff48628ca48c5b175c2c446278e620e648f4460983c228722fcc33b1b9d17ce5308a63238629122ecca49126a28ba2ebc5630ab6031a2dcc32f1845167e246927e8b2f420c83a8a288b2b0cbc85e402fa68e00ba2c9cb61064e2af22c8d4b1050114b61a1895d065e05a43634525a0c62ca228cc32d06562a12285c563018d13860f08a02891b0cec50744898cda16e2219d2fd08664baa242c97d19be0e6a219c32b014506060c0828087df283c19e89fa87334bac37786e714750dee4228d62869319bc33d8a2a86631b344864201971e08020a2c1450d6505b60b68fbe864705bc3b940a5814a2fb202bc08100ad00262968008846b1a2411a42c1806e2f2a143c0411d7908960a48942828701fc48d40bd81ae02f209bc03514d904161f2850a81ff072465c405d8df6375202bc0831809014e32d88f48013189c6a240039a22014c36886dd0c7e1b7c2c88597000601bc036801d001204142bd92cd255a2d340c481eb032a0c8c80780a105ad0026001806b00de014c004853f0006002407f8069003602cc02e8056820b000c9a8805309c2013c026804b0b26342462c91e71eb233d207fc05309c2013c02586d10dba16442c98b4d232a0fbc4ca898b131a175c68a405d8012000c035806900da01bc029863f0dbe02842f987fb1569015e9a8805309c2013c02585910b2622fc46688c3118e175c62b400980a6000c270804f009a012c36886dd0b2600245a680570af20fbc40040578006002436e86d1169a01ac03780530a761622004c56f00a6000c270856d00de25d40048c45009e0134855859e80134d4402984e1009e012c2c88593131e26c44dd933918ad000e68b805700120d6c001927a8013015c00186df24d60024163805d0006050c1c1843280bb050c08280030c5a1b247d2800900060b042ec400f81f60172004c05700061b7c2c885970b29000e02b835900ae002402980a10286003c1aa80ff133642ac029800306f616449a991db14ad01761f28c9c801f050c07f88190d3a015c00790ab0012014c0508003006e0a1c1aa82a1053a434c6618225189a04dc0a9805d213e268a112c0530006164c9a98a5d14763104262926281ff002402980a101fe050e31686c902863e94112414380ae014c242919d001202841ac8cf11009015e11280090c5a1b2402b85191f49024e0aa852480af089402b800900a616442c986c90c121cfc2cb8591129e014c2c986090c6a18fc36f862d01421ac44cd838301260d340c483230285024e1cc80530b26164430485f9069218d431686b11032213c99d94310b2e253c04980a1000600dc198861f213e31c2160c00911461d9a112c0090aa1050e86c861e80af050c246800900a618d4316805710864ab411286af0abe062443b86d6844b014c11240578912014c2c885930c120b0436f8056891b18f4244848d24a21c6a31ec4890286014c2c8859307d24ea41b344898912002428cc0530142123602986350c5a1ab49b1448980a6050c1f48225938a1b7c3dd41438286002431e41438c6a18b411286ad028508960048053014218d42c8862d0b26182435883830c6a18b402985930b221824358903b044a1bd2004c0090ade345a143c053091a4d8a004c84d0011050e029800306f64534abd80530b22164c5cb848880af23141694009a4be4a040a180571146002436f85910b2e0a1ca30851905a117666458cdb02e231ba28cc00900ae228c14380f302ae50b2143c5890c7e1b7c19080530c6a164431685930d62182462288f113263d6c66c410580a603fe31a862d0bb1015e0048287020a03fca15805300060dec31a85910c5a164c3588609188a015c8a6848980a616442c98bb280af014c2c985910c6a18b4358860919b2341c6448cff00ae30fa160c6df05ad0a1e004863f0dbe1c6c19086df0b22165c2ca80530c6a164431685930d62182444b8c451eb5002600481438a321552004c0530c6a18fc00482c302864d0c079942d2626020403f89750f2e0d2c143414380a618d42c8862d0b261ac43048c6a8013155436f800921560d5416a4009880a1c7c3a2856300a6000c1bd86350b2218b42c986b10c1231145309353058247f40048143008a26bc6468ca88287014c2c985910c6a18b43588609188a2304001803700ca201c2448d0080a7344402981430c791d9e28c85528c7b1b24316876880a7072402941438da21b2431e81430e411b5e36886d70ecd18f631e83e91a22095c029815d1bf51d9e0c9818f18f518f664f805282870d5c029c05302860bfc93d459f80060dec2c8859323b626aa2cad46105ad10ce001859119b6346c608859f192d050e95380539a22212c12b86d10d92014c0ac82c311fe050a12bc52904ad050e29b83e90e41014e42580530c1a437a029c9070da21b24390884b120e0fa43b385950286000c1bd863d0c5a50ac21980530c1a000c1bd863d0c5a50ac219855280a7429c42580530006164429988b718c9050e425890702861d9e31a85910c5a164c85582250d6242622cac053120e212c3b385930b2a23fc12b888b001e22ea01fc921007e270a45dc0031916340464b8c4118de334c107891f27291d9e483884b02870fa431a862d0d62024c46087671176241c84d884b00a6))) (q (q (ReplayFast.packedGroup 6 0xcdc1f59477217622842cb4593893a10bc29881c30ab914c646388b9102a22fa217c6630d061b7421f439782d2072a01dd40b072e10bc0e5825b0bf63064a05849d072e10bc2b88563004224dc0b493dd018e1c4c0278049117a00ec45c442f893a15721cbc25b0bf6306424e863528161434294857b0ada293428595790637502c12d85fb0ba6127431a8511085e0c6c1cb88bf118e22e43608798885f2924517867714bd0e5e46988bf118e230c45e88b90dda164a01dc03b0e7213146dd425b872e072ca65849d0c72213412d806b00da01bc8de4397a996127431c884d04b6162c2998531072e01b48de4397a9961274426858b0a6218e412d8663085e03cc6398221287a0e5c0139146909b462424e94cb0a5214cc298856d0af61ad417f80490e263c341a580d090971c9c1ad858a908b095c442405580aa041a421c79f0efa2aa241fcfed03ae405ca84481986123322143c08900820374018828721f1201e12e80bc900b0fa4ae38084900336641728d828fff02342c245c78436171a34fc7db0376047a182c36106ce0cdc8914169809644aa08fc01302d22ec41828ae5067e19f43a4889d2172047c5978333060a2b944b383430c1a4ccc3df87db10022eb20b4ca99023e2cbc4028169060a2b94009833f146619f4a288967065a1ffc34f8166900b047c4ae8b2e900356245d547ff925e1f6a182c11f23d62cba08fc3050ffe2eb408f866f0c1a2ec48598a988fff0c1408f801305fe437408587030e421c8c30385fb04ae1b7c4e745458a8a031a3f2c6e728c9160e04685828ed30284000465da1622c0a316d2591fc9189e6518c650d61164e2c78859215916460f08a5c8a2327ac98295a313dd00062c8924f032606240ca85950d1a164c1ad80012666154c7918eef1cb636a428889b5058e083475340018b22164c1ad924f032606240ca862702ee05fc72a8e631b0a374c00082c71c99189e0c48d3906b6064c0ca81751a4635946a98d2d00020b1c6a345938b22493c0ca8189031e4ccc31385931aae05dc72c45938b2a164c6b282e31a61164e0bb85531cd1146628c85928c4f4ccc2ca90be8c2f0bfc1af82a1038a0704996860513c617ec793801f03d60b4419888210d8a182619583271201171e9478cea8b2316442cac8f1267a175a2c8c3130a960bfc0cf859106cd152e85e83128a8b26f400b449f82161c0c17f92010e4214bc49144998a4e14ac63244918dce4502221c56d011911068f585f887f31acc9ec83668733165418d808d0a5215b4397850b07321cbc294850b0a660fe419b80d10bf214c47fc80c512710fe618090391132225497586ef1ac10e663978f5b141a29144728a3886370c6c2f8808d0af214c429986b48637023429985310af2319435a871d06ca0d0c04685790a5214c42998c650d6a174c38e8367064a0d9419b8b3f0d9e437439784412af21b44285831b07320fe44f844418e5e15520b3c70318fe1b22046c08d0a96059c22184410c1a1384222841b182e364a222c495220511062218167011a11042a58aad09c22f9420dc60913fd06e6327865d13c9059e0469333088602342a588f10ac6005c2c49445066a059c2f6937903522e542814167ab4a0cd42b18017245623c42c492c7176a106c1a2946902ce06e4806937907b2401416b441b8836530c910928688873f1404644418c1a023220acfe10829106e38b86170f61105660e924488231f9438b43f99492288c502841114810e66841889d113242e444a90ad2252294a18dca231442543c50041b98a0620fc0d74167868a1244316956f02623f7a057c34f06aa0c6a046c1670aba02342aa8a3d09161274517887514c502360b3855d0ade11a42aa84050916127c20a8499093a108c212808d240e02bc6c98f75155902be0578f75210a28e2057c72d144228ac51686ef0732564c44785f919be08dc5148689086502362b183f91d3a3de46bb814901ba02bc0dc935b0cb61e7c31390e9111202ac843808d0a890fe649c834907f23dd451c91e3088649fc05d833706c206b41928161203a27921fcd08514410fd6197836282cf15742b7846907f21554245842502ce158c063921b06fe0fd420d8d1d26f206a40d580bb066e111220dc37f0cf60fd40b085c7104e1ffc220839d0a064de46ec40038006106a284c0030a11138e00184e28ecf000c75b44b9800612e21f1c00307c51d1600189708e3f000c96b42b780060ada38dc00318950276001809c8df7000c6eb46f5800652d220cc00308311b8e001895e8dbf000c48946dd8006527a13dc00304f51b5e001943a8597000c16546d180065042364c003183d09ae001826a823b000c08e42c980060b22363c003274d044600181108d5f000c95146ad80064cd234ec00325b5191e001929c8867000c32343fd80061b8a1fcc55d08d2155420e848b093a059c2b180c70216486c1fe8433210a0fe2219c64d0866418c448885124de174c2ee94f923991496326926e82cf15742aa849d0916158c063921b02cd113e381844e87fb29841fe864d113228fc292463f92960a9231ec2fb05fa328a316c2fb05fa3a2a2ecd08509c3138451d455d8c5a162431e855d0ab6176231ec62d210a18f22cac3430b2918f62c4855d0ab6288449a8a308b5f17bc1c843fd8c9a25f4292416786862574085832f0f7e) (ReplayFast.packedGroup 6 0x4be7b081f4823305dc6a9407f80fe08ac72a4107833e3c2203fc3c300fe0a1c08384251e0d041e0e88da100a204640a3807f050e0584097820300f615bc78083890026134c19180b31e0e3fc40118429028a4e4408343899e0215bc2b28f091e06139c54d4107903e3c0c77c81068647134c06b8d0b08a9074696a807e828b10942148f010ffa3bea03fc287080a058408c8d5300fe39ec3498147284e232a03fc1d11aa6022c0188287080a046410180511b4203541918e7b0c0a387409e807f0eca1dbc17180ab1dee05dc0a2407f8c0a387403f807b01060e2478083d30c0e3c2a1c4c3891df6107478343898c721292191cda100a2354c1438405025e0464101807f00f615bc0a3832326b613bc21d84711e02151c331893d05b23bec1e783cd1e163c0c5fa8f08850f04bc08c807b010615bc1e48da107120a1c254844b1e110a1e73d814702c2080c03d8f01079602e473d8d530d260a1a22ace1d09f63c221e5c3cb27a63bea1e4c11905e60f2473d860503224d321e4c12f0ade23f478092491aa6080c78481a11c3a11149f743c39cf60e261c48118825f04640978e7b0713181470e82e30cee3bda097c22b1dfa011c08c8203028e0e246a99115006203740978ccd1e0104be041806d00f601fc10181191dfa04bc1158e550712354c88a83c31b4215bca0a8f088787037401881470ade0f2478084a9078610ec9f58f0a87930f1414343c3808e15bc25484b10876248c93487750eca30e41e18f032a623bea1c4c12f00f602e2115c22b1e12067c6da81188457181408c82f3032e40cc73d412f825e3c1a0a2c34d1de504be77e80470232080c0a28d53006208ac73d86051c3a04f40978f0123f20f143aa83890ee239549ce8da105c6064477b412f823208ac73d86051c3a04f40a28d5300623bf420e8efb07123954084812f01aa07446d0412f8786011c101856f213a1e2c9cc812f1e06134c54d438983123c22115c1451aa600c42028efd008e0464101807f028e03741158f01083a3bec1e184ef1caa4a1c6f28ca71c5d08ae77e8047078a13bc2d38e550ee208ac9e282c18dba3682115c6dd057505162028efd02320bcc21284291e023bec1158e7b028e03940a282bb1e1206940d0934c84573bf408c86051c3a04f4102814503a24932102c2bb03a3064c7844145808e0f2c01b82030eaa1fbc5b8807f010615bc9fc949d05823fca08cc07f00f6020c775800b044608ac75f8ea31e16074434e8e7b023205141e48f01040a3bf426384051e0e10a477d915f06d60e243f587e30f561fbc965845504aa10ec9b482ba898f3c04115814504463a8c03d808300fe002c75f820300f64a0c72a86c101ca00d402287550ee24e742a44205823201ec05c8eeb044608ac08c8f071e16081421484c6840b3bac1158119028a088c751803500f6020c03f800b1d7e011434e8e7b07923c0407282030a621d843d282048a6304ec0a481411c3a3c0c9dd8de487930464041856f079221dc78343c99dd6046483c80830ade1a7473d83c912ca3c1a1e4c43b044608ac8af8efb028a3a8c01a807b010601fc0058ebf008a3c2c101856f0d1a10fc9418593249239546d092690eea1fc441b876508aa17a409d81491dfa1c2470e8f8d1e050516785856f07a60f3c1e48f011df63bf483b897906de051208cceeb0d3a39ec1118ea3006a01ec041807f00163afc022822b1e16354c08c87151e12068c0cf81a51c3a39546d087a907a60f541e783c91e023c0c77d8efd09ce14c23d4c0dd040601ec041856f0eaa4fbc27787711e0210149e2843b09511e666a98e7b194e05f439cc2c31de51c5673d86c18276050438a8e1c82331a7473d8d5304463a8c01a807b010601fc0058ebf03a208ac1018ef7023236843608e1d0e5306847844715a6f2379237ace550dbb067478446c19dee01ec041807f001607d61768ebe8233037475f80451e16022412f939f0eea1ea40fa82ed0b6a366c70e81191e060524aef469d8c0a387403d808300fe002c75f82ed1fdd19de0ca8f088c73181470e807f010603e4303cf2705ca3afa302c18f1e11165e1f38f268adf15bc783459381ba035c2a48d528adf15bc3034589802e563c063456f8ade3874025850d0b2602322b7cf070b123c042b78f088b1318142cb85891e0e1c4c04646058c0a3c1a2cbc5891cf6039409d85631bca165c6538635908606da2cbcf070b2e181e78186058ada3c222cbcde50b1239ec0728f070a1a0f4496a808d1b42013c77e82bb1f25047608e94ea8b2715c478445899e1215c47834549a4923682299c10b059114c622591a8894b0f3c785444587a20f141e58f031dfa3bec22d84e723510fe696a8da0872b1bd432f8394872f040494d947a863708bc1478548854f1a1c839843320e248b2149c33b08f1096e354858a838714a438181c31a921b2c9a4872704b61acc25184a51271096e12d852903861c9c11387031a921b2c9a48303011a328c425425b8a52070c393835b0a52070c3598577072d070e2ad825b0c0a181c2f88529038611142c487291945096e294855b02d100ee24e825b0c0e181401d852920d6156c0b481c2807700ec12d86050c0e17ec2e9849d0c6a502c86e850b0b26143429987150e321c7421785310386236cae9868506361444a5782930d3a0a9c1fc9133064a)) (q (ReplayFast.packedGroup 6 0x4ec412b8fd480cb158c1b58037008e084403287f50fbe543423d846d026e4f2438484d30a6901062df8459256500460088da10dea00446d081071e02046473d812d1aa6037407490e900fe3c0c0208e1d027615bc084816f1196101447e8efd14b64e62083c12d01d243a403f8f03008238740088da1023239ec2b781071caa28642e684d309ae3c249c78efc820f004416040e98022368407480910f3e01fc78181191cf6010470e813b1e0e4dd478080e527e503a63cf81191cf600446d08d5301ba03a436e869281d3046473d804115ea387203fc1191cf6010470e813b00223684784819d028a1e7c03f8d530d26402203fc0111b42046473d81071e023c240d280411c3a067472a813b028a4d340af8ef705da3afc3cf844501ca010c03f80e91cea317c1f08f0b1df600dc3b082111d4604bc0da41458022368408c8f09034a15bc66081450dbe13a41de8534828b1df40088da1023239ec784819d1caa30b46f2412d80220fe2083c0411c3a00446d0807f198a057c7758db3002236840d28f08808300443948da08023004472a8107023239ec9db8de50082035c09684d31e12066498c8e1c825b041c783856f0819043652d8868820f004472a8f09033e04641b1810709a6004472a8f09033238740cf81191cf63c0c0a4804101ae06d43ce934d0f0a0b0c4348de4820f004472a81191cf63c1c0838f01284a354c0448f03029201047068f090ade132a083c1191cf63c0c02080d70ade15941e882250177134c0094041802239540208e1d03323c22020c1191cf6004472a856f00823bac05d8f03276e37940bd8ef31e120bfc05040bb8022395408c8e7b1e0e01047758799284a3c0409d80d70ade159402ac3d10026134c02a404180223954179812d020e4d32008c0bb023239ec03f856f02c2051412a81d103e238740d4810b002205c41158ef31dd602841728ebf03f207fc014870127221c8a008c1f11c3a046473d813b01ae00443c99420802304640f88e1d1cf604ec06b81b5028a07c470e8109011e059411981191cf604ec086833703a2035c020879d0f3e1e843d187710f0a1e943e680bf13da19fc25d82a903ca19fc77587c9058e004401a8ea283cb046473d813b04aa01fc65e82e51d7e40d40fc928f0f6a073c751824710da079437482f883e307d4086c1d102c202ec08c8cc1035a069c0f88915021a08120f8c11906c907460b081191cf6035c6f2901303a207be3be879f220907466f281191cf605040b09013177e046473d8de502c2404c06b9105028a19fc21d8de5023239ec96281612026074470e8103011e02ec65e879d0f3e1e448748165096e07bc19b81ad03e20aec78093a12bd641e48058d53104e232cac6937e83e315bc27d856083df074470e81f51ded07466f2811902c2404c4218de5023239ec0b0901301ae4412008c4d3087607bc0f8909d00220f041cf8369076e3bf20a2c161023239ec06b8c2b0ee21e740a281191cf630ac3ba878903fa38744f684d3021204ec0b080bb035207443b8879d01ae01042b78cc105723baca318ef3059a3a8c12380350eca0f04188801301421b8c08582868623046473d8c2b0ee21e740fe8e1d02764b6215cc1191cf630ac0fe8e1d02761dc43ce80d7045606d2143c1191cf63c0c9cc8efd0aca3c042e294428457046473d81710e7107f69bc81fc840b0ae4acb84f502160ff20fec1191cf630ac3b8879d02c2035c0a241d18176508c0e841f583463c220e8cebf023239ec61580d703a214440b88ef305863bac17293791c3907463b8879d02c2046473d81459bca404c882412f82c2046473d8ff102e20b3477941198c0a387478481951dee07d409784d30c0a387478481891caa04240ca81931b42010c03f804d0232074401681cf046a075c76a8ea3077e00d477e84d71e0605143ee41d1809a01fc3ee811904aa04bc3028e1d1e12062472a81931b420654021807f0782074478184d71dfa0f641ee83d71e023c2c77d924d006e34943ba9433287e3bac10885d11d4643c414141d19e12064c03f81891caa36841f283e107b63c0477d8efd06d64f941d24145811e0f941f08f011df64e741b5916682330464781815d009a3c240c98da10312395403f81ff0b6a07143ee8b2507ca0f8477e8f011df60dac1d241199e12062472a81931b42023c3028e1d032a3bdc03f81450f2a0b8c77581f9004a07141ab8ef30166046440c4145825e134c3028e1d09ae3bf40a28f0b1e12064c03f81fd07b23c0492681d083fb01343ee414587ba1af42e18310825f3c240c48e550326368404786051c3a04240ca8ef7028a3c0c470878b0eee04bc780924d273a4e7c69280bf1dfa3afc12a843b198e3c240c48e550c0a387408481451e0623843c58777032636840978f01249a065477b808f273e3afc69282551e160746921928f1d4504be3028e1d1e12062472a8109028a3c0c470878b0fe6064c6d0808f008601fc09783c107ce0f7c1ec8efb1dfa00dc1b583a7002216d46cd81cf03f904be78480f90c0a38740ca8ef700fe070409741458c0a38747848189032a3bdc0c9807f02ba05140e880f9025d074678481890326051403f81d1009e1f720e8cf0903263c0492686051c3a06240ca8ef71b4215bc6608efd0e0e08141e28c271bca0b8c48b8eea828b0f941f083db0e0d) (q (ReplayFast.packedGroup 6 0x414024804f265e029490382570e261de2052c049014a0414027802104960ae417682a6804300fc00e801b003e00844b0895710a6256a08cc06b00d20414024804f265e00fc036806f0232061c55a832f200e08dc1528105009e01340248011175e36dc484411982d201ac03792ed06a20d341de853e820b00fc035806900da01bc08c82bb020a12bc11f855f25da091c55a423f807e041415d806900de12bc2af81192925041615d823f073e0e94082857902d10e9615d823f007e01a4027804b00de15cc2ac89a922c612aa1cfc2bb0aee15fc0b442bb847e046401f821f05764c0c3d9434180d601a4024804b00da01bc55a81a68577158cac78016847f08fc08c821f0bae0724a49423f807e087c035806900da01bc11f83411276272c1958ab50576185484a434180d201bc01f84af047e0d0433789450f660fec08c804f00920ddc7e892ed02c244c21bbc21f0abe2adc4cc4341843e08fc1bb8341065a23721bbc21f06560d0611f864d003a006c0b582bb80d201bc01f84af023211a497695a90abe06cc2b58012847f0cbc01f806900de08fc2574247809e01248e490f515d908fe08c803f00d2013c024806d239247ac57682a5285206241b142338822026a08cc11903c7007400d834302d5046608c81b3066e11a401f804f003a006c00f804900de078c9b3941906a206541fd834d08ce19ac119841d047e05a4476939105a508fe7d9801283c7046410f804f0096158c2bb857f0afa140c2a241d3843e11e44a24119843e01a400d80b312a6087c034801b01664b7408c834b066a00749c88343007e087c034801b003e0124025806f03520d142eb8447047e12bc3d9890f08a2108c2194119843e01a400d80b3050103262ba857b1ef900fe01f81c903c500fe0f1803f0e5e087c02680490192031c2fa899d0cea04643ed86e703c224b41a0891103a623aa08cc21f03c600fc39780c9018e0bfc903871304ae501c1d28195077903260f1801d00360aec064834d065e3562064c2bb007e078c02680490192091c1ad835104fa04649768db702c21fe448e4247807e032415d821f048e0d0c1bb832b073d0dde410893f02d2453c4954247807e0aec10f92ed048e0ddc1968161007e235c1d9c33f23e10dde025804d0d89032615d821f03c600fc027839306ee061c12380c9065a3ce2064c04d11e6032446b4377843e0bfc0278393057600fc4ae92ed068a0f2c39385d306ee0cac1d9890486ef0aec17f83768797087c15d895d05fe00fc410832b06ef0ddc17f83bd007e1cbc2a9893709590dde026804b06ed0f2636f82d2877b1c0c5a687130dc20b4a15dc21f03c606240ca82bb000224dc2b0821f048e007c027875112ba00fc1de832b1d490ef602683bd04f23b5a1d2c21f03c6012c17f86171e190aee15d803f0e5e154215dc1e306ae08ce026804b269d078e119821f03c601a4035806d00de2ad419783430a96524a146c04f00922eba119c1e3043e01ac034806d00de1654a4983431569078e10f803f0e5e012c02481a90b2a006c03481e3016a3a4a0f1c937043e012c02481a90b2a0c4c01f872f0ac2154438191af04ae480201fd333120201a400d80b3009200fc1a08921009e007c33e834312ba0cbc0b0833f03c60aec3a88bbb1331078e117804d1a963b2c1249232807f087c02783c907961c243068393114e251449089c30466240430482bb067600fca9983a50f8a0a3414587d9027a0be485c87cf0cf2078c3a743cba6660e9a1e4c345048d0a1e480860d050d0f0e027804d0096386476d84d71dbd0efe840865c877b0cfc48243a7928a07844e94323809e012c7bc8b331ed10a1e46e81e111f504162c2806906460a1c39e8e8302090e964a284cd13850e7e026804b1c5a0e2e767838985ca3c42143c06b00de15cc143432380d201bc5fd95ef28163a0c255417b8caa05ea188c9b31f490aee15d89208583013c0248bcd28690aee0f989c285730124052804f00961f4471c42a79e8e10f47a14287905e14ea13cc39b03e62412125c049014a013c0268edb087a3b72123c04d009255c2115c62d2101087e10f88d304561834807422b843e3f14469421fa10a22f2108c67126150816990903883eb08141088fa302a648c494c87050d0e540491883e920e6087c1088fa302a602142f8871903ea51fc2478cc51f6a4b7c32085d5080607f2108d23120e6084494c81f50e3a095c3708fff05a1084627286cb0d0e084422e92170c6208aa108cd7d0d9648c410889f70d4608ae8ac903684231b64365923120e61a1ca718cf707f6199c233843304f20a9a102d23107d241cc10f87050d0e54042958e8b196507fe0b1959e83fb042c65083fc83eb0ed48d541f18cce216a0f2c1d5108107463bb8d2482f712dc1f891a682f315c42214165913a42020a2c4290ed504de10982170d3104be7328f2f0f5a05c49278e94825b0cbc15591d880cf0f6c2b68066820f0e2c09240a5937e348c09680a51b1a041c6d3804b1b0604bc1618d7f020205e45de412f820e369c0258d83025a3634691804d1b3236ac0be82ed1b5e0d3c0088249115504b669181071b4e01340968d7f058e0b0c6c88dab04960d6c1a8801104fa36dc46b412d820e369c026835706b60d446d5801104fa05fc6db88ae820f0134025880081d325e434188a480ff) (ReplayFast.packedGroup 6 0x41fc44e88510f362a220f9cb69057619bc544822f051e07cc19f901885772dac99983af07862b4c1c082bb16d207cc19f8ed71fd2477489943af875e2db41a1849687870ebc1decb6d03c247ac58643af96d60e040e18563018e28521c0c2bb16d20e0433a834315122dbc2a685391ea24224192833f02c2423c569438196de0aec5b48b0d2162218450a430d865a2852176c30d0d0208dc03d82ec861b1a0425188b285772dac15d933316dd0aee1868b6d0702078458687050d9212fc26082ba874f0cac50a438196ca0c348e18b6c861b0c345868d8f0b5a04b2186c8d916de2a241c993d3220e25245b3420583c22a7a0bdc6cf04f240c200fc17b0a56149c025801f03920d0c1fa417b82f60e0418686eb0a1a0e9c53183af0ab207d452f85db040a1c347478c0310f50ebe18683810dd605ec00f872d0a1a28bc7dc889b107a1c4438682f30bb6297c38286df0b710e9e186921d070305ec1868529210a29920bdcfc5003f007c294805d1b26130c186405d8ab207d200fc30d0a56149c294850d0ac6007c025805d0dd60e9c12a95790d0a0ebc10188b1083612dc1f883bd08d212542bc857f0ae605ec6c9867b224a40046868f050892470474c88270702038c28f81411c5e454cac6918f12610ef634286b32aee22a42e986490922147a1d7c10510a90e9e00f852b0a4e0c3429483a7025e125425b85f924fe364a1d3c3a7075d07f629585270096156424a843f03fa27e21d7c05d003e14ac293804b061a07248998337096e49fc6bd843f03fa0fda1d3c5d300ba007c186852905e617e452193330a3d017600f852900ba0c3425b81c926661554980859f14590176294852b0a4e012c1869579087e0fbcac58a2c803f14a400f8a5d074e4c0c02e43a78a52007c5308a5d143a017418685290a1a569452b898917dd01762948a61061a2994377848d17a1007e54e830d0a520e9c0f086eb0a1a042c508839b0bb6458c4eb89ff0e1a194498f8881141242e4428805d231e53743cd8d330ada2804288868b003d0e9e28683a717820e6a1d3c52913fa1642186c529147614341d383af147a1b9c4ee830d0e1a1c442e982f3077a28e433787e50bb6014c192916d146e0fac396870507910c3643d88791f5622547c3830d248e41a450143bd8a56149c02583af147a1acc24a849d1442419450a43af8a1a14a451d83a72666569451c847714690e9e294844109c107f602595ce83eb0ed40fa40df8f9639e406f8d4082c70a8c0b1401b803607f20bcc01b02f10e9600d8804873f006c221439980361ffa1bbc01b0d710d0600d89a68667006c2c143238036127a0b3c01b02cd0a6600d82988623006c31e430180361262176c01b0c4d023600d808c8583006c1cc402f803600ba007c01b001d0aee00d852c8573006c22742a7803617fa146c01b12150a1e00d882884f3006c3a6424b803619ca123c01b0bed08fe00d87dc846f006c53e400d8036003210fc01b0941079e00d8e488397006c0e541e38036278a0e9c01b1899032e00d80ca82d3006c55c41638036248a099c01b0f7d03fe00d80fe825f006c35a411980363292082c01b194502d600d8c94814b006c649408580363f2a037c01b18fd01b600d8c7c80d7006c6394069803631b2027c01b10c9013600d8c668097006c63240498036318a01fc01b010900e600d8938804338f470785651c75007e33685db09124c9c34b401d8b46218a00dc049009e041400d845f003a007c5d78954803f006c00e801f16f60c8a00fc21f0042012402781050036117c00e801f0ac600e4199841480430084024804f020a006c22f821f007e2584310832d11c500fe00d810505190086024804f020a006c22f803f00dd006e0528189032a087c034806b003a004c082803f009e006c00f804900da008498183352b4a48ac05a812f03d626b46948947054a018447b4021843e04cc01f8021052624ea010c0a5032a04cc026804902320e9c010835b04fa00446db88531239008608c80a50366087c00e806b002619340b4804b00420cac23a856a8233087c17f81630c9a05a402581e725e1012e0528195026600740358013020a01340258119124905a60b480a5032a04cc035801d020a013c02482c10aa60fec7ab84610cd6074c495882104f20f0a0e9c21f1f224bc20b1c06b014a0bfc0ca8133003a004c4a281630cde0dda0b4c0a5032a012c98640a5826602940cf8340814b012c02481a7003a01ac19b8133020a01240278561135a48ac0e9803f068a02941808169127504ce036803f00d204cc152806b003a15841a1832f048e0d8a099c06b003a0134099856082d300fc41c891882c7041401f804d009618344e58961023311d470a40a5843e182446e832d128901ae10f806b0bae23c40cf958e80d7087c2eb924511e1007600e81c9009200742ad804b0352078ca49401d80d61c4ca0380a5020a013c00e801b0092012c997816b034e0cdc08c821f08f2249208cc337043e04640b184c31251046608c88b51251046623c821e80d7041401f821f009e007400d801f009201ac05083af02d20014037cbaf12b101ae035801d0256029410f806b00d201b403791b90f61029601f80690036007c036810b023206540c4895d014a1cbc19a831122a2569469480b5050e07ac1528060814b087c08c8189032a))))) (q (q (q (ReplayFast.packedGroup 6 0x1940bc8f3680cb083c72f806700ca3ccc79c8e85008e38b466e8f37061a3e0c1c18d5f044a134c26b81e51e5a510c38082cb02161c8a112c9ed0f0e43a446584050a9d083e79c94c31cd9019e0328f331e723a140238e2d0086019ca618f110342158c1cf858b1e7e37842108f29006e0f34a1589630021068608581119e6e02ee477855080cf019472f82811e6e0e0c7428f37011a011c7168f331e5e3e0c05d85cc80cb3ce474280471c5a010c66e815900ca04ac9db86df1e6e00ac011828109d24c442b68067275a4dd429a8f3b1b0e3ca43848111029a00dc6e38f1080cb3ce4032856d1e6d01961868f371d0a05340ac8f39008e38b409d804300ce3cb40cc853712de0e041e083e91e523cbc79d803700ca3aac163956d1e21066679c8cdd09d21b7a0a8c3750dbd038e07280e31e5d053606e83eb1abd038e06e80d701c6357c6d5848b2491038e66e80e301ba035c7798d5f1b5649249b48417084e09aa023c0471e7105261c19218828315ec79b4047831e3a141fb8047029a05047998f8302a206640d18e5f1e4a06840a48dab011e201c779822701f6235405e825504be5104767415183460d820a0c1a10332397c74283f71b56023c1128f2d041e37bc0a0815103463c944038ef3001e3cbc21e8bbe82a3089479681991cbe36ac0a983f702a2068c792422582a605342b1804707b614da107c0471b7105460478e851e22051c5df80bd100e10f412f8ef31e5e0ce4767414d808e36e474283fb1bde0664a7b8e5e82073c4410783d71d55011e023814d1bde00cc74283fb02620fe2023c04709d63ccc27d8f2d078e3a140a484d307f60fdc66e8199034606842af855b1cbe3c946d582251e6e023c7c1842510fa201c25c8ef2808f05440a68def09d63ccc27d8f2d078e011c742814909a60fec1fb8199034606842ad8e5f1e4a36ac71882250206201c7c18ef3074e02d479495351e76041c2f285e10a41053627a84fd19ba3a141fd84030d8e0532201ccdd006a1d9c75543fb81ae06846d5414d829a0fe678884eb1e6613ec79683c7008e3a140a484d307ee156c11291831f063bcc05a909f042e3cea1fbd37903321c5a1f7cfe10aad0fae07280d71e6e3cbc9bb8daa87af3c4410482171d9e415c79d43cb855e0b421e4c5a9129d0f0e2be8f36877b0beca9582d0872b101493a40f587ca15fc82840e988420f7c07a80e9072a25e21d7c421249d0dbe9cc878f06dd0dd6418853686df135c68741db86de113420f93e10b86076c1ba8432874f089c1ef80fb11a90e061f2929080d3086c03443398436074a186c30d00260d0c34f870306810c36503811f061a1bbc5db89e08667143490442e78672130c0b2833920ca28f20b2c60d06720ccc1c083ed0ce205941738a5682cb279c2c686711f8a0594ac68a0e87030ccc202868d074e4c1c1c081791ee10e9e19c83ed0ce20ccc1d3840b113a3ee21d3c72f061a0ce41d38b9b14690e9e9a5905f10bd0e06253928905810ce61c08a2f06721c246c983811f8a28ba1c0d1d514410cce199846f070228b4373883b22ad0e0623783331f16288c3978405138211a429481c90ab90cce2378a2f06660ce63068a2c866711bc51787091f8a364a186ca1b14a10b76001845110f90b161628a49140a0b7452086ed176e277a16ec2dd148a281418685fb1d810c3632f830d0eb21442186cad713bd0b763378a05058a292485989de85b70acc01742c5a802183452342c18afa023215dc49d0076183cae942658abe522a130cc1d12b908ae0e4808c83eb19a479a401d8bba007498441f382160174562826503e62b1c28a826115a24ccc56690811b7a226c564880b107a19942438ac283e7158c186805d83ea2b44999805d09862b0a02ecacd03ea2b442698265158208ac160839b29e21c1440183b520e6017455f8ac303e6535415d928f1fd6547456442c1959a2b0c13286eb0bb60aeca3989d105ba462a115c265159a2b1c16085db04550b065638265159a134ca7885d3045708ac56141f5958609940fa8acd0c9a1b9c39888891f0e0aec81c41f584ca1b9c8df84b305822b24329903d20c622245608f870abe42c41cd81f508f90b0628882c125ca1d7a160cfb921622b04aa7839a84cb2b0c16d8ad10dde0994444920d14cd09967c3908715860b0456682c5158a2b3c89290b104ca2b02160c2db15a22b0c160801885b7183456742c185820b6c56342e788160592162cacf05ce1444162925514cd0b0656782e70ac60c3456781c90582156c5f8430d802e1442173c60d15a10aee16d8ac705ce0e6c2da82bb158e0ccc2e9830d09a6130ca78433383921bac3848c0b158a156c1cc850d03ea1c34325905f10f10b9e0e484b70dd61c242ed8cdf1816218c562855b05ce14340468333260e11a4292840085cf163c747870d05ce49b2186c0170bf10b6e561826115a2183454082bb8dd6137416d8adc84c34214561422f8ab60e62102c4bb0671079634f81e5106507ce2ac8500825b081453c4015802a2b4c1de801515a647ac586860d16de0aec33790b3151100560f9830d16da0aec1c08b6f0c9a08bc2e98255025a2c341d38014825b042c38082ff0e4a1cb4155812d0d924a3c4ea85cf09c60982186c2bb07022dbc3738a89067e0c34a324381845e0aec3068b6d0bba56945b3422f8576) (ReplayFast.packedGroup 6 0x62c986408b8e06095c391406984ae481a02dc05b1a5d01961f48f2680b705dc71540418082013c0a68e84809f010466e808b1b56036c06a80d91e5e357c7798f390aee3cdc00186a105b901060328f11016a02b479980410a1e016c79c8f83017e36ac0238e2d009e37bc080835b002206240ca88e11cbe3c943c5808f04ba5552032c04f015a0104a9a80b51e66143c02d8f2f07a2011c7168def020204e4019804305e6040c03287548083011c716804f1bde040409c8127015a3ccc0238e2d00d2135c79684d300b63cbc79c83d1009e37bc09c8033008633743c0909d01a63c441cb82090426085c7558ecf1de63cec0eb85c30d7a01041e4860b04ce10ca069c0471c5a010c0278def006604e40568f3300b63cbc1e88781213a01a426b8f2d09a602d47c1835b00220854103814480d302b479980471c5a013c6f7810100d201943bd4069808e38b402784391bdd01963c288e080b73ce405a8563008e38b40278def020204e407180651d0a08cc02d4065816a158c07080e300d23cb41ec80ad1e66011c716804f1bde040409c80f90952101403284d30a2646a41db8f2906d20e1c3ef8783024d019605a856301c6011c716804f1bde40440c4806480d3038405a8563015a3ccc0238e2d009e37bc080813900860f1c26b8f3901c601a407580f901a63ca40778107080a0a12083c001094d03be0568f33008e38b426b83c7009e37bc08081390a424b3c08384050bc2565479d40eb809e37bc0238e2d04664042071c469015a3ccc0278def2a6a131479b841d07de3aa2070c0bf1b5602b479980471c5a013c6f7843b01c603847c98f2c81c702b479983c71e5a03862258f38817f02fc79c40d387be038a05fc0b5015a02fc79680e101a5038e101810302b600fa070c0ad1e66011c71684d701de114c0c98563015a013c6f780471c5a08cc79b90112a6a107444940bf816a158c056804f1bde011c716845b017e03840c98f8301de0f642548f37083a54d480840e1817e116c2b180ad1e66011c716804f1bde040409c84d30a1e4e3c79481250f021fa406980ef07b2206c2548369080a23e205fc0ad017e034e0c98f82817f067403240b5809e02d405f84d31e72034c00981790e8e500c21540d3809e026c1cf8012816b02fc0568f33008e38b40278def0202034c47480bf01a602b479980471c5a013c6f781011e6e148c05a81d481a702b4799804f07a20f341ea83c71e5e3ca479d8f2d046609e478880471c5a337417281db1d9d02fe0568f33008e38b40278def020202fc3bf8122817f013c6f780471c5a04e43d080bf036e3a1205fcf371b5a0c32056c0471c5a013c6f781390342158c0568e8501c618d40d080ad009e026c05ac1791e7102b60a081a080d300cc84e947a80cf042c05d40659cbe013c6f781490e8d016e0f78124809f019401c820e805b019401683c31e5d00e60238e2d021201940168f2f01f20444027806727720f9401c805b06be065479c406780ca00b479780f9022205540238e2d1e664e6479c8f2d0aee0f64a21844b0f4e12a4331823680b700b47978065008e38b41f2800f00d20e2a027c04f017e3cca027c065041a011c716810900ca00b4797808f00ce016c06a80d91abe3bcc02783af1e51013e0168f2f00ca055405a8f3b0f0e011c71680ad1d9e034c79683d9009e0e22069c5b706dd02b6032802d1e5e03e40aa80471c5a010c66e911f04360f64796836b06de1d4c2da81cf03f609c413386472889019e04780471c5a04fc3c587770f0e0424032802d1e5e03e40aa80431a4a09540338ef3016a3cec9218eab044200fc1ef83d91e523cb401b836b06de082c3a985b51d9e073c0fd4067808e38b409f877700ca00b479780f902aa010c9cd8ecf0b2e3cec1ea8215271a2e1c79490791abd00b60888065008e38b40cc8e5f00ce034c07b80eb01e200446d58d5f00620384799813f07a2089421d843d1e5a46a4794802d0f0e1e2c8748777170e02b41458d24805b04440cc8e5f00ce034c03280f7002203ac6d580f11abe00c40708f3307a2089421d807d087a3cb41db802d008e38b403d810911c20794692939b04aa07e476741e580ca019c0788d5f0222066472f80d301ee00440758dab0062038479983d1044a10ec21e8f2d23523ca4204807d076e0da479c87750fce23e40f2850f002508960238e2d021249a43ba8789287e4e6410a82071e5a051679d87bd1d9d0386032806700fa3374112406780ce02fe08880651e6e15ec206406780ca019c106408b83263ce2033cf3307a2011c716804300ce04fc0a28d5f0b4e1e143b88927105a03840cc8e5f01163cdc084811100ca02fc9ce88e108763cb479c84d5235209ac12f82cb1e51051603380651e6e3ccc1e880471c5a04fc0cc8e5f0212044402181451e5200dc96a8dab011e036c24189330eaa1d8c796878b0ee220b447080bf1e721354135825f05973cec0ca84750a2a3c942f485e705d2166c26f426b80ca05540238e2d07ba400c793838a841b3ce40c98daa80cf01940238e2d1e720654792806705c63c42033c06506b60044106806684bf05e4009419980ca062479c41119e7201940f281111e5a13e4032815519ba14ca088c04703320e744d48110844b3cdc0a8c1550af60542107d45f1cbd07962b88f3680cf0b1c75540659e72)) (q (ReplayFast.packedGroup 6 0x5e402c845d1f8a02fc55640938e12024c00183571fc20d44008922b26664c0cac7861f249e2ab4030828f1ffe09fc288409385f61c241ab8041000608fc091835112ba47ac8e481850a22349c395403784fa1cac2884033806200cc0498d2d105602ec08f8037006600d40498ddd006234b4415899f12f249d46fe4037823e00cc01a80931bba00c4696882b188600dc99989a50b4a16ac07486b2823f00c401980931a5a20aca5880bb88523802049c031006a047c04981271a8e042c16680bb061a000c79f4127823e024c01a8037024e3ac4a5884291d65049e08580f328560b3415f91cf2962010419091511e91047e01a815702160b1c08f81bb0fb6326416487030025024e34f81270126004c085808b254e058e1e592cc824f00c401a80371ad2351c1668367024e1a7c9039209130636e444681c681270b3404992a6813b08e404e827b0505056e1ab8040829f133c23384a6829b0d0c073414b8cc60f841f483f2816b056402583e907c20a84001928726f2069c085834b069e55a405a414980ce000c0a48595062505267be814b0292000c03381451bb1052e0018067028a50ac13b81498292000c4ae86910ac6023418080168293000c9db808d0d2105160bc83128283019c1b2413f8386158c285835d265900ee306803b0aa904e6046858a824f0f8460981511ae904961978040822f283c1948a64820f437421740df86760aa420940a580de141a01ec03d05fe039c0338367031a042c86e825503c6065439387211e1a1cd43808151055a1aea01ec2ff00ce18343848069020e1acc01e85630396142c01d80a501d6511406f8e991ef61d0478d403d80ce0bfc092832f020e1acc08587270e421c04034832521ba00f488393c301d21a0c4b78d35083a54b441c82c510e6280201ec06705fe04941b28337065e041c08580690e421c04192860d024e045c41c8b45007a10fc57484bb19f62c6a01ec39b168a00f459541278fae54fc39b412585fe0cbc033810702161c9c39087010e6a01ac86e834d024a0b549bc81512619049633e8255064a4a3c3728126820f019c17f81e306ca0cdc19783250cfa045ca2d8106822f19f4423889b0e91041e2e985f1169101ae3668ee880cf000c15182a105fe01ac53b8066815b02b47ad4103843220fa07bc1790aa103be0bc855280fb1b6c284405780fa015a075c5790581039e1af800306c103864008da680cf03ac15182a101c2000c17f806b00ce03bc0ac896f01cd03be15082ff01d6273c2fd8f0c81d7038417f8067054203ac0778153009604d41f08029022e441c0f582d481df0d2c17f85df01d60a8417f829d08c903ae1a580e105460a8417f8067053a36e40ac8b2507263fa42ef40e180060bfc39386a91d2e0a8c150806b00ce004a035c06b011a096c39340c3843e155c006406785460c8a02eca171cd5013e02e832b0801000e061835906b60d4c00180eb05a200bc9bc80d4805f414c7ff400386b2013c061815501c201b414e8297005e04940e4806706b60d4c0d9800301ee07b408180ef015a3d2428c8107210207842af889f0eb6214c6908568820f013c08580ad0a3242040f0889d217216ec1cd81070b5e02d2083d24f020e13443d6410381c20d4c1ad83590186019c092800301ee09bc9bc81b081ef03540c780e39e3e0b847724003809e33a473181771ea2359400182710205038601780670186042c1ac835b06a6171c070823f01c61f8407b804f01aa14646dc8fa703c207cc093d021073503de07087e10186055411f835906b6058c39383e101cd03861ac80670392030c1ad85c7005e04941a9894b054203ac070922b2606024c315863112d203543d6824109a2078443540e186b6019c0e480c306b20d4c4a580eb0452020c017804f0a3207840f9833f26fa0382017c0f706b20d4cac791eb005e0aac31f41258312060c1ad835325f5019e0618155250e03bc1ac81c906a62574866833b00ce3d42091c51f01a6187c507865b0dce418c8e1921f10a6364c16285f9155a033c1d58493265d04464a5803e81df07241be40e7a20e02d2017c0c302aa012c14e80f703920d641ad835312ba4d1c159802f01b6060c5c793410aa6177a06ac4ed19c5030e073835906b60d4c02780c301aa13b40c180ef02ea394c1708e5881df0d6c06183591d1903561ad83590186039c74680f70382447c10d8359009e0d6c0bf85c705a60b3c61180ef1c6e09c436d86d51ffe015c7f085ef0e360e8c28c40c386a6030c0c48f52818704440738359009e0d6c1a98f1503920354731894d0ef61dc40918e33144e134c7a981931b5e023c2b0843b018609542e3412386a60402088c35b06a6040e6718101831e3d4a077c35906b63c340b48d8a81d70cc436686d502d21c82073c0e701d60d6c1708de881cf378c073835906b603dc0a7911f0436063c2e382d31c6e1b6c36a86e10a120eb402b850081d70d4c6fa40e786a637d46e5835b1ced038e1ac873f0fc1038678a8f4b0e163d5206dd403063d035673181751be9034e679851e817f0b9c20d40b5939e04ac0149461079502b6056832b064e2aea056ca83065a2d7a003c5dd0cde194c81e86f921fe136c2488891111e22241e6824510a220f47c385250e1e1d24073814b067e001a01cd2d51cd24b740c8926525ba35d40bb80390586) (q (ReplayFast.packedGroup 6 0x5dc01f92cd02860f2a0bbd42d0d7d016e927805a82c7058c9a7405b841a08540638187031a158c00e8351068a195c0b183730c32016c0bb82e51a99058e947820d02c5085610680c70ac6011c29a420f85260402106c1c9003a0b0c0028318841702847be42078552048a005c00b08c5045e00581168407002c2e440d38016034a0fdc00b0a3d07e6005851883ef002c1bf41ef8016175a0f2c00b0be5077e005850a83bb002c5be41db80161002063c00b018d076600582f683af002c87941d580163d22056c00b015907460058e46839f002c21b40ef801603ba0e5c00b186d071e00589da8387002c46741bd80162caa0ddc00b14c906e60058abc836f002c5ec41a180162d120cec00b13d106660058a488323002c508418b801628f20c0c00b14bd05fe0058a2e82f7002c50f41698016298a0b2c00b11a1055e0058bea82a3002c584414f80162f5a093c00b160d048e0058b5e8243002c5f4411f80162c6a088c00b14e504060058a8681f3002c55d40f780162962071c00b0aa5036e00580f681b3002c2aa40cd9b9205d470340c382ba0192052c51d0d9d027619780ae8017002c1be4093852a0be2041c1530e3d01f637881bc806b1ac496082c080174c1c03e808d0016158c7e2803480fb4c1c2bd800b0e860cd403e81810e2d01f6a44807c80171d0c005407da76e1ec2038c86f027101be8bf873280c307ac15e89ce80bb0fa47e1405987a250fa02bc221272e1e5c25c86ad0d4e10845e1402da6d20a943689248803b0df42a8400b9f8a002c306841a801756940058fc5266605941a48a2b14aa28340dc89e507da08c42c6906c8017002c3068335266600749838fc5245601640bc80eb0c5618c406680e708ba0cdc556839d024219bc81c802d113a226c85c880b0912015c7f594d714a60ed45204057946a311c4ee401d8d3e015c3278be5146a5724038801c80af295451c91730dfe2c0c2e99231148a45a4404880f1f0e2044441874b240a0b8c3f6404fa76e04ac9bc82af03520ef47b540358012005a005d3030c1a002c01a8fc5141d00d67e280350016183459b8b19260e12dc1f881c92b4a02345428b530a1a1bc41c2880d17bd00d62a793068017569400583350081002e3068035001628ec1938a9e806b295c1938848801718342c686f12666461c5304009806a001400480e7032a413401a800901ce0d149478195000a33ac16892ff059e020c36d86e10a0a05447be400981260d441798009006a0104002800303820714005810b05f6041402e806f009e00bc074827d08ae48ac28c81e100c24a1480b8705075a015c04e80a480c307b40fb81d70736018440b91791091013e020804f0e5607e4947802903ba04ac16b406f806a00144ae834105b6401c0c486d3075219148768502809f013c0f98fe126660c9c57f8a6f14e23f1c618405d80160bec0498351001200d40208003038a036c9ea924f004a4c0c02e827d0e56013a02ec06f03f1002e0498351001200d402080030022134c00281c1038a00dc03e800b048a01740c480c327aa493c04380e31d5e38446c88e4d1032097406c81d10f29038e7ff82c7285e17bc7a040c38492450c69882c7144e34b202ec011049200dc6298d232286359412e81d70a220174942409386a2002401a80410006004400281c51d22064c4ae8c53144a01f41248d651a720c240498a0e80fb024c4f340098e06183400281c90382071403e8351032a00242a8934f1e4e237a03ec035008f0bfc0734035869a07241ab8005066a3812017c27d01f24342002c02f03160634001800504fa030c0c1818f038a047c288810b12ba07cc01a80e705fe011c8a88fc701720c9c6b882c70a81011e0278040806b00140c780c306ae038a017c18b031a000c002827d0186060c0c781c1038a047c2888135004636e40598a90800b06340c5818f0392000c0e0804706ae042c0028db9026a01f401482d504324a3c80a8fed03d600bc11f845703be17ac2f783911f7a19140a783e1063900160238183031e0d5c061818b0392000c034801100a204046e08e6b1e3e3ad412e80d9011e3494109803526ba1dd434680051ef2380c61c8f810bfa3da2080c18d0316063c0018219251e3fb402e823e81f3165c4e340e98c6e1b0a023c047018606340c1818f0006071407481f9043a039a074d28f25c20ac47634047831a011c073405d83be190c02e406fa5c2473c34a405d88ae1a2411a8705075a027402b806f0a01011e0c5818d0006063c0c181c5008e03a40ef8041239e0172074d28525c22892023c18d01ce062c0c18003297a115c91582ff0c3e011c04981168187063408040af815e021436780f8815f146c0578157069e4a1c8f940af8556042c16982d7015e0bf415381d8810b042c39f80e9010a0aac1a180e712960bf418880c300060d440bd9006820b0bf417d803e81d303a407cc343200d03a61a1823d047601bc32282db1aa20aac074810501f2044208fcebb1b2e09646cf4105868608f411d806f0c8a0b6c6a880e900960d8a074c34305fa039a042c34305b602140ac8252810b0d0c803863b268e0f94155810b05a60b5c0af800f044600fc0828cc503d603e49e1853d2656021205fc227128102ee1cc8e6f00250166049870902164c1c7d291510c5618c4330837d011a007c0af930701d6) (ReplayFast.packedGroup 6 0xc05180c1011a042447394eb0e2d042600181650ac607ec9bc93b727220f2c1a780e50b11028e0fd801981363cfc95c91ae800f059400380410656034a003c1650082047c08480ad01464bac4448f87000e41fc0f9400781464bac4448f87111e20f4144866f2082174c020832d02162a1400c8007066e121442480e70b620bcc98a8c01018d04260b28041065a04b206dc165023e034c02040c18f620a04020937929864edc06d84bd05a2023492e810901821a7c19589731d0105965ad8bf907960d3c576415d803a3a5a0abc0e700b60d920a3c069008d03e67918df102ea398206fc01d24c9022e36683650662022c032405b81f2037c02d829d00ce05242888053867a19f430f805303f503e606f805b0292047a06fc05b0006027202dc20300b6028406f8169040603e42af80a1064a27941a4853881f3080c05081e481bf080c02d80a1064a0c3406f832f011d037e337855f01be19347b690631459037e0dd817f1f0a062a02dc0df00b61934192830a80b70a24192832f00d2420444c8fab00b6186c32890290201016e33780132102227442892e317fa174c46f87010ba6023c085820f2b22016c1cd81cf2a0e495c7f6801d053d037e19780f9064a01a406f83b1168103e6192832f01f2572c09141438d560f7c27b413d8832533209bcee5008a39ac78f8e9d1dca35dc0a38209006205bc8e541038012019606480650a6901ae0c492fa80cb00dc0e2806b000a019409b80d480d704dc0ae834d074a3c32032c13702ba0194035810304322c92035c06b05a904de0e48009028504260ec869e81ef0bfc19780e681cb156c0d54015aa96062c00a8a21182a28ea061c0e5036a1e7c87480891c1a11b49fe408f80e60b12027c0030696013c3d88d3b0f2d01f604780bc80e7047c03d807300fa06744f289dd0cb2276203ec07300f6047c03e81690316407c0bd407d82ae047a039c17703f601ec0bb816903a219bc08f819d04621014039856300fa10ec19d897d10e222743db88512966047c1188511051e098c3cd89870d3501ce03980c300f6047c07b8329176e1b9c3108a6081ef07ec039c0c300f60c34084819102d2074408f8169067656441548073040a0602039d081113a1edc42881cb0a22226c40987c70cde05940e1870901ee07b417782f1026e04f417c87cf00e6174c128839d1fa6062a039cbfd00e60a4489d40f78d121c0482785cb01ee174c60d41cb851e1e6ca7d885d0422174c0c081ed13aa05fa0c8c11f01860424194916b0552103a084c0c3023e055c084811f018601ec0b480f70cde0744840889d1132416419d819110a21edc3d786b70462221c85183450a220a3c131879b0ee616741274191823e01ec06181692b220c940234109823e030c118807b02ee05a43378871061a05dc03d81692102074408f86b7018608c4337889d10ae420444d881303a204248f0818a82130bfc840889d2172070c2cc870902121bcc3cf81910a1a145c28984d70dee06042de8867268a0a442408cb48323420444f875b0ad2159c2408af482130424840889f0eb6226c409880b162a143c7e98fb10ad20db4240847f15ea2ef43cf919b099105de08f80c302af0ca4ae540c380f606744f2897313b901ee061819100f606744f381cb0dda1444309884880f7047c0ab832501a605dc03d4191823e064428881cb2b9601ee08f807b01a5072e061803d13cd06460618191033a279c73386130fae487a0c8c11f02ae0c94069817785fe0d140734157ab96047a061c709238607ea03ec19d02fe062c08f833b2106226c409823102ae12d406183a1030246b403e81ca82af0cec456902881870bfc44d8813096a457481183330301020604080790a5e0ae203ec58d00f901860ab807b023e018419d88df0ba617c40c09075113a42e485680c302fd01ee01e851080c30b1486e861305fe480403483230a5e01ec03086fa82af047c86188991f56225446f89970bf6212477689dc82a31c041238720824b007c117411fa18e064203bc117153e045c53880770371045e08f8117051e144208bc125022e055c0a8868d023e19440088d95204e089c4bd8f6b2392144426c822d0cde0cfc44e8ce51aca36bc20395050ee5055e1a78010824b047c197812482a3047c092c1bb216a283a08bc11f01ce01041a18116823f047c14781510cde0cb4859812503e5047e08f815702ee054208fc215065e2a0408f8f52842b0d2c008415780820cb40fc834312ba0cfc83f91c902c2227431d87b7042a53ec0ab870517c606da08fc21b00820cb40fc815112ba0a3c0c4811f0021086e0f780a0842b19443db831b29f6055a0dbca47036e08548fd8b42842b06dc10d8899112a085210dd07f23d62bc210ad2551549083682c8895205507360368364831b525ca964177865a01020b1c363030a1caa08fd42b01b63cfa07ad1c9065e0214367809d06b6039a067c03d20d1030e0338345019e1a3c2f890d080b7047c34683bf1132225492a89fe806f00dc0e68fd4806f072429a803702c6011a01bc16300b60d5c101801d01ea064c0c48003006e030c0088dbf1ea23dfc7348f1d22ee085c4da4163832a080a02dc05b000a00740bb8351068a058a0bbc20d01ce016c0a1c2ff0a69016e0aa820d00b615ec0a180e702ee04120a1c155041a0d4402d857b0afe)))) (q (q (ReplayFast.packedGroup 6 0x17c401640578d0600b202ac6630059010e359802c806300c400783432392010c367403186861444155810b065e4724576934705b60acc319863b0c8a027c4a8805508e600240b3801503de09840188053a64603647cf8dc5276e552200acaed2392027c19783f5002a451c79f805301c501561a18511018e158c57691c9013e0cbc02a818927aa0074a2f81f480ab031c2b18aed2392027c19783f5204e00548a380ed01a2014c0778f3e80a7007457d405186a20194391404f801e3122022c069008900561978014809307bc3b44043865e021201fc00f206100b60248043005a013c301820d16fe226483f90b1007e2baa027c043009e2cd419280511f7241fc5bf837715d501460168b051069013e0218624809b00241a1800d865e00341fa404b868603da024c02d077600b41d891c3064a298417f8049029a023a024c02d064a0cb405694a112ba26e4537403182320e3c0184045828e001c9534043a10a00b201fc0cb16050086010836680670724092808e8063199c0f8834707ce21fa016c03102d200b41498123065e47ac09982ad024e4084090403182d20d0c1498122805b00b40a78031024e0cfc57490670a8500c68f5802d829e048c19d8207062a05a200ac00f000e520415580bf054900360078007000600340928015003a3d44a508041023e02b418483071f750056001800d024a007400385f91ea10036010808f002a001c1599347044e003c001802d049600347be8303247a3f540e98b250ac236540248ffc805b008417f808f0042003c01694a1149d00b600180fb00e10056001801d011a4f640af839f01b2001c1599347026a03440d595ed242a3072007c031005a038c7be800f0292019c001803100b600b4071824b29621a7c2698e971ede3a6c68984eb09d216cc72086df02760434700400f800e052403380030062016c01680e304961aa435386a1001e0d847be855f0286005416380da805b001c018805b000600b41b082fd050d00b60a48067000e00c402d829d0a2200fc021802d0262012c1c682db00a6047a016c03f00860994331803100b60a741518007000654e40198435259200b402687fa805b00c401f8003000e0a7402182650cc6019c34f805b0c5e4ac421684350dae0ffc1b881a702d6043c01640438062007201fc03100b6019c001801d049500ce00380031d8500c60a48003024a0274047402d8546000c0f381050936052c74b4021800e039a007c0070006003c1b0401f821648240ac8150803314a40464007869601040278343000e068c00c811f011e007c46480d280330d0c027834b0082047c047920701a5001e02a802d000e386410480450006383c00c8d3101ba00c401084f3009e06d48e5879f0f4243a40198d83011238349fe846b080a38eca0d8e4517720f3c71c92971c6900ce0d28e42800f00849478006805b0084003928f00aa00b4104821700be02440108019000e013c7738d4f28363b740198d9915ea02243cf90e9279a02ac1ca8ed8806700b40318019069e000c0cd81a5026d00b6048802100320154003802d1ffe51841728d4f01ba32ac0038221009e0d2c020834f00062bd43ce879f0ee21e1487480331b32022461293c527fa02a4126867f07da090c314875d060900ce076819b054a4b44729807b13d900b604880210032000c02a80070442013c01690271b2a0a947b580fb008613cc172928f1a9e3b746cc8031018644fc8ad8ed90b563b9a016c0910086008400c800300aa13cc0038221009e0a8c172928f1a9e00c406e8af523961e7c1e0877d007e33446f181591dbe0f441ea8edd28363b9a010c003003209cc12a805509e6013c0108e0f1b0634c404480bc8043000c00c827304da095402a84f3000e013c1a7807301c202f417280891a9d0066001805509e6013c1a780910032095413a826904da09cc0708021005a0b9403e942b1ca500b6028800309e6386471d820918b6035c0da80bd0f46021c9fb813d1c690086279802d18b60082016c2e5195e008605e80870e8900660488007009e01541a78019005a028c94780e1004243dc02b402181ae019c001802105ca3b7457a879f0f421df46688de3016a04e476f856500661f6c17a80588043014400184f31c32082405d8021016a372ca15816d1c1102ee71d92290cbe166434681bf227e1e8471a88370b56391435583d30d06178c16c896c805b069468c802c80af506c02b40a381e64b84a3040918006001c1a78072805b03cc110802d01220d0c37e40739a7a464a003c04f069601041a782d10556001c03380d3023d001e1a5834f05a21b6c003404f8696000c027828102920d1400c834b069e0b4436d8149000f1bec003404f8292000c0398563068a067c06383990a56149c02740738696000c3e9807300aa0d2c020834f068a067c0cb85c71efa000c9db80bb284a35dc0be8e7280e705241a58003276e01cc07d8345033e065c92e83bd054901ce1a193b70082067c73781d480ab0d2c020834f000639fc03987f71e3a05c40be8e591aae066c0cb9425276e47bc7ce8f170272369402a8f1880e70d3c039819f1e3d01ce1a780730146389a039c34f1cb20d0c0018e7f027603040d28da701ae06d43ce878500e627b2060c34f1e3d028e0d18f1e803308843cb400782ca001c0fd8003003200740b2800703f6) (ReplayFast.packedGroup 6 0x2e0058007015600fa005c003003a002c06f81c9003b001c007863b0c8618cc001801d006a0144060401d800e003c31d86330006007417e82fb12a6034403d401d800e032c001895312ba4b5404a81ad068a1f0200ac0030e2d002e07891ce8007000c00a822b002a000c0f7857b26f2260400a80030af6077c9bc80e5066e001c06c80550a1a007407591b701de024406e80d70ba6007c19280230056562c005402b8d4a562c1878b368047192c0fb86a5165207fc5cc401f8006005400381ef0af6077c9bc80dd14960a0200ec003002a03ac0ef91b7000e007404680d90a4e0154069401d8392005200cc1c5000a0d3462940178e12077405380fc802b0074001c015002e006400180091efa1584078800700ce02e200cc1c9002f005c0f7937900a5005e00a8007002e36e400c801f035215840708017003e36e40d480150032158400994b1000e015c04f807b288a02dc4d691a11d2d007e96a80148033001c0658052802f001c00b80cb0405005e003870300c602043574015a5ba072400a8f7d000e01cc0048560802b4b740048015007236e40d8834d238900560aa80070092000409582c3031e042c003802b022600542af870304ae21144c88059006500561618007006e00460558726800f007c0f7801f0ac6031c00a801f009646dc00892870392001c0d54015a6f2004600f81c9003e00540258563002e46dc02d808d003214342938007008e004402e8dd9246a008a02ec355015a1ec2008c36300220d94192807701fe0bcc4bf86e72649011e085806d039a0414062829b035a4cac074811c802b016c00f8047011a158c00a80c7065e146c1a182ab077a0bf42938363237a1f5202dc04b003e161c064858080a30f8c30e404b803e158c063801f03de011c1cc80eb00a2012c3c68ef480a3007c0f78047073203ac2788051003e07bc029c0390351014600f81ef008e0e64075804ba76e0632023c1c9003f011c0d9801f040602840c48195008247cc34f8009009607e484081e1113e06843ad91ba80970cac19688531509011e00e8f7d0096011c0298fa100a1014e023801f01424edc04d4051803e1a7a025c01f04163cfa023d2dd235e007c0508023800e533a00fc01f0da60bfc02981032401007e00e80510216007c3818d1307f9007e00f8023058636e4023801d0631011e011801f0586014a011c0230096011c4a9405381ea055a025c10305fe001c0288727000a0b5408587230b820352011c051003e008c08180f106ae0b5405980250e4e1eec025402380a6011c00f92d5000e069c0a98135004601fc059405380a60e0c0238ef480a705740094051803e0ad402d80070115013636a86db04ae020a023c00705fe007c02d8365030601aa019d33107720f74392401f803e0bfc010401f85fe00cc0239379001207140ca8345006e007c07d404b83d6180411f403385fe008408580410066062400e94071f6e1b6c36a811d0cd100ce085801d00660d4416986d500120142019c04101f20bfc002862305c60332018c469001e36246c0800d0166021c10a85a101264d743e183c51b45009e00681c7065a0c9c0de4015801a00c40138337002900c600191eb066e0aac57691c9065e08ec4a881630061009e19b81c9065e041c0e4804b0066158c19b934705b60acc013800d018e042c57691c9008e18cc60e8bf900a607a402e81188097158c19b832f001a04cc063403383de0036019800d0202003402581c90139012e019800d0096033c0dd404b8066012c0bf84c30315012e019804b03320074006800f033a03dc3dc817b0a2217e47ca404b80660c34006902f1136204c8f5895d003a17e40b084bb0eae49c4411817b073a01f40bf4033801a00cc03085d8806747ac4ae851102c20eca006c033009600340cc8853036d00360068033011e214c8f58110801b00cc006830d003a06ec28a8128809700cc025808e801b00cc047834303920032019c045009a0434019855f0405043608b864d20c6043208bc045009a07ea088c11713cd043e007836480bf44e43dd804280bb017402f409f80b2027c22580428127084c049410d90a628b2084c5610361041e0078362820307ec030c08f0e06018207fc07703b60a3c07ec1e10201001e1a18345000e0cdc07a801100ee40e444c889503c207cc14782df020103d617f8343068a001c19b8011008a023c07a802100ca00140ca920901f7314482640f5864a03d4147959103e503d681c88991f5603d45359119022103d63108100808b0024022402d81ea00b2029c68d00a503de132802c8093012401640cf819e00b2030c0610059027604e802c814b029401640f3904a00b201ac035005903be09f802c81db050401640af815e00b2073c145005900be017802c81c3041c016403b807600b201ec03d005903760fe802c81b70aec01640d785da00b2069c29900590006000802c801f003c01640d1851a00b2065c3130059030e40e802c81831b3c01640bf840200b204bc097005902f607e802c81772bbc01640b5886200b2056c68d12f502ae0f1802c81532cfc016403f807e00b2051cf650059027e1c9802c812303fc0164089aba600b2042c12f0059013e027802c80fb2e14016407baab200b2039d4d3005901c6368802c80d337e40164067887e00b2031d0dd0059017e346861080b3)) (q (ReplayFast.packedGroup 4 0x1c07581df236e149c0cd800502d6046c02f8e7502f20dea002c0070139000e0f7800300024edc1cc40038002001c0f7858701463784a964001800a001c02282ff0002019400840018006254c0028001000e005400580031de9002e003800501de038c0008005000e003c1c1804300b201d417f8003003203b41a28977008a018c05d803d02164b54384800b085201c4959801d0daa1b84198804d06f2006c50980b10062410a00ec007000a03bc022800f0706010c05482ff0006000400c92d505aa253c0128029016601e409a856103510066003801586ae040c0084005802a00040018357069a006427f8d9d000a05ca00cc015000200640e480a0802b005400f801d03de161a00ec015003e001c09c850d001e010c2e9801d25aa000419280e7012e06a40d6832f02a62d5c1a280d900aa035c5d78022803f000400180a104ed005600e80030e750006001802b1522005400f80070326003c0ca800100120014019402b802a00240028007001e007c96a924f00560654019c00700ce0422015d3d5004a001c9278055000a07146298351068a008605f904c803f000c00380ef03de077c0078009235e17b4027802107320e0c06c8a4b05f6149c02a8429011213c427282b701e5002e31d8643000e002c1f180a48017002c00ec00312a5) (q (ReplayFast.packedGroup 3 0x440fc81e1002a0cb43738f311f35005600a81a10a2a35ba00ac1dd002e029c0dc4011800206240c3815b0ed9002e17f8010800b032c17f80ec80070004003800b00060c5c05740038002000c0ef80d9000e05e4002806900aa03ac8db808d0a4e034c286803b1206003c04280d70186174c5d780270045002e00181df01b2001c0bc8005011a149c000932b035e045427286c929d6003c08780bd02090016001800703be036402a80eb236e023429380d300024edc286803b013200140b5811b00be39d47b5804301b602d42e985ab11ce0b5419282f300163f1c54081d70dce196c037400b8002000c04693b70132) (ReplayFast.packedGroup 2 0x1a000400383430059000600480010006080a000c0030002001c0cf8004801300040c18007001e061c0c481c503820614004805500160d5c0178001000e4b1c010400b800206140038189001201a40b0804105d6009a004c00127ae0724003800900ca002c00981890366)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31793 : (runProg 6 (evenMask 217) (s31793,get4 s31793 0) p31793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h63 h64 h78 h79 h86 h90 h91 h96 h106 h109 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s31793 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R Z4815 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),Z6002,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2706,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z172 68),Z3862,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R Z5110 u86 86),Z1178,Z1178⟩,⟨Z2050,Z6326,Z2050,Z2050⟩,⟨(R u117 Z2833 117),(R Z7449 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4184 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1438 96),Z5301,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2236,(R (R Z6670 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u121 Z3027 121),(R (R Z7677 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4584 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1723,(R Z5714 u106 106),Z1723,Z1723⟩,⟨(R Z2501 u128 128),Z6910,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3417,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R (R Z4849 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,Z6074,Z1963,Z1963⟩,⟨(R u53 Z2729 53),Z7242,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3886,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1226 96),(R (R Z5155 u86 86) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,Z6422,Z2072,Z2072⟩,⟨Z2895,Z7494,Z2895,Z2895⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨Z1498,Z5535,Z1498,Z1498⟩,⟨Z2266,(R Z6727 u46 46),Z2266,Z2266⟩,⟨(R Z3100 u128 128),Z7733,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z749 79),Z4659,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1782,(R Z5754 u106 106),Z1782,Z1782⟩,⟨Z2581,(R (R Z6981 u64 64) u128 128),Z2581,Z2581⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3782,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1077,(R Z4870 u78 78),Z1077,Z1077⟩,⟨(R Z1998 u47 47),(R (R Z6166 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2749 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4024 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u90 Z1325 90),Z5224,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u121 Z2125 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z7578,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4413,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1581 96),Z5555,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z6790 u47 47),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3207 u128 128),(R Z7778 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4703,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1818,(R Z5783 u106 106),Z1818,Z1818⟩,⟨Z2648,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2648,Z2648⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,(R Z4898 u78 78),Z1151,Z1151⟩,⟨Z2026,Z6254,Z2026,Z2026⟩,⟨(R u117 Z2781 117),(R Z7366 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4146 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1346 27),Z5266,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2216,(R Z6586 u46 46),Z2216,Z2216⟩,⟨(R u121 Z2944 121),(R (R Z7627 u46 46) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,Z4548,Z599,Z599⟩,⟨(R (R u96 Z1655 96) u128 128),Z5584,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6852 u46 46),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3351,(R (R Z7822 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z871,(R (R Z4761 u78 78) u86 86),Z871,Z871⟩,⟨(R u68 Z1859 68),Z5854,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2681,(R Z7103 u46 46),Z2681,Z2681⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z4820 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R Z6017 u47 47),Z1937,Z1937⟩,⟨Z2713,(R (R Z7187 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R (R Z5128 u86 86) u106 106),Z1182,Z1182⟩,⟨Z2056,Z6342,Z2056,Z2056⟩,⟨(R u117 Z2845 117),(R Z7458 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4212,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1450,Z5310,Z1450,Z1450⟩,⟨Z2240,(R (R Z6686 u64 64) u128 128),Z2240,Z2240⟩,⟨Z3052,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z735 79),Z4599,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1735,Z5721,Z1735,Z1735⟩,⟨(R Z2505 u128 128),Z6940,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z4854 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,(R (R Z6098 u64 64) u128 128),Z1968,Z1968⟩,⟨(R (R u53 Z2736 53) u61 61),Z7248,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z249,(R (R Z3977 u78 78) u86 86),Z249,Z249⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5172 u86 86),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2078,Z6442,Z2078,Z2078⟩,⟨Z2904,(R Z7528 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R Z466 u26 26),(R Z4384 u106 106),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1509,Z5539,Z1509,Z1509⟩,⟨Z2274,Z6738,Z2274,Z2274⟩,⟨(R Z3104 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4674,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1793,(R Z5759 u106 106),Z1793,Z1793⟩,⟨Z2599,(R Z6997 u46 46),Z2599,Z2599⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z4874 u78 78),Z1090,Z1090⟩,⟨Z2007,Z6190,Z2007,Z2007⟩,⟨Z2753,(R Z7303 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z321 79),(R Z4038 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u90 Z1329 90),Z5229,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2158 u46 46),Z6514,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2932 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4474 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1633 96),Z5567,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z6808,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7787 u46 46),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4715,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1828 4),Z5800,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2660,(R Z7049 u46 46),Z2660,Z2660⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3833,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1157,(R (R Z5063 u86 86) u106 106),Z1157,Z1157⟩,⟨Z2030,(R Z6278 u46 46),Z2030,Z2030⟩,⟨(R u117 Z2787 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4151 u86 86) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1353 27),(R Z5272 u106 106),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2221,(R (R Z6600 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u57 Z2948 57),Z7641,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4566 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1659,(R Z5667 u106 106),Z1659,Z1659⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6862 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3357,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z905 90),(R (R Z4766 u78 78) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1864 68),Z5864,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2692,(R (R Z7127 u64 64) u128 128),Z2692,Z2692⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z4824 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),(R (R Z6026 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2717,(R (R Z7214 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1198,(R Z5144 u86 86),Z1198,Z1198⟩,⟨Z2061,Z6358,Z2061,Z2061⟩,⟨Z2871,Z7468,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u61 61),Z5525,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2245,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2245,Z2245⟩,⟨(R (R Z3075 u59 59) u64 64),(R (R Z7696 u64 64) u128 128),(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨(R u79 Z739 79),Z4609,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1750,Z5734,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3759,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4859 u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,Z6126,Z1972,Z1972⟩,⟨(R u117 Z2740 117),(R Z7261 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z258,(R Z3993 u78 78),Z258,Z258⟩,⟨(R u121 Z1279 121),(R Z5176 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2082,Z6450,Z2082,Z2082⟩,⟨(R Z2909 u128 128),(R (R Z7545 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u79 Z526 79),Z4399,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1530 96),(R Z5545 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2285,(R (R Z6763 u64 64) u128 128),Z2285,Z2285⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7759 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z757 79),Z4680,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1803,(R Z5772 u106 106),Z1803,Z1803⟩,⟨Z2610,(R Z7013 u47 47),Z2610,Z2610⟩,Z3533⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3800,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1100,(R Z4887 u78 78),Z1100,Z1100⟩,⟨Z2011,(R Z6218 u46 46),Z2011,Z2011⟩,⟨(R u53 Z2757 53),(R Z7328 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z330,(R Z4043 u78 78),Z330,Z330⟩,⟨(R u90 Z1336 90),Z5233,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2162 u46 46),Z6526,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2936 121),Z7599,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4507,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),Z5572,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z6826 u47 47),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3317,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4723,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z5808,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,(R Z7064 u46 46),Z2665,Z2665⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3840,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1162,(R Z5070 u86 86),Z1162,Z1162⟩,⟨Z2035,Z6294,Z2035,Z2035⟩,⟨(R u53 Z2809 53),(R Z7419 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4170 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5282,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2225,(R Z6642 u47 47),Z2225,Z2225⟩,⟨(R u57 Z2954 57),(R Z7649 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z655,(R Z4572 u106 106),Z655,Z655⟩,⟨(R u65 Z1692 65),Z5675,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,(R (R Z6877 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3382,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u27 Z928 27),(R Z4775 u78 78),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5958,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2697,(R Z7141 u46 46),Z2697,Z2697⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z4843 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,Z6042,Z1957,Z1957⟩,⟨(R u53 Z2724 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1215,(R (R Z5150 u86 86) u106 106),Z1215,Z1215⟩,⟨Z2067,(R (R Z6400 u64 64) u128 128),Z2067,Z2067⟩,⟨(R Z2881 u64 64),(R (R Z7483 u46 46) u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4240,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1481,Z5529,Z1481,Z1481⟩,⟨Z2254,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2254,Z2254⟩,⟨Z3092,(R (R Z7726 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z744 79),Z4616,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1763 u106 106),Z5744,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,(R (R Z6970 u64 64) u128 128),Z2560,Z2560⟩,Z3454⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3775,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4864 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,Z6150,Z1976,Z1976⟩,⟨(R u117 Z2744 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4008 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u90 Z1317 90),(R Z5183 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2093 57),(R Z6482 u47 47),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2917 57),(R Z7574 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4406,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1564 27),(R Z5549 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2291 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4688,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1814,(R Z5777 u106 106),Z1814,Z1814⟩,⟨(R Z2634 u59 59),(R (R Z7026 u64 64) u128 128),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3808,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1134,(R Z4892 u78 78),Z1134,Z1134⟩,⟨Z2020,(R (R Z6230 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u53 Z2761 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4133 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1340 90),(R Z5258 u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R Z2210 u47 47) u59 59),Z6562,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨(R u121 Z2940 121),(R (R Z7611 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4540,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1646 96),Z5578,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2432,Z6840,Z2432,Z2432⟩,⟨Z3335,(R Z7805 u47 47),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4756 u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z5814,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,(R Z7078 u46 46),Z2670,Z2670⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1167,(R (R Z5105 u86 86) u106 106),Z1167,Z1167⟩,⟨Z2042,Z6310,Z2042,Z2042⟩,⟨(R u53 Z2819 53),(R Z7431 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4178 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5294,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2232,Z6654,Z2232,Z2232⟩,⟨(R u121 (R u90 Z2976 90) 121),Z7662,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨Z663,(R Z4579 u106 106),Z663,Z663⟩,⟨Z1706,Z5695,Z1706,Z1706⟩,⟨Z2491,(R (R Z6883 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3390,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z964 u91 91),(R Z4780 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5974,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨Z2701,(R Z7155 u47 47),Z2701,Z2701⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R (R Z4816 u78 78) u106 106),Z970,Z970⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2707,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z173 68),Z3863,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z5111 u86 86),Z1179,Z1179⟩,⟨Z2052,Z6330,Z2052,Z2052⟩,⟨(R u117 Z2835 117),(R Z7450 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4198,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1439 96),Z5303,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2237,(R Z6674 u46 46),Z2237,Z2237⟩,⟨(R u121 Z3028 121),(R (R Z7681 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4593,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1726,(R Z5715 u106 106),Z1726,Z1726⟩,⟨Z2502,(R (R Z6916 u64 64) u128 128),Z2502,Z2502⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z4850 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1964,Z6078,Z1964,Z1964⟩,⟨(R u53 Z2731 53),(R Z7244 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,(R Z3895 u78 78),Z225,Z225⟩,⟨(R u96 Z1228 96),(R Z5158 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2073,Z6426,Z2073,Z2073⟩,⟨Z2897,(R (R Z7511 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R Z461 u26 26),Z4376,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1499,Z5536,Z1499,Z1499⟩,⟨Z2267,(R (R Z6730 u64 64) u128 128),Z2267,Z2267⟩,⟨(R Z3101 u128 128),(R Z7737 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z750 79),Z4663,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,(R Z5755 u106 106),Z1787,Z1787⟩,⟨Z2582,Z6985,Z2582,Z2582⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1084,(R Z4871 u78 78),Z1084,Z1084⟩,⟨(R Z2001 u47 47),(R (R Z6168 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2750 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4028 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u90 Z1326 90),(R Z5225 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2138,Z6498,Z2138,Z2138⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),Z7582,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5556,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z6792 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3208 u128 128),(R (R Z7781 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z791 79),Z4704,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1822 4),(R Z5784 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,(R (R Z7036 u64 64) u128 128),Z2649,Z2649⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3828,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1153,(R Z4899 u78 78),Z1153,Z1153⟩,⟨Z2027,Z6266,Z2027,Z2027⟩,⟨(R u117 Z2782 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4148 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1347 27),(R Z5268 u106 106),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2217,(R Z6588 u46 46),Z2217,Z2217⟩,⟨(R u121 Z2945 121),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4555 u106 106),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5660,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2454,(R Z6853 u47 47),Z2454,Z2454⟩,⟨Z3352,(R Z7823 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4762 u78 78) u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1860 68),Z5855,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2689,(R (R Z7106 u64 64) u128 128),Z2689,Z2689⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z4821 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),(R Z6018 u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2714,Z7191,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1183,(R Z5132 u86 86),Z1183,Z1183⟩,⟨Z2058,(R (R Z6346 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u117 Z2848 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4214 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1461,Z5521,Z1461,Z1461⟩,⟨Z2241,(R (R Z6688 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3072,(R (R Z7687 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z736 79),Z4600,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1736,Z5722,Z1736,Z1736⟩,⟨(R Z2506 u128 128),(R Z6942 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4855 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,(R (R Z6100 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u117 Z2737 117),(R Z7253 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,(R (R Z3980 u78 78) u86 86),Z250,Z250⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5173 u86 86),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2079,(R (R Z6445 u64 64) u128 128),Z2079,Z2079⟩,⟨(R Z2906 u128 128),(R (R Z7530 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4388,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1510,Z5540,Z1510,Z1510⟩,⟨Z2275,(R Z6744 u46 46),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7750 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z754 79),Z4676,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,(R Z5769 u106 106),Z1796,Z1796⟩,⟨Z2602,(R (R Z7000 u64 64) u128 128),Z2602,Z2602⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3792,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R Z4883 u78 78),Z1093,Z1093⟩,⟨Z2008,Z6206,Z2008,Z2008⟩,⟨(R u53 Z2754 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4039 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u90 Z1330 90),Z5230,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2159 u46 46),(R Z6518 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2933 121),Z7588,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4493,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1634 96),Z5568,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2388,Z6809,Z2388,Z2388⟩,⟨(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R (R Z7790 u64 64) u128 128),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4716,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1831 4),Z5802,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2661,(R (R Z7052 u64 64) u128 128),Z2661,Z2661⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3835,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,(R Z5066 u86 86),Z1158,Z1158⟩,⟨Z2031,(R Z6282 u47 47),Z2031,Z2031⟩,⟨Z2806,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),(R Z4164 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1355 27),(R Z5273 u106 106),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2222,(R (R Z6626 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u57 Z2949 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4567 u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5668 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6868 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3359,(R (R Z7832 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z913 u86 86),(R Z4770 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨Z2693,(R Z7133 u46 46),Z2693,Z2693⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z4838 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1950 u46 46),(R (R Z6028 u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2718,Z7217,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1203 u32 32),(R Z5145 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2062,Z6378,Z2062,Z2062⟩,⟨Z2875,(R Z7470 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z422 65),Z4230,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u61 61),Z5526,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2247,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2247,Z2247⟩,⟨(R Z3076 u59 59),Z7699,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨(R u79 Z740 79),Z4611,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1760 u106 106),Z5738,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6964,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3761,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4861 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1973,Z6130,Z1973,Z1973⟩,⟨(R u117 Z2741 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z3994 u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),(R Z5179 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨(R Z2910 u128 128),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u79 Z532 79),Z4400,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u90 Z1533 90),(R Z5546 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2287,Z6764,Z2287,Z2287⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7762 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4682,Z758,Z758⟩,⟨Z1805,(R Z5774 u106 106),Z1805,Z1805⟩,⟨Z2611,(R (R Z7015 u64 64) u128 128),Z2611,Z2611⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3801,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1101,(R Z4889 u78 78),Z1101,Z1101⟩,⟨Z2012,(R Z6220 u46 46),Z2012,Z2012⟩,⟨(R u53 Z2758 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,(R Z4044 u78 78),Z334,Z334⟩,⟨(R u90 Z1337 90),(R Z5248 u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2189,(R (R Z6530 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z7600,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4514 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1640 96),Z5574,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6828 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3319,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),Z4724,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),Z5809,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,(R (R Z7067 u64 64) u128 128),Z2666,Z2666⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3841,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1163,(R Z5071 u86 86),Z1163,Z1163⟩,⟨Z2036,Z6298,Z2036,Z2036⟩,⟨(R u53 Z2810 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4172 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,Z5283,Z1394,Z1394⟩,⟨Z2226,Z6646,Z2226,Z2226⟩,⟨(R Z2972 u26 26),(R (R Z7651 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z657,(R Z4574 u106 106),Z657,Z657⟩,⟨(R u65 Z1694 65),Z5677,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,(R (R Z6878 u46 46) u47 47),Z2485,Z2485⟩,⟨Z3384,(R (R Z7842 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u27 Z935 27),(R Z4777 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u53 Z1881 53),Z5962,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2698,(R Z7142 u47 47),Z2698,Z2698⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4845 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨(R u53 Z2725 53),Z7227,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1216 96),(R (R Z5151 u86 86) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2068,Z6402,Z2068,Z2068⟩,⟨(R Z2883 u64 64),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4242,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,Z5530,Z1495,Z1495⟩,⟨Z2256,(R (R Z6710 u64 64) u128 128),Z2256,Z2256⟩,⟨Z3094,(R (R Z7727 u46 46) u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z745 79),Z4649,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1764 u106 106),Z5747,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2574,Z6976,Z2574,Z2574⟩,Z3456⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3776,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z6154 u46 46),Z1977,Z1977⟩,⟨(R u117 Z2745 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R (R Z4010 u78 78) u106 106),Z281,Z281⟩,⟨(R u90 Z1319 90),(R Z5188 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6486,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2918 57),(R Z7575 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4408,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5552,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R Z2292 u106 106),Z6781,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3204,(R (R Z7768 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4696,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1815,(R Z5779 u106 106),Z1815,Z1815⟩,⟨(R Z2635 u59 59),(R Z7028 u47 47),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3809,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1135,(R Z4894 u78 78),Z1135,Z1135⟩,⟨Z2021,(R (R Z6232 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u53 Z2762 53),(R Z7358 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4134 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1342 27),Z5259,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R (R Z2212 u47 47) u59 59),(R (R Z6566 u64 64) u128 128),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨(R u121 Z2941 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4544,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1649 96),Z5579,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u79 Z2434 79),(R Z6844 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3337,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4757 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z5839,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,(R (R Z7081 u64 64) u128 128),Z2671,Z2671⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1174,(R Z5106 u86 86),Z1174,Z1174⟩,⟨Z2044,Z6314,Z2044,Z2044⟩,⟨(R u63 (R u53 Z2820 53) 63),(R (R Z7433 u64 64) u128 128),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4180 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5295,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2233,(R Z6658 u46 46),Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z664,(R Z4581 u106 106),Z664,Z664⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨Z2493,(R Z6897 u46 46),Z2493,Z2493⟩,⟨Z3412,(R (R Z7849 u46 46) u47 47),Z3412,Z3412⟩⟩,⟨⟨Z966,(R Z4781 u78 78),Z966,Z966⟩,⟨(R u117 Z1900 117),Z5978,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2703,(R Z7160 u47 47),Z2703,Z2703⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R Z4817 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨Z2709,(R (R Z7172 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R Z5112 u86 86),Z1180,Z1180⟩,⟨Z2053,(R Z6334 u46 46),Z2053,Z2053⟩,⟨(R u117 Z2836 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4200,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1447,Z5307,Z1447,Z1447⟩,⟨Z2238,(R Z6678 u47 47),Z2238,Z2238⟩,⟨(R u121 Z3039 121),(R (R Z7682 u46 46) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4595,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1729,Z5719,Z1729,Z1729⟩,⟨(R Z2503 u128 128),(R (R Z6931 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z4852 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,Z6082,Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z7246,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3963,Z228,Z228⟩,⟨(R Z1231 u86 86),(R Z5162 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2076,Z6430,Z2076,Z2076⟩,⟨Z2898,Z7523,Z2898,Z2898⟩⟩,⟨⟨Z462,Z4380,Z462,Z462⟩,⟨Z1500,Z5537,Z1500,Z1500⟩,⟨Z2268,Z6732,Z2268,Z2268⟩,⟨Z3102,(R (R Z7740 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u79 Z751 79),Z4665,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,(R Z5757 u106 106),Z1788,Z1788⟩,⟨Z2585,Z6986,Z2585,Z2585⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R Z4872 u78 78),Z1087,Z1087⟩,⟨Z2004,Z6170,Z2004,Z2004⟩,⟨(R u117 Z2751 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4029 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u90 Z1327 90),Z5226,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R Z7584 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4416,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5557,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6798,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3209,(R Z7783 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4713,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1825 4),(R Z5786 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2658,Z7038,Z2658,Z2658⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3829,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1155,(R Z4901 u78 78),Z1155,Z1155⟩,⟨Z2028,Z6270,Z2028,Z2028⟩,⟨(R u117 Z2784 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4149 u86 86) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1349 27),(R Z5270 u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2219,(R (R Z6597 u64 64) u128 128),Z2219,Z2219⟩,⟨Z2946,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z620 u15 15),(R Z4563 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5663 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2472,(R (R Z6855 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3353,(R Z7824 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4764 u78 78) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1862 68),Z5858,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2690,(R (R Z7117 u64 64) u128 128),Z2690,Z2690⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z4822 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),Z6022,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2715,(R Z7198 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z182 1),Z3875,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1185,(R Z5135 u86 86),Z1185,Z1185⟩,⟨Z2059,Z6350,Z2059,Z2059⟩,⟨Z2859,(R Z7464 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),(R Z4216 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u61 61),(R Z5522 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2242,(R (R Z6689 u46 46) u47 47),Z2242,Z2242⟩,⟨(R (R Z3073 u59 59) u64 64),Z7688,(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4604,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1739,Z5723,Z1739,Z1739⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6945 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z4856 u78 78),Z1023,Z1023⟩,⟨Z1970,Z6106,Z1970,Z1970⟩,⟨(R u117 Z2738 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,(R Z3982 u78 78),Z251,Z251⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5174 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2080,(R (R Z6446 u64 64) u128 128),Z2080,Z2080⟩,⟨(R Z2907 u128 128),(R Z7535 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z493,Z4396,Z493,Z493⟩,⟨Z1520,(R Z5542 u106 106),Z1520,Z1520⟩,⟨Z2276,(R (R Z6747 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7753 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z755 79),Z4678,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1799,(R Z5770 u106 106),Z1799,Z1799⟩,⟨Z2607,(R Z7005 u46 46),Z2607,Z2607⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3795,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1096,(R Z4885 u78 78),Z1096,Z1096⟩,⟨Z2009,Z6210,Z2009,Z2009⟩,⟨(R u53 Z2755 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z323,(R Z4040 u78 78),Z323,Z323⟩,⟨(R u90 Z1331 90),Z5231,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2160,(R Z6520 u46 46),Z2160,Z2160⟩,⟨(R u121 Z2934 121),(R Z7593 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4502,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1635 96),Z5569,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6814 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7791 u46 46) u47 47),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4721,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1833 4),Z5804,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2662,Z7053,Z2662,Z2662⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3837,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1160,(R Z5067 u86 86),Z1160,Z1160⟩,⟨Z2032,Z6286,Z2032,Z2032⟩,⟨(R u53 Z2807 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4166 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1358 27),(R Z5274 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2223,Z6630,Z2223,Z2223⟩,⟨(R u57 Z2951 57),Z7644,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z653,(R Z4568 u106 106),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5669 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2481,(R (R Z6873 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3373,(R Z7834 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z917,(R Z4772 u78 78),Z917,Z917⟩,⟨(R u53 Z1874 53),Z5869,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2694,(R Z7134 u47 47),Z2694,Z2694⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z4839 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1952,Z6030,Z1952,Z1952⟩,⟨(R u53 Z2721 53),Z7221,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),(R Z5146 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2064,Z6394,Z2064,Z2064⟩,⟨Z2878,(R (R Z7478 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4233,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1473 u61 61),Z5527,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2248,(R Z6702 u47 47),Z2248,Z2248⟩,⟨Z3086,(R (R Z7704 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z741 79),Z4612,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1761,Z5740,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6967 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3762,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4862 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z6142,Z1974,Z1974⟩,⟨(R u117 Z2742 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z3996 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u90 Z1315 90),(R Z5180 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u57 Z2086 57),(R Z6478 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2911 u128 128),(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4402,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5547 u106 106),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R Z2289 u106 106),Z6769,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7763 u46 46) u47 47),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4683,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1808,(R Z5775 u106 106),Z1808,Z1808⟩,⟨Z2613,(R Z7018 u46 46),Z2613,Z2613⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3803,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1129,(R Z4890 u78 78),Z1129,Z1129⟩,⟨Z2013,(R Z6222 u47 47),Z2013,Z2013⟩,⟨(R u53 Z2759 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4122 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1338 90),Z5249,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2193,Z6550,Z2193,Z2193⟩,⟨(R u121 Z2938 121),(R Z7601 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4520,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1643 96),Z5575,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6835 u46 46),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3323,(R (R Z7796 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4751 u78 78) u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1838 4),Z5811,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,Z7071,Z2667,Z2667⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3843,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1164,(R Z5103 u86 86),Z1164,Z1164⟩,⟨Z2038,Z6302,Z2038,Z2038⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7428,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4174 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1403 27),Z5292,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2228,(R (R Z6650 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z2973 121),(R Z7656 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z658,(R Z4576 u106 106),Z658,Z658⟩,⟨(R u65 Z1698 65),Z5678,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2487,Z2487⟩,⟨Z3385,(R (R Z7843 u46 46) u47 47),Z3385,Z3385⟩⟩,⟨⟨Z940,(R Z4778 u78 78),Z940,Z940⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5966,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2699,(R (R Z7144 u64 64) u128 128),Z2699,Z2699⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4846 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,Z6054,Z1961,Z1961⟩,⟨(R u53 Z2726 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1217 96),(R (R Z5153 u86 86) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2070,Z6406,Z2070,Z2070⟩,⟨Z2891,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z431 65),Z4244,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,(R Z5532 u106 106),Z1496,Z1496⟩,⟨Z2258,Z6716,Z2258,Z2258⟩,⟨Z3098,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u79 Z746 79),Z4656,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨Z2575,(R Z6978 u46 46),Z2575,Z2575⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3778,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4866 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R Z6158 u47 47),Z1984,Z1984⟩,⟨(R u117 Z2747 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4012 u78 78) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u90 Z1320 90),(R Z5190 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z6489 u64 64) u128 128),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2926 57),Z7576,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4410,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u63 Z1568 63),Z5553,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2293,Z6783,Z2293,Z2293⟩,⟨(R Z3205 u128 128),(R Z7772 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4701,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1816,(R Z5780 u106 106),Z1816,Z1816⟩,⟨(R Z2639 u59 59),(R (R Z7030 u64 64) u128 128),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1137,(R Z4895 u78 78),Z1137,Z1137⟩,⟨Z2024,Z6234,Z2024,Z2024⟩,⟨(R u53 Z2763 53),(R Z7359 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4136 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u27 Z1343 27),Z5261,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R Z2214 u47 47) u59 59),(R (R Z6568 u64 64) u128 128),(R (R Z2214 u47 47) u59 59),(R (R Z2214 u47 47) u59 59)⟩,⟨(R u121 Z2942 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4546,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1653 96),Z5581,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u79 Z2436 79),(R Z6845 u47 47),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3339,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),Z5848,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2677,(R (R Z7094 u64 64) u128 128),Z2677,Z2677⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R Z5108 u86 86),Z1176,Z1176⟩,⟨Z2046,Z6318,Z2046,Z2046⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z7440 u46 46),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z384,(R Z4181 u86 86),Z384,Z384⟩,⟨(R u96 (R u90 Z1432 90) 96),Z5296,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2234,(R Z6662 u47 47),Z2234,Z2234⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨Z666,(R Z4582 u106 106),Z666,Z666⟩,⟨Z1718,Z5705,Z1718,Z1718⟩,⟨Z2495,(R Z6898 u47 47),Z2495,Z2495⟩,⟨Z3413,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R Z967 u91 91),(R Z4782 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1903 117),Z5986,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2704,(R (R Z7162 u64 64) u128 128),Z2704,Z2704⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z976 4),(R Z4819 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,(R Z6014 u46 46),Z1928,Z1928⟩,⟨Z2710,(R Z7184 u46 46),Z2710,Z2710⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1181,(R Z5113 u86 86),Z1181,Z1181⟩,⟨Z2055,(R Z6338 u47 47),Z2055,Z2055⟩,⟨(R u117 Z2844 117),(R Z7457 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4206,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1449,Z5308,Z1449,Z1449⟩,⟨Z2239,Z6682,Z2239,Z2239⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u79 Z734 79),Z4596,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1734,Z5720,Z1734,Z1734⟩,⟨(R Z2504 u128 128),Z6934,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z4853 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,(R Z6086 u46 46),Z1966,Z1966⟩,⟨(R u53 Z2735 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z3966,Z248,Z248⟩,⟨Z1235,(R Z5163 u86 86),Z1235,Z1235⟩,⟨Z2077,(R Z6438 u47 47),Z2077,Z2077⟩,⟨Z2901,(R Z7527 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R Z464 u26 26),(R Z4382 u106 106),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1508,Z5538,Z1508,Z1508⟩,⟨Z2273,Z6733,Z2273,Z2273⟩,⟨(R Z3103 u128 128),Z7746,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 Z752 79),Z4673,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,(R Z5758 u106 106),Z1789,Z1789⟩,⟨Z2598,(R (R Z6991 u64 64) u128 128),Z2598,Z2598⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z4873 u78 78),Z1088,Z1088⟩,⟨Z2005,Z6174,Z2005,Z2005⟩,⟨(R u117 Z2752 117),Z7297,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4032 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u90 Z1328 90),Z5228,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2157 u46 46),Z6510,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2931 121),Z7586,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4472,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u79 Z1593 79),Z5566,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z6805 u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R Z7786 u64 64) u128 128),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4714,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1827 4),Z5798,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z7042,Z2659,Z2659⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3830,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1156,(R Z5059 u86 86),Z1156,Z1156⟩,⟨Z2029,Z6274,Z2029,Z2029⟩,⟨(R u117 Z2785 117),(R (R Z7392 u46 46) u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4150 u86 86) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1352 27),(R Z5271 u106 106),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2220,(R (R Z6598 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z2947 57),(R (R Z7632 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4564 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5666 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6861,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3355,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4765 u78 78) u86 86),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1863 68),Z5860,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2691,(R Z7124 u46 46),Z2691,Z2691⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R Z4823 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),(R (R Z6025 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2716,(R (R Z7201 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z186 1),Z3876,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1186,(R Z5139 u86 86),Z1186,Z1186⟩,⟨Z2060,Z6354,Z2060,Z2060⟩,⟨Z2869,(R (R Z7467 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z418 65),Z4220,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u61 61),Z5523,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2243,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2243,Z2243⟩,⟨(R (R Z3074 u59 59) u64 64),(R Z7693 u46 46),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4608,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1744,Z5733,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6946,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4857 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,Z6110,Z1971,Z1971⟩,⟨(R u117 Z2739 117),Z7259,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z254,(R Z3984 u78 78),Z254,Z254⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5175 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2081,(R (R Z6448 u64 64) u128 128),Z2081,Z2081⟩,⟨Z2908,(R (R Z7538 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z515 u15 15),Z4398,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5544 u106 106),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2278,(R Z6760 u46 46),Z2278,Z2278⟩,⟨Z3158,(R (R Z7758 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z756 79),Z4679,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1802,(R Z5771 u106 106),Z1802,Z1802⟩,⟨Z2608,(R (R Z7008 u64 64) u128 128),Z2608,Z2608⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R Z4886 u78 78),Z1099,Z1099⟩,⟨Z2010,Z6214,Z2010,Z2010⟩,⟨(R u53 Z2756 53),Z7321,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4041 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u90 Z1335 90),Z5232,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2161 u46 46),(R Z6522 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2935 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4506,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1637 96),Z5570,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6817 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),(R Z7792 u46 46),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩⟩,⟨⟨Z811,Z4722,Z811,Z811⟩,⟨(R u4 Z1834 4),Z5807,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,Z7058,Z2663,Z2663⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3839,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,(R Z5069 u86 86),Z1161,Z1161⟩,⟨Z2033,(R (R Z6290 u64 64) u128 128),Z2033,Z2033⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7412,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4169 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z5275 u106 106),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨Z2224,Z6634,Z2224,Z2224⟩,⟨(R u57 Z2952 57),(R Z7648 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z654,(R Z4569 u106 106),Z654,Z654⟩,⟨(R u65 Z1689 65),(R Z5670 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,(R Z6875 u47 47),Z2482,Z2482⟩,⟨Z3375,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u27 Z922 27),(R (R Z4774 u78 78) u106 106),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u53 Z1877 53),Z5954,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2695,(R (R Z7136 u64 64) u128 128),Z2695,Z2695⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z4842 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R u53 Z2722 53),(R Z7223 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1213 96),(R (R Z5148 u86 86) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2065,(R (R Z6398 u64 64) u128 128),Z2065,Z2065⟩,⟨(R Z2880 u64 64),(R (R Z7482 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4238,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,Z5528,Z1476,Z1476⟩,⟨Z2249,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2249,Z2249⟩,⟨Z3088,(R (R Z7722 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z743 79),Z4615,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u106 106),Z5743,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6968 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3451⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z6146,Z1975,Z1975⟩,⟨(R u117 Z2743 117),(R Z7274 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4004 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u90 Z1316 90),(R Z5181 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z6480 u46 46),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u57 Z2916 57),Z7567,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z546,Z4404,Z546,Z546⟩,⟨Z1553,(R Z5548 u106 106),Z1553,Z1553⟩,⟨(R Z2290 u106 106),(R Z6775 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z780 u15 15),Z4686,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1813,(R Z5776 u106 106),Z1813,Z1813⟩,⟨Z2623,(R (R Z7021 u64 64) u128 128),Z2623,Z2623⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3806,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1132,(R Z4891 u78 78),Z1132,Z1132⟩,⟨Z2014,Z6226,Z2014,Z2014⟩,⟨(R u53 Z2760 53),(R Z7349 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4124 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 Z1339 90),Z5256,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2198,(R Z6554 u46 46),Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4538,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1644 96),Z5577,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6838 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3331,(R Z7800 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4754 u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5812,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,Z7072,Z2668,Z2668⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,(R Z5104 u86 86),Z1165,Z1165⟩,⟨Z2040,Z6306,Z2040,Z2040⟩,⟨(R u53 Z2818 53),(R Z7430 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4176 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u27 Z1404 27),Z5293,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2230,(R (R Z6652 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z660,(R Z4578 u106 106),Z660,Z660⟩,⟨(R u65 Z1700 65),Z5689,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2489,Z2489⟩,⟨Z3386,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z956,(R Z4779 u78 78),Z956,Z956⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5970,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2700,(R (R Z7151 u64 64) u128 128),Z2700,Z2700⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z4847 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1962,Z6058,Z1962,Z1962⟩,⟨(R u53 Z2728 53),Z7238,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3885,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1218,(R (R Z5154 u86 86) u106 106),Z1218,Z1218⟩,⟨Z2071,Z6418,Z2071,Z2071⟩,⟨Z2892,(R (R Z7488 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z436,Z4246,Z436,Z436⟩,⟨Z1497,Z5533,Z1497,Z1497⟩,⟨Z2264,Z6719,Z2264,Z2264⟩,⟨(R Z3099 u128 128),(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u79 Z747 79),Z4657,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,Z5750,Z1770,Z1770⟩,⟨Z2576,(R Z6979 u47 47),Z2576,Z2576⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3780,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4869 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1990,Z6162,Z1990,Z1990⟩,⟨(R u117 Z2748 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4016 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u90 Z1322 90),Z5223,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 Z2123 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4412,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z5554,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R Z2294 u106 106),(R Z6789 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3206 u128 128),(R Z7773 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4702,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1817,(R Z5781 u106 106),Z1817,Z1817⟩,⟨Z2645,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2645,Z2645⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R Z4896 u78 78),Z1146,Z1146⟩,⟨Z2025,Z6250,Z2025,Z2025⟩,⟨(R u117 Z2780 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4142 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1344 27),Z5265,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R (R Z2215 u47 47) u59 59),Z6581,(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,⟨(R u121 Z2943 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4547,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5582,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u79 Z2445 79),(R (R Z6847 u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3341,(R (R Z7817 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z864,(R (R Z4759 u78 78) u86 86),Z864,Z864⟩,⟨(R u68 Z1857 68),Z5850,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2680,Z7096,Z2680,Z2680⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R Z5109 u86 86),Z1177,Z1177⟩,⟨Z2047,Z6322,Z2047,Z2047⟩,⟨(R u53 Z2822 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,(R Z4182 u86 86),Z387,Z387⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5300,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2235,Z6666,Z2235,Z2235⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7674 u46 46),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨Z669,(R Z4583 u106 106),Z669,Z669⟩,⟨Z1720,(R Z5713 u106 106),Z1720,Z1720⟩,⟨Z2498,(R (R Z6900 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3415,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R Z968 u91 91),(R Z4814 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1907 117),Z5990,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2705,(R (R Z7167 u46 46) u47 47),Z2705,Z2705⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31793 ok31793)
