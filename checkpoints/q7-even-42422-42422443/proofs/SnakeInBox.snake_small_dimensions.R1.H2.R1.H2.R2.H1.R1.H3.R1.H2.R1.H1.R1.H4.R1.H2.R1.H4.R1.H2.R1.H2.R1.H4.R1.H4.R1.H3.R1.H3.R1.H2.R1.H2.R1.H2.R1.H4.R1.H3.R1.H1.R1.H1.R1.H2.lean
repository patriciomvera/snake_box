import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s22717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9298239976024551850036) (lf 90117) (lf 90117)) (node (lf 11142328842871013457958) (lf 1022425980218163268) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12691792317210304249880) (lf 1153049059767681072) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211543)) (node (node (lf 1206973497100812292) (lf 9298185936127558189114) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11437512781245968695318) (lf 855768601125404686) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 62129454243941) (lf 3359067)) (node (node (lf 2214797335) (lf 9298240003512342544486) (lf 2214797335) (lf 2214797335)) (node (lf 3825606689) (lf 990879889018322966) (lf 3825606689) (lf 3825606689)) (lf 132507191877809) (lf 981884783385329718)) (node (node (lf 88255274414891845003001860) (lf 1022425977802244128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14966988943) (lf 999900283083882528) (lf 14966988943) (lf 14966988943)) (lf 2056315) (lf 819750796135940142))) (node (node (node (lf 1335443) (lf 8412679167994082541622) (lf 1335443) (lf 1335443)) (node (lf 3288719401) (lf 1044959922079203408) (lf 3288719401) (lf 3288719401)) (node (lf 1126020867820241050) (lf 140750776483900) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3359023)) (node (node (lf 2214731789) (lf 1080983764853276756) (lf 2214731789) (lf 2214731789)) (node (lf 855785096552431766) (lf 855780695753490446) (lf 855785096552431766) (lf 855785096552431766)) (lf 8855486620552901755048) (lf 3408231)) (node (node (lf 12416458905) (lf 15235514380) (lf 12416458905) (lf 12416458905)) (node (lf 15369543875) (lf 972881983183716374) (lf 15369543875) (lf 15369543875)) (lf 811059) (lf 1144016568389681157)) (node (node (lf 127005875298467) (lf 140754334023716) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712273) (lf 990906277968871456) (lf 1712273) (lf 1712273)) (lf 140754468946164) (lf 8043744282121173909550))) (node (node (node (lf 1171591) (lf 8855473083357955145782) (lf 1171591) (lf 1171591)) (node (lf 12282405043) (lf 140747017928716) (lf 12282405043) (lf 12282405043)) (node (lf 1585320401054597152) (lf 1153049061109858372) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440955)) (node (node (lf 10134659219) (lf 9298140915524447191126) (lf 10134659219) (lf 10134659219)) (node (lf 833265998702641304) (lf 1153040261392826382) (lf 833265998702641304) (lf 833265998702641304)) (lf 2056363) (lf 3187075)) (node (node (lf 981886983751221386) (lf 1022435872601735188) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4899528773) (lf 990879889286758426) (lf 4899528773) (lf 4899528773)) (lf 8389566549) (lf 1035945571099918422)) (node (node (lf 7046832169) (lf 138001461411888) (lf 7046832169) (lf 7046832169)) (node (lf 48933972254741) (lf 855785095410679846) (lf 48933972254741) (lf 48933972254741)) (lf 17249067261) (lf 9298239972726016966702))) (node (node (node (lf 1253521) (lf 8855401027962940342330) (lf 1253521) (lf 1253521)) (node (lf 93091568025198314593337364) (lf 17181425676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1099005867797004452) (lf 3293511)) (node (node (lf 1237015) (lf 9371972930014716657754) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 855775198597922836) (lf 4094124085) (lf 4094124085)) (lf 17114718439) (lf 139647037456389)) (node (node (lf 157232310435854) (lf 1022405086678351898) (lf 157232310435854) (lf 157232310435854)) (node (lf 15638012101) (lf 999913476820959258) (lf 15638012101) (lf 15638012101)) (lf 7986667575) (lf 1135032459349426276)) (node (node (lf 1433771) (lf 124807723647036) (lf 1433771) (lf 1433771)) (node (lf 122609976631447) (lf 936845484885508144) (lf 122609976631447) (lf 122609976631447)) (lf 3293449) (lf 98962489638964)))) (node (node (node (node (lf 548875) (lf 7896044233139708969014) (lf 548875) (lf 548875)) (node (lf 105015240155303) (lf 124809469526084) (lf 105015240155303) (lf 105015240155303)) (node (lf 1794139) (lf 1044936275599523896) (lf 1794139) (lf 1794139)) (lf 3359007)) (node (node (lf 1171471) (lf 9371981919621785370682) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1153006176531857422) (lf 101717107957927) (lf 101717107957927)) (lf 132506789404901) (lf 3490139)) (node (node (lf 3825410069) (lf 124804099325964) (lf 3825410069) (lf 3825410069)) (node (lf 175925887369248) (lf 999889287296352278) (lf 175925887369248) (lf 175925887369248)) (lf 141303419117745) (lf 1080963975053443126)) (node (node (lf 12148088997) (lf 124809469231136) (lf 12148088997) (lf 12148088997)) (node (lf 130856783577286) (lf 936836688792485920) (lf 130856783577286) (lf 130856783577286)) (lf 1007675) (lf 837765193840148526))) (node (node (node (lf 106501) (lf 981884780768084022) (lf 106501) (lf 106501)) (node (lf 11879702697) (lf 138003609223256) (lf 11879702697) (lf 11879702697)) (node (lf 16980353243) (lf 17181671484) (lf 16980353243) (lf 16980353243)) (lf 3211569)) (node (node (lf 5436088337) (lf 126450683084884) (lf 5436088337) (lf 5436088337)) (node (lf 3825655849) (lf 1153022669206519822) (lf 3825655849) (lf 3825655849)) (lf 892971) (lf 3285391)) (node (node (lf 1269787) (lf 17181925388) (lf 1269787) (lf 1269787)) (node (lf 56630687883331) (lf 140750240268310) (lf 56630687883331) (lf 56630687883331)) (lf 2007267) (lf 9060483156)) (node (node (lf 8486322021408760414342) (lf 124807321796646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16174948497) (lf 122060555943968) (lf 16174948497) (lf 16174948497)) (lf 1720444884832141422) (lf 981880382721572910))) (node (node (node (lf 204817) (lf 9372080996614564446262) (lf 204817) (lf 204817)) (node (lf 12550856883) (lf 140747554865164) (lf 12550856883) (lf 12550856883)) (node (lf 1876195) (lf 1153049061915164752) (lf 1876195) (lf 1876195)) (lf 3350935)) (node (node (lf 10403111059) (lf 8486529212276024311894) (lf 10403111059) (lf 10403111059)) (node (lf 11585104750433446281242) (lf 140752387686414) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 8389501029) (lf 3416479)) (node (node (lf 14832378005) (lf 140754333892628) (lf 14832378005) (lf 14832378005)) (node (lf 5436416069) (lf 855780696558796826) (lf 5436416069) (lf 5436416069)) (lf 7852433461) (lf 119855827910746)) (node (node (lf 12416524455) (lf 140752723509296) (lf 12416524455) (lf 12416524455)) (node (lf 1761367) (lf 140748628918310) (lf 1761367) (lf 1761367)) (lf 141304291885296) (lf 8855256909476329340980))) (node (node (node (lf 1646745) (lf 8412697184591615311930) (lf 1646745) (lf 1646745)) (node (lf 101716973625493) (lf 140751984590860) (lf 101716973625493) (lf 101716973625493)) (lf 108203214782563847118798918) (lf 3342673)) (node (node (lf 5838659603) (lf 9372026973210245202010) (lf 5838659603) (lf 5838659603)) (node (lf 105015911309487) (lf 140750240251924) (lf 105015911309487) (lf 105015911309487)) (lf 17114718383) (lf 981880385338818606)) (node (node (lf 10805772432) (lf 1022431474957811738) (lf 10805772432) (lf 10805772432)) (node (lf 6107521091) (lf 855774099891585056) (lf 6107521091) (lf 6107521091)) (lf 16443580633) (lf 1135033558995271782)) (node (node (lf 12550791339) (lf 16846143548) (lf 12550791339) (lf 12550791339)) (node (lf 999917878962176150) (lf 936853187909517360) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244301) (lf 9298122882434240004148)))) (node (node (node (node (lf 1204357) (lf 9297996782744185028662) (lf 1204357) (lf 1204357)) (node (lf 131404458762415) (lf 1022431477910601798) (lf 131404458762415) (lf 131404458762415)) (node (lf 12765696388194831515674) (lf 1153040264211398712) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178789)) (node (node (lf 11745239183) (lf 981902372551442516) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 7674566188674247294990) (lf 101717107859607) (lf 101717107859607)) (lf 132506789404841) (lf 3408225)) (node (node (lf 5973155865) (lf 124805575901196) (lf 5973155865) (lf 5973155865)) (node (lf 13356277955) (lf 999895884366217238) (lf 13356277955) (lf 13356277955)) (lf 1153054011731607728) (lf 102263641866298)) (node (node (lf 56628003282983) (lf 140754333990944) (lf 56628003282983) (lf 56628003282983)) (node (lf 130856783495310) (lf 882809991307231264) (lf 130856783495310) (lf 130856783495310)) (lf 2056379) (lf 8486340039101441851438))) (node (node (node (lf 1220741) (lf 9371927874227233570870) (lf 1220741) (lf 1220741)) (node (lf 132503030849681) (lf 127558584352872) (lf 132503030849681) (lf 132503030849681)) (node (lf 17114587355) (lf 140751448555600) (lf 17114587355) (lf 17114587355)) (lf 3424565)) (node (node (lf 14026940559) (lf 1135032458745249876) (lf 14026940559) (lf 14026940559)) (node (lf 11511025036863824265240) (lf 936853185627815950) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 811083) (lf 3482023)) (node (node (lf 6107389979) (lf 1022431474152505358) (lf 6107389979) (lf 6107389979)) (node (lf 14430052551) (lf 122060555862038) (lf 14430052551) (lf 14430052551)) (lf 2056403) (lf 131948912214023)) (node (node (lf 2751782949) (lf 1022431475763118118) (lf 2751782949) (lf 2751782949)) (node (lf 5704933443) (lf 140752387833888) (lf 5704933443) (lf 5704933443)) (lf 1720444884832141422) (lf 1026916379263762478))) (node (node (node (lf 598057) (lf 1035930175722389562) (lf 598057) (lf 598057)) (node (lf 12550824083) (lf 122056528363532) (lf 12550824083) (lf 12550824083)) (node (lf 1876069) (lf 17181688028) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 14161240211) (lf 9298239994716249522262) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 7969669061156398088212) (lf 105015911276699) (lf 105015911276699)) (lf 7584210991) (lf 3539325)) (node (node (lf 14765211796) (lf 1022418280549646358) (lf 14765211796) (lf 14765211796)) (node (lf 7047094345) (lf 122056125939738) (lf 7047094345) (lf 7047094345)) (lf 16980549861) (lf 1080983766396960858)) (node (node (lf 15637749925) (lf 1022424879901212728) (lf 15637749925) (lf 15637749925)) (node (lf 12618104419007622332438) (lf 1153029267886997542) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3416479) (lf 8043618184630142189620))) (node (node (node (lf 1006739467) (lf 9371927876426256826426) (lf 1006739467) (lf 1006739467)) (node (lf 1098979476296319140) (lf 999880490666328078) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 128108608413863) (lf 3359063)) (node (node (lf 118209782145171) (lf 1135033558256894048) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015844192430) (lf 7305604289999667413014) (lf 105015844192430) (lf 105015844192430)) (lf 13577312605488510992464) (lf 837768495797583924)) (node (node (lf 12013838499) (lf 1022407286104293408) (lf 12013838499) (lf 12013838499)) (node (lf 1704132) (lf 6789194540624220913696) (lf 1704132) (lf 1704132)) (lf 17248886969) (lf 1144046255673950320)) (node (node (lf 11879669925) (lf 124807724646468) (lf 11879669925) (lf 11879669925)) (node (lf 1777753) (lf 1153029268558086192) (lf 1777753) (lf 1777753)) (lf 3162383) (lf 9298140896832749518900)))) (node (node (node (node (lf 1597575) (lf 1080963973643927606) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 140752723689542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510733439131) (lf 14899724348) (lf 121510733439131) (lf 121510733439131)) (lf 3309861)) (node (node (lf 1140973581) (lf 1144031961552699476) (lf 1140973581) (lf 1140973581)) (node (lf 105015642742935) (lf 1153009475066789902) (lf 105015642742935) (lf 105015642742935)) (lf 15638241481) (lf 3514795)) (node (node (lf 14563877015) (lf 124807723646988) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 120956345876502) (lf 1613893) (lf 1613893)) (lf 958515) (lf 1035930177937129530)) (node (node (lf 88859811120682653817520134) (lf 1022431475628900388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513271052884049936) (lf 120959031050272) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 1711436586065756220) (lf 981880382318870574))) (node (node (node (lf 122887) (lf 1144014369366736950) (lf 122887) (lf 122887)) (node (lf 1466419) (lf 720654007852449804) (lf 1466419) (lf 1466419)) (node (lf 193520556769360) (lf 17181671614) (lf 193520556769360) (lf 193520556769360)) (lf 3473719)) (node (node (lf 936845490254913678) (lf 1144046255204073556) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416639145) (lf 140750240202766) (lf 12416639145) (lf 12416639145)) (lf 1958115) (lf 3424627)) (node (node (lf 12550627467) (lf 1022405086275698708) (lf 12550627467) (lf 12550627467)) (node (lf 15503777987) (lf 1153049058022850582) (lf 15503777987) (lf 15503777987)) (lf 1728691) (lf 139646433132551)) (node (node (lf 3288670245) (lf 140752723427366) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 140748494700580) (lf 14430134419) (lf 14430134419)) (lf 1153061709118554334) (lf 1144009971320225838))) (node (node (node (lf 1384583) (lf 8043744288718243676218) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 140749299908620) (lf 33538930286613) (lf 33538930286613)) (lf 107598678076771388835266596) (lf 3342661)) (node (node (lf 10182981044251920580612) (lf 1080983764853325914) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004372998078618) (lf 855771900062990356) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16175194343) (lf 3441023)) (node (node (lf 2214780943) (lf 124809469149206) (lf 2214780943) (lf 2214780943)) (node (lf 14564270279) (lf 122058542628890) (lf 14564270279) (lf 14564270279)) (lf 8523800663) (lf 126452897726560)) (node (node (lf 1400875) (lf 1044959920468590648) (lf 1400875) (lf 1400875)) (node (lf 122610110881991) (lf 999900284157624368) (lf 122610110881991) (lf 122610110881991)) (lf 3178761) (lf 8855274923874838855732))) (node (node (node (lf 10403045515) (lf 1135009369001033786) (lf 10403045515) (lf 10403045515)) (node (lf 1098979476296204436) (lf 7305586271203111387150) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 8781695141208057757862) (lf 3211609)) (node (node (lf 963870386017198214) (lf 1144052852273938528) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 139650796011694) (lf 6125039690877872898070) (lf 139650796011694) (lf 139650796011694)) (lf 13577312604388730732592) (lf 1035926879402246196)) (node (node (lf 8338730055520019054755) (lf 124805307662368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966988999) (lf 999895885037305888) (lf 14966988999) (lf 14966988999)) (lf 140753864818872) (lf 6862999539014284247086)) (node (node (lf 1392804) (lf 16846143678) (lf 1392804) (lf 1392804)) (node (lf 53332287332377) (lf 1153040263674527792) (lf 53332287332377) (lf 53332287332377)) (lf 3227925) (lf 1144013269855109172))))) (node (node (node (node (node (lf 90119) (lf 9372026952319524274228) (lf 90119) (lf 90119)) (node (lf 11142328842871013457934) (lf 1022431477776384068) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14564384969) (lf 104465953161272) (lf 14564384969) (lf 14564384969)) (lf 3277079)) (node (node (lf 1206973497100812292) (lf 9371972912422530613306) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11437512781245968597014) (lf 7305604285601620901902) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 57731273498697) (lf 3391835)) (node (node (lf 3825410071) (lf 9372026979807314968678) (lf 3825410071) (lf 3825410071)) (node (lf 1441184869865881632) (lf 999887088273063958) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 141303419314385) (lf 100064618610742)) (node (node (lf 99517145063587) (lf 1022431475360464928) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040730767) (lf 8560118000500578123808) (lf 16040730767) (lf 16040730767)) (lf 1024123) (lf 8412535048407959912494))) (node (node (node (lf 1597587) (lf 8855401025763917086774) (lf 1597587) (lf 1597587)) (node (lf 3288719377) (lf 140752723771472) (lf 3288719377) (lf 3288719377)) (node (lf 1126021967331868826) (lf 140751447654460) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3408175)) (node (node (lf 3288473613) (lf 1135026961187029076) (lf 3288473613) (lf 3288473613)) (node (lf 855784546461073558) (lf 999895883829346318) (lf 855784546461073558) (lf 855784546461073558)) (lf 909421) (lf 3424615)) (node (node (lf 14563942553) (lf 15235530764) (lf 14563942553) (lf 14563942553)) (node (lf 1026930679425286276) (lf 120959030968342) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 679987) (lf 1144016568389681159)) (node (node (lf 127005875364007) (lf 1022413883576811558) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948553) (lf 1153035864554209312) (lf 16174948553) (lf 16174948553)) (lf 140754468946140) (lf 8855401021365870575662))) (node (node (node (lf 1237127) (lf 9298194941127789690934) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 81367887151116) (lf 12550840499) (lf 12550840499)) (node (lf 1585320401054597152) (lf 8560262136579375169606) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473723)) (node (node (lf 10403094675) (lf 1080981565830070358) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 122060555796494) (lf 1531963) (lf 1531963)) (lf 137454927233194) (lf 3219847)) (node (node (lf 10805797013) (lf 138003608666132) (lf 10805797013) (lf 10805797013)) (node (lf 5436416071) (lf 999887088541499418) (lf 5436416071) (lf 5436416071)) (lf 8389566517) (lf 1080981567373705302)) (node (node (lf 7046897705) (lf 1022424879364341808) (lf 7046897705) (lf 7046897705)) (node (lf 12544308436063486623812) (lf 999900283486535718) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141304359002353) (lf 9372080992216517935150))) (node (node (node (lf 1384593) (lf 9298122885732774887482) (lf 1384593) (lf 1384593)) (node (lf 101716973740197) (lf 120959567183884) (lf 101716973740197) (lf 101716973740197)) (lf 1099004218327990436) (lf 3342663)) (node (node (lf 3691192343) (lf 8855473103149164445786) (lf 3691192343) (lf 3691192343)) (node (lf 8389107771) (lf 1153018271562596372) (lf 8389107771) (lf 8389107771)) (lf 1958119) (lf 819750798753185838)) (node (node (lf 1318945) (lf 1022407285701640218) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 1153035864151556122) (lf 14564335817) (lf 14564335817)) (lf 17248985321) (lf 1135032459483644004)) (node (node (lf 1400995) (lf 138001997414460) (lf 1400995) (lf 1400995)) (node (lf 118211661586583) (lf 122057602334768) (lf 118211661586583) (lf 118211661586583)) (lf 3326217) (lf 1080962874132299828)))) (node (node (node (node (lf 286739) (lf 837769592691966006) (lf 286739) (lf 286739)) (node (lf 97318524477583) (lf 1044959921273897028) (lf 97318524477583) (lf 97318524477583)) (node (lf 1558312547387064394) (lf 140749836877880) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3408159)) (node (node (lf 3154255887) (lf 9298239979323086733370) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 6125039686479826386958) (lf 101717107957911) (lf 101717107957911)) (lf 15638257893) (lf 3539291)) (node (node (lf 5972893717) (lf 124804502028300) (lf 5972893717) (lf 5972893717)) (node (lf 175925618933792) (lf 1153012774138593302) (lf 175925618933792) (lf 175925618933792)) (lf 1153054011731804368) (lf 1080963973643681799)) (node (node (lf 15369412773) (lf 138003608764448) (lf 15369412773) (lf 15369412773)) (node (lf 122059750949006) (lf 122056528592928) (lf 122059750949006) (lf 122059750949006)) (lf 2072827) (lf 7896044228741662457902))) (node (node (node (lf 172037) (lf 8412697182392592056374) (lf 172037) (lf 172037)) (node (lf 11879702673) (lf 1044959922616074328) (lf 11879702673) (lf 11879702673)) (node (lf 2072797) (lf 17181687868) (lf 2072797) (lf 2072797)) (lf 3244337)) (node (node (lf 5436219409) (lf 131948912312404) (lf 5436219409) (lf 5436219409)) (node (lf 3825655833) (lf 104463134588942) (lf 3825655833) (lf 3825655833)) (lf 909411) (lf 3375473)) (node (node (lf 3959644179) (lf 1022405085873045518) (lf 3959644179) (lf 3959644179)) (node (lf 12027664485213765386246) (lf 1153030366324899862) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2007251) (lf 125351037140999)) (node (node (lf 8486322024707362447494) (lf 138001461329958) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1728595) (lf 1044956070567280672) (lf 1728595) (lf 1728595)) (lf 1720444884832141422) (lf 8855419035764380090414))) (node (node (node (lf 335889) (lf 981886979388637242) (lf 335889) (lf 335889)) (node (lf 12282388643) (lf 122056125661196) (lf 12282388643) (lf 12282388643)) (node (lf 1892579) (lf 140752254074968) (lf 1892579) (lf 1892579)) (lf 3375425)) (node (node (lf 12013723795) (lf 8855464093750886432854) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446215706) (lf 1153049057485979662) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1957999) (lf 3441021)) (node (node (lf 10738679956) (lf 1022405086409916438) (lf 10738679956) (lf 10738679956)) (node (lf 5973286981) (lf 999895884634652698) (lf 5973286981) (lf 5973286981)) (lf 2072821) (lf 1035947770123173978)) (node (node (lf 15637749927) (lf 140754334122032) (lf 15637749927) (lf 15637749927)) (node (lf 48934106488855) (lf 936853187238428710) (lf 48934106488855) (lf 48934106488855)) (lf 3162371) (lf 9297978767246163886132))) (node (node (node (lf 1646761) (lf 8486484160886587736122) (lf 1646761) (lf 1646761)) (node (lf 134702591025317) (lf 127558113624076) (lf 134702591025317) (lf 134702591025317)) (lf 108203214782563847118798886) (lf 3375445)) (node (node (lf 5838921751) (lf 9372081016405773746266) (lf 5838921751) (lf 5838921751)) (node (lf 140200551866551) (lf 1153040261795479572) (lf 140200551866551) (lf 140200551866551)) (lf 1958063) (lf 1035923580867362862)) (node (node (lf 2617548835) (lf 138003608715290) (lf 2617548835) (lf 2617548835)) (node (lf 6107521035) (lf 999889287967440928) (lf 6107521035) (lf 6107521035)) (lf 16443580601) (lf 1144040758250029158)) (node (node (lf 11745452171) (lf 138004279394364) (lf 11745452171) (lf 11745452171)) (node (lf 972895731106496662) (lf 972881984928546864) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260685) (lf 9371909858729212428340)))) (node (node (node (node (lf 1138823) (lf 981884780365381686) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 1022435875957178438) (lf 131403519221903) (lf 131403519221903)) (node (lf 12765696388194831515674) (lf 108864402407484) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195173)) (node (node (lf 11745222795) (lf 117654187327572) (lf 11745222795) (lf 11745222795)) (node (lf 105015642841255) (lf 990879888481452046) (lf 105015642841255) (lf 105015642841255)) (lf 15638257865) (lf 3440993)) (node (node (lf 10268893333) (lf 124805710135308) (lf 10268893333) (lf 10268893333)) (node (lf 14161584323) (lf 1153018271696814102) (lf 14161584323) (lf 14161584323)) (lf 1153054011328954544) (lf 1026922978548154426)) (node (node (lf 56628003266595) (lf 1022408385884373028) (lf 56628003266595) (lf 56628003266595)) (node (lf 1712209) (lf 891817190561988640) (lf 1712209) (lf 1712209)) (lf 2072701) (lf 8855274920576303972398))) (node (node (node (lf 1351813) (lf 1026920777310273590) (lf 1351813) (lf 1351813)) (node (lf 16174686377) (lf 17181925598) (lf 16174686377) (lf 16174686377)) (node (lf 17114587351) (lf 120960776126552) (lf 17114587351) (lf 17114587351)) (lf 3359031)) (node (node (lf 11879587985) (lf 1080990361923141716) (lf 11879587985) (lf 11879587985)) (node (lf 101717107974313) (lf 972881982646845454) (lf 101717107974313) (lf 101717107974313)) (lf 811051) (lf 3539313)) (node (node (lf 10404369013426299748362) (lf 1044959917650018318) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15503794375) (lf 140752253534230) (lf 15503794375) (lf 15503794375)) (lf 2056371) (lf 131950455947348)) (node (node (lf 3288670247) (lf 1022435873809694758) (lf 3288670247) (lf 3288670247)) (node (lf 6107619411) (lf 1153049058693939232) (lf 6107619411) (lf 6107619411)) (lf 141304358887647) (lf 1035923578652721198))) (node (node (node (lf 79791760605869320014184452) (lf 1080966172667183162) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6863008549520194945170) (lf 140748226035724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 57731139018789) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 9372081014206750490710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 999881590580625428) (lf 105015911211163) (lf 105015911211163)) (lf 8523735143) (lf 3359103)) (node (node (lf 14765260948) (lf 1022424877619511318) (lf 14765260948) (lf 14765260948)) (node (lf 7047159881) (lf 140747823611930) (lf 7047159881) (lf 7047159881)) (lf 16980549813) (lf 1135026961187028997)) (node (node (lf 12416589993) (lf 1022431476971077688) (lf 12416589993) (lf 12416589993)) (node (lf 122610110882003) (lf 1153040263003439142) (lf 122610110882003) (lf 122610110882003)) (lf 3514795) (lf 837768493180338228))) (node (node (node (lf 1812045835) (lf 1026922976333529146) (lf 1812045835) (lf 1812045835)) (node (lf 1098979476296319124) (lf 1153002877996924942) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 131407143297191) (lf 3408215)) (node (node (lf 819738705199775878) (lf 1144040757645852768) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1144019321196298414) (lf 990876590483390486) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 13577312605488510992432) (lf 98961684070407)) (node (node (lf 11476983971) (lf 1022408385615937568) (lf 11476983971) (lf 11476983971)) (node (lf 1802448) (lf 855780696961450016) (lf 1802448) (lf 1802448)) (lf 17248755897) (lf 1144046255808168048)) (node (node (lf 11812552868) (lf 138001998397510) (lf 11812552868) (lf 11812552868)) (node (lf 53332287348821) (lf 1153030368069730352) (lf 53332287348821) (lf 53332287348821)) (lf 3211535) (lf 9371927873127721943092)))) (node (node (node (node (lf 1204363) (lf 1135007169977679926) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 140754334302278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610245066907) (lf 127556100358204) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 2214731791) (lf 119853210615892) (lf 2214731791) (lf 2214731791)) (node (lf 855785096552530086) (lf 999889286759481358) (lf 855785096552530086) (lf 855785096552530086)) (lf 15638241449) (lf 3539297)) (node (node (lf 10805780629) (lf 124807857881100) (lf 10805780629) (lf 10805780629)) (node (lf 11953868501719538221060) (lf 122055857504278) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 974947) (lf 1135009369000722437)) (node (node (lf 88859811120685952419553286) (lf 1022435873675477028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396716473473078722576) (lf 122058542678048) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1711436586065690684) (lf 95663954755630))) (node (node (node (lf 188423) (lf 8855464076158700388406) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 936826793187459084) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401054597152) (lf 17181687998) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309881)) (node (node (lf 1543675923) (lf 1144052852273938516) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 1153029266276384782) (lf 12416639129) (lf 12416639129)) (lf 2056431) (lf 3539315)) (node (node (lf 14698111115) (lf 138001461182484) (lf 14698111115) (lf 14698111115)) (node (lf 15503909063) (lf 6125039693076896153626) (lf 15503909063) (lf 15503909063)) (lf 1126034062429536434) (lf 139647037456468)) (node (node (lf 3825541157) (lf 140754334040102) (lf 3825541157) (lf 3825541157)) (node (lf 14698569923) (lf 140750240383012) (lf 14698569923) (lf 14698569923)) (lf 1153061709118554302) (lf 9298185929530488422446))) (node (node (node (lf 1646727) (lf 963872581281824826) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 12751175692) (lf 31339638464533) (lf 31339638464533)) (lf 134705812644005) (lf 3162439)) (node (node (lf 12147925139) (lf 1135026961187078234) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998013082) (lf 7969714097152671875092) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 17114734831) (lf 3473791)) (node (node (lf 1812127759) (lf 1044959918186889238) (lf 1812127759) (lf 1812127759)) (node (lf 15638012103) (lf 1044939577490210842) (lf 15638012103) (lf 15638012103)) (lf 8523800631) (lf 131950455947360)) (node (node (lf 3959808043) (lf 140754334187576) (lf 3959808043) (lf 3959808043)) (node (lf 122610110881943) (lf 8560118009296671146032) (lf 122610110881943) (lf 122610110881943)) (lf 3211529) (lf 9297996781644673400884))) (node (node (node (lf 11476787339) (lf 1144016568389992506) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 990874390923231246) (lf 1499191) (lf 1499191)) (lf 1044962122311188646) (lf 3227993)) (node (node (lf 963870385950048390) (lf 9298240002412830916708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094107697) (lf 855771900197208086) (lf 4094107697) (lf 4094107697)) (lf 141303419363561) (lf 1135006071204577332)) (node (node (lf 1351717) (lf 124807321747488) (lf 1351717) (lf 1351717)) (node (lf 16040730823) (lf 1153018272367902752) (lf 16040730823) (lf 16040730823)) (lf 140753864687800) (lf 8043591159733843034158)) (node (node (lf 1441956) (lf 127558584090728) (lf 1441956) (lf 1441956)) (node (lf 103971162662587912732344344) (lf 122060556075056) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277077) (lf 9298185932829023305780))))) (node (node (node (node (node (lf 155659) (lf 9372080995515052818484) (lf 155659) (lf 155659)) (node (lf 105015240155307) (lf 1022435875822960708) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564384921) (lf 936849882932019256) (lf 14564384921) (lf 14564384921)) (lf 3326231)) (node (node (lf 147335430619140) (lf 8855473085556978401338) (lf 147335430619140) (lf 147335430619140)) (node (lf 11437512780695877238806) (lf 990876589946519566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 62129454243913) (lf 3440987)) (node (node (lf 5972893719) (lf 9372081023002843512934) (lf 5972893719) (lf 5972893719)) (node (lf 175925887434800) (lf 8560009908611962896406) (lf 175925887434800) (lf 175925887434800)) (lf 141303419314353) (lf 1035927978913873974)) (node (node (lf 12148056227) (lf 1022435873407041568) (lf 12148056227) (lf 12148056227)) (node (lf 14966907023) (lf 1153022670414479392) (lf 14966907023) (lf 14966907023)) (lf 1040507) (lf 8855256906177794457646))) (node (node (node (lf 1597603) (lf 9298122883533751631926) (lf 1597603) (lf 1597603)) (node (lf 7583703087) (lf 140754334384208) (lf 7583703087) (lf 7583703087)) (node (lf 16980353243) (lf 140751984590908) (lf 16980353243) (lf 16980353243)) (lf 3440943)) (node (node (lf 5435957261) (lf 1144034160575987796) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 1153018271159943182) (lf 1515577) (lf 1515577)) (lf 893027) (lf 3457383)) (node (node (lf 14564139161) (lf 16846143500) (lf 14564139161) (lf 14564139161)) (node (lf 1630279) (lf 122058542596118) (lf 1630279) (lf 1630279)) (lf 111830139851395718072385586) (lf 117656804573268)) (node (node (lf 6715398561535624495238) (lf 1022418281623388198) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16174948497) (lf 999917875270189088) (lf 16174948497) (lf 16174948497)) (lf 139105000128732) (lf 9298122879135705120814))) (node (node (node (lf 1368199) (lf 9298239977124063477814) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 104463671148556) (lf 12148170915) (lf 12148170915)) (node (lf 827491) (lf 1153040265150922822) (lf 827491) (lf 827491)) (lf 3506491)) (node (node (lf 12013707411) (lf 1135024762163822678) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 140752253468686) (lf 32439015923739) (lf 32439015923739)) (lf 7584194661) (lf 3375485)) (node (node (lf 14832378011) (lf 1044959918052671508) (lf 14832378011) (lf 14832378011)) (node (lf 5973286983) (lf 8560009910810986151962) (lf 5973286983) (lf 5973286983)) (lf 7852564565) (lf 1135024762902249558)) (node (node (lf 11342766245) (lf 1022431476434206768) (lf 11342766245) (lf 11342766245)) (node (lf 102762974708232082422267924) (lf 1153022670817132582) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17249067249) (lf 819754093865517108))) (node (node (node (lf 1646737) (lf 9371909862027747311674) (lf 1646737) (lf 1646737)) (node (lf 101716973740181) (lf 140750776483852) (lf 101716973740181) (lf 101716973740181)) (lf 1892455) (lf 3211601)) (node (node (lf 5838675991) (lf 9298194960918998990938) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 104463537242132) (lf 68723570860085) (lf 68723570860085)) (lf 16040911023) (lf 837765197262700590)) (node (node (lf 794657) (lf 1022408385213284378) (lf 794657) (lf 794657)) (node (lf 15638077641) (lf 1044957169676255258) (lf 15638077641) (lf 15638077641)) (lf 17248985305) (lf 1144039658738401380)) (node (node (lf 1532075) (lf 15235514428) (lf 1532075) (lf 1532075)) (node (lf 122609976533143) (lf 1044931877553012784) (lf 122609976533143) (lf 122609976533143)) (lf 3178765) (lf 1135006070466052148)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412553067204515938358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 140752723673156) (lf 131403519221927) (lf 131403519221927)) (node (lf 1558312547387064346) (lf 972881985465417784) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3490079)) (node (node (lf 3154239499) (lf 9372026955618059157562) (lf 3154239499) (lf 3154239499)) (node (lf 105015777091751) (lf 855771899660337166) (lf 105015777091751) (lf 105015777091751)) (lf 16175145191) (lf 3318163)) (node (node (lf 3825475609) (lf 124804636262412) (lf 3825475609) (lf 3825475609)) (node (lf 1597507) (lf 792716001816215574) (lf 1597507) (lf 1597507)) (lf 1153054011731804336) (lf 1080963975187660854)) (node (node (lf 8412526037914533249156) (lf 1044959918857977888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130855843971214) (lf 1044923081459990560) (lf 130855843971214) (lf 130855843971214)) (lf 2089211) (lf 8043618181331607306286))) (node (node (node (lf 303109) (lf 8855419040162426601526) (lf 303109) (lf 303109)) (node (lf 16174686383) (lf 140754334449752) (lf 16174686383) (lf 16174686383)) (node (lf 14967070935) (lf 140753058463804) (lf 14967070935) (lf 14967070935)) (lf 3309873)) (node (node (lf 10805715087) (lf 138546787385428) (lf 10805715087) (lf 10805715087)) (node (lf 3825639465) (lf 122055320633358) (lf 3825639465) (lf 3825639465)) (lf 909387) (lf 3408241)) (node (node (lf 6107127827) (lf 1022408384407977998) (lf 6107127827) (lf 6107127827)) (node (lf 12027736542807803314182) (lf 999913476552523798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2007219) (lf 126452897726548)) (node (node (lf 8486322024707295297670) (lf 1022424878693253158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 140752253616160) (lf 5839167571) (lf 5839167571)) (lf 210015244730486) (lf 9298140893534214635566))) (node (node (node (lf 598033) (lf 102261024522298) (lf 598033) (lf 598033)) (node (lf 12282388627) (lf 104464342319116) (lf 12282388627) (lf 12282388627)) (node (lf 1859779) (lf 140752388292696) (lf 1859779) (lf 1859779)) (lf 3408193)) (node (node (lf 14161207443) (lf 8855473100950141190230) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 5903633724897170210836) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7584211047) (lf 3473789)) (node (node (lf 120957017735316) (lf 1022407285433204758) (lf 120957017735316) (lf 120957017735316)) (node (lf 7047028805) (lf 1153018271965249562) (lf 7047028805) (lf 7047028805)) (lf 2007269) (lf 1080983764853276677)) (node (node (lf 11879653541) (lf 124806918275128) (lf 11879653541) (lf 11879653541)) (node (lf 12618104419557713788998) (lf 120959031099430) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3195139) (lf 837768492375031860))) (node (node (node (lf 7379454317793767374980) (lf 8855419042361449857082) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702591025301) (lf 17181687820) (lf 134702591025301) (lf 134702591025301)) (lf 108203214782563297027211302) (lf 3424597)) (node (node (lf 84023517546404981246148614) (lf 1080989262411497568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 140200551866543) (lf 140752387735572) (lf 140200551866543) (lf 140200551866543)) (lf 1974385) (lf 1135002772669693998)) (node (node (lf 11208532131) (lf 1044959918455324698) (lf 11208532131) (lf 11208532131)) (node (lf 14832771269) (lf 855775199403229216) (lf 14832771269) (lf 14832771269)) (lf 16443449529) (lf 1135039056419192944)) (node (node (lf 12550758563) (lf 17181728828) (lf 12550758563) (lf 12550758563)) (node (lf 999917878962077846) (lf 120959031181360) (lf 999917878962077846) (lf 999917878962077846)) (lf 3293453) (lf 981883681256456244)))) (node (node (node (node (lf 1204359) (lf 100062001266742) (lf 1204359) (lf 1204359)) (node (lf 105015105904783) (lf 124809469542470) (lf 105015105904783) (lf 105015105904783)) (node (lf 122610379350227) (lf 118760007204924) (lf 122610379350227) (lf 122610379350227)) (lf 3227941)) (node (node (lf 783705509597364358) (lf 1080981565829988436) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015642841239) (lf 999887087736193038) (lf 105015642841239) (lf 105015642841239)) (lf 15638257833) (lf 3473761)) (node (node (lf 10805780631) (lf 124806381305868) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 999900282412793878) (lf 14161600707) (lf 14161600707)) (lf 974965) (lf 1026922978682372154)) (node (node (lf 56628540203047) (lf 124807321780260) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192721) (lf 936853186835775520) (lf 62128917192721) (lf 62128917192721)) (lf 1711436586065756268) (lf 9297996778346138517550))) (node (node (node (lf 1613957) (lf 1080963973644025910) (lf 1613957) (lf 1613957)) (node (lf 16174686353) (lf 140753059471464) (lf 16174686353) (lf 16174686353)) (node (lf 139652943790294) (lf 140751985426520) (lf 139652943790294) (lf 139652943790294)) (lf 3408183)) (node (node (lf 14027071633) (lf 1135033558256894036) (lf 14027071633) (lf 14027071633)) (node (lf 101717107974297) (lf 120959030902798) (lf 101717107974297) (lf 101717107974297)) (lf 614443) (lf 3359091)) (node (node (lf 12550627475) (lf 140752723230734) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 1044957169407819798) (lf 127008023060679) (lf 127008023060679)) (lf 1859795) (lf 138547525812308)) (node (node (lf 3825541159) (lf 124809469280294) (lf 3825541159) (lf 3825541159)) (node (lf 14698602707) (lf 1153018272636338212) (lf 14698602707) (lf 14698602707)) (lf 141304358756543) (lf 1080959575597514798))) (node (node (node (lf 1187975) (lf 1135009369000935482) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 104464745021452) (lf 1482805) (lf 1482805)) (lf 107598678076773038304280644) (lf 3547567)) (node (node (lf 1220629) (lf 1026940568519573594) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1153003977911222292) (lf 102816351084699) (lf 102816351084699)) (lf 7449927727) (lf 3383707)) (node (node (lf 2214813719) (lf 1022425977131155478) (lf 2214813719) (lf 2214813719)) (node (lf 13490512069) (lf 936853186433122330) (lf 13490512069) (lf 13490512069)) (lf 16443547829) (lf 1135026961187028999)) (node (node (lf 15637815465) (lf 124809335210040) (lf 15637815465) (lf 15637815465)) (node (lf 119311441748167) (lf 855785096081768496) (lf 119311441748167) (lf 119311441748167)) (lf 3547567) (lf 8412553066105004310580))) (node (node (node (lf 2885787659) (lf 1035930175722487866) (lf 2885787659) (lf 2885787659)) (node (lf 9002839869819446395028) (lf 6124994650483552600078) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1071984270166999238) (lf 3424599)) (node (node (lf 963853893275631750) (lf 1135039055815114848) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796044470) (lf 999883789738131478) (lf 139650796044470) (lf 139650796044470)) (lf 13577312605488510795824) (lf 98965106982964)) (node (node (lf 12013854883) (lf 1022413883174158368) (lf 12013854883) (lf 12013854883)) (node (lf 1802436) (lf 7674638256163890004000) (lf 1802436) (lf 1802436)) (lf 15638143161) (lf 1144052852273938439)) (node (node (lf 11812552868) (lf 138002669486160) (lf 11812552868) (lf 11812552868)) (node (lf 53332287348809) (lf 1153035865627951152) (lf 53332287348809) (lf 53332287348809)) (lf 3178773) (lf 1080962874132398132)))) (node (node (node (node (lf 1335435) (lf 1144014369366638646) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 1022435876628267088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126021967399051474) (lf 17181425724) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3211559)) (node (node (lf 3288473615) (lf 1026940568519524436) (lf 3288473615) (lf 3288473615)) (node (lf 855785096552530070) (lf 1153011674090078222) (lf 855785096552530070) (lf 855785096552530070)) (lf 16175145161) (lf 3457381)) (node (node (lf 12416393365) (lf 124808529051660) (lf 12416393365) (lf 12416393365)) (node (lf 11953940559313576148996) (lf 140747555176470) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 974931) (lf 1135009369000722439)) (node (node (lf 127005875314855) (lf 1044959919126413348) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712329) (lf 1044939577892864032) (lf 1712329) (lf 1712329)) (lf 14020088513050675347516) (lf 1080959575597416494))) (node (node (node (lf 319495) (lf 9298185933928534933558) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 120955808628748) (lf 3959857203) (lf 3959857203)) (node (lf 193520556769312) (lf 140753059168360) (lf 193520556769312) (lf 193520556769312)) (lf 3359035)) (node (node (lf 1812111379) (lf 981902372954128470) (lf 1812111379) (lf 1812111379)) (node (lf 12416622761) (lf 1153030365788028942) (lf 12416622761) (lf 12416622761)) (lf 1958059) (lf 3252619)) (node (node (lf 14698373275) (lf 1022424877485293588) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 855771900465643546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007157) (lf 981902375571374166)) (node (node (lf 7046766629) (lf 1022418282294476848) (lf 7046766629) (lf 7046766629)) (node (lf 14698569875) (lf 855780697364103206) (lf 14698569875) (lf 14698569875)) (lf 1153061709118423230) (lf 8855473078959908634670))) (node (node (node (lf 1187973) (lf 8412679170193105797178) (lf 1187973) (lf 1187973)) (node (lf 33538661720085) (lf 14898659340) (lf 33538661720085) (lf 33538661720085)) (lf 128108474179749) (lf 3211591)) (node (node (lf 12147957909) (lf 1144034160576036954) (lf 12147957909) (lf 12147957909)) (node (lf 1126002723126591642) (lf 999887088138846228) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1974511) (lf 3506559)) (node (node (lf 157232310468630) (lf 140752723296278) (lf 157232310468630) (lf 157232310468630)) (node (lf 14027399365) (lf 140750240301082) (lf 14027399365) (lf 14027399365)) (lf 7986798679) (lf 138547525812320)) (node (node (lf 3959775267) (lf 15235268668) (lf 3959775267) (lf 3959775267)) (node (lf 119311441649815) (lf 1153022671488221232) (lf 119311441649815) (lf 119311441649815)) (lf 3227913) (lf 9371783757939645825076))) (node (node (node (lf 11476885643) (lf 8486529196882861523002) (lf 11476885643) (lf 11476885643)) (node (lf 31339772698647) (lf 999881590177972238) (lf 31339772698647) (lf 31339772698647)) (lf 1071983720075411622) (lf 3277145)) (node (node (lf 1253401) (lf 9372026978707803340900) (lf 1253401) (lf 1253401)) (node (lf 4094107681) (lf 7305631311597431685142) (lf 4094107681) (lf 4094107681)) (lf 141303419363537) (lf 1144013270459334708)) (node (node (lf 55528894308389) (lf 138001461280800) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027382927) (lf 855785095008026656) (lf 14027382927) (lf 14027382927)) (lf 134155989614776) (lf 810743596881182766)) (node (node (lf 1433647) (lf 138004280098920) (lf 1433647) (lf 1433647)) (node (lf 12691760790363645214744) (lf 140752253747248) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326229) (lf 9371972909123995729972))))) (node (node (node (node (node (lf 286731) (lf 837769591886659638) (lf 286731) (lf 286731)) (node (lf 97318524510351) (lf 124809335308356) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311374549144) (lf 122058139205688) (lf 119311374549144) (lf 119311374549144)) (lf 3162395)) (node (node (lf 147335631970308) (lf 9298194943326812946490) (lf 147335631970308) (lf 147335631970308)) (node (lf 105015777091763) (lf 999883789201260558) (lf 105015777091763) (lf 105015777091763)) (lf 62129454243881) (lf 3473755)) (node (node (lf 2214797333) (lf 9372081028500401651824) (lf 2214797333) (lf 2214797333)) (node (lf 175925887434784) (lf 1153009475603660822) (lf 175925887434784) (lf 175925887434784)) (lf 132506789224625) (lf 1080963973643681797)) (node (node (lf 15369281699) (lf 124809335013408) (lf 15369281699) (lf 15369281699)) (node (lf 16040845455) (lf 104464342548512) (lf 16040845455) (lf 16040845455)) (lf 1007707) (lf 9297978763947629002798))) (node (node (node (lf 7158066364012550996100) (lf 9371909859828724056118) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124826914795094032) (lf 124809469689944) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810651) (lf 14899970108) (lf 1810651) (lf 1810651)) (lf 3457327)) (node (node (lf 3288604689) (lf 125351037239380) (lf 3288604689) (lf 3288604689)) (node (lf 3825655861) (lf 999900281875922958) (lf 3825655861) (lf 3825655861)) (lf 893003) (lf 3457387)) (node (node (lf 7969822190145161576596) (lf 127558583386124) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 56630687899719) (lf 1044939577221775382) (lf 56630687899719) (lf 56630687899719)) (lf 2056437) (lf 8926265428)) (node (node (lf 8486285992611741450374) (lf 137999849848870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174948553) (lf 1153040262600785952) (lf 16174948553) (lf 16174948553)) (lf 2089087) (lf 9371909855430677545006))) (node (node (node (lf 1630343) (lf 9372026953419035902006) (lf 1630343) (lf 1630343)) (node (lf 12148170899) (lf 122055857192972) (lf 12148170899) (lf 12148170899)) (node (lf 843875) (lf 1153049061244076102) (lf 843875) (lf 843875)) (lf 3522875)) (node (node (lf 14161191059) (lf 1144031961552781398) (lf 14161191059) (lf 14161191059)) (node (lf 11585104750433446281258) (lf 1044957168870948878) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 8389533805) (lf 3391869)) (node (node (lf 14832328853) (lf 140752723279892) (lf 14832328853) (lf 14832328853)) (node (lf 7047028807) (lf 1153009475872096282) (lf 7047028807) (lf 7047028807)) (lf 7852564533) (lf 119855693693018)) (node (node (lf 11879653543) (lf 1044959919931719728) (lf 11879653543) (lf 11879653543)) (node (lf 12544308434414017740820) (lf 104464745201702) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249050865) (lf 8412535051706494795828))) (node (node (node (lf 1384601) (lf 981886979791339578) (lf 1384601) (lf 1384601)) (node (lf 99517816152213) (lf 140751447654412) (lf 99517816152213) (lf 99517816152213)) (lf 57731273252903) (lf 3244369)) (node (node (lf 3691175955) (lf 9298239996915272777818) (lf 3691175955) (lf 3691175955)) (node (lf 8389107765) (lf 140747420958740) (lf 8389107765) (lf 8389107765)) (lf 2089199) (lf 963865986829303854)) (node (node (lf 6509830161) (lf 1022424877887946778) (lf 6509830161) (lf 6509830161)) (node (lf 15638143177) (lf 1153049058291286042) (lf 15638143177) (lf 15638143177)) (lf 17248985273) (lf 1080990363466727526)) (node (node (lf 1400971) (lf 15235530812) (lf 1400971) (lf 1400971)) (node (lf 999917878962176198) (lf 140749300006960) (lf 999917878962176198) (lf 999917878962176198)) (lf 3195149) (lf 1144013269855010868)))) (node (node (node (node (lf 1138821) (lf 8855274924974350483510) (lf 1138821) (lf 1138821)) (node (lf 105015240155279) (lf 140754334285892) (lf 105015240155279) (lf 105015240155279)) (node (lf 1558312547386998810) (lf 140750240546872) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3522847)) (node (node (lf 9961448974183116652550) (lf 9372080998813587701818) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015777091735) (lf 7305631307199385174030) (lf 105015777091735) (lf 105015777091735)) (lf 132506789404873) (lf 3375457)) (node (node (lf 5972959257) (lf 124805307432972) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 855780696290361366) (lf 4765294659) (lf 4765294659)) (lf 1085498367650955440) (lf 1135007170716205110)) (node (node (lf 1368103) (lf 140752723378208) (lf 1368103) (lf 1368103)) (node (lf 130856783577230) (lf 140748226265120) (lf 130856783577230) (lf 130856783577230)) (lf 2056411) (lf 837765194645454894))) (node (node (node (lf 565253) (lf 9298140897932261146678) (lf 565253) (lf 565253)) (node (lf 132503030849705) (lf 16846143708) (lf 132503030849705) (lf 132503030849705)) (node (lf 140202699612375) (lf 120960239255632) (lf 140202699612375) (lf 140202699612375)) (lf 3375413)) (node (node (lf 11879456911) (lf 139646433230932) (lf 11879456911) (lf 11879456911)) (node (lf 3825639449) (lf 140747018305550) (lf 3825639449) (lf 3825639449)) (lf 909355) (lf 3457393)) (node (node (lf 3959644171) (lf 1022424877082640398) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821732469624815622) (lf 1153035863883120662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056419) (lf 131948912214021)) (node (node (lf 1384489) (lf 1022425978204897318) (lf 1384489) (lf 1384489)) (node (lf 6107603027) (lf 1044957170078908448) (lf 6107603027) (lf 6107603027)) (lf 210015244730478) (lf 9371927869829187059758))) (node (node (node (lf 335897) (lf 1026922976333430842) (lf 335897) (lf 335897)) (node (lf 12550824099) (lf 936836688792256524) (lf 12550824099) (lf 12550824099)) (node (lf 1859747) (lf 1153049062452035672) (lf 1859747) (lf 1859747)) (lf 3440961)) (node (node (lf 12013756563) (lf 9298194958719975735382) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 855766402504769556) (lf 105015911276715) (lf 105015911276715)) (lf 8523751535) (lf 3506557)) (node (node (lf 14765260954) (lf 1022408384944848918) (lf 14765260954) (lf 14765260954)) (node (lf 5973352521) (lf 104463939895322) (lf 5973352521) (lf 5973352521)) (lf 2007221) (lf 1080983764853276679)) (node (node (lf 12416524453) (lf 124807321944120) (lf 12416524453) (lf 12416524453)) (node (lf 12618104419557713788950) (lf 140750240399398) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3293443) (lf 7896044232040197341236))) (node (node (node (lf 1138699) (lf 9298140900131284402234) (lf 1138699) (lf 1138699)) (node (lf 828761849185206420) (lf 855765302590472206) (lf 828761849185206420) (lf 828761849185206420)) (lf 131407277777063) (lf 3473749)) (node (node (lf 118209782161559) (lf 1080990361923141728) (lf 118209782161559) (lf 118209782161559)) (node (lf 140200551833775) (lf 855768601662275606) (lf 140200551833775) (lf 140200551833775)) (lf 62129454063665) (lf 1144009971924451374)) (node (node (lf 11476967587) (lf 140752723329050) (lf 11476967587) (lf 11476967587)) (node (lf 14765654212) (lf 999890387479085088) (lf 14765654212) (lf 14765654212)) (lf 17248887001) (lf 1135039056553410672)) (node (node (lf 12550758539) (lf 17181925436) (lf 12550758539) (lf 12550758539)) (node (lf 999917328870719638) (lf 140750240481328) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326221) (lf 8855419039062914973748)))) (node (node (node (node (lf 1335431) (lf 1026920777310175286) (lf 1335431) (lf 1335431)) (node (lf 105015105872015) (lf 1044959921408114758) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610379350171) (lf 14765506620) (lf 122610379350171) (lf 122610379350171)) (lf 3260709)) (node (node (lf 1187857) (lf 1135024762163740756) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 8560009904213916385294) (lf 100617327796375) (lf 100617327796375)) (lf 16175145189) (lf 3490145)) (node (node (lf 12416393367) (lf 124806918242316) (lf 12416393367) (lf 12416393367)) (node (lf 1017928977795809475) (lf 104463671459862) (lf 1017928977795809475) (lf 1017928977795809475)) (lf 958547) (lf 1035930177802911802)) (node (node (lf 88858040197222780681601030) (lf 1022424878559035428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1513262256791027728) (lf 972881983854805024) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 14020088513050675347516) (lf 9371783754641110941742))) (node (node (node (lf 1105927) (lf 1135007169977778230) (lf 1105927) (lf 1105927)) (node (lf 1080961229026295952) (lf 140754334580840) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287299617) (lf 14899970238) (lf 53332287299617) (lf 53332287299617)) (lf 3424567)) (node (node (lf 14027202705) (lf 1135039055815114836) (lf 14027202705) (lf 14027202705)) (node (lf 12416639157) (lf 1044939576684904462) (lf 12416639157) (lf 12416639157)) (lf 109412288176133264657432618) (lf 3391859)) (node (node (lf 14698111123) (lf 140754333843470) (lf 14698111123) (lf 14698111123)) (node (lf 14430036163) (lf 140752387751958) (lf 14430036163) (lf 14430036163)) (lf 1859763) (lf 139646433132549)) (node (node (lf 7046766631) (lf 1044959919260631078) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 104464610983972) (lf 14430134467) (lf 14430134467)) (lf 140203773386943) (lf 1135002771931267118))) (node (node (node (lf 1253511) (lf 1144016568389894202) (lf 1253511) (lf 1253511)) (node (lf 33538930286643) (lf 120957419438092) (lf 33538930286643) (lf 33538930286643)) (lf 107598678076773038304280612) (lf 3227973)) (node (node (lf 10182836929063844724740) (lf 1035947767908532314) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998078634) (lf 855768601528057876) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8523735087) (lf 3408255)) (node (node (lf 2214813711) (lf 1022431474689376278) (lf 2214813711) (lf 2214813711)) (node (lf 14027399367) (lf 972881983452151834) (lf 14027399367) (lf 14027399367)) (lf 8523800679) (lf 125353386082400)) (node (node (lf 15637881001) (lf 138003608961080) (lf 15637881001) (lf 15637881001)) (node (lf 119311441748119) (lf 7674674293757002055728) (lf 119311441748119) (lf 119311441748119)) (lf 3383707) (lf 8486340042399976734772))) (node (node (node (lf 5033271307) (lf 1080966172667281466) (lf 5033271307) (lf 5033271307)) (node (lf 1098977826827436180) (lf 855766402102116366) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1071984270166999206) (lf 3473751)) (node (node (lf 7896026202252887867526) (lf 1144046255204073568) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139650796044462) (lf 1153006177068728342) (lf 139650796044462) (lf 139650796044462)) (lf 13577312605488242360368) (lf 1026919677798285319)) (node (node (lf 12013887651) (lf 1022418281220735008) (lf 12013887651) (lf 12013887651)) (node (lf 14765654212) (lf 990888685782564896) (lf 14765654212) (lf 14765654212)) (lf 140753864818904) (lf 1144052852877934716)) (node (node (lf 1441962) (lf 138003206357080) (lf 1441962) (lf 1441962)) (node (lf 53332287332425) (lf 999917876343930928) (lf 53332287332425) (lf 53332287332425)) (lf 3195157) (lf 1135006070466150452)))) (node (node (node (node (lf 1597579) (lf 8043744286519220420662) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 138003609157712) (lf 1450033) (lf 1450033)) (node (lf 1126021967399051418) (lf 140750642249788) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3309863)) (node (node (lf 5435957263) (lf 1035947767908483156) (lf 5435957263) (lf 5435957263)) (node (lf 828762948696850582) (lf 1153012773601722382) (lf 828762948696850582) (lf 828762948696850582)) (lf 16175145129) (lf 3359079)) (node (node (lf 14563877013) (lf 124809065988108) (lf 14563877013) (lf 14563877013)) (node (lf 97926681115941660810297348) (lf 936853186164686870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 974899) (lf 1135009369739460666)) (node (node (lf 100617059360931) (lf 140752723410980) (lf 100617059360931) (lf 100617059360931)) (node (lf 1974481) (lf 140750240350240) (lf 1974481) (lf 1974481)) (lf 1153060609606975708) (lf 1135002771931168814))) (node (node (node (lf 581639) (lf 9371972910223507357750) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 122055320256524) (lf 3959873587) (lf 3959873587)) (node (lf 193520556703776) (lf 1153030369411907652) (lf 193520556703776) (lf 193520556703776)) (lf 3391803)) (node (node (lf 1812127763) (lf 8855419057754612645974) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 1153035863346249742) (lf 12416622745) (lf 12416622745)) (lf 1859755) (lf 3449251)) (node (node (lf 120409073868947) (lf 1022431474555158548) (lf 120409073868947) (lf 120409073868947)) (node (lf 1646665) (lf 7305631313796454940698) (lf 1646665) (lf 1646665)) (lf 8389566565) (lf 117656804655190)) (node (node (lf 3825606697) (lf 124806381404208) (lf 3825606697) (lf 3825606697)) (node (lf 981902380672499858) (lf 1153018272770555942) (lf 981902380672499858) (lf 981902380672499858)) (lf 1148555359906676926) (lf 9298194936729743179822))) (node (node (node (lf 1384581) (lf 8486466146488078221370) (lf 1384581) (lf 1384581)) (node (lf 93091568025198314593337380) (lf 17180360716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1099005867797004484) (lf 3227975)) (node (node (lf 810731505810817156) (lf 9298185953719744233562) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227823600260169882) (lf 1153009475469443092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16175194287) (lf 3539327)) (node (node (lf 157232310468622) (lf 140754333909014) (lf 157232310468622) (lf 157232310468622)) (node (lf 14564270277) (lf 1153030366593335322) (lf 14564270277) (lf 14564270277)) (lf 7986798647) (lf 139647037456480)) (node (node (lf 3959775243) (lf 16845881404) (lf 3959775243) (lf 3959775243)) (node (lf 122609976631495) (lf 104465416290352) (lf 122609976631495) (lf 122609976631495)) (lf 3260681) (lf 981883680853753908))) (node (node (node (lf 93468824289419) (lf 8855464078357723643962) (lf 93468824289419) (lf 93468824289419)) (node (lf 11437512781245968695334) (lf 1153003977508569102) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1908841) (lf 3342681)) (node (node (lf 1677910037) (lf 9372081021903331885156) (lf 1677910037) (lf 1677910037)) (node (lf 4094042145) (lf 7969714098252183502870) (lf 4094042145) (lf 4094042145)) (lf 141303419363505) (lf 837769595309211702)) (node (node (lf 10773132748219717271556) (lf 1022424878290599968) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16040845521) (lf 7674674284960909033504) (lf 16040845521) (lf 16040845521)) (lf 140753059381432) (lf 9297969756748374245422)) (node (node (lf 26941189316623) (lf 17181925566) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691792317210438467608) (lf 140752387964976) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162391) (lf 8855473082258443518004))))))
set_option maxRecDepth 524288 in
private def p22717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8429784bb0a4e35a438984970a1a142c22f857908c2074c05b803500da33043b1859113de0b9c171818b0de11d8e25d852f08ee011c2c887690e3e1d8c170818b0df51d8e4f589a708ce278a389c761097632e438981d3093e14323b0c4bb0a4e127428583630aed1c4e26081f71ad216443b089ef05c61c543898d5e8ec335a43b087631abd32e66b485270af2127c24e89ef13b60bf417d89911396141c65c4d698b22149c6ae89ef1ad215ec4ed812305fa26426b4c497057e35a444082e10ff535a615f84970fab0b9c17187d49abb149c2bb81250af132e625d85111aba02cc0368cb900820e326b3c3190785359663f86348bbf177c06c86a90bf535866b085dc9ac719ec6b0c6bd0ccd357e11a806c9abb00d41b84cb78b1a32da30ac6bd0c29356e058806c9ab304940364d5798d61504253859488270b2c6a684129aab0a8c14d80c9022e03d26a9c58f09ce16fa699cd330842130c1de83bb03ce35460f180269a0b16342748d049a9f161c11f8131190a10346a6c6470caa1a2a6a5c58d09c216ea6a4c0b302d1351e35f86749a8b04940e98d43816e01b26a0c6550c8d34fe35886a48da70cec23a463d8da618f42d5c5850b56147c1634d3d8d2210f269dcc990d8934e6279821f043133b62c48cec995316240988c67059212d46544d378b1204c42074d358d921a42699c535084134c634b8cfa99bb12042794c5d873e0e32353c5910d4e3172303c6c10c0d315e66e80528d4f16440f681ef18ad18ee346863a879f0ecc1e744b78d4e12da697c4db0b7134b626f82189a57160c2ac85ac8ba317443634d2983d2130a693c5370985175e2c386970bae33ea692c59105da13a42df4d2383ca07da2ebc6810b52175c28a86c50b29348636a868099f7161c207840d095a33ea68bc5870d061b1c68b45af8b0a16ba68fc165087d347619d8c529a371b1c364864c9a33137466346978b061b4c36b85d70ba21b143418d168ba7174c34b4d17881e103425385170b29345606480fa9a270fcc1e74d1181120e3a687c4d71945343626e84c29a1716142ca8cef1a1316142ab84d30b5511b6223846c9a0f112c271833b08f9341617685ba9a070bbc2dd4d01839607142304cff8896113c0d346898ba61a222d2c5910b4933f636486828d471a8c36c4cfb8a3a16a267cc44d089e009a67bc393071d33d663186aa99e7133c2d44cf18892331a677cce30da5189631286a38d7e1a8a33bc6a50d6219da676c23f058d33ae08c80f28b5316142d44ce996e62c3c0aa8b4899cf076c112820099cb1a04671c6d50d89189e358862699c3069427281a899bf030406f4cdd8d52177a237c24d0a76033414e420d808a11bc10681a699b700cc0e2816d031909e614782c084df09bc296827899b301140e382090349031e06380c50a75335e12182d699ab090414e4cd38a720f9a668c3d30a75333e018811d00d932ee238835b197533362a7827299972e4c1a38b9c9993071c0e281f2998f16440f284c2998b138c2614cbb808a32ea661c28d04120bc2660c045039201b265fc2f109d20bd265ec1e1098532ee0d4802506790f7e1ef853a9973011c1ad806c97672ecc2778ba2996f164417a4cb58b1a14ea659c54f04ed32c60a182768c271b0c3094cad838a32b2657c12102d132b6022816d0351000e1048045038e06aa000c00900060004029832b0bb2196e360865a8b3b1b142ce4cab8b0618f432285d70ba61b14344840d081e145c253859c9953148c2084ca783ca07e2652c58b0aa21682651c5850ab616c2650c36500d91296252859d0d8a175c31e86b5058e12cc29244a5894a12a429282c7193f1ae435f8640993b01842034c9b89d60e4264cc6d50c79325e2c2823f0ab60b3464085aa992b31c421c4c5598aa108a649c2a7060d32462c5854b0b41323e1f984389207112422f47bd92061ef4646c9011917152c644c58b0856169262dc54b18b5194e36f83090bab17543294c8786be15da642c131059931c6631868e919b03ac0ae48b38a9631623dec5850f7a221446685d70d8a31c42a088b29907166c25482c698e30b8c2cc4c618b1e0ed4216841c919b161431e86d30b5a16bc28f8559095e233416681290262238c3ffc58f076a10b421147bd8b0a31843ff86c50bae1b4c2d685af0ab6135c42082e90f791ffe2c287ff0b0a31dc0948c710a2a145c2d686d7027a17444718683081931de2c881e505b931c62c281290b2a128c25385af0dae04f42e888e30d06103a3ffc2430ffe150c173859898c307942c8858505ae09241218c6110821ffc36b855b0a8617443418c7118ee238a63ec585190518fe2c28c7d0bae1b1463c863f0ba21b5c641c5ad0b5e1454251859698f30b2428c8c7899031b5c63fc6c90c7d31f62c2863d0da60b2428f85ac98f708f41634c79859612a42cb4c778b2204f416d4c758b0a1a0434185d70ba21b1436b8595094616a2638c5910b0a31c436985d70d8a1654253840f025231ce0f282da98e316442c285a918c212b426b840f0f7a04a40f482de98df04c40ed840d0a460b32636c24905f131ae2c383af081531a618883550a9a0c8a633c58702620b2a632c64b18c71b543694c618492210462fc55b0b593176210853905b9316e2148c598b16169262bc42118ab0eec1de802698a7112c27281a308f9) (q (ReplayFast.packedGroup 6 0x102a206c587081910462c3841088af111422b4459888a1162675c04319d526862c689a09a030e7c6ca40fd8b1603f2639c59118e533fe2c68d2e99c310c46a9420d838e083266fc04519c1335e2248d00997700c466f4c69808634525a0c59119ad257e0e58cba834b01140d241a7808a069a0d4c045035106b602281ac867b011c19e45bd8b1a16f22ddc58d0b7516e62c685b88b7f16342df41ab808a06aa20fc58f083d0b7e2c882de8847163c211441d8b1e1072210c58f084105e62278178862f113418b447d889611f207ac04301e903de02180f681f7010c07d40f9808603e204ac0410129037e01880de81e7010c07944618892118223dc44b08f511e6225847888ef112c23b4475889611d20c6c03303190c8e01a832285af164416b42d98b220b6216dc59105b50b762c882dc88c7112423145a38b16168a2d0c58b0b41167e2c5859e8d8f00cc5a046a5808a33fa33ac03518d1126e42088230aba211407c86a509ce211c68486d90d7e19d424d847f0afe0fc46d780f91082208c273849b08ce257c03186c692bf03e4273895f05f22ca40ac8169173d257e17c8c3b070e2ae224dc49b1b651b1e0d58db48d4b21044228db10d0236cc07c882309371e1442384470aba342436d86b10d4a365c0c884d508d21b1c0c7870912ba20ec24d806d12be0be462080ad187b05945cf495f812e1c2c38382f9165230c40728daa92bb132429f8d0a8d8f0be461e46819046210407c858d0b7236b421886c7106a20b45898bfd0d0205640ad8b7b028a2d32340caa50d0202b40b28b7a8d8f16342dc88410aba1e1426a8447086220b436381ff08d61a843648d1702b62c2c4ae84c302e606b2363c58d0b7220d4218882d0b76210434080630942112466382f08d030ecc2ae878509aa111c2c1870900da257c24d883b099214fc2ca86cd0d8a1b1c35886d50d921a94340869108d210341e58155087936d617c8bce8b97172c0064db385f22fba6d8c47f1b5936be1e683ad103136b6203857e92bf29fc4ae895f00f536ae1a1839a80f7025403d84c29b53014c06b85f70bb5369e19e844d062a14ea6d2c4bf03de07b429d8da3876e0ee40134da1971e308c21b8c249b3f12fc03f8cf89b3b2e3c605830117cd365e269846a8ec3112c0d187609b27153422484610af2073c6cb4d918a9a125c2bb46d389ba112c24686d28b6313542ab85b09b1b08d46c64c878aae15644674c41957207fc5e742bb857636425e8cbd11881117e2a68c8708bd03be0778d929b3714ac2bd4d9989ae134c3df4d6d803e35b26cbc5770af204941604d9589ba0e3a6c9c40507d9364615c806c9683016400b818c9603010c02282a295272d04580815b1525363e26e839f0a21363626e83a50a21362e26e849d0746142a6c4c44709aa157c6c44d359a6a1b1a6c4c19508d518f62c1863c8b3b14fc26485830b39361e29f84c90b2f160c2cb4d8588961d826c1cbb915ce096c6054d8182ca263a632cc65060d35fe0ed8cec8b33160c2cc4c7b83b631ea3b0c48d0ec135f62468d7b89b21432671c3b3081918f62cb8ce30c7935e60b283069aef1b442ea8304987f0f5429d4bd197a2119c61f4d75806607e26b8c58903b60b1a6b7c23b054e09fa6b0c4bd0a2132e63138642993f00d4516c39f06e1289626e85109437327c29246218daa1882507c03303f5276e0d889b6937735c402949a780a635c404349a189b616ea4a4c4dd073e142a3b0c4d908ed1b9e64c864a8b0305945d840fd81fa00d41b880fd00661604260850703e91a76358869c8cf716342c8820f05ed199626984688bbb1af42ee805287370e6c2f3cd6100a503f629387610b02127c25d80fd0a2232e4373848d09da26442f3857513b60bf44f745e7944a149c3738991015215ec516834f021e10dc1cd86670cca1af4361867b0bce10041ff83c913420cf41888a0f005e0f044a48ccf015e24a449b80710105268625d8a1b0796257c08b806d015e0e32389c209034d1b9e4f186b70af517fe36085fe8d6f04844d342198d921adc29240fd8e2616043b083a90a4e35bc2bd8507091a127c22889cb145a1b9c0368ccf01fa0afc0908117057625244c8895f005602ec053803b137608640d48cdb004a268419181b9141e0d2c1e085df8bbe014a4ddc58d0b220bcc4ff46e7945a272c29884c10976010c0208045008e257c49b89bb0436286c1f581ff07961b9a6b9c6790bef1b0c2fb408180a602046b8c9eb0bb535be28385751ade02d44ed8d71139535be2ba8507093e276c4e58d6f00da048c6b8c301132135be25d80410982011410d80430a660a7c4ed89cb12be24dc4dd827d03fe1b8a6b6c33d072135ae2ab855f109135a611e823f0f95357e14086d90c6f1afc31b46b98d7e1ae42924d5d8d7a19ea2f8c6c10be108662c684c10976164417a82189a37155c269838d064a16c435184688cef15741e6867708d133062c6858f086932e625d876293d71b0c2f349e38246269e059806c8ec70104023838c8b031c4c3b0852f0976149c286850b0af235740e980b70b02269c0368cc1008e11dc3b187688b0316044d3c033006a28dc4d08453141d160605b85270af2074c10f8d5d00da330425d852f08ee011c29f84c90a4e15e415285810b221d8c38c82e3060a346c2cb4763946e26ec2338a1a8e27) (ReplayFast.packedGroup 6 0x132433983cd06860c3c1cc832d0caa199a386c48b0af2117c092870c9b5b1a4434785d118c6165425185a89b5712b42d4466f811a138c41a882d0cde10d419d8475108e122c41d8d970b4221126cbc545075e311426486d70b2a1b14690840b1acf12b42d7466f8b422114335c4331046059464144559ace0dc21e6c545075a0f0c337866b0d3a197c22a83cd08fe0c9423a4d958d1210326aac54b1089335e23a847b09ca335c6aa81a49adb33bc2cb4d5789ca11d26aac16d08c1354e11e82e51a7934be29e854b0a9a2064422883b07e613246974d3d8b2e34ce69d82c89a5f165469986ce9083055459445b18396069224dc54f0581023624d808d084e314224dc82d011a210462f884709363422046c08d0b611c2603d838c811b206442088351a5e208c2ae808d00ca0fcc38488471a121b74699c5d30b9519ce1f98541075a0f342ca85d10ce534be04688411032150469785950d8a318c2198d09108d34be264883b0933126422f4d1b84321b5a68bc079012934560648c85822e03ca2cfc8450852314224dc59f0b61023641a849b011a317c64288469a07075c250449b811a126c4238c8510691f2617382e30f92203c671c13d192b090c63b4c859082342436f85d5054a05941858307043e16c41718d23101d126e24d84311059126e2198823106a023424d8121024a05945d383f31031126e41a8433104632144228407093532160b2881919070fcc63ccc451a7931362cc859505c60b9c264880f0f9220ec624c1e5031607e24b7c1d305811a060f482d68b0308f4164449b8a9602342bb81d70d0103960c58270811b023441a80e51046126c40c83f3189a048c2c0449b81ca208c41a849b108e10d44b788450a9606424b7c8411032342436e85d30db219641f983ad191e15041c983c30632109c1b7449b90820394411855d106a0234030806710321c2424d88448e131c24218882d07e60ecc273858d188a19cc34883cf079a323c21e8325072605541c6809500f601e44b74c4599fa174435e4a37803e025224dc49b0d03329425040e581ca02322e7c0ed01d317fc2e740e580ce10142bf80e90af50236046883501ca21022cfc6d70ba233f462240e598be167a046c681011a28dc0724c3d847a0b32580c165175928de41187090e1a10d24d3c44919791c3641188351032101c1f9842718951c262188d05105a203c1d9813105c610346558ce50d6d1a0641a88410866167e4238d090dae1b742e885d31032167c2d8cc911089167e2a08595099220ec2a6857b07e2172a0c8c4250b3d02360468c5f16010236046883507261e144208191108a152c63c84330af6211c1f88c950b610646046883507261e14420819110461a0442385b10dba174c64788188d0302341bf870d0e1236b423f8681016e07540364191886610b440c8847105a15042ab8c751a16129c635408d811a064433bc43318bd172e0b2843c8937152c2bc446983aa1282194c3b5084614ec1f780cf19d5064e06480f283231e1442388410b621b742e98193032221120c9c54b032506464208785108e16c436e85d3032215340c9c57b07e220d421e816318790646423884112ba20ea074c54d0941039663c8844811b126c42088230f0a13543868709011a317c2738dad086211fc0ea84a1105a01b42a683b3015e15ec1f88677064a0e32046cdb10f0a211c42085b10db634fc24d88230aba1354223870d0e1211ac234819303220c9c1948b01011a039403681d5146e28d403d89a681cb211c22380af134d023641180f90f0a1c1c385838719062ce46248acb01ca03a404f808d0b95320e384870d03aa01b40598835187b0be461e4c458d7a206224dc70d18f2126a5e9cbd308ce311263dc311067931e62a584070af5317e27385b898ab1a2420545cb8b96173a580c2f91875269e2c28d1a8e2700fc6d546d58052269a364c58f1a65104e2c48412894b160c25246c38b06320a03dc04100f51b060098d6c8cef111c33b46bf9602355235ec5831aad1aee2c78c548d6f160c63c445f8892117a35ac58919091ac62238d968b6316142d846af8b1a340a354c58918f5199622386648d3f0114389469983a61ada346c58519c509e608b82788cff161462f42cb8b120b2a22ac44508a9035e01580d688d3111c2344181805a06020bfc02d02fd0c76017831c863700bc18d431f805e0c7a042c0290109020e0148082810f00a404340ed807603b2047c039011d066601e8198832f00f40cb419b807a066a06cc02b01b10cb601f832c865f00fc197432b807e0caa2d6c5850b5911ae223846a8bc31b542f046718daa1a7a32fc6d50ce118ce36a86328c131b5430446178d52185a2f5c6a90bd5195e35e86568bf31af42fc46558d7a197a307c6550c1d183634c860c896f1ac425b466d8d621aba318c6bf0c61196635f866c8c93192432c46698c9219fa331c6490cd118b632486628c3f1a34316461b8d1a187a30cc68d0c31173636185cc8b971b042e545e38d82186a292c6bb0a49178635a852480a7178c02945db8bc2014a2ecc5db00a5173e2ec8052801b173c00645cd8b9a0032323c6470caa1b7c2d4468382620b242918585059612d428f84af0b521b5c364868308210b1e2c482c6859b162416642c98b120b222cac5830b29166e2c1859a881f161c207440b8b0e))) (q (ReplayFast.packedGroup 6 0xa9c11d828088771024344882d087617244118d210d1e23d40b2843d116e0fcc21988d090471a2c6a086890d9e1024416843b08aa23f42e4887710a610cc41149018262374247ec4090d1220b421d85c90b6a23341e848fb856e37a2466c2491b5d20b636e85a7086a200c684867f0b5e240404684d71bc9200e36e86cf0b5e16b425187c98a2a165222ac13108a91ade0b288cc8d0f0b8c2cf443b9a421a3c34486cf081210ec48388f7117215040b285950b3210f426482e305ce0fc447e888d100615346ec83d088771a2436787c9086610ec098888b10ee208c429443b886620b434486cf0d16350434386af087622dc429845585c61ada21dcd210d1e1a2c6a086850cb223ec47a88d111161f040b283f31bb610ec28c839308a923ee34486cf0d16350441188770f6a0b8c0ed8c66904715040b2859919060b8c4304687811a1a1c45b8dd110a51a1e046868b1a821a1c34e86850b0e0ebc411888b18ea353411f8d4f09d20b240ec85bb05c207e40fb880102f606140c58cd911f6151422b8dbf08fe11dc48048238a82374441188769ba30b8c6e848238d121b3c2ca8d4d10451f2620486851a8e10cc465808d07a223d445b87c911a137fe124853a9bfb153c6ec4df38d161a246a086dd1be537ee271833b08e937be6fd8d310262214c62286d71bdd37ee44688b91bf304c43b84df78dae31fc35a4df5826237ce2d78df18b5a12bc28f82cc9bdf223468487bd0676314c6f587929bdb0b943544deb89ae16ba6f4c2411999379e04482029bcb0cec62987c09bc715042cc4de18aa616826efc5b504391abe27486ae9bbb092c0d34ddb83b61ad26ecc2b70af5375e25485969bab15540c58dcb84820adc1384dbd83c207da692c0a1010d23b6692840c91970bac1248dcb0b751dc61d7840c8c17062c13b45e1848619ac6de43d1850602342e488f702ca10d43b987710b2222e4622860b0c9a1a44649843f10060e4c121854f1b4a0b5c16e82f902520514275815f131e02241ef838c8507023414185b30b6a10cc41683d11156230c2a0856111961b14690840b081a12c409485e11b7a08ec3fa48cb8b2a132467888ec87a310cc41688cb07a21032465c1650d161a2430786cf119603ac0ae83d182520f42693c2431b4a2d02141cd270505324e1738c929a4f04a427388ef83ca331c29b82dc87a316440f28c7305ba16dc6934283811a10cc41684e7081a1a1434586890c6e351c30786cf119603ac2b083d102ba0f3c192816507e234143da88ef1ade0a0c3fa82a50a9e15ea477c18f032a11f447748cb912a15042ca84c919e2232a072c55501c9374e2ca8cef0b59374611f859e9b8f0ca46e38dba9b9f369416e419189c606426e6c5551205372e25e82d69b9311742504dc78262214a6e1c11301e537061d7855b047615246e08dc3081537160c584609b8712b42588d1b194537062ad86850d121ae436e84ab194536fe223855f0d7136f612182d89b771a5c2d6440f896a103a6dcc47f08ed353625384a9047e04c41668d4d1a6d1af62a185988bc3160c1d786bd0bc21b126dbc21f1a4536d60ca8bce9b6303ac2b08d13875a344a692c433105931d63e0888b116e076c626c3af1a9d20b61d983af1129208e42983af081a1a146a3843310c21f26075856107e60f3a385c43310c11c1e11f82c88b3f32ac1644425823203e2111c1c903550236046859f04461c1c212841d0a563162383c08d0a9631d2111cdb1011904b625a841081d3090c139408d811a211440c859f106a15043e485990d9e174c362860902ca355421e882307e20ed41f4842301c204a40ae408d8b3e023440c8845105a0ebc2a087070e1620d4622860b0c461a442e48165189a320c21e843f0d8a0fdc1fc83931a4231ac20684b5095a04b409884e7071e203c0448d2502c21e1407682030442088c0744d97827a1a9a423c4eb0985167e40c8d97108e20d42cf81651b6610b44114db38ab20fcc2d68c710879365e6cb88451b6317040464d978b3e02342c98d970b9136be0f282d69b5b090c29d4d97885e208c41a81650f9220646aac54107e61c362cc8d35087919ae16e81e905f1167e3868d550e1a20b4335859e8bcf179c1cc470d8e1a31d64168c75103134be264853f0b2931d663a8c891089335e0b2840d0d161a24690860f0dba1a3c0af8d090b5e10fc04487bd09960e4c19d838c98eb211c194855719ae1ef2386c08d0cd61704422466b905a20d433588188cab07945a0459f8e1a211a1e6c18503e50ca61d78654811b0ca40468d5483230cec1c4408d865206440468d2f108e14f42a6883b099216543628c6318ea138c295833b08ea15a41f343298322365c2cf81911b2e02342718a331a5e211c19483cc9b5715042ac83f31b5a10f26cbc82d03222064628808d1a5e211c66b842b1089335e1d786551b2e156441d882309160cec66b432988960ed419d832907cd34be27085b88e1b152c2a68819108a365c41d41918322355441a81910a7a153440c883b099216543628c630e1a211c6cb882d085a31d64118c4b8ab216b2386c4331a5e208a339c6890dba16b2337c5490d7119562a08c4518ea102c36b8daa8323023427188190cde10b42188847079a064442243cd9046156440c85411b5a20d440c882307e610f464780a908ca109c625870d1076) (q (ReplayFast.packedGroup 6 0x73c0c64935942a289c1e589588e57112422586f780d2019c25046f38d16350416445518aa23162239c13b026e009a14bc5551b8903de01d8a7f052e153c01e8a9f01ee0a445548297007e2af465d8a7308e62b0433a854d0ad22aec66d86f7159511ce65d8a73007a2a7c07b829115520a5c37983c108e62aea379c03d153e1bcc12d8a9d0a9a336a239c297007e19d455e43118a9e32ea16bc311064503de01f8abd01ee0f9456440f7852e00f454f803f157a257c5658935158211cc034806b01ee008406082d7035111ce49a8ac1007e2af401e8a9f12be2b2c07d8297007e2af4011802101820cf416bca73007e2af401e8a9f08e6153c33a854d05ae2aec54e83c108a61caa49ac03f157a00f454f895f15960a5c08c80f70182153c33a856d0a9a29cc55d8aa919b61bde54e825b08a61bda14bc03d153e00fc55e8937126a39fc08c83dd06b238ec0218297052215e42388da69cff39fc54c8115126e24d47418e859c7203ca741ce7f1532045401e8a9f007e2af449b893505320a5c148846f1d0203d273fc03d153e39fc14c8ab89cff00fc55e89351cfe24dc71c80fb1d030f8c29d4e7f807a2a7c73f803f157a0a5c0ba8e7b035139fe0e381c9154a0c045544e7d839206a273dc4710aed32ee0898cba85af063466d81d108ed093e12781ed05ad39e623e85b108e939de19084629ceb02dc1b84e738ace14ea353c13d084e1a9a738c539084539be0f681ef0d7539b61d984109cd70bac2df4e6989b212342854e67822e03e2732c3b507cd398e19d83e69cc315642d44cc58896331272fc5a9095e0b1a72ec24905ad396e09889009cb31b9c1824e578b1a3956120853a9ca711fc10f84f29ca305b40d24e4f831607ca726c1231c9702d40b44e49848e036c1394e4783f607dc0c281e7004d391615b8cd49c87150c17285969c83047c2034d278b22349a71fc5410b2938f671f811901ea33ac1eb82951c7938fe06580cd1c7b15a429d4e3b81ee38e606680cb0a7538de2758cbc9c0b04647024e35848a092c1604e33849e07b416e4e31814200a401d80bb0bbd18163168604989f13842df461f8bb6187c11346498c9217ba5e9cbd3189d38be0358067080d23be03388ee9c5b048c0b44e2b846e074c0ea857e9c53109c1b94e2789ce0e3a712c06902d1388e32485fc9c43326470fc64b060d3876059823700ce05a270dc3470bb9386603582369c2f131c2a18e1585ce165a709c2410535383627281a308ed194633686509997154c62c4b93837600b401d810318ad184608580bb079603b20c0c611172e060419f8b93199638342034e11819e14ea707c0bb01b138363088b9707b22e6a705c5f90c5505c60b8818c9c0f035c00280829c0b0f7407a44618a9a1182700c3c9080d2e56145853a8bdb18642f64b938c2238045cb4b9188ba0c8a5b4c0bd01b106060c08b970c230d145c9834f1c0a2e522f1c5f701b10606028833f0232049408f8afb16fa2b642028e07172a0d0c1a4835117262e445ce8adf067211c42328b6d04fa0c8c228845d16d2096c0b581810332178c3084e079c02381a704c31115be122c1914e07999638161bc8b9a9c0727ac2f9408f80e2023a700c56f173d16ae6318c990b5537be29b829e8a37146c2908dd98b52374664082c69b9f07340c64dc784760a9c12f4dc1816632ba1cdc34f086e02a41cd4dbf876a0fa2467c85f05c6233a50dca1b0d51353e28f82c6833706cc0cd4d4d869e288266bc28f01f131ee6d183e88ccb155c68486a30cc931c60ed820295bf0d5463d4a5382d605fa071c42701c522fe0b287ef8b5e1eae638843e85bf16446ff428384920b7a073c11501f1038e21580e3117e1722071c28301c610ac47340e3850622fc6a685d30c1a236421a87ab02ca0f2436f843d087e1754071808d049231dc0948145028e05745c78adf020a02ec17380ed01ae17dc30040e399261fbc1218c77025205140a3815d02be294c56f80e301ce027c66b4d1382b62a3245fc42b086222fa465c5d3087922fe14188e711b2059421988cb0b6a233445f808d01d631cc0a28c6915f5232e45f88cb011a03ac68981e505ba090c12887ef01f60b9c58e4d13828a31a458343d187e60f4468948e383d22d023d5c8e9086a342433f85af11c6023426b833b18a61eaa6a6c803084e23a2698c3f30879335e03880d7010631d62f585fa920308f417082c891df018411b42df85d207a416f48ed862a0efa141c42b05051db662b876c905b03ac2b082808edb19f41fe470b8b823242343c24905d21a0221dc1310d0d0f3e06480f4850710ec14183cf111604c469b840d096a12b428e852307660b344688d4108661b7c2d48906879f0a0c21d83cf116e09241d78c7508190f3e14183cf081210d4046890711ea16443b7876d0b0e22dc1d78dc119ae2004094824311dd0f3e1e7865f84920bac6d743cf850623d40b2808d116e10cc46883f301d615841e783d1887a197c34742838876102414183d1086a1c2c6f7808c8e172404446855b1b8d0f46141843b11da04c443b816510a6320c385428388760a0c12483d1105a31d60948c7691fb1474256840a91df153c6e7482d881a0ebc69888b887a30a0c17583d1049204a416c43d1887623b2141c409011a0f44141855b1b76208e09488ef097a13ac17c82da8503) (ReplayFast.packedGroup 6 0x13a417785be8c17008c0a045558aaa182a79fc2ff173131b66398c6d18ed3cf60c281f89e7709a40fd4f3981923b8a79bc845044a1e1a79ac2fd155b2c6c0ac8aac962b2e04553caa7162939c65508159161d380e7378e7105b92ef60ca8bbc97ab380c0474b7d98062f5417f8b7c9e6713442794f31891611da335c66b05b13cbe08f80de8ce319c43554709897a12fc3844f2d875e1042669ccd319d60fba795c01f077d18e60ed823f032a09fc10086270c710f360f183cc9e53045c07a41f389be08b428681f308fe05ec7924f278ab6318c64c85a9095e33b2792c4c90a7e115a75bc4d11d6d107e7918473083d3c8e1dd841c9e43009418a8efc82f306140bc4f1f9e3e14e420e4f1f883e107429583bb04e206142394f1b9e36165a78ec2e303b6361c78dcd3b19d934e62728e0d034611fc69c4f0985c6165c3628c990ab633b42578d6c882704c42d785ad095e12b428e841299bb089466e4eff89aa120475b4dcf83f2373c0fb4d6d9ada16a26f6ce431a7637b26c4c4811b113bd61248c7687fb042c1fe408583620212136c11d04d93a9e02c8ea68737043c1cd4da58b2236926d3c0471b4d31be2c48c6e8c8f156c3234eb7898e3bd2718c5911d6d146e0808e30895712ac28d4efd89c239e2768c4cf194502fe08280be865b0d341964ea583623a92728c10701b138261b08e089c2707447844d9382263aea6bec1cb1da1294e0d88a52944f04645134d77856e384a047c099011d335e08b8cd68d63155c358469f838e1a7a1aac1c51ca103de01c80f685af0d5416b4d5186be3a0a323c64719d91c9e17082250e4d2a9e0ac8aa68aa30b9c1128d771c2d091e1238efe88bf117c45584c5098e229c456842b0aa1117e22f884d03ca164478b88ad0992229c2248d0c9943042c650413788921b241ba84c3026e04ec1908d508e4f3964109445f9dfa1f846be88af0b8a117a2e1c22d1b79117e78d8efd0fc235f445785c3115a132445387290e4e136c24b854d1d7e117c2bc8d93046a0aea78dc42b115a109c44d8efd0fc208f421d4efd9e363bf44564f1b8e521c9c2648e77114d170e2e185a29afb08f41708d7c9e33350436885989cef15540c581f91cee079c0f18027048e036c13b4f13884e107a6bec4a309520b1c78a86430ab6155c3138815115236143b0818f0f360804789821f115a171c6be4f178b8e324278ac4a309523762789c4d703b60b8c2d586c51b0e229c78985570ab222a4449848b1bf53c4e17184d703b616ac3628d87114e16a436b8c7f04260b1c3f085190b2e131c4558f11892e0a5a6acc1d31ab118d610c863504fd02fe1e580bf01d93c3e01d81050bb93c36035806509d6192626e8236863b014402580870c920c72785c4eb07193c2622e818c9e0f04442ee4f05815e345a781c9eb1db9085610a84c2939b07544e64f0180fa130a77fc245004d359609f8026850b08fc1428d65058d33fe2e28cfe9b5b16446d64efd8856332a77dcc77198e33e609c813519f13be66808207840e3bde057807a9deb08942794ef389a2080a778c6df0b5d3bbe36b8c7f0e0d3bb6366869d08b13bae1da842f08393ba6296829c9dcf079c03f4ee583b6325a707c0ff1c1d3b8e08b828f01e53b864f58e9c9c2303447084edd80e23b7276fc06700c605a276ec09901053b6e0b5819686b30d6403645ef8bde198c1cb467d98ae19f41ff4ed98c5a014a76ac0211da93b5e1ac812307b2101a765c5e90105181603980a513763b2a2f1c0ed0c0a0cba1fec3fd0bc619e276ac1a91da7337c23a4ed188e206a2767c3610645116e2a7845a9d9b0d7c2034ecb814a020a764c4330bd93b1e1a1832a9d8b075c0364ec3824602b40b44ec1852207241604ebf892e143275ece3901e90a5614a853a934317144d04ebb818203d275cc2870a75386e01f8e1a9d6f153c1218cd08023004400a806c801f003c009806c84d709ac131853a9c0f27ac7034eb583c223ba136c0df04ca09b429d4eb389c611da5b4c10716d13ab61ed8eac9d630d8c08c83db080d2e461b08b908bbf00ac085834f0bbd0cb6187846706593abe03880829d5b04641e745ed89ce16fa109c2e10d51081e10382130985021604285ed14a5116e22d8cda9ae704641ed80f48333186c0cc4ca181b235cc1fd4c9d87c2033407a4a3180ca32724e6c0b7194126fe664869f053a06a24dec9bd137e0c044e649bd85fa0bfc4de49cf85fa273a4daca3108ce26d2755c07919f13aa615b89589d4f010402a821d046d3a5e25f81f91d3607da644c52919112886052808693b7096408480d6933b3a5c50583491441264e4c989db13393a9612e8a529d47043c08389409d430a440d44e9f81423a7603980829d3711242278dce9d3309f43e24993837a06dc4c94e9786a20d345014e95814202a448e4e938bba17642f48e078bee381a748c0af1d1f083c11b4e8b84d2256262cca21086e28aa4e3c047097e112c2268357067a07e40fb8033039e02dc62c8e8b00d9268e4d189c7036626da4d1c1c1036e268a4acc449089e2562317cc990c5d3a36229897e92ab00fc01d89549d17045c29ac53507d60de41f44e8992fe0f044c24e87846a1442741c449089a0c8a73fc35d0645371636b8c7f05913166092806d03a6073c0fa4a278a6e112c2278067024a257e0d3829e92b3)))) (q (q (ReplayFast.packedGroup 6 0xf420d5ccc9035510ee098843a9fd31b9c6bc4fe78156187a7a4cf4905ed34d621f8d351a5d3f9619b83888f3b133c26b879c9fc71e9470688249fc331ac34488029a9f16bc2d684af1a9d10ee206852308753f662e986449f5701947124f8d873e13741c48f4785ae28b21e1c3ad07e60f0a73cc4cf0b5d393e69a8d309c1f174c68f4d4589023f3219cc3391cf131be6908c9918dd2226171841288ab1b3c22a4887898e38fa386c16505c61c32442cfab1c7d0fbe19b83ee90fb188475b4875815a0252435c2d70719217e366866d1d6d214626386ab05c61882208c3b3026210423ebc06900ce12842bf450b8a9a136c28547178e2e322c44347918b8219da38bc7910e2e21443eb8c3b10be19dc4448f470d8a348463185af095a10b443e485f8e2e214443a8c3910be320c7ec47d790d622243c887d690d71e4438b885110ea169c6d5885f1e8e1b146908c630b5e0bdc25684cf18d62214435842d1f1921f6635886a8faf1c5c43a88510cee3e1c42f8c8310d51e460b288748e33109c630471790ea214438b8de30d9e174c0b2871910d6393c714471990ea21446f186d10baa1b3c2e986c518c634846a2885f02ca31ac21f84ad07260dc42d788890b1a10cc27385c50712221416b83090892089471b87908e2f351442f887502ca214438b871905ce1f5c73b887d1a5e1b143678d2118c6174c707886b18d610fc256839306e216bc16b888908663afe27383889c1f132471483931c1d351643a816510a215041d683f31a62320c349886b0cb20f0c18c8fac8a17125c75f8d910932142c6a285789c1f14fc2ca8d35087d31d663a8e0e9fbf0324762c07902812cde1b28ec495932b240ac8b369fbb170462f4fdb8ab233ca7a3cde31c7e34bc263887d110a125c1738f46986f10ac61b4fd9884e21aa7ebc22506113f562d78c450dad154615385508c9302bc3248ef686bf0d7c01a8041015e35625f8cbf915c60f045f8436f873e0dba7e9c66d0c85375e1718c7f0ba2375c6764d298b2234a22a9c58b0aa5211e2c788469fa3163c261446d8aae11b27dbc23f1f6e35fa7e7c39f071116f62dc8cbf0b793f3626684f09a670b8c69985989f9708b41794fc9845a143a12fc2e104bd1d1e63f8cfd0e8d3f1e26e838c9ca7133c2784e4f872610fa272c58f0896139465e4df9852e394c7274c818b1637e2341c0eb1181104e3418c8108253f166a086df0c8a1a241d985a9095a10427e1c33b07dd19ce11f86729f83078410d4fbf83e2130a7ddc26902a511e626c8478891f123c26c833508e93b9626b8ee49adb3c546b64d3b83b634ea6fcc4eb1bf13e3e26e8f8e8d0b00547dd44b1847e161c098868509621d1a69dc2c71a76165a7dec4c70b293eee02b80de9f730cdc18b413f84a204fc16c4ed99db23b1a7dbc1950c8218dc13f4747825a0b32290c7470e9213242904685847e04c43424dd989ae076c6ec4f2d8262319c3228d410d121b447964fb589ce16ea796c597094e3cb27d9cc61028a1ffa7d8c4bd03ed3ebe213841c833f067c14d413b8276108a236c4d308d93eb621383749f330b947cc4fab99ca1dc27d4c249027a31da7d3c42f1e813d361258f4c83e707840f94fa587123e8e0588d16999710a46654fa1876a10bc2114f9f827a1ffa13bc033006209da2a9c5531ca93e7619d84e31cf139c67388b729f3704c46f9840c9f2f3e5c3e982e710f1397e10882f88d1b13741cf850e8957161425546739e2a3c2210cc58918fe0862292c6730d1912ce2c78f90895712ac29286b91a821b6472f44ab896612aa7cccf190d513e5e17182e10fed34a626f8d289f2b309460f83c115cd3e4e1b08e829f23137c65e4f8f9df2363a7c6cd8f041e34027c5c4311e8138660328e189f1316342748cbc9f0f10c462f45219cee235210cc52104312c8e1218680956b2ad4591815917313e161cf83729f07090c77d4e6b89ce39aa319c6330c953e060b283089eff384478081409efb07840fc468185da1a0215ac24101ba0ad41394f7b89c211d2359c6b30b953cce3488cfd0ee137e66448cbc8d671a4467e8df88d57089479946958cda1a52310c6ad0d561acc63f86211ef317541654f77844a134427a411d823a037a069c0f10772034a7bac4df05f13dce17c8dae9ecf07f417c44a5847e15042524da58a9e090c6d28f669ee3138c23a4ebb8a9e090415b8e4504ea037475d461b875a186a290c4b30a420b1a252c3ad09493d761718f5c9edf371c1828f6d82f6087c0fa4f6b8a9e0adc2be4f698a5615f27b3c24305b92c660758b189ecb13ac1c74f6385f219527b0c52d0af93d7e17185411ebe1662252c56109493d7e3628c991a420b8c6544f4b808a011c23e42cb844a13441658f4b18e13d762cb8f510d893d6e0f082f08407055c20584b504053d660b6829e9eaf05b40d34f55817a035a7a3c87d052e1f5a1e3c02b005e0f1a30dc4471e8d003630d800c9b97153c6e542cb83b60b2a7a9c3b50a753d466908c9919513d3e0aa83069e9b09340134f4b82ae0c227a4c1a3053d2e3617d8301171912c6320841109621ae27a3c55d0d711896100862508d536e6313866d040213cc0c78db89cb3076c1128e59058d3d1623f829682f309140bc4f4389c211da342c5890d0a1a2c35c8d4109660b320bcc1e302f13cae79581409e83) (q (ReplayFast.packedGroup 6 0xf741af8031121e25cc01e8961131a260c1a88971037a00b4039808112c201cc4b98d51130a04144a58cbb04aa02121afc98d13060d4449c890f014a26744d68109021625dc1af8984935b066c4b883dd12e600f44c681bd005a17644f589ad1d3a25824d6c0af0a5e25ea4cec19b201d25fe29483f10af9066e4bf898d201a260c0e789591d16095449c8d51130a042c0158351097e243c0fb80a51c0e40cc0cd8972932f075c667432580661124192892f05ae2602497c92f00650c96019900d064a12e4044838c92ff35444b3c5290af911a6224844b08d1254e1a28f0688d3141c234493d8522406a497cfab1d05246627684a08d4b28d477d8a228c27112416b45ef8bde3b72048c3c907fd00ce019893d14121a941e4892f140a184c08980c107ca280401f8345140e051c0a4896712fe2464087802901423a7c07985e91aba17741ff84371406283404889d11d160a442b88992925f1a9450483db0c251a96019893d1b26184e4a98a07006624f40a4861312fd18a61b184068c2700cc49e815502b2259c018892e8c0303046b94031808200c22f9c44b089a3fca1eec1c70337082c35240d5822a05a2019c03301aa14dc294819b04ea3a5a0cdc03301aa12fc13981f68123112422581af038606fc50589c30a0e0d942504033812200cc4bf9015138500ce0cd8032812324642f983dd012237044bf81071c0d17ce05090348a5f083c68b43dd84aa25644cb825d13c100ce019897f012227ac4b38919064e37044e1432781463a72019c967064e00cc1c08a08864f055c497419b828a281a019c09107ba27ac019892f1d5e2462019c19b135a024430983dd064e010404889eb0066256412a89191c0e3a7407f89671d56254a1eeca03014a2462193c9e11d4a265a048c0910337406c14689f0812324644d6809112a603fc193803d005614dc297844b0a5217cc0cd8069024a0484502897f014217641ee83450a6a409a2f9c0970bb20f7405880b520710f764ce8a02833726b4048895301fe0c9c01e802b0336270c8158a08833702444a9903713e102460cd85f3022e27c47b3809113860f7448c8601125e083c04a801b01e518062f989f11ece02444e18629067e045c0cd89ad007a00ac04c80f90806281408586008c530f740e98ee287bb02bc497808f1231024625c84bf043e340c10d8091022e40744d681b31ece00f4314802b205a25fc08383dd0bb140b608b8168a03b025c053816912fd340e80e80a312310f76224844b067e0f745058d0309da089a80ec9ad13e2045c0cd802b097240c450583dd2066042c502857301f20be41ed85b89ecf045c0cd89ad007a00ac0fe8f67138606cc0ff892f01e6006c04a8097015a02c44bf8a03020e17644cec34f133a15d45024f6783fa27c40cd8f67203a16d4506501d83a626b401584b90b7233fc2b8901d0ae608dc5058a05012e042c8194601864e17620cdc6010335184605285d88c030a3c4f84327836e40c4505419b84f626b401e861d0c0200ac29b852f089614a44a982a301fe02ec07683c9206e270c0d98a090c2240ac0328097205a369c2ec892f140207fc193819aa05740ac0b49039925e05644bf461181fe02ec07683c90a6e14bc225852900d204946d38a050c222802816c5370a5e112c2948065012e02c46d3902d0bb140ae0b4897f014e17641c08a03070a40aa81bd037125e02bc1078d1712ce0554657897ea06f056481acdc112fd40ce01e81b70bb140c62b88a0ca05f048c2be502d940640ae1a18a00a03b1124225833f07ba40a450543dd867e40741a383dd140109ce29b852904e63a6a6d4c0bb1b5140a60ea85050941409e6d38a00a00f11242258529200e15e2812c44b089e071c0d440c382463522018c031089e113403c80c3004d167e098859ea047072c0d4421d85ea087231cc55f09aa18e2810c06900d60b0280fd01f130135366a6835306a228726a6cd4d1455407e4b98467131926e64dc8a349ddb132429f8eed1a5d40761a683531409406e225844f1cf9286648c891f0782242a4dcc9b908ce2862744ce891271114e51a8a0d08a6267a80cc4bf03f1405e17f89ec9dc7045c0088ee2a02b0bfc4f0501385c2223a808c2e705c61f724b6c95b02aa25b2807c4bf03e9069e0e581a687bb112c22683dd067940361ae8e829d1b3a344b8500b80ca018c2504efb89de27224dfc5c90af126f625f85370896113c4df4979937a25e44bb82fb12e937be25c85371df526fe4df8deea013001472850078af60d9c2344eab81923aaa802c3670941349e25e850c84ef153c13b8d269ab70d8c6ad500385c6166a7a6cf4d0a75400624e849f00d92eb65628b3302b22eb27ffc05b00ae101a62ec4dd008e010462e4ffd89c23d2a7fdc4e31e953fe624684749adf156c6b74f319e62122c1aa84609fef0bfc60e4dc38182370a1acc04706b13fd60b28c929fdf13547f7463d89ae18f27e2c4e707211ac61d98fc50e8e0b3436b84af0b511a8e68486a30d613fce1ab833c850b03ac14244ab875a15642554fb78abe3eda337c3af0cdd3f4e05782369e13084c7e986aa9ba314fc784463d8c7a3fcc28c8dd09fe716a428a863c9fe3131c2cb4fef9afe065465c82009fdb2aac5c38159162d3fae58e8159155d33ee6908c6319f53d4e2c78f528ca319441844cc981d6) (ReplayFast.packedGroup 6 0x264e02e8e76848f0174123413780ba04da353c05d0d4d263602e8e6e88e70174239498980ba27324c1c05d1c8d25fe02e8c7a92eb01746d1497380ba367a15dc05d05751a6602e86988d93017436446bb80ba1aea013c05d004d01b602e806c92e3050c47d897311f625b44b880b50b8a3a1a4b8c54f12e225d42e28caf0af125d647d89738b860be24b8c05d0a9e23ec4b89001057e048c07482f50b8a15ea4b8c05702d125b626d8f748a6714cc0f28d0c8cdf01741b18d42806300fc01845878b0e19ba019c0a10065254e01f895284ef090c13b46b18ab21ac24a6c53919a51c262608708923f13144a6407d80fa247a4b4c4c91ba125962a78cb0926703fc4994963817a276a027c0af009d14be174852e836306c476d4961885e36fa4adc3b71f7109362188fc481a7093406942b58a9e0ad2074c54f01d125662a78dac92af153c72449558a9e395a293c5270a5214ac136494f8a823cb24a6c4cd19b9251626e8ef884bf08f412f49418a863e6249fc0451d4d24f602e836703aa278a499c0bb01ad24c61898ece925f0a446424031815200c2496c5d118fe08f472184a9058d0336151829b019a3ca2495ce29086916962a585a4924f055c53d4523826237cc69b440f82623e6c6f9840f0a45248e02b805502d124864438cef1fb5247e02e81ed1ac924760008319145909d62a78274922f02b46574915822e32745ca8e848a4714742918df70b5912462488d7a9227017459b4911898a131c41e431f861e0d0418f490f807e0fe41f98ed885430a846ee829c8f5705943d58e78921b159c70846c180f21b02138c54f04e1242e04e80a31479126e08b849b1d0909e614782790a9e3a12484c1eb012601fa0b7c1fb03ee05bc0c648c980ba02dc4e68d590af1118624b846090bf0a7434f829e8f8b007c1b98e7f06e91bce25e81f88d7f217c70b462f847a084c317825e8ce7076c7f74663847a376231ec2e500bd096e26c8ff880bf076c31e405d84b6327c02e805f046e283a330cc9918c6353a316c5c71bc1184e2ad82e30ce517ce26784f28bc7383462981a30aea381414f45cf891a15da2d1c03b0b9d14be14182491a3a068c35f4469898e166a226c15b160510ee59e8d1315f50f7621d8ce520050d7e09883518de61032197c5c70b450c9e2a782411ea50c0e11e82e51ad9096e0f08d74841716a46778de283330c0c373890080a70c3c029862d1c020caa0b3c1cb06b611c4250404d8416071c7e9404b8866398a024c1651aa9002e25f81f704b60d4429a85f3064e02640b3809700020c64224844b006a0d7c005827b204a32bc4a5892b130a263480f8981079625ec464820f1d1a345c745814a80170d7c193809902ce025c00583dd195e24aa005c35f04b600d41a885350be6059c024804d0096025c000844d195e26144b9901f13020c3c1e5832f0bc619840058198889b0d7c0b38097195e252a1afc25b006a0d444b3425b86a20c9c0518099014a059c04b80010a6e14a44c189571262271450e83dd136232bc4e989bd04fa05a408d893f04e609d41e0899904b61f121a8c35f064e02940b3898302460d421afc0971c5a0c9c04c816712560e040b38988864f0c9c0b3890f06be2424226891d015624541ee891308d2242c4868001063214dc2948121024609cc48b89bd1432244413a825b1d3111a60b38351121d1136491835f070224221afc167121e025c04f809d123a24540b480350a5204848174351812e05a2193c167121e052449041678142026c4848e950702248a048c55b047e1ac2027c20f012900d61b28468806727ac2fb9009010500c61a18c5680130d1c62b4001806635440198f9312ce00040188a2b001206dc4d98ea9203500c60008035036e259c018804f000200d40de896720360a347548994809f013c4d1894f02aa25940ac892d033626a2027c93d134624f44d484bf0a6e112c227869f1e720a3c16e896505e2055c107892c806b00d4000804f0096259c019832706da353401884bf18b225140b3895904aa249c0fb8e070cf227ec1a8809119ad0d464ad896d02b224cc0cdc0af0a5d059e4c9901b051a27ea01ac00112ce0c9c0188e8b1326051c80d829112da3a2c4c9901b052206f44a6815512c5002651581bd133500064b38001000b3a2c80c400180020d7c509803100660c9c1b68a1d015228ac75189410056386c2f48035123d0006018800102ce00c4000896700660c9c1b68d4d06be066c08783510056176402989eb0bee18b4019832706da0d7c0188437142224740418005001239441f9832a86a300c4000843712ce00cc193836d1a9a0d7c0cd810f054a11341a8891d1dc21762000c32700660db46a6896706be000201acd25006100060cd8031021e0a94019836d006a3a0c02d8e9506a2176402989eb0cc60e5c508891d1d3a25a40418edd000224c41e58eab12ad0d46015802d00520d44485419b833624f44aa444d927e051c4b4435f8c2600ca1a8c9111d16245a193c033201a0dca192c5e105e9066e01f803d135d00c6497832500661124226892b1d9e00c2042c449089640a2018d00d131a066c4b881bd005a112c227898306a20d7c6a88985010a25d44bf80ab00621854787894b064e0724750432792e6294c12a8cba806300c44b085e9064e243a042c983010a029448740858336))) (q (ReplayFast.packedGroup 6 0x3dfa583cb07082e38b40a54b079c5a054a581c20f1935257e7a0895e95e7281c5794add9e46182a568cad115ba13bc588815516952afe5188e2c95232afc5d04a0583aa28124a1ca91128505c647d817119b60a7a543ca8718120bfc5ed4a29897e07da08cc119145100465818f7a801f0044007814096070f646274aff844a064234ac69509e92bd62a18ff095a70074569460b803e182a56ecb6502aa2cd2569c02102812b465b0815516592afe5bb84ef175529d601d8a74952b13bc5c68a9495232a4460282ff17ad250e5ba894316fd2a9e0aa8b5895473c040134a9596e213bc5c14a9185fa0c045f04a87971a0bf45f24a858272009a53ac03d007229d2540cf35154d035605680d494fb2d240ad8b0e94f72dec5528159162529c65bd8155162529ae55c8b9f02b22ca2533c0a501322afa527c4e71efd288e5338eaf157d28160208a04887710ec5114a3b96f62f9c17e8bdc947332fc10a82f0813f28ec52780a5013e28e2527ca4f01322a4251dc0a10152026c51d4a69968e2a640ad8b0693b7369c1c644f982b22a8a27bcadd13b629c2251c4f9094613da523c21f148d298e5b18ba302aa2cba523cd9d145f0bfc17d8b849317041c4c54a298b1a3af24f4c04513d103b605d80ec943f056459a49e9848e009c0b68cb293b7056456949d782b2291a4c5c10b01fe2bfa4b5c101021e2b42004c03f0011250e17d8b88924b085c1aa49038162025205ec54d1205020e0418a33017a287c21b8573145102f64eb808305fa27a2041c98b1466287c2c684bb0b1628bc0a2814912d6250c49289e9017a029403980830bd217e44ed89d70ae217246e0850e8c0b048c76643498692181252bcb8116f20bec5c542678a9e099c29d4a49996e09e251ecbc503662f7218fce23063d28d608c83589457071c0d24595875e1652511caef167a0564540443b8876055c0aa8a76889b2874226815514f928765a1844d1529286663a808294272a945a6815b162528460dd81bf1769283e27384331fc904b60988d21193204b4633450b8b8a142a506c54f08963952048c1310121244e09080b51225282e22484c2835300ac7494175808a05d40d481a50456124c036420d82da08347df43fd879602ec1fe4a098246101a0c8c2e1032111360ab844c835305d40d44a0781c22a4c0aa815915092816057806c94070f5c14f47fd8a8a15243fe4a01969a2d8c2778b6684ff156c13f451795ea0564543440b894e145c205491d923a3e3a2d2c42b0b4926be7108900925b039c59448fd8a9e0adc2bc42c7847a0b8416348959dde3b42160c061058109d612082b704e9072e0d281c9039615e2421c55b05c608fc7938f150d8a400a255c549047a12aa0ebc1d103ae09d240cc3130645203e0e981cf03f51f2605d89da8f7b026474e47a398ca19fa3cec2e512591e161da842d00b91ad6224854d0a7516566ca832e8a470cbc2d685af0d1223f228fc24104e1132e08f8ecc865f1b742d686dd0b5e1b7473c8803065e156c04684ad09961b746848e790b4e200c19787bd09ae15642ad852f0a46203a265c6dd1a1239e42d38803065e1ef42658f4b09ae12bc2ac855b0a3e112c32287c10b161ad4407878519890cbe2ca832f0dba1e8a2cac5950f3a0cbc36e8d090f7e1c5c33f88428f4716b42d7867f0ab2282a3cec6dd0c8a37d22cac6dd1bd50cbe19785950f461b7478b8d091cf2169c3de85ad0b5e19fc2ac879d1032347444a45958dba39e436787c9135e28042d685af0a2a128c26b8595140e282c4688d1d1089280636e8c4a935f1b7433f47c98dba19fc36e85af0dba1b3c25189af0f9216b24d7c6dd0b5a1b746848d99095e191428f86b5140628023d1c6dd1a121b3c4d78a090f4616b42d7867f0ab228145058d99140604c45004a0b89ae12343698fe2940b3c5c3d1c6dd135e1b3c5048a0b1cf234242d387bd0b5a16bc33f855909ae1e8c0988a049417342473c85a70f7a16b42d7867f0ab2135c4228de511a128267ea84a31c7d203e40787929403342438b8e790cfe282a4d7ca010dba28244d74a0b91161d844084a099cf216b42d7867f0ab2128c26b88850f46281443187951a3a2042502ca051e2e1e4a502cf17101f203c68e88608f47135c5028a090d0e3c5c046478583da07bc2c887a30f0a152c4ba8dfe94133c5c3d1878501c603ba502c4d708962814503c7a50da61f02502c5910d0e07a46868844935f1b746848a010e2e16442d385af0946133c3de8f17110a36643b481e9135e3432501cd9910871a1c4214a018dba19146f886dd0b5d1b9e0ed82e309a208942638db90c861b346b885191fe10f9e1718a00836307147ab419186121b9c35440ef89c63d2c683833b1bf6072c0c8839106ca02c4077806c80bb37ec68381cb0676138c7a5819107ce3f0c08c805d0721003601e800d03612806263859b13f71b3436286d10c4e32647bc49f19cea02bc56f838c93c7298c52b846714d527865248a69079629924e9c2e30b521b5c63f86c38ba2166428c86c293a3031c79749cd875e0f1a4e2c1cf04f3045c13c49c39d4a097430b89b38bf624ca02ec05d1ab526c602e8cf8935f01746f749ad80ba40021acc05d06b126a602e8f4c934701746cb450b80ba142a4cec05d1c05266e02e8da4933301747c1441f80ba107a4cac05d1e3d) (q (ReplayFast.packedGroup 6 0x28141c749cf90e22cbc4184495804a0cf2249c447152907564e781d51e8511d62a78b368667138c199849308e9067624a819c966f2a3c2bd4a0189c6280259ac1171c75286e2c4823d0a92286a598c54d0aed2cbe6bf87ae954f150429f884e84330eb410c46b1847a1ac254bc541152d08662a482188d73158411f86b894af2a9c52b4b219e4e0a9c70f419d833a3aca4ebc9d717352a9e5538c0706022f8a56dc96b13162b6a2b4c1b5037e2efa068c0d10ad1290e015802914852ace5ab8b2102b62aca596c68d144e181e7048a2c8267181c0994b25816a32ba58fc48d034d2c462bd852d053d2c2e082810b159d2c266068b9706022faa577ca7905ed2a9e17f82fd17b10d361a683411885275e4eb8aa715dd2c062b5853a95fb3ec42874af3897a143a54dcafd170d2a4e7fb8bee94a309b40628e72947f14242e449d782aa2c921c3c387040d269e52889d7147d268e54d8b0902b22daa364c0bd03190d7627589a680ef150c2a087e680eb01dc03a84b686af153c72a431786ba0d5c18b4183830609c21bac3750d91086611e82e104311b2645986c890b7364c72246c995e6268c42d86c90b9230a461c8f971bfa0bd242dc6c90b922c02364caf313462c2c364885b10f621e469586d70ba234bc4398f111f2e1af43e946c995e62c7c5858af30b1e3e5c17188f91622137479f8c391f221b245f6850502523dac54942c5858a1ae2547c2bf151d2cae15f82bd074d0ea64d68576874f0ea41d3806c96172bcc4d18af316162c7e5888c1696172bcc5858c39162312cc17b4b0b95e6163c7c882f71e7e2e646198bed086e14246174b0783c6009a582cb950af92bf65be82fb16e52bde2c78d0c95e72bc47c285c895e310d46284ac789ba0e7c5638d8e86eb000418c837495a32cac59c846716152a8e569860b01922a8a50bc001069a0d0450b4ac9885e33fa563c20707192b0e6a08ef087170104023838a95631704682422f845e08c40364aad846608d40364aa18b8a19da2cdc1650b3514be409889f0a5e1e62401cc451fc21b5c6b3459b887a174c401440b8b36102c2cc4a978a861f8254ac5850aae346c6844a9390f21edc77288369523363c2b7868c951f0af40364a87866e289a3d1c2a70f452a0e36b852294fb084417b4a79840a08442614a6597522cc40ac8ac294932ae4594815b16b928e653e8aa0943b2d7c74e8a648a2f145c5478afd02b62cfa28bc51715060564578451782ae055453c444d889a145c50e4a3595922ec2299c5370a65033629c80cc8bdf0d0c2f74223955a2e2a08cc2230231273e0e389ce889b04a42264a2f851e2922076c0ff01d925ae083896a944f13747e74a09822a3522500c4d11b7123261b188c88bdf02942f743038a860c0a0ccc2e1033126c638b8481110124fe16f8e8484570e2c61f84b9071d08a6115822900d91cae09e843482330d540d6824504e1025608c809518bd1a9649f8bae842b085403d44f9814602945fa437796f213e4588416b997231c204ac16b012a051c08f84cb080e0d8c1bb41719fd62e3a050c09b0142290204ac4ed023202541b18407024a28241c08171146a04640b58ead0d4905c608c84ed012a28c427385bb08620d8c20381251c5e3ffc0b58ead0b1a08dc39582f1144e3dfc2a6817103f51cae2dd858d05a626c4261456988363caa04ac431012a15a40b5858d09da0d9c203872b09ce3dfc2738cc68d4b36745178a7a8b6f3c841df4095957e05ac08c858d1f6a16dc7ff8e2f1462054c20b8a010d4a14a451c80791c6e025251cc38d0cea0dc2500c9b1198d1a962bc812506b20e340cd8ec50d4a3842189c313077d05ae0b58363080e047c504814a82d704640b584e90b761abc2128a311c5a38bc51c8575024a0d64785820f140128e65188e2d023205ac27485bb0d5e10946828e2f09da28d45438a3914d128d62c690071c6d05ae08c8e2f09da28c411b8a870b1a139c03d8a311c5e38b41c68a3514d100360b5800c94c72d54558815b163d291e54b8b4502b62c1251dc579018e09b250fca471475280650f8a0102aa298c50384ef167121064208b5c9513055c55c4a81826234f2534ca6915022a240ac8af69473139c2c6807b0d5e28e2543c4ed0896112480286a49503055c0aa8a7e94e30ecc1af4a0794e22d32493caf3140e249c5494a1f97662dea4eecc450d2124fe50f8ac68cdf0b8c3e6411989da19bc5188e2f127e16fc583811f0ae6046411b8e8f1e8210940b489dd028e2a024eecb07023e28c433784ed1c5e046411b81691e82109449f85bf1d1e15cc4ee41198cde28c4583811f080e0d8c2b785650ae628a408c8169152a051c5488943150e13bc5fd4a9592862b4454a8b78960f15cc7178a310b1a13b45838363080e2cb411b8eb51c6e09cc0fc4b2d960e0d8c51884ed141238bc49f85650b1a28a40fb8cc703ce052c0a98e11084e0502540ca8117512c1e2768a311c5e15cc58382371efa09cc7c44b0789da28c4717893f157e052c71485650b1a28a46918f7e93bb2a0450e49cf841208da49fc4e9046e3ec2337c4ed0b6a16cc7178573160e14dc25f8d5114523a5c49f8ccd023e19bc1b8497b93ba273c4bd4b078aca16cc2c68b0706c628242038431198e293c08f814a960f2c1c2658370960f159451885b3160e2afc0a5858d198e) (ReplayFast.packedGroup 6 0x11fc15b8f6b012a0f541eb8dcb053e3dec0d8433b8c5a22bc2e2862d115e19dc13087e10676205431ec8fd11f637f424e8e408677224c19d82e304c21f8413d80eb13e22c7213ac11f036209d2316c33b00bf0b8c22f805e867709843f0862d115909863738aa3115e098464888ac84c30984455845f1c2e18f4362833b0f352a8e13088ab05c21b9c11e870b115a385c36586c50c6e32646b8879b0d5e2054383882d1ea204a44498a959f42226a130cf17115a095454b84ed05c208f422f8e430d961b143688631193217546b88aa3102a0a9c64987071b8e098454a8304954708f41708c991ae21e6c37386af067622ba54ac1b9014e089c7058b688dcf1b9c096c12d11591b9e62d889b0262117c1708413120222bc6a086d11c861704456433b85c6318c7938d091a56205419d88a8825b0b8c22f812d115e017e02f810308261e6c094889b0ffe163c4498d2b0dae17446c3835d114d04b617187290dce22ac2e2850b0cee3e1c4538893113614fc09686c515291b9e373845f08620f7444d46e7928a139c2df82e30586117c3cd82f11bda188475b86e70fc222a412082b7090203944534a9588be165a19dcc530676224a53cc84d075e219a44ac23d05c2133c1538f27112a2ce43258f4e8e8f04c41d7874694d7150c17385990d8a318c33f49f181f6032c4f84a5185ca19843ce86c50dae31f249fc5c11bc10ece49f83ea850b076c2ae8195050904b61d9812c93cf09144f34a4f89fe113a51ecaad1a4528ee0f38b06945f06c46bb4a299aee06c46e5429b8a5a0a6a50bc54f130e3912337c2e70cdd285648a8a6a93e3370c7338ccc93db3f9401345338a663dca4f3c18504e127960ec84bd1a223bca3ecc2e305ce1f6212bc257061527664ba868093ab0b8425549d18f5a08944734033806619e2000c00116bd27260008a3c938f000461f49c580022cd24dec00116010a56000829493730004577438780020e1a133c00104cd154e0008552936f000456349b580022bda1abc00106ad26a60008e72934b0004528499f80022a8a4c7c00114f124fe000893e930f000475e4215800208524c2c001147526060008a4e92f70004517420d8002083213cc00104f125e600089c492e700044e8449b8002126a48ac00112292436000890c92cf000465a432780020c9a103c001040d256600089a892ab00047a94649800219224a5c0011efd251e0008d2889670004259494580023e2249cc0011ded24d60008e36908f0004423491b80023f42487c0011f21233e0008d188ff7000468647d580022512340c00112b118fe0008e308b430004708426b800209aa29dc0011d7109b6000826c8a6f00047404535800238e2294c0011979130e0008954897f000471e42df80020b7a03dc00100f5031e00080c688df000423743df80020f7a248c00119a1114e0008cc6889f0004261444b800214ea224c1db18790ff63628c631cf10d3600085910caa38dc17c4349800213741a4434b89be3f22137c297031615c4137434996be0e3216ec241053d0b36112830a851327a40bc427380022c120eac52d0af5071e51584908327018c0ea417589ae2a52017c289005d00362c7800c826f08fc166410385c618fa057c4d119cd02161a5834c80a70d0c487403580560d22017c1c702e900b61d089f0801b109c09b400b805a0032002c1151c95000600080050246002a002c0010a5200bc2bd896714520014042402f80020484005cd49145100160348d48800300040178193000a00d42b780af00b6010c01b8045008e015c00581030892285c36a8053123502be057800507f902be0c98273000a14d429b81471d2e09c44ab81cd12e602bc5a18d9305b9112622481c3036e2692224c9d9036a26da16ec535097e14dc16e800508923a444bd44498a6a00144de80350b8a3f2c4bd4273800a14d4139901883a710c42e440358a6a14a40028579006a2d92002c0050a6a113c224844b056e39f429481930ae6074c2ba812500020c6473a8371119204941ac8d81089626e43ac44498a6a064c2b985751d36329c29485a100020c6422489ed128e267c22987d504ba1fea29ac1930a6a15cc4bc45359392263a25cc16511550ff64c389d505fa27920c9c19312ce12fc5b2803503ed064e00284b9000226141a58b611272052c5b290191d2e271c75482bf1302064c1fe894a897332245b3857102962d9429b844b089e28a405b81d3147e142411b90191d2e271c3408ea9057e39f40c98535097224d44f388cf136a285225cc4b9097e0e046ef4b678a5215dc5b280351393405c4e44b6580020c641b84b6387ca03e25b0c00106323a224bbc1d1200925460e88270820725444bb810312952546080810d12a12d7e26e8381040e14425accc31086e30d251eccc11a1915a62b48a3c96af3ec40fd8cf103192d2e5c38b1702aa2d3a5a3cb1702b62d3a5a2c2d706e100260db800895b713bc6164acd98062c5c13e8bc6958731045f7498b9b360faa248c1a5092206b20d3c471034d25ae4b5898a87df009c4ba83ee92ff0fb4023897e8ca30894328498b93162b6c0828acc8b4702ec2d14397869e0e5c6b18ac296871014201806c8917122c05e4b3f86420dc259cc55b1abe328a59bc1c919bd2cbe0f1897495870d3c1ff42c180c60b0234ac695087d2a565618d70940b))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9c0ad8ab684eb2d645cf4267973e2a245ae4251963605545c5410d8a9e18fc2be40f58a9e16344d08cff05e20adc12088fd1bfa127425f8491053e09d420340a18a6e0a8a043c45d1262099a004caaf00122a6404381491589021e0238abd008a2a7c0218a7f002e29cc4e18a9d010e02843638e13194a2b2c233847b0df20b9c3b440a18032016c1918a73008629fc0228a9f13862a742388aa904c61552043c08704aa0282043c04314fe011454f89c3153a021c36340a19576010c53f89330bea196c0238abd061e0d040218a7f08e22aa40228a9f06560cb407a8aca810f2aec0218a7f01fe02ec2388aa9008e2af4228810d063e0362004c047157a010c53f81010012021c54e86c708a22904050868514e6094455d830f063a011c55e8abb0682010c53f84711552146c086c10d017909460238abd008a2a7c07b845d159606dc1a386d4810f021c53980090d09021e0228a9f0086270c53f4009814209540218a7f010e29cc49985fb0bd617dc0158101008e2af40228a9f01ee002456584f9153a116c2ec8045153e2904190825088b7011c55e80190682116a27cc255008629fc0438a73126617ec30b804514a62a7a043c25508e22aa40228a9f04d22a740508a4114a618542f4808688e311c402b8aaf05f63524011447188e22a6224ac2fb004511c617e8aae88b72e4455d43c1846e008a07ac3cb01e90c860d781b3004602dc2838937062324d411b410d878203d62ba8ac081af0d3c08885da817f0c440a5402381ae008c5bd80bf021a284c056811b02d102fe52c8ae300462dec08680d714262c4c48b8bdd17ce1f242fa85fb0bfe0c840118b7b021a2c4c06b8b4d17fe284c7618bf9017e03d2190c02316f6043406b8a1316262fbc48b8bdd17fe09ec13e8bbf042e0e041aa8bf509f22ed41908b9281af008c06b8b7a87af364c6e18cbb07ae0d5a13cc1171d81069e1ad81a708e21252086c10d01ae2d32086c0d5154a296408685e90f79043622d8ae313962fbc76f827917ba04242fc810d17cd116e0a48bfc821b272c7aa896304ba2f744bc8bb481af05145fe402382c6008c50380d7028e2ff206bca5902c6008c53d8b1317fe0e045fa83210bae00ec08686d500462c4c57180bb14b2149c0b18a7b17fe175c5f7810d01ae15a472840d795c602ec52c845b01ae15a62fd85eb010d116e5f381af15c609745da845b180206dc5df828d1249116e5f38ae304ba2ed412a857517e211740b74321868603d61c28bf280472ffc0b2832117f203d41e483e107ca2fcc3948ae30056116c1a2803f021a008c33e445b8152026c5fa83811549008e190802317ba15a40e18a111802116c2bd402381ea0f8401189cb190a24bc1458bbf036e26f46004729939618b66e1862586ae32ea07ac02301ea045c293402386422fe408680c9169a055c5528bef0bae0e045fa84370c4a335c0608023139614d402f8bf10a9a3b3c2bf462597f20f241cb45d781520e045fa43218642149e0b18a1e86432fbc66b83db17fd04364e5810f021a04040838bf917ba2c4c5718dc30182364c145852707ae112a128ca671442288a0c3c45304a2348c12781e503f2061c012832106e23c3419143219a4608440f281f9039a02dc280823684a30c8409ac251026a31da190c1e51b9e33c40fc8d23039a16442eb8c7318ee263c124896d0641175e0f28dcf19e207e469181cd0b2224d409a81390642009c2808b3e864323bc11b80df016639d40a5832115090b4e4938ab505a6003a22fc55f08bd16de8118e7d0af905b6656816d1da5154e1ab82411405117e26a81950c490f566a38db08677105c53442eb8a6a33aa139c58d121d098617189fb1fe105ae7b08273190904b66fe88fd12ee372a07dc53501f502be0b58d7080bf04b4457870b015e1e6c02f884d115a098432a87e105d622ac2a888cd10290bae09688af04c22682164c59109b60baa130c12d115e098436682c91156136c02f845310990bae0f2844e859319b469f812d115e017c42682eb102a22b4057879b0b22154475b87e108fe153c64a8c490d0216844538d891152338c6fd85b684c322b402f884d04c2312469788a684c3117c130412d825a22b4057879b09ae169c02f884d08be31b4094813d0bae226a130c7e1152e3852096c05f0b4a2132057c2c900be21340578687102902be09688af015e29ac3f0412d80be21340968ab1115904b605787e105ce2a5c0968815054e017c426845f0b2e1b442ea8db7060904b602f884d05da2332057c05f109a1ca41218daf1b7a08444cc405f80be205409688af067622ac22f8ed10db6189c33682610f3602bc355818f032a11fc75988a884c30984164cc811159098602f8815025a22bc19d88ab1da2078436d866d099e09843f0845f12d237e4453412d80be20542c6833b115609843f0854f0586154c1648893012a03ac09685bd0af6245458e42c98aa6017c40a823f067622ac1ea82c91a821b4433b85c108d222b22a9c2610fc20b8c49f88ac87ab04a40988a9480bf09843f083d50676017c2e48553075622bc7cd862c80bf0f5445782610fc2017c6f088ac87ab0cec45582610fc2130c1ea86e71bfa04b62e0812c8dcf0f4c04a43d587aa3f74456462d9996226a1eacf410f360cec455822509a209843f084c30482117c171862109e6) (q (ReplayFast.packedGroup 6 0x9e0048026808300240364037801209da00ac00909b62662009c5a1077d003e0048cc509f20ce451d4009801210ac45980099ff600243ae833b00ae1da47258044801300dc00a8009001e1bd45358702801f015c19d8e4b008e00dc004800f0b4e0cec020804314d629a402285c900261c12023c0570676392c00a8009001e169c020804314d201142e480130df100de004833b1ff600dc023800f0b4e015c72580450e2201561418c6c808b002400785a706760114020804314d2145c0b285c90a06291c2338af91516056c59d4047801e3bd438b40379ff60054004833b0726294437a86f909a622fa00ac2dd00b6005419d81f70976015402c85010621005602d80150012169c0228041043a016c00a8009006e1c7c7a58046806f01d42ad823f006e210c376403783b63764171803680eb1c3c444891b0e01016e00a80090b4e0cec022804103b212f40f082f3006e016c37f86e305c630745e38aab147e07fc5ef405b8012156c00a81d9097a078401b8f4b008e0b8c11f86471bb2134c37540478012196c38b895d0d463d1438a4037808e011438f86ed0e1e08fc2ad8d0f1bb21b6c36c86270c6e006423e86928033135c10082fb04fd005600780090b4e090c16e866a801f015c02a8169002a04a400485a7008e0104021800f082e04f455a82f505ee314c00c800906760e4c0b2843f0d1e10b46318642803300243888759020634243ae86d718fe240466586f4801f0054094805700aa016402d800f0032016402a804300ae010402d82d30b220cec1bf844e803300242d380450bee00643a487590aae36ec215875c8033002419d83930f563174071401582520104021892314ca109c021800906760e4c023803707da00642ac80150b5a1b747078748806f010c0208a3514ca0cec00485a7085628fc2b98a568033002419d83930e7a33ec3478d1f0e7d00562ac85248013317400486150ebe00546458776802b00243b984cd06760e4c2638019006e1d9400a8d44806f131c2c184cd088e0024370833b0726011c0228037008202f439d836d110e278c36686cf00ea19b42e984f509e210e44858485090e0fe4040401980121dcc263833b072611fc27880158d5a1744443873a8027011c022850308f1002600b800900ae015402380150026010402185d7049a16d40a081690875005e273845280130e2c19d839f008e0104126867709ce0d1c7fe858d0676005400c842b06da3ffc1df844f0012163400a80170d6a15342dd82cf03aa118c29d826304a500267ff805b008e011402c84a1091600243ad85f917a61d9a004cfff00121d6439f83c10ead002626380410012011c0228043010a1d04392873d15a2056c44240858082002419d8393008e010c4f0802901323b742f480850e961cb44ee8c8e810b011c022804317a22b445e98685010a121c787448b9ffe011c022875d0ed21d1439a83f317a50f06240868487170d1c24586170dfa32443bb833b07261dcc1b684c70e7638fc366838b0cda37341e0847f1f9a1daa30bcc910eee0cec1c9854307160f043b5848b0ee60db47de84c7099a1b3433684f108fe02f2245c38b0676122c1b680bc8917125c1c543c186760db4245438b99221ddc19d83930eca132469786cd0cda31743b98d450c290d1e020833b00ae010c7258bac867719f430d861706760f041a386ef0082011c7854347808e01047858e290c36185c33e833b0782015402c82370dd2348c37288890c7e1bb219dc33b19221dba19dc77300ae0154022804100860e2c19d8d07085a1d9c0b487511a120d1c534433b8716015c02a8041008605a41b9833b08691a4e34986ec8cfb185c30d805700aa05a433e801500260104021838b0862050453446938ed206543874685808e01140218c4717a60f2c568467d9f6a015402c82ed046e348a338c14518710b76022804305b9196e38b86ff032a1b92321cd090b5a15643a0461b9916186a31fc42b06e5186e62e838b0b9216cc3b14617808e01047e34615808e01143b584e308f917e63a183f30e650b7615b82dc8bef341c21a4517808e01040218516878313b402a805903fa08941e045eb851e14d4642441d883a051421145199f620e3a08cc11915990226112808885630b1c67682b081130b8c26384d10bd6165c28c80af1ae20224321866d19ee3dda2f5c1db0d9a189c3368ef31eee022467b458b8112162a0c9c193046d091e2a782470895060e00e8247151e060a2ebc041008e3f122c5c3931c4d15a622781e7165d09c61228179030a09c408c85711bf515566c48671123d149e6fd80950af9146e56f836d1d7d13ce2a4861a878b3e5c191c36f078a116c2798323088238a42678507872622fa191c43106de0f1417086fb084e3eb4714839d1e46139c006832289e70b84400444188f620121e2c36f0fb6163c7cb81651f5a38a422d8719126a0c641c9888b10aa218c3ca8549075a0fcc11284410d261a6c32c85d5078a0964185436f89e64044173845b06de38a41c987ab1f2d13ce27384310b1e13cc27cc1e3089d13ce17182e70de2109c20f44bf941e0cdc7d1824c88f740448094471a022201222dc4271f090dbe3ec88008693162c215836f073e247416b834888ab190c36d8d4e868f04a434b432d82620c866558ca90d12115218fc1bf038613ca18ecb5b0547) (ReplayFast.packedGroup 6 0xcc027c145185100ce01981b5009e30841c2804f1842055c6128379171e026c07b811282af013c6108ead16a62e3c0ab8385155d013e5c781bb1d5a2d4c1878c0b02ae35cc5578c1d0036013c1808022861f00cc0da41bb984a0d145c7803f0066026c08981b599ae3072089cb8f184a043c06086d514bd030660581bb036900ce5c783c907b60f9461080c10226302c52f830f06022f9c0198c28836b06d45dc403395ce30941a289ef00663e541b68c230bde0e1c5574033821e00cc1fd430f9b4230a41c08aaf06da3b7460f8f950bd2195c18741138182052c79c8c1c8183044c06083e113de18940794379869e08361bc8c228007082434f8003036200841bb8f2e838709ec13e8925179106d660589ef036a06fc0e18bc917ce083461643c1807e03dc1c28c2086832b9c0bd8c0b1b062e4c4d9409b8152026c6118381155d0c6e085802b069e1842187c30f06820c6a1d9c37b1afa05cc2274087810e147a14ac29505e10d465ea8edc869308a46de42e5876a399448a83ea84eb0ef4013417d88a20f040be85c7069105f6204845107820ecc1cf84dd05ca105c1d7817d02621dc434486cf04ea08f41a8417d882e11443fe888f10f61f7439087230992165c0b286cd0da231e469a869d0baa0fe41fb830909da087c055850f0bce11fc0be8f2487670e7c26e8591128e1fec7c681ef03da10d402b8f47136e3f1c384838700c2143c2b785630765105e23d847087830f046458417030e223220bc187111e131420b84250782114470b86cd0cda061c06486bf123e3ddc23f83930e2e2d147b84417991610940c3847b082d10961e081870fb90f0622882e50ffa0f042648f5c8783322c16182e5120e11041e08417926a17244f743c18262322c1d783c1100a1f0c11e8ddb1b2a19121e0c4c502622212172c329030e215c3f382e5099208f42a38a8086eb322c3ba4329991622ea13acd2f100908e6465832e842b0ed409d800884170f04034837481e304a40b1815710822ae4212838104e90326064879701e21e2c64587950f1e05946d5878881e303243cb80f1085a1e343c4880319161e52078c0c905ee27e43c480c90f2e08e41da87850ffe03c438b84d30aae082c2a789550b42091410a894c8473032417b87970f1a200c61b879481e30d5c078420b98c210a43ca83c5041503c63bc854901921e5c02e87170aae111c68486d90dae1744078878d18c210a43ca83c50b3103c606487970b0e0ca411c87950a96112a064c58d01921e34273878f08863b243c884330f2a0bc40b28789188a31e434883f11a3e113c21c81e709f20fa41c980f1082d110e3c780c90f1a1e2c22185c10a01110e25f87930f161e3c3c4844302ca09fa25fc5c50b1a26dc3038948888732443ca40c9886233fc3c980c90f163f743c7879502ca1e2413fce4f110d03262c6842f076a2b243c984e719c219dc3c884230f2a1e3c25f82f102ca0c9c3bc8e170d9e174c06483e907e21594221827f072601e471340c98192107c227450182ca1e54641878889eb0bdc5cf44f183c63cf202cc01f0036016226dc1e7089d0dde146851e84470ddc58a82fb044513364ad80268977031c2d0814a829f053c0a8811b1c95128662a832e8917087c6de447580ae0d5a239c54f130d10ae21a83e51f8d0f9e4a18b09086e2a6a188c311017d0ace15981890a3d0d6606380de842b0cdc03640b18162085213bc25b091a153c2e7857907b238bc51882bf06b109ce0b283070f3a193207ac6af01e908064d0827305e107ce13b81f31166228a0f9c201114211d445285c503e50806100884b07ce1e642c9894508e6229213bc277114a122c215820110963244239448b84ee2294100884b1e2e11ca215c2770856172213bc20110961c2c45181f30b8a122a0f9c70b1146080442582e30b1a128467f8277113a14fc2648d870d9a1a740f987991e3a250469d88130fbe08e46fe854f092218f2250c2011096122e45083e7128a1e62100cc8b11460804409865f0916229223ccd610752349a100c479030e1954624801505da227445087990aaa227c270820088f322942d28479030d11d62c98473109611d423c87de88eb164c23a448b8b26122c3ef847585ce11d2245c54f1baa227429f84c909160b8c6e5884b030a0b7c64a813900ae22442ac8dd28917164c23a44799146312444e84790dae11f62e88d2e88eb11d43628c6308f311cc6f5867f1096342429744759146361c44e80bd0d7a1f7a239c8a314a21f7c23a8473017a227223ac2e3114511ce330859c88cf1934183407b897a02c403d4463847a0b840ba42479272389a08ec0c7023900260048246830700240c14439801215a20c3c009030d107e0048a3a882f00244f643ef801227621f6c00914790f0600484748753002448943a780122d0a1c5c00907dd0dfe0048b2a86eb00241d4434780122a3a19dc00906e90ce600483a6862300244cf422f801208ba16ec009155908a6004822880fb002403e42d3801224f2167c00911910aee0048996850700244d6427f8012256213bc0090a150936004899c843b00244cd4201801226620ffc009083d040e0048994817b00244c9400d80120032042c0090d4d01d6004898c80db0024239405b8012262202cc0091305015e0048974808f002415d404580121a62021c0090d75))) (q (ReplayFast.packedGroup 6 0x26a420a8419017d03160bb80c4819f032c2e28b250ace08c42c789c509fa113c4a381ef03da0be409f8027077626a416a8b4a819708c42c784fd089e17142b3857312aa05f40bb82e506fa114c12982f51556033c0658b4685cb322c1e282d50ffd031612980c5019e052a118c231074a011a118c5c519160e8c2e440bf991617b461d85c913ae052c05f82e513f20f5c6c9862d19760f8c1db8d771b960adc7b5825b036213ec118430199161722172c9d71b86052a169c2411bd2364c7a48cd4859f0adc6f48dcb030a0adc120854f0b860b3c2be8b1f1b260a7a167c2b5099618a41b8424b84963d62164c14902861082140c55b05010b162b08cc88577194c2d6427d886a2ec20f8ca9b16fa07c41808bde84e7293c0fb425d89ce113a085c10702162e5a0abc3ad0a8a055a10bc42f042d002e005846a83470b8409889ae819b04842bd40a18482283462981a301420332127c021003616840214231833e11bc22781eb004d08be09886b084570d9405a8040842f3c8c08441f1854a0bf454d41d7869e3c3a0ddc14515b905c62768e18824b0c9c23940ff96b62d542778b4880a3049407f81bb105605c44108051159220ea0ddc1bb101a070e09882e3064106ee07f8051059220ea07fc0ff107d05c640b883302ca20cc0dd883d07e631e46aa882b05c60b9c4068ce30f8d0496645883c80a305c4092883f00a210c44154051824a20fc02884e1037620f448883dd08a620320ddc1250e1620fa028c1bb00a220cc0b28125107e19dc092883f104202545d383f3102d01460dd84ed00a2049441f8d4902d2008c05682250f0613a47e08cad03f506ee0b88125107e16d42e08833107a05940dd882104fe205a0ddc1251d9220fa0b8c125107e317c0b885c1107905c6092883f128a05c44158125107e17b40e182f082e3049441f84c707ba005c4064125991620f407fc0ff101a0494415813d0ffe208440b8921119e20ea092c0ff101a169c29188230d2d03fe444882b084e1c644108f85011a248440b40f980d6018c0eb80410576254200ac0ff0429000e07c80030a2203e40018d61168200546fe896c802b03e4289849d0aea03a406e83ec8007090c63b82c9002a000c09e814715e1000e33b80370a9e090c2c880dd02e2100c4e3822f04b60be400182b70aa5005600a814b048632cc09281f11681049609281719bfa0be41188170824b090c66681250b22153c0cd84911e7228d2092c243199a1cac79c819b1469027604e8eae81f303e408fc2bf01ba03a207cc339057a047c24f8f6b0afe1714121806b00c603e433580e9028606ea08fc24306c6047c6668cb3024a073c1d28040823f047c2a78d230a120b3a10ac03b005636a2106cae904ba2eea089c1170225082e22384d30aae0b1425b41d587420e741a341c98cf6083c324419f8496067a0e2c24f16ad070e09e824c8377051c09c83ef067506d616e850c8367322c46041af9b260f3c0a54183882a010a028c12100a1021e0438de882fb163c17241718a9e082a0b6c2e104e5055e2c486b88213163c10a40f9804a060a079c2e31a9d03b62c9836e81b314c421c40c1838a05b203dc4c100f502c62c6898081531244115409b8aca25ca04cc8ff02fa23aa028c1230fad013e0ea852d05a615e201ac0f301f20ee4065896680670e0c0584031806200cc557809914bd00ce615803114be02940dd403180622abc0198b1d02e2056c0274031985600c461281c9006a00c41c08da1185205140568b5314be01440188c2501362b9c0198b1d018201cc05440c1835e03040908040815300ac7878eca80a302b47124035806a00cc58e809b15ce00c461280a900a23e54614836d18460d3c52f80ff07fe051433c8ee116a502a604d803100a23e546128c2906da308c0848b8e80a300c46128033163a026c57380bb01fe27bc65080d9069e0d4c1a285f5184630b461085ff06f603b413d83b3179209f460e8c0b01620ea40b84035806230940198b1d01362b9c05d803b18560f2c610803500a2177c106405180662c7404d8ae7017603fc01a80d90bfa19a40188c2500a2100201ac031184a00cc58e83cb18420f2404d81571f2900c60da8c2300662c7404d8ae701fe00ac01a8b8f02e205540548b53185630740cd8023036628c41e483d918420d0c0e180310b4617ec13d893304aa0b0450f41c3838206fc0e18c2c836700cc58e8b8f183a05c40aa8b530336008c68b8217179206cc6158385184202a404d8ae701fe00ac0b28a1f0e2615d456d41c38aea302a01acc29024606d46118033163a026c57380ff005600ec0a28b5314be056c0528c2b155e307476b8d49122e30840118c0b068606fc1a08c57006a2ee430183c9038603b20dace4d006605c41c08c2a8137026c0da41c9869e06ea0dac033163a2e3c614814702aa2d4a0abcadf0cea382473d8eb28213043c054839681370524614404f809e2d4a019cc2b0066055c605809b16a606d41ed860115ce042476b8c21007e3ac461180c114be00d601a8605183d06d601981b514be02940028c2283770e0461141b594be055c61281b518420de40148c0b184a04441e0838501822abc78185d8836b026c5a9802902ae302c61281b512a617a474e41b58182055e0198c1d1dbe25ea089c9150a5a327414881c9125e2d8c4de8ed48137) (q (ReplayFast.packedGroup 6 0xe4c076858d05c602f4103884f04ea066a103c2e301da02f413982650726163414488870d961964273837106320b5c1e18ebf071a10cc103819b10b90a2605e88730336163413ac4e706e2081c435427381da0b8c05e8aa684cb03b417180bd154e0b8c263858d1f7a1b343368f77042b24d406440ed85c60b9c3e982652022163410a87d9098e0b8c17380ed04ba24d40b280c909a2089434a83930f9a09fc62287cf0c4610cc4f24265842a1f6426782e305ce0994076421585c60b9c0768215082e170c06484d704cb3f54337421585c60b9c3e982e305ce03b40b287cd19062a843e74157888a055a108c27f03e507b60188b170b6a2c6a0dbc2e309ae06dc4e986c50a2a16620eac3c901d624b20decad502922cca0dbc1db09ae16aa0cdc1fb06e205ec18c8eec831733f42e8840a82d713846a5857108ed056e32a880f0389054e2b3891481cf099c0738a4881db03b43e840ff85ea2e1a04bc0b31c5501f62be80090aed00ae0f980970fe60b54015887105c6378c36686c5193201f4418869d1b9605ec04b87f3056a0b542a080ff03160acc47084c908b20c6419c837080fb03fc015827b00f903fe16a802b10e20b8c05c402b812e1fcc07f86870f5e054c474822505660c040158023046e02dc1b94153812e1fcc09dc1e5192a19542c8897104e6000a07fc0970fe63d8c04b87f311c6031e22982111a45025e12a818705aa025c17380b9860200c204bc871012e076c2e187ae812f21c416382d505ce150c78c407d85aa21c417185c3139d01e61678300805700c416a802b05c60b9c0a388710fe623ec1a6402b85c60b9c4388c950fe5008615f82b7001215cc2b8807d060210d426e837f004234540158097071a0cc41a382dd017100ae03c838507d614c41dc80570ff607b4762402180fa0c0400484350da60dfc27682b70ace15cc2b88325018e245c1c2802107d614c41c3868c804324546e18c8513ea27cc4be89fd127627dc010803f005616dc1cd81b71355031e1bf842b057e10ec04bcd490d1901f615f82b704aa159c2b985710b6a00d403e81691a92245c59280970292051451c8a6315660d3c585831d0382031c53b821514dd031e01c80c7042a056c56b40c7948a06a4567409f9472298c27782a301fd01fe1c0837080fb159c2d9858d001201f425d80d9062607541b8407d8b6a19542b385b30b1a00244d4826500eb252c0a540098ace002403e8573084e10c40638152801301f403a82bd056e163c2b385730ae20a242e28275049e338c0b589c5001210644eb807f03f609a40a5407f9d2201fc66181788013159c03a82b70b1e15c42b9828900fa093c0b589c519c60afc12a89a904d62694211813b048a002437981fb0b7e33640cd82f104520cfc18b809f14ea25ac27b86a5134e268c0de81a882d7163c4aa8961076a05aa13ac2bd057e338c0ff8275030a05e466186f30b7d0a2603e80750ae60a24791810906750a262b9807500fa0adc2c785670ae2093c1448955076a05ac6df42898602163c48782f9138a0a2413584230de607ec2658f05071d0a2620c89d684a309445a840c78b1e031c13683b5067509d60ff8e35030a3cec65941eb8b1e09d40044183803a0084144407d80ea01f415f8d49079901f603a82bf0b1e01f46a48917028a07ec773818304d501fe17a82f10b6a010c0f5807e80fb01d415f858f1a9207ec134807d04d5140664589be8133322c04c44179916105a1e2cc8b07890c8e645832289fb322c4e844cb991628fa25fcc8b1f2d12de64589b0893b322c7f1447b99161a0a239cc8b1e6d11c66458c8688d7322c6b44451991635aa221cc8b0ea9110664587528873322c47f442999162042212cc8b105d10866458824882b322c3d6440199161efa1ffcc8b0efd0fee64587a487db322c47a43e19916236a1eecc8b10c50f6e64587da879f322c38e43cb99161c6a1e0cc8b10dd0ede64588e48767322c40043a599161e7a1d1cc8b106d0e8664587f6872f322c4784383991623e21becc8b0f0d0dee645884886f3322c43c436f991623121b1cc8b0f6d0d1664587c28687322c46943419916223a190cc8b12090c3e64588d085cb322c42242df99161f0216dcc8b120d0b66645888a85ab322c475428b9916239a129cc8b0f95093664588048493322c3f4423199161fc20f7cc8b11bd074e64587ba82fb322c44041779916206a0a6cc8b116104fe64588b6819f322c45a40cb9916225a062cc8b0fc902fe64588548103028c040407d87760ef420f806d004e053448b807e80eb322c213807500fa0f146134075991601d40e9407d991601d42e4813d049a16d46394075991602fc27f80c50b8a163c2b385731b8201d403e83c50196159c2b985c509fe01d46e0858f019e0a2c1038dc11fd9033e2c785670ae626a44aa8419067501f612482df1cba0b641dd807c80eb37042c782870a76255419d8419082a113c03a89b881972d2c48a8c18817f02fc2b88afc818b02fc2b880c5019604f457982db12da143a065c4ff08a5031605f857115fa03142c78a4e818b032c0f180c48197322c05f857115e625bc08b9021008a0f142e2858f0ace168406582f31695032e4c78b4a818b163c12989a90776107a05fcc8b09fa02fc22983c4817f15cc06585c5164a0cec118858f09fa113c06782f5018a) (ReplayFast.packedGroup 6 0xed402e8c8d0aae1ffc09485ad0dae31fc039813d05b101ce03682db00263b9422482e5064e0eca036c3ed0026059433b800900da1ffc764842f076a107409e82f11716295c1918109160501b621783b5064e39ac1e2841d1715004e04582d9061e01b41458013076608f41708a708027022c04e806d011e0b6c305807305ca16342a780130985028e2ca813e80db01cc172806d013a163c15b83570832106c081406d861e028c16d8559013a022c16c812907660f1411e806c8147022c16c809d025201cc172830f1f0e10c4004813f07da059405383b301462402053c4c30832040a045c09d011604f4145408b80e60b9432f82db061e102404e812907da0c0421a8165065e165413e8c3b0d1218340a182e91cda05740af8aed14da0b7c1b5808b1431027604e83ec81473f64698409d811e0b6c04e828b08623c4a04ec07305ca023c16d830f0cbe0b6409f809387e61aca047c3ed02ca0c3c6d9813e80e70c3c1f6816501d615841e8813e80b7016c5024029805200544ff8387187500a63388b9f05fa303c014854f13fe285461d4045804a060a014c08f028600a402283c515a50116574801500e6065c12c81cd031a303c04784990089023e0148073005e0b845cf808182ca0de2039c671173e00bc0b283a080e319c45cf40298caa061a00ac02314c201c45498b9f002a30d44ff8caf164a02b46188ab9013a17a42f289eb0be2146407b8023014600a4047822115860c6c0eb8113037901c624a8c0e80df0b84064406d9b8a16b200ace4d002a2afa032c0930999005676181230ae6352400a8fb118760f641c6403f86420dec1a28639068100f66a4851280770ccc6fd8406806f02d40f540158ae6048c0b48015056e02cc2ba80371a4616f42c6803b04d607ea01dc3d3157d00de059854f122e0bd417c85910d02178412181e90286168409c89651f62086c060831513d100562b980151c5a02cc0114015843e15d448b8e2d00ca02d4160856d050e0a3400a859101522afa00acfb11f8211dc17b858d0b7212444ed4007802a07c4003803705fe277c52d8031005200ec40781c50ae6305408785710012159c60d84bb03820d4c040806f00e605045a7403b807a00ec5e38279162d00de00a8bdf000e07c40b2815b097d001e003803f17d2005401181f10ae62fac21b800717be008c0f889c10a9e12ec15b802f07460af4004849b161e33a473880eb1d8a00dc1b7403f807e001c011830100da3ec42df406d800e008c0f880211f7607ea01fc37f03e1001e00a81f105fe00c401f8b1700da040401d82ff0062029c00380710209001e52d8bb70372001a01fc1fb03e2005417f803100e2153c131803f00da041617f826915ca041c52d80a7000d01c60e08571183501b62b8857318360d4c60a403f93be00fc01e8c13178e14dc14889c4800f00a412a80810bb606a4003861915ca05fc1348bb6802b2dcc5cf81f10ae22e740e08573172e002452680a3005206044be880f03f601b457d803b020a02040378073167a243400a81c5028100560c0825504d2005456c406d83e2203c2b380090ae615c44be806d03e2203c5b98b9d038229340148181038a09e45b6803d022e2b640a5810b1fbe02040388a8c822f045c4be835883d702cc5124049805e01220cdc02f0061065e106803083130bc46704185890a121c195819708d90586017818b150500e636885d50d9e174c362860918c61b2c32c8541005e05942cd8e791bd6347c183830907f20fdc2d680ab037e147411383c70c5600e430f413b83161a4421f834f024a183c2a08de30d960e6432c8667139a177401ccf0f00720582099c6d10dbe31f2092c68b0da2102a05dc02f01761af206dc7ff025234ca05dc6d10baa3fd2017c0db005e02ec09283010266047e08f8591056e23ec6e58dfd11fa0f5c1b3824b080e087409c83ee826700bc05d834c824b036c09d802e81eb08d40fb40ed83ca3254624814703ee03a470c8347103239d206dc187005d02ee00b802f81ea03b4171802f017600ac42b8c450c461ab405e88831a5e1b343628d2118d612d425680db0602223409280c909d63df46de8529031227fc4948e9106a224da092c4c9044a3bfc500871681b702f42e18a2d073e032416b819b1f8e087c6f340bb817607cc29180bd0dae11f442740bb8a82200c05d886d1e2221a4264895d1ba61c5c2ac86d310b102ee1fe8886805f116c017404f8b1e0ad4092402f81ea03b401783010b1e013c15e806d856e126a017c0f501da081c02782b705ea03b407a8207009e163c594806d017600bc06d826c805f163c1358ae9057e153c6598bbb138615dc5e7802f03f502ee15b82bd0a9e15d44c2844b04d62ba41228bbb13862f3c59b8529034901b607680f505c6013c17383bb077a107c0fc83bb0a7210246598ae9030a24cc05d806d03d617d45ae806f026507e6076826903f1013e2a78217181e0bf417d8b9f0046013c4aa8ccd05922afc6cd421785ea09041938dcb1bfa23f416980e512ed081e18080f5840e03b42e28cff04ee03d41004207840e03b4171887702ca085c12380bd1a6a21fa123c87707262184714886d1906214a10bc20705c621dc0768217072602f443f819b0b1a139c49a8433048d042619b8108842f09944368427042d09960b2843f0d223114429420784ca)))) (q (q (ReplayFast.packedGroup 6 0x163405a801d0aca026c03a401d9e8216342738939016a05c400b8e27016e011c2be83111ec20a7a00dc5ed003e0a3400d8527033a06842a6818d1e82139c0fd8193039202dc1c7401b8bda0a641498c5f003e016c2c68033089615941f48f41036217b414c828d0526005c00d8025003a2b4c4af885f00c6345c11140259e82139c76f895f004a21d40268e4b071d0136034833d1f890076226804d03f5006e2f68299051a0a4c273801d0036257c03580671dbe1b0406f814a806717b4146829309ce16342958f69012a271c1c880330711007e2c6854f056e130c00f8f6b0a4e025437385531b963d040d8401f803e3b2421980ef05de01840d8837680c3130c00f82b704820a7c1f18ec905de10cc273839100f6028a00fc24109860adc02d854f09ce16340538f41003e0a7c4c3853500c223b41df8a370721007e7a084c309ce069c09383bf003e0e444818388824f0adc4ab40a7812a37f42c685b5056a285a02dc05b0e323e1c0048431012a3da47d7405b88623e1c2b180a70ade00247a08ce1002e139c2c684db089e078c20f81ff00860eec0a381bb03e20a54093835b00b6295a160c3a106c63c241bc41ad835a005c13fc945031106b60d6801704fe202c41482b19ebe017a13fc1ad0286005c2c6827f05473b2449a82f084ff059413f81c30422207a13fc80904fe201a0d6c017074610a44a282f103123b2421082a30849050e0a1858d035a07947ad42a3812605da134cdc104d10a762da829c85230cd46ab407b897a01ec1c4428b844a0d12144c5a702250a1e7d881fb14160632141c135052d07c67d28390827b04f40f88c6c84f3124421a4277928a032213ac32700f109ce11882a7084902d62768e1c812f13b405a403d89da025a009c03d002500de01b80128007000c00940f581ea004a138c4ed1fa509b6167801284d70d2c009404d89da0132134c479002506d60da801284cb13b428042018402004a0c9c4ed0325097622d801284b73f1c009412d89da04b2128cd2d0025093e2998012849713b427e42479cd2004a000c001002509164e48012838f071c00942438b9e004a11bcb2d002508d657e8012846726dc009422d936a004a113ca87002508867888012843b2a44009421b8d1a004a10bc4ed2015083627686f6840f289c00941f988c2004a0f8c9470025059e276816683d7123c00941e98506004a0ebc25b002507562598012839f28b400941cd9f0a004a0e2c5c3002507062768472837f243c00941bd919e004a0dcccff002506b63fd8012832f1f54009418b89da23ba0c1c4ed1c5506063b0801282ff1b4c009415b9b1a004a0a2cd910025050e4d08012827f362c009413b9b0a004a09ccd01002503f607e8012826b12240094117892e004a089c4ed0601043e24680128217171400941098a0a004a083c5030025041627f8012820713ec009410189be004a07cc4dd002503de26c801281e7127c00940f189da08da076c2350025038e116801281af0e7c00940cd8466004a063c56505d503061a681868163048c06640ab85c22c82050c54f0141029e2c7824e8147163412e400f89c6003a047c1cf0d91023667080b0809f14841f04013811e028c053804f00261cc439788b90182197c02f84b9011a062c05d864d0d220c243f18d790b9610fc1218b230d020a9415482ab069e02ac666876d1b8603b458c40c1809e023c0538013065a214a05cc82d0c663fd205ac36101f23722054c27b01d607545948c3b173e31a40788b5c814f029c02781f2814f028c02788b900ab163c2738431084e0152051c5a70151013e0278165002600bc2a085990da217540538307054a1b3c2e9843f061202ac0df821f014610f41fb83f9015202d4009802f006216d452b8149028a2d445218a5d1e263a743a789ba816b02a40538013005e00c42da8c268153004c01780b8814f028c009804f0a8200bc2cc86cf0ba6059421e843f183202e4009804f0a8200bc2cc86d10baa059418480ab060e06fc1fb83f90d8a3264670874f0e9a035c31d80a710da038c60b40a7837e0ac40ed861e8147004c027809d8a8200bc2cc86cf0ba6059421e83f9087e1b442ea8309060e06fc055813a811f00bc009405d856e0b4a02bc02f1bc5013e009805d0146015c43b808f0f6a0274054802f1f0e00244a087f5014e040c02788fb02920942054c09d08620172051c09d011e017402b8188813b236402b8877011e1ed40ed8013005e253a047c05710ee0174009802f1bc61b140478c99013a230c7d388350e0e04a47d0409d80ae21dc02e8013005e378c362808f094a3e2c41a408f802600bc02b88771ea2236202ec05710ee004c47b802f1bc61b146318c9901e5015e009802f002e02e202ac4f903fd004e02b82db002610cc02a82d9128a0b7c02e828b02620fb409f877118de1a2c34781650c1e022e21f858b02bd01ce274852880af0174145805505b204c40514029805200c202ac18700aa04a402e828b00ae028c16d40578486153c02a81390026197c591896700ae10cc1388c5e80ab004c02a821d07650156639805505da0b7c32f82e507da059400982a700e616d409a8c771c6625347ce8337191a06b4013819517862dbc48b8ee680e7015433b801280ab31cc02a80c705f10176009842d00ba0b7c036c58f1269017603682db0026) (q (ReplayFast.packedGroup 6 0x5c2c6802f001f0de405f8165058a0a8c1ee40098046001c13d80170066153c00489e7017a2514178800f06e20b5c77e80a31d921c2404a82170af9003e0198023002e255c05e80550022001c13d894505e216342a7836d006a3b2400785ed073a01fc04a89f10afa10ec76f8918806b008c003827b002e0bc4019854f011900461b987c50282053a004c033057a0a940118017002200bc003827b017a13c44a282f1034a3ed40b58009006a08940ed8639076e3134067403583a610541d284010a8a0ebc2af84b08023008c003823f04f61634019801100620a9400482bd1cb2126c01a804b0c9a31fc38381310079012e1828d79043e36f41b1403d8b1a01cc20a4035854a001c2638035026207cc0f6854102aa375c2334035847e1c1c69e8c990a82192c6bc805e802300cc2a78023002215f4018800704f6163401e803501f6370c666853904de012c106403d8066153c008857d0066008c00380170b1a279c039827b0b620bc456640118066008c018800704f6005c2c680950ade031c2018405069209ec17880110231008e0268022804f21ec0248864804700cc089854f0046009c0588d488047044c0118dbd0515009e0198113070605944c8803d0726153c0308027173e0d1417a832505a2397c10780851eca0e341ef827c80c3044c1c181651322018449a84f4807b00cc089838302ca00f403080671b7a01a45cf8991040a29f42274069856a3522033c113007a01841c18165068a13d411280b50045018608f8032807b0e0c0198329007a02142f0802b02523ccc68f403d87060594013834502260bd44ff8934806700f4003818700ce00cc263802f00c2150c70b879d054e3c6c365864d03b218c41828f6d04bd0186003858d00d200bc263823f00c2098469e8131126a1dea030c541065a07ca019c03d000e019c0c38033018a01a41188061189901a6003827b04fd00ce00382a705c21c9c4a2836302ca35e40d180330c9e109c7758637054e1c9c41683fa80cf00f40c3806706f202fc03383db000e0a9c2c6893502ca001c13d80c905e20b34764864f07aa0f72033c0070b1a00bc03387cd0a823fc436885d50fa605947eb821480cf00bc2a18e170aa20a9c36586d1019218c42ea81e11edd00f60c3803c80c73d7c43d405b83b2211a026c02f0015011e1d784a08087109c61c403d8226105c01840398012279c021402d805e04cc6a08d4f0d861b5a013c11303fa089417c8023016a2e7a012c3651231007e26081e703c611d200ec27b000d006e01780391bc5002e0898030800f163400381b9021610cc06b8233048e2b7c1b84007835a016c00f800708fe006c7da8ec90ade002c00e8945004a009c11888510ef5009e0e1804c804b059411e82e115fe00942cf8046804b0b8420a806315e9007676480170b1a00741ee893502ca0324112803d172e02d45f5401d82ca005c017894500d1002e0d68007003616347da85710ac611bc764847f003e016c00b800b126a019a005c4bf003a131c005887d0059002e0cf800b05621fb2005c1fd098e150c6a98e430f3a04a4098812b025e1b3436286a10d5a22f434e8c99058e0764257835d121234e446a802711ae115c186855d001500761d083e106de396c32286890822129c49a82c0803711fc00f805b002e139c177801b003a16d401284bf00ce01ac1b183a109a20894310823d0946162c057406b898e0224016406781921f4c35f8378804b016c00f847f05de006c00e85b5002e0594012802f00ce01a606486511d6d019e26384e70112070c3bd8e4300c71b1464c82c700c30764051402582ca016c00f847f05de006c00e85630b6a005c273858d004a00cc03080330262031472d8aff0c8a18340af894b06a2292a030c13102ca1dc43458d210c1e1a3c045402582ca016c00f847f05de006c00e85630b6a15bc00b84e70b1a03241128025007a0f7406c829507d100f61f980be804b2e9405a8bf6803b005c33b80950af614f42a6819b004a059400e806107ba02fc06483f3044a2e9c01e802280c305941708033009b092404980c4804b12fc012401d82ca0074023817d0192131432886aa808f05940198f510c963f5c1fd8093074900ce1258415032208c200ec1651f7a1b343368eb70192070c10887a080370bbc00f805b002e1634152856b051e15c429d801b003900b63be87a90262150c6a9402586de0e841bc83e1047a29c200ec19b003a0d8c1d0837907c21344112823d0262066425f8b0d02b202ba00ec1650046089412580c903460ffa00dc57118be19dc2b58575002e163401e811d01a2052a003c1ad003610cc04a801d000e3d8414e857e800f007400d801f00b6005c2c682b9004a16d42b3802d000e2c9448b809f0c162b4c2d0841f050d001e2da8006805b159c2da80170b1a37041c3808d0875009615c801b0866025400f84e71f6a1abc598828d1d6605bc0168182803b006c219858d003a335c0a98fb4803b006c2198095003e16342bf857d0b6a0a6c2a68cdb126a07ec0c580b5035d006e00f805b0036009400e81fb09ce163426d8eb318be005c27c80330a5a159c2a6829f02de3b7c18840338bda139c2c6857d129617ac08e808f12fe146c0a8402589ce163426d8f4118be17b400b80950aca026c4a580d309f2036414a838a803b3d0462f801709ce) (ReplayFast.packedGroup 6 0x7c0ea8023008600cc00c8029000e0034023813d0e2d011e01181b711e50036014800701ee3eb400682d703ad010e0118033003200bc01480070f721ecc02180c9008e1df414180310f6225a413a8780808f008c52887b88087001c01987b301ee114a019c0230052001c0198043027a0322021c023006600643dc895d0f62155c2698007060608843be40338052006401780330083008c7cf842d05ee3062019c0230052001c09e802309aa111c2328019005e0bdc01988c710f60a142ae883900be0eb450d87f9145e3aea019c5570b521b5c2e8805700bd00660148019010a0de200cc02307060d8c26b8029000e076c02083a3047e343c32380330db61b641cb86270c6e04ec0c780188083008c02f82c30706001c01e84bf07422754331836f0aae1e141cb403d864e09b201ac0f902b604fc0f481b48067065411f84d703b6342432386db0db2189c31b80188053001c00fc01f0012017c01180290706018c46e402980661504014880310ce184c13688288067008c1f0836f06f200d4048822f072e0e8c02e83a0803f017c019801f07c2002401a817f072d00d61bc8131075e342436b8cfd0819007e00f8009005300a44018a5110cd007e2a080091006219c3098829009e007c68582b5056603d446b81eb008100ce011805f070623747af800910f500a625f87ed08261f4a00ac007002a087406b8e2f125604e40cb81c913f1007617a8007021600740148d05040100a600e802580120bc2011c007002b00740a140118b22065c11b400b839604ea004c1bd000f002401780070b4e002a004c0070012004473c86d90dae18dc63f80230b1e00541e280290e3224d401283ff1afe0f6a014ce790dbe175436b8c7f0db6189c129842905960b1c02d837c804b20b444a83dc8047001c0088e790dae31fc36c86370012169c01180250052094c72d80c1085100a60038009002239e436c8637004600942d380290492024406083da8053001c0088e790dae31fc36c86370b4e20b472d80c107b90096212847b050208c2011c023000e169c00880090462109444a80c10781008e0128015000e004473c86d718fe396c36c8637001210a42ad8d6f0476063c6838717088e161c0114025800e004473c86d718fe002400a83db08d61d1c011401784e635e41f040118012001c2c2827b00220f2400a80171cf21b6c36c86d71a7e19b463f802504620f04221844103e6152417082c70d52160425484b503ba077c20a812b1a3a0edc10583b10b9a197430e81851ca63b1c3324025800e005400485a7078a002a00bc007099e16bc36f85d50dae31fc36d866d002a00242d38113002e059401282a50046165402382390fde04a409884a706d20fc408883f707260e541e783cb063e15ec2ee837100a615342f482d71439009618382cd0616122c0144023817e396c06240178012001c25f841306f100560048186802300240c380070012169c0088023002a005c10f8113004a10d45198934804b07840fa81d11c5213947d6845d0049005e23f84cf0b5e1b7c2ea86d718fe1b6c33685f3061212a40b283a1058e0de200ac023002200240038017044a39e467a8014802f0ffc064801707f5005600385a705ee11fc25183931c520052011c009000e0f142d38113097e00540b282f704fa00cc6de40118012001c2d38011078a008c01481e1022612fc00a816504fa07dc019c2091b82030c5048b10805301bc1ff402380120f1400385a703fa0bdc00ac0070b4e044c21a8c3a802300240038011002a39e436b86df18fe175435480811fad005600380090022005413d8e0d093a032400bc4ab074900560038009002211c467986d7002a03241fd82190749005600385a7126a33040898a328023133c1ed82490826398422a82310dae1b7c3138c7f0baa0b2c007c06d07fd00260048241000e169c008800f056e0394089812c801f090400385a7056e255c0078dfd0bc6047c17b40118012001c2d3801102260acc018801513fe00a405080f104e202cc13340118012004442d88fa8023002400882b504820acc6bb82b71b9628a44f3895701ca025c032802502ce3c2a008c0090a9e001c2d382b704c9003e14480068013002423f8297000e169c06082f5001e10a425b80070b4e37ec089837901520f72007c00f000e04c4008859502ed0046007813100120044240847f000e39e436b8c7f0a9e169c11f8091026e3b943a380cb03b20e94067826503ee0a4415f8228801f003c00385a701820024008848108fe39e436c8425078207cc1db81571bf606ca007c0070b4e030417a800e8023002423f8297000e39e436b85a700a2053406082f502fa08fc3a381ef001f044c0214009800e39e436d866d0012087c112800f017a36f40e9400f800e39e436d866d0012003c112821f0dae31fc2d384c51ca60e4c71480c103ee36f40ec80c9082a04c409b400f843e36f40e04009800e133c2d385f3094612a42628393017a38a4060817d00a207bc0988c96800f008c003827b002e0024007827703fa0622007c0230012005c01980070022003c01a805f10ce139c6f186d10baa1b1469086cd0c4e29e413d858d0a9e24d44a580c905e22d3c268822504063f5a01ac01702ca11a436885d51fae3e0424580c8801f0024011800704f6005c2c6800e80230024011800704f6))) (q (q (ReplayFast.packedGroup 5 0x262a00fc01f000e00dc0b4401f81ba048409180e90069001676f81631c9a08ac1d4800501ba03a400f80359bfa007200fc07118760e045244001800e03e42298007001a05942c7804b1f66013461d8071003e0004073401f800e3b7c2c7822d006a06fc1348115003d0136003858f037e0182025c007001a05942c78045837e023a01fc01b03e50096003803f001a15c408b856f0212041c081805903ee07141b884c105ae021c01283e710ea0e3201fc007022e03cc084816e8077001c113803b022e3b3c0e7403b800e003406b8083032e086a00ac00701ae03f411981451689002e003800b007604d407b80151e62038c10d403b800e002c00a804f0076088401f80548077001c00a800b03f232b401d810101c60944678801c807f022c025801500ae0a9c028808d1f6d00ee0f281e100aa00ec025800700a2002c00a805700b615240fc817b054e18ba01dc0070442002e00480150016012c028808d001a015c153803b1fd20b1a01dc00b00a202440ed806d00a9002e00381c5000e002c039805b0a8a005402b800900a208fc2c4805500c613c4022821f145600ec09d804f007e065433982fd179a05245b64045800e01540398445002a015c0fd81f706aa130409d804f00f606545de8bc705f618d45e083ab04c626a201dc00700e60054004800b00c613c4028805503b6095402b8075043e04145158109011211dc027803f032a117c15582a915c22f2c52a8483014a06a2005c007002a00242a78053001605e40b9804503560374087803b0485002e003801500c6015402b800b038e0132029c007038901366da804e802b005402d4027864e10b47d983c517150056003802703aa009c38c8027010a018421380150a9e023460b4015800e014c02a8027010a01442c4804d009608f4109864109e6013c087801500f90136003803d004f009c0048050804f01341d782c3004e012c046823d06bd009e02683af000e0b0c006804d02ca04c4206868b0c1e05740708e45038a0182011c023004d01de0118076812b008c13c403f804600fa03cc02300f1024e01180fe8057008c015409180460262047c02309e9023601184168117008c12740898046132a03fc0230bc101ee011845080eb008c1ba4073804610e2037c023103901ae011873880d3008c432406780461e9a032c0230fd5018e01182f280c3008c17b405f804610d202ec023104d016e011832880af008c1bd405580460d12029c023068501460118340809f008c190404d80460b52025c0230499011e01187e68087008c42b403380462262014c0230e6d007e011800705ee0a84774810f0af100660b2800d800e) (ReplayFast.packedGroup 4 0x12400880688027001c005800d000a004c04e802a8027001c0ea800b005e0102002c00b000a00cc0048043002a01dc023823d01b6002402180130015005600380090086000c005803d0027070c015400587920004001800500f2011a002c0070016150c006816500d600a401781bd008605b415682af0f3a193434883090e1a250421f83f51fcd000e005800d000600140378033002602e40234013801a000c002803300de002c0178013005604940e1860f00861adc094807e8027000c002803300de03ac005802f19c600744f88b16800b001c00681650006002c01780010092378c02e86c50da2027405d8c990baa00ac032830919c6087c011870719da04a40ec8059048a00e2001c00700160034001802b0002009401781c3024a175401d809d001600bc006806f008602ec6bc8047054a0432001c00b005e00340b28fb31f3e024a000c19b00020fc400a40018002000c005800d02ca00145d38019002608e41184019800e00da009ccaf02d2304408d8aeb04b200c2002c00d02ca00147168009000e26440224005800e056a001c00701fa001400180010a9e00645d88b9f003a090404a8dfc800b00140098121024615fa009c0071c96004a002c001000a007c61d805f000e00d41f280d504b500d60b1807114920e140568ec3195e)) (q (ReplayFast.packedGroup 3 0x5d400b800f001a000c0b2801c801f11ac0ba800e803b02ac036837c80330f141708230802b001c008800b001a000c0008013004a08c4231841503020edc269850704d5004e006800502ca009a008c00b000600141e0808107b60f143d180270851002e00181610006103c00380030002009400280bf01020f6c1d785230a9205fc10d86df0e2e087c2ea85570926095c15d4005800e00040028025001a035c10d805f0106065a002c00704b9000e0008003002601e4005800d000a012400180050026004403280151f5201a200ac007001600bc6f186c51932084c0ea80668023001c00580050056004c006805f0386) (ReplayFast.packedGroup 2 0x90002001400180070442153c06b81cd004a073c11a82d701da033410383a7004215f2001c003001a003c00580110026006c3e64013801a000c53580130036201a005c00f0016003401f80028023003c0168002801f0054001801100160064330864b08d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22717 : (runProg 6 (evenMask 217) (s22717,get4 s22717 0) p22717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h47 h64 h78 h86 h94 h96 h102 h103 h106 h112 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have good : Claims4 f s22717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5413,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1151 u31 31),Z6602,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2268 u60 60),(R Z7687 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3424⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z5575,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1364 u31 31),(R Z6923 u31 31),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2667,Z3733⟩,⟨⟨(R u4 Z551 4),Z5864,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1623 32),(R Z7198 u46 46),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2895,Z4340⟩,⟨⟨Z888,Z6322,Z888,Z888⟩,⟨(R u103 Z2012 103),(R Z7441 u47 47),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z3105,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5475,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1187 32),Z6666,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2346 u101 101),(R (R Z7753 u64 64) u94 94),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3536⟩,⟨⟨(R u4 Z345 4),(R Z5764 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1392 u123 123),(R Z6973 u31 31),(R Z1392 u123 123),(R Z1392 u123 123)⟩,Z2715,Z3786⟩,⟨⟨(R u68 Z589 68),(R (R Z6014 u46 46) u70 70),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u102 Z1744 102),(R Z7260 u31 31),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u57 Z2927 57),Z4417⟩,⟨⟨Z958,(R Z6400 u64 64),Z958,Z958⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z7475 u46 46),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R (R Z3206 u94 94) u118 118),Z5277⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5499,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1265 121),(R (R Z6730 u64 64) u70 70),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7817 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3593⟩,⟨⟨(R u65 Z415 65),Z5794,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1441 u96 96),(R Z7030 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u117 Z2750 117),Z3866⟩,⟨⟨(R Z651 u79 79),Z6150,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1822 4),(R Z7303 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2952 57),Z4604⟩,⟨⟨(R u4 Z989 4),(R Z6460 u31 31),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2151,(R Z7579 u31 31),Z2151,Z2151⟩,(R u124 Z3291 124),Z5308⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5555,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1311,(R (R (R Z6855 u31 31) u64 64) u70 70),Z1311,Z1311⟩,(R Z2608 u118 118),Z3649⟩,⟨⟨Z493,Z5827,Z493,Z493⟩,⟨(R u32 Z1501 32),(R Z7098 u31 31),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u117 Z2843 117),Z3970⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z6234,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u68 Z1860 68),(R Z7385 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z3015 57),Z4686⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z6538 u94 94),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2228,(R Z7646 u94 94),Z2228,Z2228⟩,Z3357,(R (R Z5375 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5422,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1160,(R Z6618 u47 47),Z1160,Z1160⟩,⟨Z2295,(R Z7695 u94 94),Z2295,Z2295⟩,Z3460⟩,⟨⟨Z281,Z5580,Z281,Z281⟩,⟨Z1369,(R Z6931 u64 64),Z1369,Z1369⟩,Z2693,Z3739⟩,⟨⟨(R u4 Z560 4),(R Z5954 u70 70),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z7212 u47 47),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,Z2905,Z4354⟩,⟨⟨(R u86 Z901 86),(R Z6338 u47 47),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z7447 u94 94),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,(R u57 (R u53 Z3123 53) 57),(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5481 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1209 86),(R Z6680 u47 47),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u78 Z2384 78),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3546⟩,⟨⟨(R u4 Z352 4),(R (R Z5769 u106 106) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1399 32),(R Z6991 u64 64),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u53 Z2725 53),Z3823⟩,⟨⟨Z599,(R (R Z6028 u64 64) u70 70),Z599,Z599⟩,⟨Z1779,(R (R Z7264 u31 31) u64 64),Z1779,Z1779⟩,(R u121 Z2932 121),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨Z967,(R Z6414 u31 31),Z967,Z967⟩,⟨(R u102 Z2072 102),(R (R Z7483 u46 46) u47 47),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z3232 u47 47) u64 64),(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5508,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1274 121),(R (R Z6763 u64 64) u70 70),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7842 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩,⟨⟨(R u65 Z424 65),Z5802,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u31 31),(R (R Z7035 u47 47) u64 64),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u53 Z2758 53),Z3875⟩,⟨⟨(R u78 Z691 78),(R Z6168 u64 64),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1831 4),(R Z7334 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2956 57),(R Z4624 u112 112)⟩,⟨⟨(R u68 Z1004 68),(R Z6490 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2189,(R (R Z7596 u64 64) u94 94),Z2189,Z2189⟩,(R (R Z3314 u96 96) u112 112),Z5323⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5560,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1328,(R (R Z6877 u64 64) u70 70),Z1328,Z1328⟩,Z2634,Z3696⟩,⟨⟨(R u15 Z506 15),Z5834,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1590,(R (R Z7144 u31 31) u64 64),Z1590,Z1590⟩,(R u117 Z2847 117),Z4224⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z6270,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u53 Z1888 53),(R Z7402 u31 31),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u124 Z3092 124),Z4704⟩,⟨⟨(R u117 Z1064 117),(R (R Z6560 u47 47) u94 94),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2238 u123 123),(R Z7654 u31 31),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3375,Z5388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5429,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1164,Z6630,Z1164,Z1164⟩,⟨(R Z2320 u46 46),(R Z7726 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3488⟩,⟨⟨(R u103 Z317 103),(R Z5753 u106 106),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1375,Z6940,Z1375,Z1375⟩,Z2699,Z3759⟩,⟨⟨(R u4 Z566 4),(R Z5974 u70 70),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),(R Z7235 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2909 u118 118),(R Z4396 u112 112)⟩,⟨⟨Z924,(R Z6348 u64 64),Z924,Z924⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z7453 u31 31),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u121 (R u117 Z3149 117) 121),Z5230⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5487,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1218,(R Z6702 u47 47),Z1218,Z1218⟩,⟨(R u103 Z2441 103),(R (R Z7786 u31 31) u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3566⟩,⟨⟨(R u68 Z367 68),(R Z5777 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1418 u60 60),(R Z7003 u31 31),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u53 Z2731 53),Z3830⟩,⟨⟨(R u15 Z615 15),Z6078,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u103 Z1796 103),(R (R Z7287 u46 46) u47 47),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u121 Z2940 121),(R Z4575 u106 106)⟩,⟨⟨(R u4 Z973 4),Z6426,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2091 57),(R (R Z7487 u47 47) u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3237 u31 31) u47 47),(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5546 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1280 121),(R (R Z6790 u47 47) u70 70),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2560,(R (R (R Z7850 u46 46) u47 47) u64 64),Z2560,Z2560⟩,Z3617⟩,⟨⟨(R u65 Z431 65),Z5812,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z7048,Z1485,Z1485⟩,(R u53 Z2810 53),Z3879⟩,⟨⟨(R (R u78 (R Z703 u70 70) 78) u94 94),Z6190,(R (R u78 (R Z703 u70 70) 78) u94 94),(R (R u78 (R Z703 u70 70) 78) u94 94)⟩,⟨(R u4 Z1837 4),(R (R Z7359 u47 47) u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2977 121),Z4636⟩,⟨⟨(R u68 Z1012 68),Z6502,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2215 u47 47),(R Z7611 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3331,Z5332⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5565,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1336 u94 94),(R Z6898 u47 47),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2649,Z3716⟩,⟨⟨Z535,(R Z5845 u112 112),Z535,Z535⟩,⟨(R (R Z1600 u79 79) u96 96),Z7181,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R Z2880 u64 64),Z4260⟩,⟨⟨(R u65 Z845 65),Z6294,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u102 (R (R Z1973 u70 70) u101 101) 102) u118 118),Z7423,(R (R u102 (R (R Z1973 u70 70) u101 101) 102) u118 118),(R (R u102 (R (R Z1973 u70 70) u101 101) 102) u118 118)⟩,(R u124 Z3096 124),Z4718⟩,⟨⟨(R u86 Z1103 86),(R Z6570 u31 31),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2242,(R Z7666 u64 64),Z2242,Z2242⟩,Z3382,Z5395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5469 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1177,(R Z6650 u64 64),Z1177,Z1177⟩,⟨Z2328,(R (R (R Z7738 u31 31) u47 47) u94 94),Z2328,Z2328⟩,Z3495⟩,⟨⟨(R u4 Z335 4),(R Z5760 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1384,(R Z6945 u64 64),Z1384,Z1384⟩,(R u124 Z2706 124),Z3763⟩,⟨⟨(R u68 Z581 68),(R Z5998 u70 70),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R (R Z7253 u46 46) u94 94),Z1712,Z1712⟩,(R u57 Z2918 57),Z4404⟩,⟨⟨Z941,Z6378,Z941,Z941⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z7457 u31 31) u46 46),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R (R Z3181 u46 46) u64 64),(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5493 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1235,(R Z6716 u70 70),Z1235,Z1235⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7793 u31 31) u46 46) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3577⟩,⟨⟨(R Z384 u70 70),(R Z5785 u106 106),(R Z384 u70 70),(R Z384 u70 70)⟩,⟨(R u124 Z1429 124),(R (R Z7008 u31 31) u64 64),(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u117 Z2742 117),Z3837⟩,⟨⟨(R u78 Z633 78),Z6110,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u103 Z1803 103),(R Z7292 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u121 Z2944 121),(R Z4587 u106 106)⟩,⟨⟨(R u4 Z982 4),(R Z6446 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2125 121),(R (R Z7530 u64 64) u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3258 u123 123),(R Z5297 u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5551,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,(R (R Z6828 u64 64) u70 70),Z1300,Z1300⟩,Z2585,Z3641⟩,⟨⟨(R Z462 u14 14),(R Z5819 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1496 u94 94),(R Z7073 u31 31),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u117 Z2833 117),Z3883⟩,⟨⟨(R u15 Z710 15),(R Z6222 u47 47),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1853 68),(R (R Z7367 u31 31) u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3011 57),(R Z4656 u112 112)⟩,⟨⟨Z1023,Z6526,Z1023,Z1023⟩,⟨Z2220,(R Z7640 u47 47),Z2220,Z2220⟩,Z3351,Z5336⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5570 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1340 u94 94),Z6910,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2662,Z3726⟩,⟨⟨(R Z544 u79 79),(R Z5852 u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),Z7189,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R Z2885 u64 64),Z4296⟩,⟨⟨Z859,(R Z6310 u94 94),Z859,Z859⟩,⟨(R u103 Z2008 103),(R Z7431 u47 47),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u124 (R Z3100 u123 123) 124),Z5194⟩,⟨⟨(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R Z6592 u31 31) u47 47),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118)⟩,⟨Z2255,(R Z7681 u64 64),Z2255,Z2255⟩,Z3415,(R Z5402 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5414,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1153 u31 31),Z6606,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u124 Z2276 124),(R (R Z7688 u31 31) u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3427⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z5576,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1366 u31 31),Z6925,(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2669,Z3735⟩,⟨⟨(R u4 Z554 4),Z5865,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z7199 u47 47),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,Z2902,(R Z4344 u112 112)⟩,⟨⟨Z892,Z6326,Z892,Z892⟩,⟨(R u103 Z2013 103),Z7442,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 (R u53 Z3110 53) 57),Z5216⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5477,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1190 32),(R Z6670 u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2347 u101 101),(R (R Z7758 u64 64) u94 94),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3538⟩,⟨⟨(R u4 Z346 4),(R Z5766 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1393 u123 123),(R Z6979 u47 47),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u53 Z2721 53),Z3787⟩,⟨⟨(R u68 Z590 68),(R (R Z6018 u47 47) u70 70),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1762 u106 106),(R (R Z7261 u31 31) u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 Z2928 57),Z4419⟩,⟨⟨Z961,Z6402,Z961,Z961⟩,⟨(R u103 Z2062 103),(R Z7478 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R (R Z3208 u94 94) u118 118),Z5281⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5501,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1268 121),(R (R Z6738 u70 70) u94 94),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7825,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3594⟩,⟨⟨(R u65 Z418 65),(R Z5798 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z7031 u46 46) u47 47),Z1447,Z1447⟩,(R (R u117 (R Z2752 u101 101) 117) u118 118),Z3868⟩,⟨⟨(R u78 Z679 78),(R Z6160 u47 47),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1825 4),(R Z7304 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2953 57),Z4608⟩,⟨⟨(R u4 Z990 4),Z6462,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2157 u46 46),(R Z7585 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3292,Z5312⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5557,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1316,(R (R Z6865 u46 46) u70 70),Z1316,Z1316⟩,(R Z2611 u118 118),Z3651⟩,⟨⟨(R u15 Z499 15),Z5828,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u32 Z1504 32),(R Z7117 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u117 (R u103 Z2844 103) 117),Z4196⟩,⟨⟨Z758,Z6238,Z758,Z758⟩,⟨(R u68 Z1862 68),(R Z7387 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u124 Z3089 124),Z4688⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z6544 u94 94),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2230,(R (R Z7649 u47 47) u94 94),Z2230,Z2230⟩,Z3359,(R Z5378 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5424 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1161,Z6622,Z1161,Z1161⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7696 u64 64) u94 94),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3462⟩,⟨⟨(R u15 Z289 15),Z5582,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1370,Z6933,Z1370,Z1370⟩,(R u124 Z2694 124),Z3741⟩,⟨⟨(R u4 Z561 4),(R Z5958 u70 70),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z7226 u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R Z2906 u118 118),Z4355⟩,⟨⟨(R u86 Z908 86),(R Z6340 u47 47),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z7450 u47 47) u94 94),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R u121 (R u117 Z3136 117) 121),Z5226⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5482,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1211 86),Z6682,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u102 (R u78 Z2394 78) 102),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,Z3547⟩,⟨⟨(R u4 Z353 4),(R (R Z5770 u106 106) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1400 32),(R (R Z6992 u31 31) u94 94),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u53 Z2726 53),Z3826⟩,⟨⟨(R u15 Z611 15),Z6042,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1787 u39 39),(R Z7277 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z2933 121),(R Z4567 u106 106)⟩,⟨⟨Z968,(R Z6416 u31 31),Z968,Z968⟩,⟨Z2083,(R Z7484 u46 46),Z2083,Z2083⟩,(R (R Z3233 u31 31) u64 64),Z5288⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5543 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1276 121),(R (R Z6776 u47 47) u70 70),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7845 u46 46) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3614⟩,⟨⟨(R u65 Z427 65),Z5803,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u31 31),(R Z7036 u64 64),(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2806,Z3876⟩,⟨⟨(R (R u78 (R Z699 u70 70) 78) u94 94),Z6174,(R (R u78 (R Z699 u70 70) 78) u94 94),(R (R u78 (R Z699 u70 70) 78) u94 94)⟩,⟨(R u4 Z1833 4),(R Z7340 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u124 (R u121 Z2973 121) 124),Z4632⟩,⟨⟨(R u68 Z1006 68),(R Z6492 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2198,(R Z7599 u31 31),Z2198,Z2198⟩,Z3317,Z5325⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5561,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1329,(R (R Z6879 u46 46) u70 70),Z1329,Z1329⟩,Z2635,Z3707⟩,⟨⟨(R u15 Z512 15),Z5837,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1592,(R Z7166 u64 64),Z1592,Z1592⟩,(R u117 (R u103 Z2848 103) 117),Z4236⟩,⟨⟨(R u1 Z814 1),(R Z6284 u47 47),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1891 53),(R Z7408 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u124 Z3093 124),Z4708⟩,⟨⟨(R u117 Z1065 117),(R Z6564 u94 94),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2239 u123 123),(R Z7655 u31 31),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3376,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5465 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1165,Z6634,Z1165,Z1165⟩,⟨(R Z2321 u47 47),(R (R Z7734 u31 31) u94 94),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3489⟩,⟨⟨(R u103 Z323 103),(R (R Z5754 u106 106) u112 112),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1378,(R Z6942 u46 46),Z1378,Z1378⟩,(R u124 Z2700 124),Z3760⟩,⟨⟨(R u68 Z574 68),(R Z5978 u70 70),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1694 65),(R Z7237 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2911 u118 118),Z4398⟩,⟨⟨Z930,Z6350,Z930,Z930⟩,⟨Z2030,(R Z7454 u31 31),Z2030,Z2030⟩,Z3158,Z5231⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5488 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1221 86),(R (R Z6708 u47 47) u64 64),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u103 Z2444 103),(R (R Z7787 u31 31) u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3572⟩,⟨⟨(R u68 Z377 68),(R Z5779 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1422,(R Z7004 u31 31),Z1422,Z1422⟩,(R u53 Z2732 53),Z3832⟩,⟨⟨(R Z624 u14 14),Z6094,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u103 Z1797 103),(R (R Z7289 u46 46) u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u121 Z2941 121),(R Z4576 u106 106)⟩,⟨⟨(R u4 Z976 4),Z6430,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2095 57),(R Z7488 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3245,(R Z5293 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5547 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1282,(R (R Z6792 u64 64) u70 70),Z1282,Z1282⟩,Z2576,Z3619⟩,⟨⟨Z436,Z5816,Z436,Z436⟩,⟨Z1487,(R Z7050 u47 47),Z1487,Z1487⟩,(R u53 Z2817 53),Z3880⟩,⟨⟨(R (R u78 (R Z704 u70 70) 78) u94 94),Z6202,(R (R u78 (R Z704 u70 70) 78) u94 94),(R (R u78 (R Z704 u70 70) 78) u94 94)⟩,⟨(R u4 Z1838 4),(R (R Z7361 u64 64) u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2979 121),Z4641⟩,⟨⟨(R u68 Z1013 68),Z6510,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2216,(R Z7626 u64 64),Z2216,Z2216⟩,Z3337,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5566 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1337 u94 94),(R Z6900 u64 64),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2658,Z3718⟩,⟨⟨(R Z540 u79 79),(R Z5846 u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1601 u96 96),(R Z7184 u46 46),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2881 u64 64),(R Z4275 u106 106)⟩,⟨⟨(R u65 Z849 65),Z6298,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u102 (R (R Z1974 u70 70) u101 101) 102) u118 118),(R Z7425 u31 31),(R (R u102 (R (R Z1974 u70 70) u101 101) 102) u118 118),(R (R u102 (R (R Z1974 u70 70) u101 101) 102) u118 118)⟩,(R u124 Z3097 124),Z4720⟩,⟨⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R Z6576 u31 31),(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨Z2243,(R Z7672 u64 64),Z2243,Z2243⟩,Z3384,Z5396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5471 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1178,(R Z6652 u64 64),Z1178,Z1178⟩,⟨Z2334,(R (R Z7739 u31 31) u94 94),Z2334,Z2334⟩,Z3498⟩,⟨⟨(R u4 Z339 4),(R (R Z5761 u106 106) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1389 u123 123),(R Z6956 u47 47),(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u124 Z2707 124),Z3764⟩,⟨⟨(R u68 Z583 68),(R Z6002 u70 70),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1734 u38 38),(R (R Z7254 u47 47) u94 94),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2920 57),Z4413⟩,⟨⟨Z942,Z6382,Z942,Z942⟩,⟨(R Z2055 u39 39),(R (R Z7458 u31 31) u47 47),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R (R Z3182 u46 46) u64 64),(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5495,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1239 57),(R Z6725 u70 70),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R (R Z7795 u31 31) u47 47) u64 64),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3586⟩,⟨⟨(R u1 Z389 1),(R Z5788 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 Z1430 124),(R Z7015 u64 64),(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u117 Z2743 117),Z3841⟩,⟨⟨(R u78 Z634 78),(R Z6136 u31 31),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u103 Z1808 103),Z7294,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R u121 Z2945 121) u123 123),(R Z4588 u106 106)⟩,⟨⟨(R u4 Z984 4),(R Z6448 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2126 121),(R (R Z7538 u31 31) u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3259 u123 123),Z5301⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5552 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,(R (R (R Z6839 u31 31) u70 70) u94 94),Z1302,Z1302⟩,Z2601,Z3642⟩,⟨⟨(R u78 Z472 78),(R Z5821 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1497 u94 94),Z7077,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u117 Z2834 117),Z3884⟩,⟨⟨(R u15 Z716 15),Z6226,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1854 68),(R Z7368 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z3012 57),(R Z4660 u112 112)⟩,⟨⟨(R u53 Z1038 53),(R Z6532 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2222,Z7641,Z2222,Z2222⟩,Z3352,Z5338⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5571 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1341,(R Z6913 u46 46),Z1341,Z1341⟩,(R Z2663 u123 123),Z3727⟩,⟨⟨(R Z545 u79 79),Z5858,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1617 32),(R Z7193 u31 31),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2890,Z4308⟩,⟨⟨Z864,(R Z6314 u31 31),Z864,Z864⟩,⟨(R u103 Z2009 103),(R Z7433 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 (R Z3101 u123 123) 124),Z5200⟩,⟨⟨(R (R (R u86 (R Z1128 u70 70) 86) u94 94) u118 118),(R Z6594 u31 31),(R (R (R u86 (R Z1128 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1128 u70 70) 86) u94 94) u118 118)⟩,⟨Z2264,(R (R Z7682 u46 46) u47 47),Z2264,Z2264⟩,Z3417,Z5406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5417,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1157,Z6610,Z1157,Z1157⟩,⟨(R u124 Z2278 124),(R Z7691 u94 94),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3430⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z5577,(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R Z1367 u31 31),(R Z6928 u46 46),(R Z1367 u31 31),(R Z1367 u31 31)⟩,Z2672,Z3737⟩,⟨⟨(R u4 Z555 4),Z5868,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z7200,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,Z2903,Z4352⟩,⟨⟨(R u86 Z895 86),Z6330,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u103 Z2021 103),(R Z7443 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 (R u53 Z3116 53) 57),Z5218⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5479,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1191 32),(R Z6672 u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u102 Z2382 102),(R (R Z7762 u64 64) u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3539⟩,⟨⟨(R u4 Z347 4),(R Z5767 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,(R Z6981 u64 64),Z1394,Z1394⟩,(R u53 Z2722 53),Z3789⟩,⟨⟨(R u68 Z592 68),(R (R Z6020 u47 47) u70 70),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1765,(R (R Z7262 u31 31) u47 47),Z1765,Z1765⟩,(R u57 Z2929 57),(R Z4556 u106 106)⟩,⟨⟨Z964,Z6406,Z964,Z964⟩,⟨(R u103 Z2066 103),(R Z7480 u47 47),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R (R Z3209 u94 94) u118 118),Z5283⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5504,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z6755 u31 31) u70 70),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7826 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3595⟩,⟨⟨(R u65 Z421 65),(R Z5800 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R (R Z7033 u46 46) u64 64),Z1464,Z1464⟩,(R u53 Z2754 53),Z3873⟩,⟨⟨(R u78 Z682 78),Z6162,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u4 Z1827 4),Z7305,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2954 57),Z4616⟩,⟨⟨(R u68 Z999 68),Z6470,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2160,(R Z7587 u64 64),Z2160,Z2160⟩,(R u124 Z3295 124),(R Z5317 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5558,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1317,(R (R Z6868 u64 64) u70 70),Z1317,Z1317⟩,Z2613,Z3690⟩,⟨⟨(R u15 Z500 15),Z5830,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1507,(R (R Z7128 u31 31) u94 94),Z1507,Z1507⟩,(R u117 Z2845 117),Z4200⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6242,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1863 68),(R Z7395 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u124 Z3090 124),Z4692⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z6554 u46 46) u94 94),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2233,(R Z7650 u94 94),Z2233,Z2233⟩,Z3372,(R Z5380 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5425,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1162,(R Z6626 u64 64),Z1162,Z1162⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7700 u31 31),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3465⟩,⟨⟨(R u15 Z295 15),Z5583,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1372,(R Z6937 u31 31),Z1372,Z1372⟩,(R u124 Z2697 124),Z3756⟩,⟨⟨(R u4 Z563 4),(R Z5962 u70 70),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1659,(R Z7228 u94 94),Z1659,Z1659⟩,(R Z2907 u118 118),Z4356⟩,⟨⟨Z914,Z6342,Z914,Z914⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z7451 u94 94),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R u121 (R u117 Z3142 117) 121),Z5227⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5484,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1212 86),(R Z6688 u64 64),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u103 Z2438 103),(R (R Z7768 u64 64) u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3550⟩,⟨⟨(R u68 Z365 68),(R (R Z5772 u106 106) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1405 32),(R (R Z6998 u47 47) u94 94),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u53 Z2728 53),Z3827⟩,⟨⟨(R u15 Z612 15),Z6050,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1788 u39 39),(R Z7280 u47 47),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u121 Z2934 121),(R Z4572 u106 106)⟩,⟨⟨Z969,Z6418,Z969,Z969⟩,⟨(R u57 Z2086 57),(R (R Z7485 u46 46) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64),Z5290⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5544 u106 106) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1277 121),(R (R Z6784 u31 31) u70 70),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7847 u47 47) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3615⟩,⟨⟨(R u65 Z428 65),Z5807,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1473 u31 31),Z7038,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u53 Z2807 53),Z3877⟩,⟨⟨(R u78 (R Z700 u70 70) 78),Z6178,(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨(R u4 Z1834 4),(R Z7342 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u124 (R u121 Z2974 121) 124),Z4633⟩,⟨⟨(R u68 Z1008 68),(R Z6494 u94 94),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2210 u47 47),(R (R Z7601 u31 31) u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3319,(R Z5330 u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5562,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1330,(R (R (R Z6882 u47 47) u64 64) u70 70),Z1330,Z1330⟩,Z2639,Z3710⟩,⟨⟨Z517,(R Z5839 u112 112),Z517,Z517⟩,⟨Z1594,(R (R Z7171 u47 47) u64 64),Z1594,Z1594⟩,Z2859,Z4248⟩,⟨⟨(R u65 Z840 65),Z6286,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1961 102),(R Z7414 u31 31),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u124 Z3094 124),Z4714⟩,⟨⟨(R u117 Z1067 117),(R (R Z6566 u64 64) u94 94),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2240 u123 123),(R (R Z7656 u31 31) u46 46),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3378,(R Z5390 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5466 u106 106) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,(R Z6642 u47 47),Z1169,Z1169⟩,⟨Z2322,(R (R Z7736 u31 31) u94 94),Z2322,Z2322⟩,Z3491⟩,⟨⟨(R Z328 u79 79),(R Z5757 u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1379,(R Z6943 u47 47),Z1379,Z1379⟩,(R u124 Z2701 124),Z3761⟩,⟨⟨(R u68 Z577 68),(R Z5982 u70 70),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1700 65),(R Z7245 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2914 57),Z4400⟩,⟨⟨Z935,(R Z6366 u31 31),Z935,Z935⟩,⟨Z2050,(R Z7455 u31 31),Z2050,Z2050⟩,(R (R Z3179 u46 46) u64 64),Z5233⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5490 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1224 86),(R Z6710 u64 64),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z7790 u31 31) u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3574⟩,⟨⟨(R u68 Z378 68),(R Z5781 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1423,(R (R Z7005 u31 31) u46 46),Z1423,Z1423⟩,(R u53 Z2735 53),Z3833⟩,⟨⟨(R u78 Z631 78),(R Z6098 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1799,(R Z7290 u47 47),Z1799,Z1799⟩,(R u121 Z2942 121),(R Z4584 u106 106)⟩,⟨⟨(R u4 Z978 4),(R Z6438 u47 47),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2121 121),(R Z7511 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3247,(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5549 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1288,(R (R Z6809 u31 31) u70 70),Z1288,Z1288⟩,Z2581,Z3620⟩,⟨⟨Z440,(R Z5817 u112 112),Z440,Z440⟩,⟨Z1490,(R Z7052 u64 64),Z1490,Z1490⟩,(R u53 Z2819 53),Z3881⟩,⟨⟨(R u15 Z706 15),Z6206,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1848 68),(R Z7364 u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2981 121),Z4643⟩,⟨⟨(R u68 Z1015 68),(R Z6518 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2217,(R Z7634 u31 31),Z2217,Z2217⟩,Z3339,Z5334⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5567 u112 112),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1338,Z6904,Z1338,Z1338⟩,(R Z2660 u123 123),Z3719⟩,⟨⟨(R Z541 u79 79),(R Z5848 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7185 u47 47),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2883 u64 64),(R Z4288 u112 112)⟩,⟨⟨(R u65 Z851 65),Z6302,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u102 (R (R Z1975 u70 70) u101 101) 102) u118 118),Z7428,(R (R u102 (R (R Z1975 u70 70) u101 101) 102) u118 118),(R (R u102 (R (R Z1975 u70 70) u101 101) 102) u118 118)⟩,(R u124 Z3098 124),Z4731⟩,⟨⟨(R (R u86 (R Z1125 u70 70) 86) u118 118),(R Z6580 u31 31),(R (R u86 (R Z1125 u70 70) 86) u118 118),(R (R u86 (R Z1125 u70 70) 86) u118 118)⟩,⟨Z2247,(R Z7677 u64 64),Z2247,Z2247⟩,Z3412,(R Z5399 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5472 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z6654,Z1181,Z1181⟩,⟨(R Z2342 u101 101),(R (R (R Z7740 u31 31) u64 64) u94 94),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3500⟩,⟨⟨(R u4 Z340 4),(R Z5762 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1390 u123 123),(R Z6958 u64 64),(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R u124 Z2709 124),Z3780⟩,⟨⟨(R u68 Z586 68),(R Z6006 u70 70),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1735 u38 38),(R (R Z7256 u64 64) u94 94),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2921 57),Z4415⟩,⟨⟨Z952,Z6394,Z952,Z952⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z7459 u31 31),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R Z3183 u46 46),(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5497,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z6727 u46 46) u70 70),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7796 u31 31) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3589⟩,⟨⟨(R u1 Z392 1),(R Z5789 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 Z1435 124),(R Z7021 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u117 Z2745 117),Z3854⟩,⟨⟨(R u78 Z635 78),Z6138,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1815,(R Z7298 u31 31),Z1815,Z1815⟩,Z2946,Z4592⟩,⟨⟨(R u4 Z986 4),Z6450,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2128 121),(R Z7569 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3260 u123 123),Z5303⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5553,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1305,(R (R (R Z6845 u47 47) u70 70) u94 94),Z1305,Z1305⟩,Z2602,Z3644⟩,⟨⟨(R u78 Z478 78),(R Z5822 u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1498 u94 94),(R Z7079 u47 47),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u117 (R u103 Z2835 103) 117),Z3885⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z6230 u64 64),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u68 Z1857 68),(R (R Z7369 u31 31) u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z3013 57),(R Z4668 u112 112)⟩,⟨⟨(R u53 Z1041 53),(R (R Z6534 u31 31) u94 94),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2224,(R Z7642 u64 64),Z2224,Z2224⟩,Z3353,Z5339⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5572,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1349,(R Z6914 u47 47),Z1349,Z1349⟩,(R Z2665 u123 123),Z3729⟩,⟨⟨Z546,Z5859,Z546,Z546⟩,⟨(R u32 Z1618 32),Z7195,(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2893,Z4312⟩,⟨⟨Z879,(R Z6316 u31 31),Z879,Z879⟩,⟨(R u103 Z2010 103),(R Z7435 u31 31),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 (R Z3102 u123 123) 124),(R Z5201 u112 112)⟩,⟨⟨Z1129,(R Z6596 u31 31),Z1129,Z1129⟩,⟨(R Z2266 u60 60),(R (R Z7684 u46 46) u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3420,Z5407⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5421 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1158,(R Z6614 u46 46),Z1158,Z1158⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z7694 u47 47) u94 94),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3441⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z5579,(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨Z1368,(R Z6929 u47 47),Z1368,Z1368⟩,Z2673,Z3738⟩,⟨⟨(R u4 Z557 4),Z5871,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z7201 u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,Z2904,Z4353⟩,⟨⟨(R u86 Z897 86),(R Z6334 u46 46),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u103 Z2023 103),(R (R Z7444 u31 31) u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u57 (R u53 Z3122 53) 57),Z5220⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5480,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1205 u22 22),(R Z6678 u47 47),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3540⟩,⟨⟨(R u4 Z351 4),(R (R Z5768 u106 106) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1395 32),(R Z6989 u47 47),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u53 Z2724 53),Z3806⟩,⟨⟨Z595,(R Z6022 u70 70),Z595,Z595⟩,⟨Z1773,(R Z7263 u31 31),Z1773,Z1773⟩,(R u121 Z2931 121),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z966,(R Z6412 u94 94),Z966,Z966⟩,⟨(R u102 Z2068 102),(R Z7482 u64 64),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3211,Z5284⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5505,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1271 121),(R (R Z6761 u47 47) u70 70),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7832 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3596⟩,⟨⟨(R u65 Z422 65),(R Z5801 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u31 31),(R Z7034 u47 47),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u53 Z2755 53),Z3874⟩,⟨⟨(R u78 Z685 78),(R Z6166 u64 64),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1828 4),(R Z7306 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2955 57),(R Z4622 u112 112)⟩,⟨⟨(R u68 Z1002 68),Z6486,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2161 u46 46),(R (R Z7588 u31 31) u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 Z3301 124),Z5321⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5559 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1322,(R (R Z6873 u64 64) u70 70),Z1322,Z1322⟩,Z2623,Z3691⟩,⟨⟨(R u15 Z505 15),Z5833,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u32 Z1513 32),(R (R Z7136 u64 64) u94 94),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u117 (R u103 Z2846 103) 117),Z4220⟩,⟨⟨(R u32 Z778 32),Z6262,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1864 68),(R Z7397 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u124 Z3091 124),Z4696⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z6558 u47 47) u94 94),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2236 u123 123),(R (R Z7651 u64 64) u94 94),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3373,(R Z5381 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5427,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1163,(R Z6628 u64 64),Z1163,Z1163⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7704 u31 31) u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3467⟩,⟨⟨(R Z304 u39 39),Z5586,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1373,Z6939,Z1373,Z1373⟩,Z2698,Z3758⟩,⟨⟨(R u4 Z564 4),(R Z5970 u70 70),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),(R Z7229 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2908 u118 118),Z4364⟩,⟨⟨Z917,(R Z6346 u64 64),Z917,Z917⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z7452 u64 64) u94 94),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u121 (R u117 Z3148 117) 121),(R Z5228 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5486,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1215,(R (R Z6692 u46 46) u47 47),Z1215,Z1215⟩,⟨Z2439,(R (R Z7783 u31 31) u46 46),Z2439,Z2439⟩,Z3563⟩,⟨⟨(R u68 Z366 68),(R (R Z5773 u106 106) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1406 32),(R (R Z7000 u64 64) u94 94),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u53 Z2729 53),Z3829⟩,⟨⟨(R u15 Z613 15),Z6070,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1789,(R Z7282 u64 64),Z1789,Z1789⟩,(R u121 Z2939 121),(R Z4573 u106 106)⟩,⟨⟨Z970,Z6422,Z970,Z970⟩,⟨(R u57 Z2089 57),(R Z7486 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64),Z5291⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5545 u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1279 121),(R Z6787 u70 70),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7848 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3616⟩,⟨⟨(R u65 Z430 65),Z5809,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z7044 u31 31),Z1484,Z1484⟩,(R u53 Z2808 53),Z3878⟩,⟨⟨(R (R u78 (R Z702 u70 70) 78) u94 94),Z6182,(R (R u78 (R Z702 u70 70) 78) u94 94),(R (R u78 (R Z702 u70 70) 78) u94 94)⟩,⟨(R u4 Z1836 4),(R (R Z7353 u31 31) u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u124 (R u121 Z2976 121) 124),Z4635⟩,⟨⟨(R u68 Z1010 68),(R Z6498 u31 31),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2212 u47 47),(R (R Z7604 u31 31) u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3325,Z5331⟩⟩,⟨⟨⟨Z175,Z5564,Z175,Z175⟩,⟨(R Z1335 u94 94),(R Z6892 u31 31),(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2646,Z3712⟩,⟨⟨Z529,(R Z5843 u112 112),Z529,Z529⟩,⟨Z1597,(R Z7179 u31 31),Z1597,Z1597⟩,Z2878,Z4252⟩,⟨⟨(R u65 Z843 65),(R Z6290 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u118 118),(R Z7420 u47 47),(R (R u102 (R Z1971 u101 101) 102) u118 118),(R (R u102 (R Z1971 u101 101) 102) u118 118)⟩,(R u124 Z3095 124),Z4716⟩,⟨⟨(R u117 Z1069 117),(R (R Z6568 u64 64) u94 94),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2241 u123 123),(R (R Z7659 u31 31) u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3380,Z5393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5467 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1172,Z6646,Z1172,Z1172⟩,⟨Z2325,(R (R (R Z7737 u31 31) u46 46) u94 94),Z2325,Z2325⟩,Z3493⟩,⟨⟨Z334,(R Z5759 u106 106),Z334,Z334⟩,⟨Z1381,Z6944,Z1381,Z1381⟩,(R u124 Z2703 124),Z3762⟩,⟨⟨(R u68 Z580 68),(R Z5986 u70 70),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1706 u101 101),(R (R Z7248 u31 31) u94 94),(R Z1706 u101 101),(R Z1706 u101 101)⟩,(R u57 Z2917 57),Z4402⟩,⟨⟨Z938,Z6370,Z938,Z938⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z7456 u31 31),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,(R Z3180 u64 64),Z5234⟩⟩,⟨⟨⟨Z88,(R Z5492 u112 112),Z88,Z88⟩,⟨(R Z1233 u96 96),(R Z6712 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2472,(R (R (R Z7791 u31 31) u46 46) u47 47),Z2472,Z2472⟩,Z3575⟩,⟨⟨(R u68 Z379 68),(R Z5784 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 Z1424 124),(R Z7007 u31 31),(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u53 Z2736 53),Z3835⟩,⟨⟨(R u78 Z632 78),(R Z6100 u64 64),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u103 Z1802 103),(R (R Z7291 u47 47) u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u121 Z2943 121),(R Z4585 u106 106)⟩,⟨⟨(R u4 Z980 4),Z6442,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2123 121),(R (R Z7522 u31 31) u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3257,(R Z5296 u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5550 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1289,(R (R Z6814 u46 46) u70 70),Z1289,Z1289⟩,Z2582,Z3635⟩,⟨⟨(R Z461 u14 14),(R Z5818 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1495 u94 94),(R Z7059 u31 31),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u53 Z2821 53),Z3882⟩,⟨⟨(R u15 Z707 15),Z6210,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1851 68),(R Z7365 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z3010 57),(R Z4652 u112 112)⟩,⟨⟨(R u68 Z1016 68),(R Z6524 u47 47),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2219,Z7637,Z2219,Z2219⟩,Z3341,Z5335⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5568 u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1339 u94 94),(R Z6908 u31 31),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2661 u123 123),Z3721⟩,⟨⟨Z543,(R Z5849 u112 112),Z543,Z543⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7187 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R Z2884 u64 64),Z4291⟩,⟨⟨(R u65 Z854 65),Z6306,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R Z7430 u46 46),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,(R u124 (R Z3099 u123 123) 124),Z4732⟩,⟨⟨(R (R (R u86 (R Z1126 u70 70) 86) u94 94) u118 118),(R Z6584 u31 31),(R (R (R u86 (R Z1126 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1126 u70 70) 86) u94 94) u118 118)⟩,⟨Z2253,(R Z7679 u47 47),Z2253,Z2253⟩,Z3413,(R Z5401 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5473,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,(R Z6664 u47 47),Z1182,Z1182⟩,⟨(R Z2345 u101 101),(R (R Z7747 u64 64) u94 94),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3505⟩,⟨⟨(R u4 Z341 4),(R Z5763 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1391 u123 123),(R Z6970 u64 64),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u124 Z2710 124),Z3784⟩,⟨⟨(R u68 Z587 68),(R Z6010 u70 70),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1736,(R Z7259 u31 31),Z1736,Z1736⟩,(R u57 Z2922 57),Z4416⟩,⟨⟨Z954,(R Z6398 u64 64),Z954,Z954⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z7460 u31 31) u64 64),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R Z3205 u118 118),(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5498,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z6728 u47 47) u70 70),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7802 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3591⟩,⟨⟨(R u1 Z398 1),Z5792,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u124 Z1436 124),(R Z7026 u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u117 Z2748 117),Z3861⟩,⟨⟨Z644,Z6146,Z644,Z644⟩,⟨Z1818,Z7300,Z1818,Z1818⟩,(R u57 Z2951 57),(R Z4596 u112 112)⟩,⟨⟨(R u4 Z987 4),(R Z6454 u94 94),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2131 u106 106),(R Z7577 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3263 u123 123),Z5305⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5554,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1310,(R (R (R Z6847 u64 64) u70 70) u94 94),Z1310,Z1310⟩,(R Z2607 u118 118),Z3645⟩,⟨⟨(R Z490 u106 106),Z5826,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1499,(R Z7081 u64 64),Z1499,Z1499⟩,(R u117 Z2836 117),Z3886⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z6232 u64 64),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u68 Z1859 68),(R Z7382 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z3014 57),(R Z4672 u112 112)⟩,⟨⟨(R u53 Z1043 53),(R (R Z6536 u31 31) u94 94),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2226,(R (R Z7643 u31 31) u94 94),Z2226,Z2226⟩,Z3355,(R Z5374 u106 106)⟩⟩,⟨⟨⟨(R (R Z225 u70 70) u101 101),Z5573,(R (R Z225 u70 70) u101 101),(R (R Z225 u70 70) u101 101)⟩,⟨(R Z1363 u31 31),(R Z6916 u64 64),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2666,Z3732⟩,⟨⟨(R u4 Z548 4),Z5862,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1620 32),Z7197,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2894,Z4316⟩,⟨⟨(R Z885 u22 22),Z6318,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u103 Z2011 103),Z7438,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u124 (R Z3103 u123 123) 124),Z5206⟩,⟨⟨Z1135,(R (R Z6600 u31 31) u64 64),Z1135,Z1135⟩,⟨(R Z2267 u60 60),(R (R Z7686 u47 47) u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3422,Z5408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22717 ok22717)
