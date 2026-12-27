import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s30129 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 1144009971319816236) (lf 30239321546787) (lf 30239321546787)) (node (lf 14430036163) (lf 1135030259721961556) (lf 14430036163) (lf 14430036163)) (node (lf 15638257893) (lf 87970459942926) (lf 15638257893) (lf 15638257893))) (node (node (lf 7379454317793767374980) (lf 3408255) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307602444) (lf 1144039658134208556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027415751) (lf 1022425976460066828) (lf 14027415751) (lf 14027415751)) (node (lf 16175194343) (lf 8117423161029972967450) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801155093) (lf 138547525812276) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 1135026961187029044) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761685926086) (lf 1022421579755667488) (lf 118761685926086) (lf 118761685926086)) (node (lf 7986667575) (lf 103365904662576) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832607393) (lf 981902375437156438) (lf 14832607393) (lf 14832607393)) (node (lf 8523341871) (lf 8486466146488078221370) (lf 8523341871) (lf 8523341871)) (node (lf 6510321753) (lf 12751495230) (lf 6510321753) (lf 6510321753)) (lf 3211543))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1080963973643681836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399367) (lf 8855446079352376918102) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 87970862596116) (lf 893003) (lf 893003))) (node (node (lf 42334217707533) (lf 119855693643820) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 9297996778346138517550) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 1022431474152505358) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510795824) (lf 7010609512704666730528) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 102263507550266) (lf 1253401) (lf 1253401)) (node (lf 828762948696850582) (lf 7896125297933001785398) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101272217) (lf 1022431475628900388) (lf 15101272217) (lf 15101272217)) (node (lf 2072827) (lf 7231979464182001549372) (lf 2072827) (lf 2072827))) (node (node (lf 4228128791) (lf 1026940570734198874) (lf 4228128791) (lf 4228128791)) (node (lf 1144019321196298414) (lf 9372026955618059157562) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1013430876934635680) (lf 15235416144) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359023))) (node (node (node (lf 1613957) (lf 3539303) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 1035940071326973996) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 9371972930014716657754) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 120956211920916) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 819750798618968110) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849705) (lf 8486511175887282241582) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609772716176) (lf 1022438071625023508) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 118757993938976) (lf 974947) (lf 974947))) (node (node (lf 12416393365) (lf 112159112200268) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 9371909859828724056118) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057755) (lf 16845684774) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089087) (lf 120959030493246) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 1144037459580928096) (lf 6509830169) (lf 6509830169)) (node (lf 1441184869865881632) (lf 9371909871923351961676) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076773038304280612) (lf 8117243009348296425484) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309881))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 1135024762163740716) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 9372081019704308629600) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 8117450180428713984022) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 100064618266676) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 963882476215304244) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1022405086678351898) (lf 48933972254741) (lf 48933972254741)) (node (lf 1126034062429536434) (lf 8117423166527531106340) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 981886983751221386) (lf 1144026464598868044) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860077) (lf 9371981917422762115126) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 1044959920468590648) (lf 139103322218701) (lf 139103322218701)) (lf 3293449)) (node (node (lf 1351717) (lf 1135039056553410672) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 9372081008709192351820) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798918) (lf 7231979437793722482700) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3490133) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 119852807651372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1135033558256894036) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 101164599672846) (lf 15638257865) (lf 15638257865))) (node (node (lf 5033271307) (lf 95666437472263) (lf 5033271307) (lf 5033271307)) (node (lf 34637770711055) (lf 1144052852273938476) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730767) (lf 15234859020) (lf 16040730767) (lf 16040730767)) (node (lf 17114718439) (lf 127553684439066) (lf 17114718439) (lf 17114718439))) (node (node (lf 83572884127876) (lf 139647037456436) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407855654) (lf 1080987063388209204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211594469526) (lf 1022435873407041568) (lf 118211594469526) (lf 118211594469526)) (node (lf 16443449529) (lf 108863462883376) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832607373) (lf 1026938371710943318) (lf 14832607373) (lf 14832607373)) (node (lf 69823216705591) (lf 8265123232001670463546) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288929) (lf 1022431477776384068) (lf 6510288929) (lf 6510288929)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 102260219002924) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 9371972927815693402198) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 6936768486617095995412) (lf 909355) (lf 909355))) (node (node (lf 13758472331) (lf 125353386082348) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 8043699246124900122670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206729) (lf 16845488142) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856721) (lf 103364830920736) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972893719) (lf 981886982274367546) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 8486421108292781178934) (lf 3825655861) (lf 3825655861)) (node (lf 104576584816600607743361050) (lf 15235055652) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072701) (lf 8117450201319434911804) (lf 2072701) (lf 2072701))) (node (node (lf 516129) (lf 1135026961791287386) (lf 516129) (lf 516129)) (node (lf 4228358177) (lf 1008918473160163404) (lf 4228358177) (lf 4228358177)) (node (lf 1013430876934635680) (lf 15235481688) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244337))) (node (node (node (lf 581639) (lf 3441003) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 117653516222508) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 9298239996915272777818) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 8117261029244364079126) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 95666437783598) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 9371972905825460846638) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107619411) (lf 1022401787874983958) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 6936768495413189017636) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 963882479503720524) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 8855419040162426601526) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555767885) (lf 1022425978875985968) (lf 53332555767885) (lf 53332555767885)) (node (lf 17114808510) (lf 108864805060676) (lf 17114808510) (lf 17114808510))) (node (node (lf 15100813457) (lf 1080989263820882020) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 8855419052257054507084) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 8117288045344570212364) (lf 128108474179749) (lf 128108474179749)) (lf 3473723))) (node (node (node (lf 1384583) (lf 3449251) (lf 1384583) (lf 1384583)) (node (lf 26941055131661) (lf 1035947767908483116) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 9372026979807314968678) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 8117504223624242528278) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 8926167092) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 119852807913524) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726246480931749908) (lf 1022420479841370138) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 8117540260117842952228) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378011) (lf 119855827861588) (lf 14832378011) (lf 14832378011)) (node (lf 68723570810925) (lf 918836584202731578) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520908) (lf 1022424880169648188) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3244301)) (node (node (lf 55528894341157) (lf 1144046255808168048) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 1080981565829988436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071984270166999238) (lf 114358605185036) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 139646432870444) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 1144052852273938516) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388457) (lf 107761669537806) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624254603) (lf 9060122668) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 8043600166933097791534) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074081079438) (lf 1022401787338113038) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718383) (lf 90170691190816) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546404981246148614) (lf 1035927978779656246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 1144039658134208564) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691760790363645214744) (lf 16845635616) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16376332472) (lf 120958090969136) (lf 16376332472) (lf 16376332472))) (node (node (lf 990895282853200012) (lf 1080981567373705302) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216672815) (lf 9371927876426256826426) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555735073) (lf 1022435875957178438) (lf 53332555735073) (lf 53332555735073)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 1026922976333217836) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 8412724223781565628506) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 101165002326036) (lf 1958125) (lf 1958125))) (node (node (lf 11745239183) (lf 138547391594540) (lf 11745239183) (lf 11745239183)) (node (lf 3288719405) (lf 1080959575597416494) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 1022408384810631188) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 8117450185926272122912) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825475609) (lf 1026922978548154426) (lf 3825475609) (lf 3825475609)) (node (lf 12416639129) (lf 1008906378532257846) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867820241098) (lf 1130506871703568422) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020088513050138345532) (lf 118759872987196) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228079631) (lf 1026943869269082208) (lf 4228079631) (lf 4228079631)) (node (lf 4094107697) (lf 1135019264605585484) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 16846127196) (lf 811043) (lf 811043)) (lf 3424565))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 131948912214060) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8855464099248444571744) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 87970996813846) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 1026916381478387758) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 100061195714612) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1022420479572934678) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 8560081973902582349860) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707979) (lf 1026932874152804428) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 8486511180285328752694) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12839366271999406669900) (lf 1044959919931719728) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3416479) (lf 120959433146436) (lf 3416479) (lf 3416479))) (node (node (lf 87650737709102135901454371) (lf 1080990363332509798) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8338874188302428700867) (lf 8486511192379956658252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 7010501415318493364236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375425))) (node (node (node (lf 1384581) (lf 3391869) (lf 1384581) (lf 1384581)) (node (lf 26941055082509) (lf 1026943867054456876) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1022399588180606988) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399366860) (lf 127553416003606) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10403111059) (lf 119855693643828) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 138546787287092) (lf 33538930286613) (lf 33538930286613)) (node (lf 7986683991) (lf 1022438072027676698) (lf 7986683991) (lf 7986683991)) (node (lf 2072821) (lf 8560118003799113007142) (lf 2072821) (lf 2072821))) (node (node (lf 12684845197) (lf 125351037140999) (lf 12684845197) (lf 12684845197)) (node (lf 4228341815) (lf 9371864826031473524794) (lf 4228341815) (lf 4228341815)) (node (lf 8523620439) (lf 1022435875286089788) (lf 8523620439) (lf 8523620439)) (lf 3162383)) (node (node (lf 88255274414894044026257412) (lf 819750793317302316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1026940568519524436) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 6936651389728249266190) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 963870381587218476) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352521) (lf 8855419057754612645974) (lf 5973352521) (lf 5973352521)) (node (lf 16175145129) (lf 118756785979406) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476885643) (lf 112159112134700) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 837765193840148526) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1022413881966198798) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 8117360113933724549152) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963853893275631750) (lf 1144014369366392839) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 100617327796375) (lf 8264979114614571089974) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 1022420480512458788) (lf 15101272279) (lf 15101272279)) (node (lf 1024123) (lf 103366441533496) (lf 1024123) (lf 1024123))) (node (node (lf 2214813711) (lf 1144031961552699399) (lf 2214813711) (lf 2214813711)) (node (lf 140200551866551) (lf 9371954898024021098554) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709890961569) (lf 16845946950) (lf 123709890961569) (lf 123709890961569)) (lf 3391789))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 963882476215304236) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 9371954915616207143002) (lf 6107521035) (lf 6107521035)) (node (lf 1941675) (lf 8117450179329202356244) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 139646432804871) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672361) (lf 8855401021365870575662) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556881) (lf 1130511268542185492) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367650955440) (lf 108862389141536) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805780631) (lf 1135009369739460666) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 8265105215404137693238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020317460381850) (lf 1022431475763118118) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1139548161054703804) (lf 107764890763326) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 188431) (lf 1080987064797626464) (lf 188431) (lf 188431)) (node (lf 11806195463340117327904) (lf 8412679180088710447180) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1859747) (lf 5903624713299868942348) (lf 1859747) (lf 1859747)) (lf 3408183))) (node (node (node (lf 335889) (lf 3482023) (lf 335889) (lf 335889)) (node (lf 3020251147) (lf 1008923970718318636) (lf 3020251147) (lf 3020251147)) (node (lf 51132458639373) (lf 9298194964217533874272) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 103364159832086) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 1144009971790233646) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 1026922976333217844) (lf 3557187603) (lf 3557187603)) (node (lf 51132995624981) (lf 1022438071759241238) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056371) (lf 7231970443788607258660) (lf 2056371) (lf 2056371))) (node (node (lf 14698111115) (lf 1135019265344110668) (lf 14698111115) (lf 14698111115)) (node (lf 4094124077) (lf 8855464076158700388406) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 1022420481854636088) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 120960238452816) (lf 3178761) (lf 3178761))) (node (node (lf 11476983971) (lf 1144040758115811430) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 9371972922318135263308) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 7231952416195958210572) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 1646737) (lf 3506557) (lf 1646737) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 1144037459110920236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 1022408384273760268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 96767358402586) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 125353386082356) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 1144031961552699444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 1022407286104293408) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 7674674293757002055728) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684894357) (lf 138547525812308) (lf 12684894357) (lf 12684894357)) (node (lf 4228309039) (lf 1135009369000935482) (lf 4228309039) (lf 4228309039)) (node (lf 745559) (lf 12617277500) (lf 745559) (lf 745559)) (lf 3277077)) (node (node (lf 1026913085091496068) (lf 981880382318559276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736550504451858438) (lf 1144034160575987796) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454227529) (lf 8117261024846317568014) (lf 62129454227529) (lf 62129454227529)) (lf 3490125))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 100059182432300) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503777987) (lf 1144037459110920276) (lf 15503777987) (lf 15503777987)) (node (lf 16175145191) (lf 90169483231246) (lf 16175145191) (lf 16175145191))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1144040757645852716) (lf 1433647) (lf 1433647)) (node (lf 14027415695) (lf 1022431474018287628) (lf 14027415695) (lf 14027415695)) (node (lf 17114734831) (lf 104463939911706) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182836929063844724740) (lf 139646432870405) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 1144034160575987764) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761685926038) (lf 1022424878290599968) (lf 118761685926038) (lf 118761685926038)) (node (lf 13798732086115580952630) (lf 104465416306736) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12684796045) (lf 981902375571374166) (lf 12684796045) (lf 12684796045)) (node (lf 1040447) (lf 8855401027962940342330) (lf 1040447) (lf 1040447)) (node (lf 6510321745) (lf 15235268670) (lf 6510321745) (lf 6510321745)) (lf 3326231))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447494) (lf 1135007169977434156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270279) (lf 9298167937122211463254) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 6493992585651732906004) (lf 892971) (lf 892971))) (node (node (lf 9887652990688889487364) (lf 123154228576300) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 9371783754641110941742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206733) (lf 1022435872199081998) (lf 15101206733) (lf 15101206733)) (node (lf 13577312604388730732592) (lf 7231970441589584003104) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1677910037) (lf 102263641767994) (lf 1677910037) (lf 1677910037)) (node (lf 855785096552431766) (lf 8043699250522946633782) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1008925627905540248) (lf 1022435873675477028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089211) (lf 7674701321951836094524) (lf 2089211) (lf 2089211))) (node (node (lf 270359) (lf 1026940570868416602) (lf 270359) (lf 270359)) (node (lf 139650796044470) (lf 9372080998813587701818) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709823844512) (lf 16846028880) (lf 123709823844512) (lf 123709823844512)) (lf 3408175))) (node (node (node (lf 122887) (lf 3309929) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 1080976068271767596) (lf 15637749927) (lf 15637749927)) (node (lf 1663171) (lf 8855473103149164445786) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 127553281785876) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 819750798753185838) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849681) (lf 8855446057362144362542) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728595) (lf 1044959918052671508) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 120957017227296) (lf 974931) (lf 974931))) (node (node (lf 14563877013) (lf 112155823800327) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648923) (lf 8265123229802647207990) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 1022420481317765168) (lf 51133398294605) (lf 51133398294605)) (node (lf 14093884496544902529086) (lf 127556100358206) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 794657) (lf 1144037459715145824) (lf 794657) (lf 794657)) (node (lf 1597507) (lf 8265123241897275113548) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 82472767504396) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359035))) (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 1144031961552699436) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 9371981942711529554020) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 8560172038198548529174) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 102263507337268) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 981896874993221684) (lf 12550824099) (lf 12550824099)) (node (lf 51132995510293) (lf 1022407285701640218) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 104464611000356) (lf 2007157) (lf 2007157))) (node (node (lf 10805797013) (lf 117656670355540) (lf 10805797013) (lf 10805797013)) (node (lf 4094074925) (lf 9298239977124063477814) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 15235219512) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 55528894275619) (lf 1144046255204073477) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 981902372551442516) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 8117423153333391573004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 123151745187884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 1144040757645852756) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 7010609502809062080526) (lf 15638257833) (lf 15638257833))) (node (node (lf 9597722763) (lf 8926167047) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 1144009971319865390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624729743) (lf 16845471756) (lf 13624729743) (lf 13624729743)) (node (lf 1958119) (lf 6936714450018637217824) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 918834388467810358) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1135030259721961524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1022438072430329888) (lf 1777753) (lf 1777753)) (node (lf 15638143161) (lf 114361021104176) (lf 15638143161) (lf 15638143161))) (node (node (lf 846764701211852940) (lf 1026938371845161046) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228341807) (lf 8412697184591615311930) (lf 4228341807) (lf 4228341807)) (node (lf 6510223393) (lf 1044959921273897028) (lf 6510223393) (lf 6510223393)) (lf 3260709))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 963872580610506796) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 9298239994716249522262) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 7674638249566820237332) (lf 811051) (lf 811051))) (node (node (lf 13758505101) (lf 126452763508780) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 9371864819434403758126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 1022399588717477908) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856689) (lf 104464342564896) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214797333) (lf 981886982408585274) (lf 2214797333) (lf 2214797333)) (node (lf 3825639449) (lf 8855355989767643299894) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439131) (lf 16845668388) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050675347548) (lf 107764756545596) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1812127759) (lf 1135026961925505114) (lf 1812127759) (lf 1812127759)) (node (lf 4228325425) (lf 1026932871938080844) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 16846094424) (lf 827491) (lf 827491)) (lf 3309873))) (node (node (node (lf 1171591) (lf 3457387) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 119852807913516) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 9372026973210245202010) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 84672461881366) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 963865986695086126) (lf 5436219409) (lf 5436219409)) (node (lf 131953275027600) (lf 9298239972726016966702) (lf 131953275027600) (lf 131953275027600)) (node (lf 14698602707) (lf 1022405086409916438) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 7231916400593078714404) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 981896877879017548) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 9298140897932261146678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057749) (lf 1022431476434206768) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204511707326) (lf 8117504248913009967172) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 123156108083344) (lf 1135032459349426276) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 9298140910026889052236) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 87970325725196) (lf 130307497435301) (lf 130307497435301)) (lf 3506491))) (node (node (node (lf 1646727) (lf 3187075) (lf 1646727) (lf 1646727)) (node (lf 24741897609229) (lf 1080983764853276716) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960662733) (lf 9372081023002843512934) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484325) (lf 114359276273686) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 5637570567) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 123151745450036) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 1022421579353014298) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 120957285662756) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094669) (lf 123154228576340) (lf 10403094669) (lf 10403094669)) (node (lf 16980091067) (lf 7896125300132025040954) (lf 16980091067) (lf 16980091067)) (node (lf 6510305367) (lf 1022425979681292348) (lf 6510305367) (lf 6510305367)) (lf 3260685)) (node (node (lf 88253503491431971867082756) (lf 1144052852743716988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 1135024762163740756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071984270166999206) (lf 120955675049996) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 837769590141796396) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 8265123247394833252438) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 8117459183229922230286) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403045515) (lf 100064484048940) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 8264961095818015064110) (lf 97318524510351) (lf 97318524510351)) (node (lf 130855844003982) (lf 1022405085873045518) (lf 130855844003982) (lf 130855844003982)) (node (lf 1958063) (lf 6936768493214165762080) (lf 1958063) (lf 1958063))) (node (node (lf 118209782161559) (lf 1080963975053443126) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 1144040757645852724) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438467608) (lf 1022408385884373028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 134155989614776) (lf 127555160834096) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 990895282450497676) (lf 1135024762768031830) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8523341879) (lf 8486511182484352008250) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 1022438074980466758) (lf 53332287299617) (lf 53332287299617)) (lf 3260711))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 1135009369000722476) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 8486511200076538052698) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 7010609506107596963860) (lf 1941731) (lf 1941731))) (node (node (lf 11745222795) (lf 138547525812268) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688749) (lf 1144009971320127534) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556937) (lf 1022413882368851988) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587504) (lf 8560172043696106668064) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972959257) (lf 1035930177937129530) (lf 5972959257) (lf 5972959257)) (node (lf 101717040758936) (lf 1080963973643927606) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126020867820241050) (lf 1022421580158320678) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852565098911132447113276) (lf 120958896275516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221199) (lf 1026943869403299936) (lf 221199) (lf 221199)) (node (lf 4094107681) (lf 1144026463994544204) (lf 4094107681) (lf 4094107681)) (node (lf 1876195) (lf 15571116136) (lf 1876195) (lf 1876195)) (lf 3473717))) (node (node (node (lf 204807) (lf 3408241) (lf 204807) (lf 204807)) (node (lf 3154485291) (lf 138546787287084) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140421) (lf 9298185957018279116896) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389533805) (lf 7010501420816051503126) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 1035923580733145134) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 1080963973643681844) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 96768029491236) (lf 2007219) (lf 2007219))) (node (node (lf 12550627475) (lf 1035940073407561804) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 8855446061760190873654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492374438441861204) (lf 11811971120) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3514795) (lf 127556503011396) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1080990363466727526) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 90169349013516) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408193))) (node (node (node (lf 1646725) (lf 3416479) (lf 1646725) (lf 1646725)) (node (lf 33538393350157) (lf 1035951066443415596) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 1022401787203895308) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 6936696432321592819738) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 123154228576308) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 139646433132596) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401623) (lf 1044959918455324698) (lf 5973401623) (lf 5973401623)) (node (lf 2007269) (lf 101166210285606) (lf 2007269) (lf 2007269))) (node (node (lf 14832328845) (lf 126452763508820) (lf 14832328845) (lf 14832328845)) (node (lf 4228341807) (lf 981886979388637242) (lf 4228341807) (lf 4228341807)) (node (lf 794711) (lf 1022438074309378108) (lf 794711) (lf 794711)) (lf 3178773)) (node (node (lf 88255274414894044227608580) (lf 918829986595848236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027664485213765386246) (lf 1035947767908483156) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 8117243010447808053262) (lf 1908841) (lf 1908841)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 981884780365135916) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 9298140915524447191126) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 120955809267726) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624369291) (lf 8926167084) (lf 13624369291) (lf 13624369291)) (node (lf 131404458762415) (lf 7896044228741662457902) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192781) (lf 1022420479036063758) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 96767761055776) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7896026202252887867526) (lf 1144014369970962486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 8412553067204515938358) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 1022424878559035428) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 104465953177656) (lf 1040507) (lf 1040507))) (node (node (lf 4228128795) (lf 1144031962157006934) (lf 4228128795) (lf 4228128795)) (node (lf 140200551866543) (lf 9298185936127558189114) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890896033) (lf 1022435876628267088) (lf 123709890896033) (lf 123709890896033)) (lf 3440941))) (node (node (node (lf 1155205) (lf 3408231) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 981896874993221676) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 8486529214475047567450) (lf 1679563) (lf 1679563)) (node (lf 1958115) (lf 107762072190996) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 139647037456428) (lf 2214731791) (lf 2214731791)) (node (lf 3288702993) (lf 8265123225404600696878) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579089) (lf 1022425976996937748) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085497268139327664) (lf 7969930276531855818784) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12416393367) (lf 1144016568860000314) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 8412679167994082541622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 1022435873809694758) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 108864402407486) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 516119) (lf 1080987064931844192) (lf 516119) (lf 516119)) (node (lf 1441185969646010416) (lf 8486466156383682871372) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 598033) (lf 3539313) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 1026938369496236076) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 9371981940512506298464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 8117423158830949711894) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 1144009971319816199) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1135009369000722484) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1044959918186889238) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 8117414159328276348964) (lf 1859795) (lf 1859795))) (node (node (lf 14698373275) (lf 1144026463994478597) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 9298185933928534933558) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766861) (lf 1022421581366280248) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211529) (lf 120960775323736) (lf 3211529) (lf 3211529))) (node (node (lf 12013854883) (lf 1144040757645852679) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 9371981929517390020684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 7010609501709550452748) (lf 61029942616135) (lf 61029942616135)) (lf 3547567))) (node (node (node (lf 1384601) (lf 3539325) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1035953265466703916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 1022413881831981068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 7010609509406131847194) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 126452763508788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 1008926169741606964) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 1022408385615937568) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 101166881374256) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832378005) (lf 139646903238740) (lf 14832378005) (lf 14832378005)) (node (lf 516151) (lf 1144016568389894202) (lf 516151) (lf 516151)) (node (lf 1040475) (lf 15235252284) (lf 1040475) (lf 1040475)) (lf 3293461)) (node (node (lf 125355399856260) (lf 1008901980485435436) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430052551) (lf 1026943867054456916) (lf 14430052551) (lf 14430052551)) (node (lf 62129454227497) (lf 84671925010446) (lf 62129454227497) (lf 62129454227497)) (lf 3211601))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 102258474123308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503909063) (lf 1135032458745249876) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 91268994875406) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 1135039055815114796) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040730823) (lf 1022438071088152588) (lf 16040730823) (lf 16040730823)) (node (lf 1974511) (lf 114359544709146) (lf 1974511) (lf 1974511))) (node (node (lf 10182981044251920580612) (lf 139646903238708) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65425170161703) (lf 1026943867054456884) (lf 65425170161703) (lf 65425170161703)) (node (lf 972895731106496662) (lf 1022425977802244128) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443580633) (lf 7674728336952530599984) (lf 16443580633) (lf 16443580633))) (node (node (lf 14832279693) (lf 1008923973201428566) (lf 14832279693) (lf 14832279693)) (node (lf 34638576148527) (lf 9298122885732774887482) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321697) (lf 16845881406) (lf 6510321697) (lf 6510321697)) (lf 3359011))) (node (node (node (lf 1335435) (lf 3342685) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1144014369366392876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 9371954913417183887446) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 6789140490831622602772) (lf 909411) (lf 909411))) (node (node (lf 9887797105876965343236) (lf 123154362794028) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 918829987132964910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 1022438071222370318) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 7674692299359418548256) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214797335) (lf 963872583764852794) (lf 2214797335) (lf 2214797335)) (node (lf 855784546461073558) (lf 8265060179407863906358) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 1022438072698765348) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 8117423179721670639676) (lf 2056411) (lf 2056411))) (node (node (lf 4228128783) (lf 1035947769988956250) (lf 4228128783) (lf 4228128783)) (node (lf 139650796044462) (lf 963882476215369804) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709823778976) (lf 1022438076188426328) (lf 123709823778976) (lf 123709823778976)) (lf 3457327))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 1135019264605519916) (lf 11879653541) (lf 11879653541)) (node (lf 1794251) (lf 9298194960918998990938) (lf 1794251) (lf 1794251)) (node (lf 1859755) (lf 5903651740395191353366) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 837765197128482862) (lf 5435957261) (lf 5435957261)) (node (lf 97318457376912) (lf 9298167915131978907694) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839167571) (lf 15234924564) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 127554087092256) (lf 974899) (lf 974899))) (node (node (lf 12416458905) (lf 112159246417996) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 8412697182392592056374) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 1022421580829409328) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114808558) (lf 8117459212916736180292) (lf 17114808558) (lf 17114808558))) (node (node (lf 6509830169) (lf 1035953267547095140) (lf 6509830169) (lf 6509830169)) (node (lf 4765294659) (lf 8412697194487219961932) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 7231844329804901122060) (lf 130307766132933) (lf 130307766132933)) (lf 3391803))) (node (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 1008926169741606956) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 9372026978707803340900) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177957) (lf 8117459187627968741398) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 112159112134708) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1008918473160097844) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 1022408385213284378) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 8117450188125295378468) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797005) (lf 117656804573268) (lf 10805797005) (lf 10805797005)) (node (lf 8389107765) (lf 9372026953419035902006) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 16845832248) (lf 16980386013) (lf 16980386013)) (lf 3178765)) (node (node (lf 55528357437477) (lf 1144046255673950320) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840344261) (lf 1008923970718318676) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 8117450174931155845132) (lf 128108608413863) (lf 128108608413863)) (lf 3260741)))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 125351036878892) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436416071) (lf 1135039055815114836) (lf 5436416071) (lf 5436416071)) (node (lf 16175145189) (lf 103363622961166) (lf 16175145189) (lf 16175145189))) (node (node (lf 10403029131) (lf 95666437472300) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 6863008546213539004462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855844004038) (lf 1022398488803180558) (lf 130855844004038) (lf 130855844004038)) (node (lf 16040911023) (lf 7010501426313609642016) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691175955) (lf 100064484294710) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091763) (lf 1144037459110920244) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348821) (lf 1044959918857977888) (lf 53332287348821) (lf 53332287348821)) (node (lf 16376463576) (lf 8117540266714912718896) (lf 16376463576) (lf 16376463576))) (node (node (lf 990879889287708812) (lf 1035945570965700694) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216705583) (lf 8486484160886587736122) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 15235317828) (lf 53332555800657) (lf 53332555800657)) (lf 3309861))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 981886979388424236) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 9372026971011221946454) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 8117360107336654782484) (lf 614443) (lf 614443))) (node (node (lf 918813498284261508) (lf 126452897726508) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 981880382318870574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 1022405086275698708) (lf 16175079633) (lf 16175079633)) (node (lf 132507057660081) (lf 7305793446681575456800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410069) (lf 1008908580038639674) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 9371864823832450269238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733373595) (lf 1022418281623388198) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020088513050675347516) (lf 108864268189756) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228079639) (lf 1144034161046044762) (lf 4228079639) (lf 4228079639)) (node (lf 4228325409) (lf 1035940071327039564) (lf 4228325409) (lf 4228325409)) (node (lf 843875) (lf 1044959922884509788) (lf 843875) (lf 843875)) (lf 3375413))) (node (node (node (lf 1237127) (lf 3539307) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 123151745450028) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 6936696430122569564182) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 963865986829303854) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026295952) (lf 9372026949020989390894) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 1022407285433204758) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 7674638258362913259556) (lf 2056437) (lf 2056437))) (node (node (lf 6107389979) (lf 1008918475643289676) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 9371927874227233570870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057741) (lf 1022435874480783408) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162371) (lf 114362363281476) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1144039658604183652) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9371927886321861476428) (lf 14161584323) (lf 14161584323)) (node (lf 134705543946405) (lf 6493992581253686394892) (lf 134705543946405) (lf 134705543946405)) (lf 3522875))) (node (node (node (lf 1187973) (lf 3219847) (lf 1187973) (lf 1187973)) (node (lf 33538124898317) (lf 1135026961187029036) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301325) (lf 9372081028500401651824) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 118757322850326) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 9060384820) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 125351037141044) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401683) (lf 1022425977399590938) (lf 5973401683) (lf 5973401683)) (node (lf 7852564533) (lf 96768163708966) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684845205) (lf 123154362794068) (lf 12684845205) (lf 12684845205)) (node (lf 16912982202) (lf 8043699252721969889338) (lf 16912982202) (lf 16912982202)) (node (lf 8523620443) (lf 1130512370738184252) (lf 8523620443) (lf 8523620443)) (lf 3293453)) (node (node (lf 88255274378863047984037892) (lf 1144052852273938439) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 1144031961552699476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 81373390077966) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 918834384642424876) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286981) (lf 8412697199984778100822) (lf 5973286981) (lf 5973286981)) (node (lf 15638241449) (lf 108861181181966) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 102263507337260) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 8855256906177794457646) (lf 105015240155303) (lf 105015240155303)) (node (lf 130855843971214) (lf 1022407284896333838) (lf 130855843971214) (lf 130855843971214)) (node (lf 1974385) (lf 7674638256163890004000) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 1135007170581987382) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 1144046255204073524) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210304249880) (lf 1022413883442593828) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 15571026104) (lf 7674692312553558081592) (lf 15571026104) (lf 15571026104))) (node (node (lf 990895282853150860) (lf 1135024762902249558) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8523341871) (lf 8855446063959214129210) (lf 8523341871) (lf 8523341871)) (node (lf 12986944727638820388896) (lf 1044959921408114758) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309863))) (node (node (node (lf 172037) (lf 3506533) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 1144016568389681196) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 103364025614356) (lf 2056429) (lf 2056429))) (node (node (lf 783705509597364358) (lf 139646432804869) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583703087) (lf 8043744282121173909550) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579145) (lf 1022418280415428628) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 107762877497376) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5973155865) (lf 1080966174210916410) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 1144014369366638646) (lf 1531963) (lf 1531963)) (node (lf 1126020867820175514) (lf 1022424878693253158) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14020088509751603462204) (lf 127555966140476) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 516123) (lf 1035951068523839584) (lf 516123) (lf 516123)) (node (lf 4094042145) (lf 8043744298613848326220) (lf 4094042145) (lf 4094042145)) (node (lf 1892579) (lf 16846225512) (lf 1892579) (lf 1892579)) (lf 3522869))) (node (node (node (lf 598023) (lf 3441009) (lf 598023) (lf 598023)) (node (lf 3020251171) (lf 139646433132588) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 96767089967126) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 1080959577006932014) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 1144014369366392884) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 1022431474689376278) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 7231952429390097743908) (lf 2056419) (lf 2056419))) (node (node (lf 14698111123) (lf 1080976069681348684) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 9298167919530025418806) (lf 1548349) (lf 1548349)) (node (lf 123709890977997) (lf 15235153968) (lf 123709890977997) (lf 123709890977997)) (node (lf 3547567) (lf 120959567364166) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1135033558861054054) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 9298167931624653324364) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003056068993060733092) (lf 7674638245168773726220) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440961))) (node (node (node (lf 1253521) (lf 3441021) (lf 1253521) (lf 1253521)) (node (lf 33538124849165) (lf 1080987063388209196) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 1022405085738827788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 8117288053041151606810) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 125353251864628) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 981902372551442484) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 15234973722) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 103365233573926) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832607387) (lf 131950321729620) (lf 14832607387) (lf 14832607387)) (node (lf 516155) (lf 1008908577555513402) (lf 516155) (lf 516155)) (node (lf 1040481) (lf 1044959920737026108) (lf 1040481) (lf 1040481)) (lf 3195157)) (node (node (lf 92370051022980) (lf 95663149137964) (lf 92370051022980) (lf 92370051022980)) (node (lf 12027736542807803314182) (lf 1080983764853276756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243941) (lf 82472901722126) (lf 62129454243941) (lf 62129454243941)) (lf 3440973)))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1008906378532012076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159881) (lf 9371927891819419615318) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 127552879132686) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 5637505031) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 8043618181331607306286) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396644407632368042000) (lf 1022421578547707918) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510992432) (lf 7674674284960909033504) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963870386017198214) (lf 918836587491065914) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 855785096552530086) (lf 9371783759039157452854) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564384921) (lf 1130511269615927332) (lf 14564384921) (lf 14564384921)) (node (lf 1007707) (lf 8117450199120411656248) (lf 1007707) (lf 1007707))) (node (node (lf 270363) (lf 1008926172224684122) (lf 270363) (lf 270363)) (node (lf 140200551833775) (lf 9371972912422530613306) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 1022438075651555408) (lf 123709622460577) (lf 123709622460577)) (lf 3457325))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 1008918473160097836) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 8855464095949909688410) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 114359142055956) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 95666437521454) (lf 3288473615) (lf 3288473615)) (node (lf 7583703085) (lf 8855419035764380090414) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353737) (lf 1022431474555158548) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 8117504229121800667168) (lf 974965) (lf 974965))) (node (node (lf 14563877015) (lf 1144016568994218042) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 8486466144289054965814) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555817045) (lf 1044959919260631078) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548160517701820) (lf 8117504245614475083838) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 516111) (lf 1135030260326170720) (lf 516111) (lf 516111)) (node (lf 1441185969646010400) (lf 8855401037858544992332) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731139018789) (lf 7231799293808627335180) (lf 57731139018789) (lf 57731139018789)) (lf 3473719))) (node (node (node (lf 598041) (lf 3359091) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 1035945568885194796) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 9298240000213807661152) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 104463671476246) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 1144009971924451374) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 1144016568389681204) (lf 12550856883) (lf 12550856883)) (node (lf 51133264076869) (lf 15234940950) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 103365099356196) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 1144026464464650316) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064504365) (lf 9371972910223507357750) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 1022431476971077688) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 127558113624156) (lf 3227913) (lf 3227913))) (node (node (lf 12013887651) (lf 1144040758250029158) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 9298239989218691383372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427989127207) (lf 7231970430594467725324) (lf 65427989127207) (lf 65427989127207)) (lf 3359043))) (node (node (node (lf 1646745) (lf 3359103) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 1080989262411497516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 1022420478901846028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 103364428267546) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 131950321729588) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1026940568519524404) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1022413883174158368) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 7231970450385677025328) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894349) (lf 139646433132551) (lf 12684894349) (lf 12684894349)) (node (lf 8523341879) (lf 8043744288718243676218) (lf 8523341879) (lf 8523341879)) (node (lf 1040471) (lf 16845865020) (lf 1040471) (lf 1040471)) (lf 3326229)) (node (node (lf 125355601207428) (lf 1026916379263352876) (lf 125355601207428) (lf 125355601207428)) (node (lf 15503794375) (lf 1035951066443415636) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960214593576) (lf 6936696425724523053070) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3244369))))) (node (node (node (node (node (lf 286731) (lf 3473749) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 112155286732844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1144039658134208596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 96766553096206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 1144046255204073516) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027382927) (lf 1044959917515800588) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 120956614574106) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981059645284720644) (lf 139646432870407) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93694038668630720082395158) (lf 1035951066443415604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118761685827734) (lf 1022431475360464928) (lf 118761685827734) (lf 118761685827734)) (node (lf 16443580601) (lf 107763951239216) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832607381) (lf 1008923973335646294) (lf 14832607381) (lf 14832607381)) (node (lf 4228341815) (lf 9371909862027747311674) (lf 4228341815) (lf 4228341815)) (node (lf 6510288977) (lf 1022425980218163268) (lf 6510288977) (lf 6510288977)) (lf 3424547))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 918836583665713196) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 8486529212276024311894) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 8117306064141126238228) (lf 909387) (lf 909387))) (node (node (lf 9887797121270329483268) (lf 125353251864620) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781442908838841073806) (lf 7896125293534955274286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 15234875406) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 7969840204539308245024) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410071) (lf 963872583899070522) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 8412634131997808754742) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 1044959919126413348) (lf 6241869851) (lf 6241869851)) (node (lf 2056379) (lf 104466221613116) (lf 2056379) (lf 2056379))) (node (node (lf 270351) (lf 1080983766262743130) (lf 270351) (lf 270351)) (node (lf 139650796011694) (lf 981896874993287244) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709555343520) (lf 1044959922616074328) (lf 123709555343520) (lf 123709555343520)) (lf 3522863))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 1144026463994478636) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 9371981937213971415130) (lf 1663115) (lf 1663115)) (node (lf 2056395) (lf 6936669408524805292054) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 918829990421299246) (lf 3288604689) (lf 3288604689)) (node (lf 131953275027624) (lf 9371954891426951331886) (lf 131953275027624) (lf 131953275027624)) (node (lf 6107603027) (lf 16845537300) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 6789149506826970382372) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 963882479369502796) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 8486484158687564480566) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718605901) (lf 1022424879364341808) (lf 68725718605901) (lf 68725718605901)) (node (lf 140204511707326) (lf 8560181070686570725444) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 15100813465) (lf 1035953267681312868) (lf 15100813465) (lf 15100813465)) (node (lf 97322144410151951708749891) (lf 8486484170782192386124) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 134705812644005) (lf 7674566187574735667212) (lf 134705812644005) (lf 134705812644005)) (lf 3440955))) (node (node (node (lf 1253511) (lf 3309943) (lf 1253511) (lf 1253511)) (node (lf 837765199679471754) (lf 1026940568519524396) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323589) (lf 9372081021903331885156) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980517101) (lf 108861718052886) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 112159246352436) (lf 1812127763) (lf 1812127763)) (node (lf 837769598262853778) (lf 1144026463994478644) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632852) (lf 1022413882771505178) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 107763145932836) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684894363) (lf 119855693643860) (lf 12684894363) (lf 12684894363)) (node (lf 8389107757) (lf 9372080996614564446262) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1022421581634715708) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 55528894308389) (lf 1144046255204073479) (lf 55528894308389) (lf 55528894308389)) (node (lf 918844288368394372) (lf 1026938369496236116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 107761535320076) (lf 131407143297191) (lf 131407143297191)) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3211609) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 138546787024940) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973286983) (lf 1144046255204073556) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 104463134605326) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 8925904940) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 7896026214343152943150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114362766901390) (lf 1022399588314824718) (lf 114362766901390) (lf 114362766901390)) (node (lf 2089199) (lf 7231862355198526914592) (lf 2089199) (lf 2089199))) (node (node (lf 5838921751) (lf 1026920779524898870) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 1135032458745249844) (lf 101717107957911) (lf 101717107957911)) (node (lf 103971162662587912732344344) (lf 15235022880) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16376463544) (lf 118759067680816) (lf 16376463544) (lf 16376463544))) (node (node (lf 990895282853200020) (lf 1080981567239487574) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8523341883) (lf 8855419042361449857082) (lf 8523341883) (lf 8523341883)) (node (lf 53332555800609) (lf 16845930564) (lf 53332555800609) (lf 53332555800609)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1008908577555300396) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 9372081014206750490710) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 96766955749396) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961448974183116652550) (lf 131950321729580) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 1008901980485746734) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 1022407285298987028) (lf 15101206673) (lf 15101206673)) (node (lf 132506789224625) (lf 7674728328156437577760) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893717) (lf 1008908580172857402) (lf 5972893717) (lf 5972893717)) (node (lf 12416639145) (lf 981884780365381686) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 1022420480646676518) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020088513050675216444) (lf 114361826410556) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 221207) (lf 1144034161180262490) (lf 221207) (lf 221207)) (node (lf 4228259873) (lf 1080976068271833164) (lf 4228259873) (lf 4228259873)) (node (lf 811075) (lf 15235514460) (lf 811075) (lf 811075)) (lf 3391797))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 125351037141036) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 8486529217773582450784) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 8117288050842128351254) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 981880385204600878) (lf 10805715087) (lf 10805715087)) (node (lf 131953274978448) (lf 9372080992216517935150) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134419) (lf 1022413882503069718) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 8117360116132747804708) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 1008918475777507404) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 8412724203990356328502) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 1022438073504071728) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227907) (lf 118760409858116) (lf 3227907) (lf 3227907))) (node (node (lf 2885984291) (lf 1144039658738401380) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 8412724216084984234060) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 6936714439023520940044) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3350935))) (node (node (node (lf 1253509) (lf 3375485) (lf 1253509) (lf 1253509)) (node (lf 33538393350181) (lf 1144034160575987756) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 1022395190134030348) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 120956346138646) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 117656670355508) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 131948912214068) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401671) (lf 1022431474957811738) (lf 5973401671) (lf 5973401671)) (node (lf 7852433461) (lf 7231952430489609371686) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832328853) (lf 125353251864660) (lf 14832328853) (lf 14832328853)) (node (lf 1564735) (lf 8265060181606887161914) (lf 1564735) (lf 1564735)) (node (lf 794715) (lf 1022431477239513148) (lf 794715) (lf 794715)) (lf 3326221)) (node (node (lf 88255274414891845003001860) (lf 1144052852877934716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878649892996) (lf 1008926169741606996) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1044962122311188646) (lf 5903633721598635327502) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 100061195714604) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 8486484176279750525014) (lf 7047028805) (lf 7047028805)) (node (lf 16175145161) (lf 114358739402766) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 102263641554988) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 9371765740242601426990) (lf 97318524477583) (lf 97318524477583)) (node (lf 130855441318030) (lf 1022408384407977998) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856913489) (lf 7969786161343779700768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 819738705199775878) (lf 1144014369836744758) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841239) (lf 1144052852273938484) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509769) (lf 1022418281489170468) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056315) (lf 8560136028093227171896) (lf 2056315) (lf 2056315))) (node (node (lf 2214813719) (lf 1144031962022789206) (lf 2214813719) (lf 2214813719)) (node (lf 105015911309487) (lf 9298167921729048674362) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890961617) (lf 15235334214) (lf 123709890961617) (lf 123709890961617)) (lf 3375405))) (node (node (node (lf 303109) (lf 3539301) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 112155823800364) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 9298167939321234718810) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 104463537258516) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 139646903238700) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 8265105211006091182126) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353741) (lf 1022420479438716948) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919390896) (lf 8560181050895361425440) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268893333) (lf 1135009369605242938) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 8043744286519220420662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224362949183415074970) (lf 1022425978204897318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054703836) (lf 8117450202418946539582) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228046863) (lf 1035951068658057312) (lf 4228046863) (lf 4228046863)) (node (lf 3825606689) (lf 8265105227498765598796) (lf 3825606689) (lf 3825606689)) (node (lf 1859779) (lf 78074720927756) (lf 1859779) (lf 1859779)) (lf 3359031))) (node (node (node (lf 204817) (lf 3457393) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 981902372551442476) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140365) (lf 8855473106447699329120) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194605) (lf 7010609507207108591638) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 1135002772535476270) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 102260219002932) (lf 3557187619) (lf 3557187619)) (node (lf 51132995625029) (lf 1022435872735952918) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056403) (lf 101166076067876) (lf 2056403) (lf 2056403))) (node (node (lf 12550627467) (lf 1135019265209892940) (lf 12550627467) (lf 12550627467)) (node (lf 4094124085) (lf 9371954895824997842998) (lf 4094124085) (lf 4094124085)) (node (lf 139103322218715) (lf 16845766704) (lf 139103322218715) (lf 139103322218715)) (node (lf 3383707) (lf 118761215164496) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 1135033558995271782) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 9371954907919625748556) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 96766418878476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473729))) (node (node (node (lf 1384593) (lf 3473789) (lf 1384593) (lf 1384593)) (node (lf 59926403915789) (lf 1135030259721961516) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 1022407284762116108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 87971265249306) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 125351036878855) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 1008923970718318644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839052823) (lf 16845586458) (lf 5839052823) (lf 5839052823)) (node (lf 8523800679) (lf 107763280150566) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805747853) (lf 138547391594580) (lf 10805747853) (lf 10805747853)) (node (lf 8523341883) (lf 1080966172667183162) (lf 8523341883) (lf 8523341883)) (node (lf 8523571287) (lf 1130531062436134972) (lf 8523571287) (lf 8523571287)) (lf 3227925)) (node (node (lf 1026913085091496068) (lf 963865983540641836) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217821732469624815622) (lf 1135026961187029076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 5903651735997144842254) (lf 57731273498697) (lf 57731273498697)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1026920777309929516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 8486511197877514797142) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 7010456383720266088468) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 117656670355500) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 8264979110216524578862) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716473473078722576) (lf 1022425976594284558) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 111225344864161882050265136) (lf 101165807632416) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 963870385950048390) (lf 918836587625283642) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855785096552530070) (lf 918834385179476022) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101272265) (lf 1022425978070679588) (lf 15101272265) (lf 15101272265)) (node (lf 1007675) (lf 120958627840056) (lf 1007675) (lf 1007675))) (node (node (lf 2214780943) (lf 1008926172358901850) (lf 2214780943) (lf 2214780943)) (node (lf 105015844192430) (lf 9371981919621785370682) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709823844560) (lf 1044959922079203408) (lf 123709823844560) (lf 123709823844560)) (lf 3522861))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 1026932871938015276) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 9298185953719744233562) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 118757188632596) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 95666571739182) (lf 5435957263) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 9371927869829187059758) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353681) (lf 1022435872601735188) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 114359947362336) (lf 958515) (lf 958515))) (node (node (lf 10805780629) (lf 112155823800325) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 8855401025763917086774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817037) (lf 15235072038) (lf 53332555817037) (lf 53332555817037)) (node (lf 9335178535360133824700) (lf 114361960628286) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 1135030260460388448) (lf 1318945) (lf 1318945)) (node (lf 1441185969645944864) (lf 9298122895628379537484) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076773038304280644) (lf 7674521151578461880332) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522871))) (node (node (node (lf 598057) (lf 3391859) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 1080981565829988396) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 9372026976508780085344) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 7674728322658879438870) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 100064484048948) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 112155823800372) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076821) (lf 16845553686) (lf 51133264076821) (lf 51133264076821)) (node (lf 1728691) (lf 7231979450987862016036) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868939) (lf 1144026463994478599) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860085) (lf 8855473083357955145782) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 1022438074040942648) (lf 16980353243) (lf 16980353243)) (lf 3260681)) (node (node (lf 8338730055520019054755) (lf 1135039056419192944) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 9372026965513663807564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 103363488743436) (lf 57731273252903) (lf 57731273252903)) (lf 3490115))) (node (node (node (lf 1646761) (lf 3383707) (lf 1646761) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 1135032458745249836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 1130511268005314572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 7231979445490303877146) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801122323) (lf 138547391594548) (lf 46732801122323) (lf 46732801122323)) (node (lf 65425170178103) (lf 1080983764853276724) (lf 65425170178103) (lf 65425170178103)) (node (lf 118211661586583) (lf 1022420480244023328) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 7674692308155511570480) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832377997) (lf 139647037456468) (lf 14832377997) (lf 14832377997)) (node (lf 516143) (lf 8265105217603160948794) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1022431477373730878) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 1368103) (lf 1135002771930857516) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1080987063388209236) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 8117288046444081840142) (lf 132506789404901) (lf 132506789404901)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p30129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3446187110d5e180c30c85bb1aae36ac32480811d6e04840a2813b0662331c6888cdf006a038c0638045119a411c11081f7005a34ac1f582311b1e1054270875f8ebe0182466c7230e4e0e841d78d848c9336ac6ab86d70c9218f4026804b009e014466f8ca91a820a9c6cc8505050e13d4466506da0da0414838c80f0eeb21b43ba5067a0ae2e6c49988c301b2037425f84bb20cd41be2a38bd6a0db105428a50678b7636ac6889067191541ae03080a320d335b43ad50678e4a0fbc2b48d8f1b62137422c858f1751230e357870b118603746b290671aad418e2a0906291871c2c35786191aca355c4618081028e419e1db8d10a0cb2fbc2a78bc2a0c7151c2a28ba8918718f40258649009e0a9c02686d9064235946ab8cdf19523504180828711854186830906317aa150c60050638a7a14fc5d85061986e2f2c2a48bf6a0bf101c24b505d897e020282dc6f70dfe2d9a82cc30b11061eee43487baa0a31bb4430c86910c21b2a3d7c8730f5d1dc64358770a08f1c8c324863d0e4e0e8c1524d778ff635b643687669a63051c61fc0db010124ce5cd90570daa18f436686b30d621c3c828824b01be24cc69880811f5e01442f58c3f13ad24ce4998d31807e01046da8d2b0b7a363a499c0df0d9a1c3c12582af20a202047d7863d0daa17ac02886e50cb21b3438783270e461c5c3938c3f126627741ad8377077620a43964c3f9b6a35042ef8d989737415c36a863d0d9a411c5cd8c3f0c1a1acc35885cf0e1e092c06f804101023ebc69887271afa0d9c1ad88969a6318f436a85eb00a21c9c4eb89391a620d644594d319aee34c42ef8d6ca0af18f436686170d624156216870ca0a703740404c3fa08e1c9c61f8ad91af92e6e823872720a235f4306905317360d5c58750538c1a2b661b2835b15b14146366870d02921c3a4d1c9a313420202827c9b1136602023afc75f020a213c3bc4fbd80c23ef4409504ba0961d72826c811209721943fe478990ca1e22824c9cd139e0202823c72706d930fe392872318ce15ec61f504581a602027b6cf6d0775410e0a48080a083095c1b0833aa07f0c9418e80f1027604627fcc7230d223fe281ec7cd0fb6208a81dc0db039540e60a4824b206f037c04050358fb61f3241fc859107d3f3e3178fcf0f913f3638f83891f9940ce158828ca06310142f4502f90fa1f0c3a1c71b0e861b1419b502d9f2e21ba815c69d055e0a92814c71f06e23f32364c71f06ea053481483390c5a1b22814c3751ee1409e32186db0a6d40962528490a0470d9c15883bea04310ec23a501f885602027f7c7271eca0d447b382e305ca3fba80ecfbd00c13d96393864b04c609947b247c1904e1f023abc7570f2d406e33486b0a033212c31750178d061d127f6c5570e761b4429848718e4e1b7c17182e51fda14e23a8c75110e140563ab886f0e59404e12f864ca023086c2f5481990fe20627cac72702be112c7ca872704ca057c1a8500f880a3d82806c7190cc20d9c158873120170efc414c87110e61f4a3a9c75310510b2e12682c4858f0b2c03b82c6a0131b9c803c65f2001401633f871b0df60e443a15003888e110c01750018e361cac7ffc7a71ffb1c6c37b867b0e853fee2da868b080a17c239ac65f0dce1cd27fcc39b0e8d0e761ce87469fef090c11e85d09feb16d42dc821e908b1d5c422862e9fe71ccc7f8c62f10de21fc42248218ea6208240dc87310353fbe2258fed889200ba7f5c441087a00ba7f4c2bd0d3920f641e88829fcf16dc2dc802e8fef21643fb4fe58d3a3f8e438887310a53f867b588509fbf195c7ea869d0f4221fc4284fdd8cee3f6e38d87429fb30af43504fd78b661bd433585d08f4f3f0c43e47558eaa1e9a41ec86910793f5612982b30515211e423862e9fa7035c1664fd18c5e207c7e7c85910953f3616d83369f9704f408b4fc9899614227e3c25b056a0a2a7e2c8191f8721fc43747a590b21e927e0c7a510b222127dfc0e902113ef6427875e9f770b8437080f5063d07de01f823d03ed3ee618983329f6f013c11f829504393ed6265853281db03bc07686e09f531b7c2804eb7807a05040404eb38bca10947d441f783a607da756cead1d6e102c7594ead8822105c7564fb38d163ec621d864c8003002400084e307b53ea60278fa89f5f013c12080809f5b0e7c34883a29f5710fc3264fa9844200b42034fa780a210940404fa59d8a1a6475f4fa1847a3e827d1c14503953e8602781d30441088e027823f04451fa643587e88d931b242944f9f885e02027cec86110d21f1a7c1c7251f053e6e03a85229f331a4c24b4f9790fe1f0a7cac6df0a713d8e7b185389f2710040174f919e42376c22a8f229ef716ac376865d1ef53e3e19483bc9f1b206426383d90eae200c2724f8b8b66173a3ecc7550fb13e26214870c867f053419f4f878e62188c19b4f858e4a132c7c1c4450a613dde3928f769f031ba433083690e593de619c86bf1ef13dfe44087c590e61f127bec2d5066d3dee0f485c29ef30cec311872c9eef111426585389eeb1c6c33f82530e8618bc440884790e6211a7b9c3c9083e1bcc1f54f718e3a053419d4f6f856219fc1c083bb0e863db63e88f6b90fe21f27b4c66106ce1cc27b3c5370dbe0d427b2c5371ec71344269802e9ec316d4346821b0be13d7e03a807b059d) (ReplayFast.packedGroup 6 0x99e25b847e802f14bc02087170c92210400b902f04cd005e29786e91082005c2da80410e2e19241b288c111a2234c32c908d202e2362773c1c31a1d230600b88410a5e0d941b6863b00da00f402080711ad232dc84a82c50d66350c38582b11ae2138444d4841802e16d429786491082230445e806300e23fd42da88df1a7e080c47d48c180821c5c84888f5117a23ec48286590dca0e047734841802e16d429780410e2e192484988c100821c5c2da90171081425601e803f196e34641798d58a12714bc1b286e9002e16d402087170c92424484990950702234446986592111425601f8d29007a33141798d6306ca35ec037806d0026018c0388d8306823ee405a8cf519ba06ac6535093939a2364036803f00e20b1445b81e90562345200bc52f0c92005c849502fa1161c6447a88bd11c61964372867f06b640ba849c06d00e2424c47d82c5212d424e13388bd0702010438b88f50dca1964773cfff19730d9c4474267a02e241200bc52f00821c5c031801700e2099c10e884b1dce230603780710666018c0388017043a1ba41b28cb911a22304469865906fa3ffa65cc3650dd21c641c089110df60ca47b78ef3040622aa488c90f122219647ff484180de01c41998063002e087448b88d9139a27641bc82d3065216ac33e86ff040632e418485f30f7e178c3ed88408e5f1c643974f7d84b63df2773c0410e2e192480b90951399212e3018c8a84cf099c84d852f0dd2010438b806d00e20b1484b884b11a2229c4e28365070219847ff484b8cb242640f483690b5601b403882c50dd21c6401d803f00821cb476e8ee71ba63b4c43b8269056221640c088d310963bac33d862f08b210d423e88c684cf192480b80410e2e2734297806d007e01c432485ab0cb2424c162836d212e099a849c06d007e01c484888d9058a424a84dc52f0dd2010438b806d00e2192484d88d106ca405c4e68381058a229c84b909f8cc23ffc4e2509b8a5e1ba403680710c9219641629097213e0db484d86590b5600fc133c26706d23f3e0f48edc84cf005c00982670e3222dc44a888d11561a0c1ad825b05aa0dcc33e864d066e10d47e7509f80da01c416286590dd2424484a909ba1320da40f4909aa13b1a1425686b6a13700fc7488ed305620ebc7ff88d2a1331ba444688ab06ca0e047ff50978c061a04359509580da01c4162803f11b2424e45b82b103d23b4a848c3990e8d40be12d8fc38e5a3f0c817508f9e8616f479c508d9ffe422e1c08377118942261c18ffea02b40543e1508790f61f641dd4fff8e323ffc396506d89c241b2842c4f90dc141d60ff82a48a5f41d4297507f83d24212763c1e920fd24ce4438ffc8a5f010438b89cb116224cc2f98ec70a5e245447f90858cba16ac376836305a60ca42e0908185ee20e641988590f6514be76390810d0e24cc30189d500821c5c4e586490a5e0abc35b883904be0e5c3268483055120e6458803f126e0d641b68edc8a5f22c432e85f30b5620e447f86ed06c6170441888690f3609ec12882570c9a24dc16e8ff9072e0d4c37089eb0a5e15ec4d448398cba17cc2d586d30dc61c1c2e088ff105a20c41b1887f10d220e43cd827b0c52095c49b8ff9072e27ac18e86f703fe178a841c25706b240a2840c8ff00821c5c4e589330be6235c76388b120ff1bb42d5865d0562094c1b185c104f641f641888690f352e6e1588b9aa0f70b4c1948308a0f3190435b5077883241a27cecf9d0d951e8643f87a0a0eb00fc7638d289a7b08a469e5069a0d20182839c29305320d4a833c06120d2029a82bc685095a1ac2156c68704be0e5c156504b80da01c41624ff3894a1aea763c8ff00821c5c76389ca9de30f647734eef8d0a1aca763c1e911611d1e3418746997300fc0208ec71de216f47774c8b8d0217aa499c6491266405c4f54c7f9f2e1f425cdc253051524ce34286b1095a15d44de48c38a321c3238bc5b30de618342e746498e461c945cd89330c921c5c4618c7f096e322a461c03b0082191c23c88c312ad1c5e324803b008224cc30185f317361c9439187170c8e1c9c32c86e5197211e47f988c312a624744a5894106ee15148004ff38dca19642d589ad127625744bd854706b60f643998db10b7d32e65cd86491266129463f4c8b9352322c4f54c7f8c061c943918cb918fe26a44f584ad191715b44de4c7f8cb617cc2d587250e461c5c39386e518fe322a68ec859106532e64ae894b0ada12b44a64c8b9242226c4a0897b12e6259c1b082570cf610dc2a38ff298ff1b9432c803d007600fc02085ab0e2e0f642a785bf18fe32e468e883110d221d4399827505ea223a461cda31b1e115464548118e461c9c14c83a48bc319ec2f0475d90ca1d740304767893e412c03046498d9a415c49986190c7a192435b8b9b1186337c30186951a221d9c38588111ac936c6418886910e92046393836d102136ae1d68d8490230ecc6be47679b461b3466f8d1101921c446d584190266164c24f87fd0ff6219443688110ece145428984eb20ce101c1e48d8f00720f6427084dd198e36c475b818501a2322c65480830149419e2778d98a08f04ec0404d41852a087a695c3310101337e69888cd0e211dfe435877e987f148404048cd828a30fa461c63d0c8e012c028849090bf21cc42f86ca8c932e6c499905720ce)) (q (ReplayFast.packedGroup 6 0x21fc3db47e5909e1f923c9c84f0f251e2e427878a8ed7213c3b547ef909e1ffa3f6c84f0fdd004643280108fc721943f1479190ca1e423bbc8650eed1f6e43287ec8f7f1f6c3df47b58fb61ed23cfc7db0f3d0f1e41583c6901320ac40447f990561fe2413c8592031209642c885683a321a40e847b190d21ec2402c8691009205e43488308f9f1f3c41247e78f9e1f9a400c7cf102d1fce3e788008fc31f3c3f94703904e1c0a3efc82710851eae41387aa8f2b209c3ca478d904e1e323eec86d0fc11d36435874c8f1f21ac3c7470390ce1c0a365c8630d951e1e42e86ca8c5f21343174785909218ba1e3c7df078d1d8e3ee83c683a31e1c0e847618f0a0742030c76300c11d6e3b080608eb31d6c030474f8eb20182008c74f00210cde38f833686731c7c19c433d8e3e0cf2395c7190e551cce38c87328e631c6439845298e3a14a22e0c5ab0b81170e2d585c29f9701347e547478e461d1a645c5b519154236252908c9daf19a476b42678cd2099a324c7210c91405e39190169fef16cc7fb4fbf807a3efa7dac7251f693ace1218eb2843b013c10e421f809e087a110c04f044108960278224880f014420347498e461d223a5c7230e9514d639285348a671c9429943538e4e0d4a29cc7250a7114c639285308a6f1c9429b473b8e421cea0efc5b903bd0f462db83d08be316d42f84119809a046208dc04d0235047e026811e823b013408e40b5809602d2056c03b0159042601e8108822f013408b45d18b6617422eac5b30ba917be2da85ee8bdb16d42f645eb8b6a17aa2f4c5b50bd107d601f81f483fb00fc0fe41f9807e07e20fdc03f03f50fa602083e887cf01041f343ed80820fb21f5c04107d50fbe02083ee86971c9c1a5434d8e4e0d321a7c727069d0d4639383509f031c647c045d38b66174a2ebc5b30bad1cfe390873e8e7b1c8439e47398e421ce239bc7210e6d409e38c90a29f8700fc7e147178cca1c5a7fac725204d3dce0278ff49ba701047b94acb84e609bc6e94745967e2b2c34787448e9b1d340084acb967e025c3a2c57d16c9025e3918744812b02d404a80970c992a1603081030eea1d6a4ffca85056a0af44ff4a8595960ac454243cf880e16dc1e786e0a17b1b8407d90b4a177191413282630dc242e626684cf005d42de7548f2f0b263cc285ac645216941b6097803920d942d6321809d1fcd42ce7548f19076e3c02858c195031e023405645e38cf6178a857c6cf0e1942b612f8397055142ae025804f054d212e2da821b109542a6379860d0e19429e32e81e904f542962ba857b186d428e38e871b189940c634285b50c0640c2850c0510a0d404619890108b9f1bcc7c485cea13f044c80a509b8a0642663688710a0bf009c223905e987f147c61f5093827a04ec38850918da6423e386870f02920cca846c6850876124a80ac51d0a0d404619780809f9f1864197870e9f8701a400f81f89dc3013402783249dbf39d472781ab1bfd3b5e34284a50d6d24ce34284b10d6d1f363e687db126532e638c8fc28f8724742a789208eaf1d5c3e149118da213ec38848c18b5620b43d685c105ee17cc193870e90fb1b9432c85ab0e3220b43d6886f0b860bec271873290671b9432c872d8e321cb2297c5b51095005e41980410e2e23d429789111ba21c6432c86e50e5a21bc43f887d0a5e32e400b89111ba220cc471836d06ee23047934cb98a5e005c488883300821c5c3248cb89ba30d9c1ad889499731a1c38c88f511c6223c48286590dca0d6c1ce88df202a420a488c52f0c92005c4198ff9120a097c65c871900821c5c47a86e50cb21cb4437887f10fa2304488806f00e21b4c16e88df06660df43878ffd0c0623ea488c35302b615ec47848c186de3ff447d85b51ba121062a38d24906714bc1b2883310820db46bd4841906616d429783650dd2005c020871700de01c47fc884106de0e5c1998ede9083005c4198ff90c86191436e85b50a5e0d9437480410e2e00ec324834b06a6056c0ba816708fa21044a889cd138a197c84448338a5e0d9400b806f00e21924419836d11820ccc76b48c186ca1a1c0208717073a244446089cd12620ddc79348c186ca00fc4608edd1e4e07a41bb88949d1b1ecc3cec8590f3924461b286e900821c5c1b78dd11dc20d94374803f0cb223047ff8edd03d222aa460c03f1f9e22da419c52f002e01bc03888c10666404403780710666005c02087171ff220cc4e6890f06520df478d4833802e3fe403780710666097c297836500821c5c3248e8d1dae20cc38786d306a6056c0b38175108120ce32c83650e321ba4396887710b220cc2d585f30c06170448881e9205f0df44494e8d80de01c41998e8ca0230e6c1b783650dd2010438b8dd11dbf3b7c770c9cd213e229a76fc9111d19374634386030bd60a5484b49118dd219641b28fff007e22ac6e889109daf00f401f8edd1c6a0bcc78c4e8d807e245c45b8dd1865207a476b48c1802e097c29783650dd21a1c02087170c920e7416e839706960d4c0ad816702ea21044e688a70cc20e0c7ff89c50c064042420c841070600fc45b89ad03d223044e0826712ba151c77542678076010413348c183863a42420c65906ca1ba401f804110823ffc771908f03d2180c4554841807600fc02088b703d23a346e88edf1dc2070c22c89c112ba) (ReplayFast.packedGroup 6 0x1da405151b58b920faa8d9c46507cd46c60728104a35f1dd408251ad8f1a1dea057c083015d46ae6b680a48e873dac7cb8742a3531f4c3e887c51ed61d0a8d3c6dd06411b1e38f86c1104e1f2444287428d831b0436391a59fb6468e7bf8336a34309140fc4fe59fca1caa8cfc24703f14676169832905ed466e373854b0e5d466606d8fa2a03f010480f4adb95b60d645074a3386c60d5c5195197811602b28cac0b10749464e8c98bfd0a822fca8c9c54b0a8a30ca8c8c4cb0a05463e5178367172d463630e8fdaa3173e7442b51899b6216fa8c3c31105420e9a69dcd911a76177c6d3518589be0412408c0d10532204404a47df862604722fec75b0fbe17f28c1c4c9098a2fe28c0c6610dce1cb28bfd0b90a0520f637b8ffd107a1782146c25b051945f604580b49a83107c6a0517b839a07aa5c2c29901a20b12530cb8506b22982502c36706b60d945025179808200ec23c51778cc21cc28a8c72722a1458e16e9162a2eb13142735173827204728b8c68b22df08642f8478182061dd43c0516d8c720d428afc37b22bd45ae169912485cb0d4c172811ea2d308d480e4f698dce3da28b3c65b226d459616a83570671458e1cb825f06a5458621b845ca2bf043c380830aa2bb1bc4386515b8de21ce28acc2dd072e44d28abc21b064945560788118a01b0dfc806430b86520b4c185513584be44d48655153829a0dd4432c35b10c9454616e86e0a29f0f4c2eb514d8d1610142f4514b83d21bb42e0514986be215a8a3c6e70e5d0e76348839ca28b1bc4388514385be087a8a0c6230e6544fe06080a6a27b053419e513b83d20bda89cc6590cc229f289bc3d90b853e3e1b28f8ea26b05d41a9434386861b823dfc7bf0d9544ce85d8350a263128c21d91058d164412877c6f321dd449e3748661224d44be045802ea25b0b4c3749124a25704dc08b512984060a2a893c3690e6544962d686ff10c1448e132834ea24317cc2f5511f84ae0d84814511d8f0e21ba88dc2db0671446609e811ca22f1ed4365511585620eea889c07509813fbe0ad8feea2230d6412b833aa21f1a4c326510d898a1392885c3410745419e21f855d0a6d2d261ba90ea967f0d4412f83a6952b22043a8872a8d131964372872a85d30ba43448b6520ce2a54368857b0afa2d2459f91098d1611147c284050a02165c2464a9585d21a2454a8b64a20f05140405009887e402254ac57b0afa2d2459f872515294416202848ca2071a2c36884050bd21c142804a95888a16d42658405152a1402880c6e121ff0f341f346898d12025a87ec66106ce1cb287dc6ef10c143e63ed87fca1df18047fbc5e90bde18c43468ff721de087287bc7a70e5943d60eb81f4a1e7202443c50f181a60aa2877c1d30ba143b616a835f21d71cb4874d02d0671439e32d850d0dd613142a490e587b2139422d90e38fee201a870c56116c5437e28f86090e1943760cb8e5ca1b7159439b505f84860872174d06720be0ba4254851f0ab2167a82fcb490af6417a86cc5650b3d435e33586f50e6d43561b583a28c27108c212870c8b9f184c2e748cd8cd62332869c09301691d163788f8708621c42174c74520ce0ba428c8f6316ca15ec5a484cb1eee140c07890d18276045a80cc6f12031433e127861aa19b092c19950cb84be0d2a1cac2d506710ba617483950e8943262ab8f849ecf196c7b350c79f8a1cca7b4c6610e652b4e088877f0e9d233637a8f8a872b01ec28e87151ed21c42174c395218a2d94466906705d22b4a84dc36b1ef3159439d4b638cde1cda5afc6370e6d2b4e5a485192136045c0788f769077128c21d848c85d31c748338b5f0b5a3d8c28c8b6516661c547bc87110dee131c2f983f10dc61bc437985e115a62d8c5ac883b0a8a19643ff875110be17041748732a0cf419c5a950c58d22025a861c5bf2183139485fc8091069428e2af8736a0e7197c3954fdf888a3f7a833c57520bf3d8c5b250418cde1ce281fc5670cde1cf280cc66f0ace1cda804c5550a610e567b183949fdb132c7efc5590a613f5670081a11be93ee612281fc9f0f1bc43874b2b849a186a54ac4cb0a721b8428480f71f950e563a28a9516be2d941ca857b0aea2d245a98445099614c429d85570aaa2ccc5b1900916553df607881169ef3141c28084cf022d3dbe26585309ed31bcc30d4f6787b216fa7b1c68f012d123e31f848e9a830f2420348cd8afa2cfa460c6ed118121fe019906690e71c647c3409580960252436c01b20bd21ae770903e90d30acc7ef48678e4a3d8a432c7191ef1218e38d8f6e8b9f16cc2e7485d8e4a3fb2391c7271ecd0cfe38f833e8bc716b42f1439d8e460e7242cc72720e5215e38f8f7c8bc316b42f0484f809e3502426c24b1199212638f904090871c647b4483182763ee2417c6791fa920ae06b82ce86771c7c19d45bf8b5616fa081c035020507c601b81f083db00dc0f641ef806e07ba0f5c03703d50f7601c83dc87b700e41ed43df80720f7a051c0330145029601980a4814f00cc0534111808a0442057c043015d081e02382068413011c1044205808e0812083c035020d0f8601c83e083e700dc0f9420b808e082a082c03502090fd602483f487ef01241fb43f380920fca1fcc04907f11e6643987988fff21cc417478790fe1e1a3b1c87f0ec51d8643f87608f6f))) (q (q (ReplayFast.packedGroup 6 0x105480e51b3884e46ca950ccb10bbe32ea94fc0931fcd32d6026804f234d0bbe1778d171ab20bd465a529d81763282945ccad025e34226cfc455018a029a6c5c2f1025a040a6c4cd891b16104c6cf4d3da51634f4693529b85ea45ea94cc133025632fa94bc0cd22f94a560609293810a028a948c5b30b724682947c0cb017a3282946c2f515d90bbe9468cb705de32ba946c2f105e63462945c235045e344a6c4c41b082e3622944c0c10192320a8e1c75d0eb21da43ba91c2992f011c0218c96a50f32ec27a8caaa50b0394836528381724072940c5b30b72467a93fcf970f59340e2de8d02a4fb01240228cd2a4f71b6c281527989c62bb2930d2771a1649846845277a4ee164c2c88da4a4ef36742c78d9aa4eb0f646c652738b6616e412481f8a187196c1ec90c2a4e336342708da8a4df340c2708d08a4db16cc2db83eaa4d716cc2da90cf16563ef2934c0d90d6d499e6d48da10b26343a932c42707d1498e2fa8db2a4c316346834e19807a38626b0cd2719860bcc6b0525f884e0faa92dc42701b211a426049b78b6616d44db89b30bea26ea8eec0d923b94156367842f20a9184e3678612a4af1bb42de82f69f7b343c6b183b71aa93e8612783329c3303ac0468fe6995316cc2da897180fa01ec30d48eb8dea1cfa445c15902aa00ba2f3cc7f077d0c662bb856d16fd076e5be85711711014e02280531be901567de850e80a7011c7028053062a38240ed80491c2a3efc6f680551c32374c37987051c2207dc18c8e1c80ab3efc6f680471c0a014c18a8e0903b6179c27080551c21179e0238e0511d60bcc70186f303ed01560ed80491ba63852029c1db009238540298dd31c21014e7df8ded00aa012470a85e709fa386427581db008e3814270888b11d625c402985bb03ee380c2de82f31c3a1c1c7044971809a16242c38e011c2e04e406e80811f5e08f470482f31c0523de0b48f7687bf0f241f54055809238542f384fd1c3213ac0238e0507fe1094210841f1f42387470b8e111c06161c2de805309c23efc6f640538006014c02a850f07be1f9440945e783b6011c70280491c2a3acc70e88f71c3225c403e807f023600a407485e7044125c647b8e19009238540238e051d66387408f81db00923854015802901d2101c2f3cded009238540238e050bce374c37992571c22380c27085bd12e123de0248e15008e38147598e1d03b604f408d80e91ba61c243798ded1c2238240fb83199c060bcc2de88f683b7011c70280491c2a32a465381db027a13f421191f3009a0c6418a870f0bca0f3a27fc4450925076e0ed8e01027232a465384ff1f7747c408b44ff83b6380409c80471c0a012470a8ca9194e0c6c18c83151f7613fc08c41db808e38140ed831b062a383c1d68e0883b7012470a8ca703b632a48f8811f09ff13fc37041db808e381492f80491c2a0c640ed925b0441497e11f82411c0e0edc704525d8482088292dc5e50e193efe09b8fbea4b3074c0fa525783f207dc12485ea86970b8c131834aa0bf17c482f85e8a4ab175c1248f8aa4a7035c06f8478a4a3033c869524f8d5a1a9c326524d887e155429a48718dbe21c2132c64b04c60994433524b87b216fa924c6fb1fb5491e21f8530a48b091c0fe5243805207e2913c52f212e490411f9226a4831a0430186b0a47f17cc83f46bb83d2445a35cc6bb0c621ae291ec669096e1ac291dc139023148e67e28528a46f43f47f18fe890e314e42258870a46b132c2805233880a1402918c7510e593ece2da8fb2a45f40d44438fdaa45b087c18e522b86fa3f6a914c5f50cea3fa2122c2450589489e06f82c4a44b3f6c3148336a4470af413d522185ba0d2a7f4c6571fd1445e8ce82d3222d487e87f83e70792140290ecd1d103d16fe2df845b24371fe441a4f8987de10ac7c45219849207f290bc42b07dd485633b83770d8d484e15e83baa423095c19b520f83a60872810c4a320411ffe3ff8852a41b051c905c0dd039548267b58fdaa40f17d42df52058dd20d7c39652038286148a833c15b0996419a8fcd1fb027a04647e584fb062e47e28ffd1ff2406292c2a08a52a40714f42a58a6ca403186400b8080a3ff2934532854514ed47f626080d3092d47ee07980f523f31c143704289851208128fbc2f303d547d67d98406a3e7046c8f8c0f501e61b828f7c68d054900960148025019e04e405a8215022d470609e91c0a3db18c431f8478a3d717c430d447f88fe18dc23b51e985c6098c1a851d388160f1408291d307b5081e2ef82069f630fac1f3866d1f6117163c78205050602d2233c5c508ce0fa28f3c6390c9611ea8f2c145019e407a8f1c42f09821a9635486a50c991e0e3f08782892b13841e283da891f123c24a47ab8eb61eac15f47e787020dcc1bc8b1c8edf0f6c3f3876ea3c301fc03e8332a3bf037c26051dd88da13028edc07f00f6148a8ecd1970981475e0a381caa3ab18c431f847aa3a71f9c3be51d18bea0f727f2c6531fc9473e208875ca39b3e3c41491cb8ca61ba41b2872ca3931a3410d85eaa38f0f0434e91c5904a1f5a8cbc46108de19323d4c0cd232d1e3607b86e08ef71ddc3d445c78b2e148a02fc5c703f1017602e805b00be07ac3c6877b0eda470e08180050145470627e8118a37f19b48dec6f30ba146ee2758522a3730c3c37051b78f12) (ReplayFast.packedGroup 6 0xf9a9dec43b08f546ae8d58758a77700ac0b04fab8cd23eaa90ec54324394ee606b80ac9fa33f449d753b784960b129dac0f1261537fe6ff81b91c9d37c60d181a71be14ece2518492a763097c1a7426584ca21c41a844738a6614d436f864b06a1118e23184730c99487637583d9243a4ebe26384370a514eb63ff869ca7571e1c416521da43a170a9c8d19d27220eea1e5c3cb07d94ea621483eaa74f19e434e5387832a035c85850cb872e432a9bed37d270e0f9a9d2c3cb07cd2cfe59f834c8fe701843f9849ca74715647da45d18de6180487785d10baa107c1e4866d07cd4e463d787d2a7174e449c58a86a743159439f539f832a4e760a18108a737090410f53998bea31aa9cbc6510bea48a43ff914aa72b1a4c1525393827a04629c8c2bd05622b329c7c4c70a514e3606f82cea7170ad45004fa99f524e267e58508a70f4df403f842b03ea17429c2c65704f9002622b8008a7071c74263885ea7030344167537f84ca21c41a9537d8bae49540fa537b86fa49229bcc5f30d394dde37d8f6b1f2e3f6c3149028a6eb097410a81dea6e720cc4378f971ed61b9432c90eb06761b143148fdaa6e3196437285c0a6df15649b652b38cf24aca9b6d367111614cc29a84d326d7112c01753698432077a9b3c4d1089214c29b2c68509254d8e1ab865126ba1d5c90853618cee0d8c15e8f6ca6bf0d8c1588253214d4d760f48257244540ae34691c9043617cc815535b86b61cb44378f9706ee1bec814862921ed4d26437862926914d66265900890bb1cf431b885ca6af0da412982b31f02429c9aac79f10f54d3e38a859d0d7143de87b8fdaa0bb12f482e53338af62fd2997d205205a4522908c2d506ba48428ecc0d923b1480630b9200a2671c9c899409b8c8e026a54ac65315294c76329934e801303140044511825e144285dc72721750f3e02883ce9f9b1bec7e65319881e4cca886c6e722194b46329931ca567194c98c431986b24aca0edc31903b51b0631286c090d319e443452498cee492228ac41d0a294b06213932ea0a701348294281825a0a0294dc417258147de114929aa3cb04ac0824763849e479224ac40f0929081e11782068b6308cc8fb45af8b5e1d8a0e8c5b103a11d862d88760878f16bc1e34467885e119a02fc24900bd04de09b92d08bcb090c2f2517b845245ea9a9c141021102be05c80ae8fbf04ec3ef51398ca644e22f1c6f70bc5178637b85e0909f08fc42752b7849620aa907c0cd256d08f611e920e80a7010c02943df883e0f7a917c42924d9192631a86489f9b0e249178fcc81371e3404d8160a6a30d9415a908723952a5654a9248a69f43dc924534d8f9620842945071825e41c29a5d03510f61cba9a4cf97066d4d1e21f855d0a694d1697285e897f7293432e8bfb0cc230043318ba90ace435a8d2c61d0c464692821c24b20854d0e1f4802701590c2642f87b906113ede1888fb6a5ef0f9c97b83eaa6830e5c162533f8d26434a10ec07f00fa0874014811aa67b01fc03c82c50d0e0b3a99dc6850d6a4ce631b8492a66f146428353358d2612428c2c0e5025e4612999c4ef0b0e144a28ac1350a294cc606890d2a65f010406c8469010200841f4530181b24c027cfc24d1f3d4cb604d80990c994cae06e84c0a6531a1421d86690c994c9e433815d005d4c9632f84370a8e116a829c13920a54c8e0ab81531fcd4c86334843b211a4c7e14e80d1012944362a7910ca63b0af487e931b9fc61a8298cc2b50d39244637890e08557141c488850085470aac32082a2a62f16b433a8844a62b18048e453138de21cea475c66b11d54c4644087c522354c3e09c811909a614c223bc47708f619b41ef530d9a3a170a865c2dd2195481e3289206a593194c902400980124b22985c13b0626045a984c48f1a824b9421d868b09254c1e1f392e507961232982cd6d25c14c0e33285d097cf16f45f3530188d202b297fd1b1080d1e3607c878ca5fb115c97cc08325f14bee03d807703954be605c80a4a5ef19b42e852f5839a0812979c42301014bc638480eca5df40744098512a5db0214062906925c51e0e088878307ed144628891af101d17962f28220a5d710ac1f552e9884a101a973c02b0786046427583f2a5cb0f2420f83e6a5c7031422a80a4a5c3021405240098ffa1fec3ed8d6d001210341f952df849e020296ec147019e072a96dc24106654b6631b8496a5af183433286b2a5ab47c408c4317862e1b82969c45307b54b460748118a59f0c3437052cd84923e9a004c0090149473e02491ce802b005400e8080a597004c00d8080a593103424e52c788b20292962c4af187d46c634585ea812304ac8d8408f811e024432651b5885646d292cc23d24b14b0e18d8fb68ebf00d43af52c1878a177c1fa52bf827a455295ec03b01aa020295dc4830912193295cc48f087612348ea92b78d2645f295ac35706e6215a959c37704ae1d0a7b6c6fb06fa0ca47b68fdaa0c70f341f65061a0c64182832c66520ad418683090650a9615345d35063a0c6418214ec293053a1932958c0e509c6474a140c0e505e6040a13cc2790c460a02957c79504114ab601681f8a55700dc0948045083a45a2954c0e5025e137c838c10520e2143a953c0f11f953e6e03c8f9a83df08a40e681eea54b093c12385d09f3f037c7cf52a38072)) (q (ReplayFast.packedGroup 6 0x129423a545d8e46157ca2e54fb82b64fbaa60d12706d207a4a608874a0371294342901aa21f097c88754f9a6e236c434454f7904a1f22a08d4112105209e21b8826a9d73f5c92c85eaa0271c9c80951378dd644da7d5c7251f55527e2569364a7db19949f651678dd6459aa2bc6e7293d4da633494569ecf1bac7b3514b85be4da2892c65d22951d8e02587628e47157c1b5815b06a21b4ca758722a10319748a581e921011e168928784a9eb18c439c523d896e11ec23f91d5087a4bac91e54f3893211eaa78c56521ad438e871845ca9df131c2628c1ca747052c9d154ed8cd6510a71dc4dd1c7544262659108a9d718dc39f54e98a922f82a73c6750d3553961e985f31199538e22d94e18932169aa6fcf970679537612d8336a1d30d6c874872ea9b7159439e43e987920fa2a6cc6850921535e24d86550d41535633b869aa9a7195452253ed8d024fb2a68c4450a71533e2a18978a99b1ea49dc8447092521762ab885ca99715f460d54c98ab21692a63c66721395316202850896bf14cc29a86d116bd521616d83892909135e26c84d71c7517b634085ec9fd702a4220847a87c719b47f5802f07c611d2a61d1a521ed18962638624a9771a14a34518d803a52ea816c3370d8340b439946258a8a463430f86250d821caa98ec677263953063d882f6a97f19a4020803b28ad52f6329872aa977019c0844fd18cc63f4288ec5ab223a1a221e8c40107a13fde7c592e51fed52e612b8fcc952b19dc54a54b784ae0d84a50902d066d524e1b59492a96b101491994b3a54e1422875c14b21d5463638c885f10c2220443a918ca96341f4853527f85aa095c0f4833d24fe0beaa57c38f242152b62659150a9570a747cc54a99f2e20b2705c1a71c153dc61b088491ed118860a685451ee21f2c81a882110f61ccc310938e91ef23dc7c252478aba491aa53c2d50c55529610a831c88931b7c9f084490a7146368c6872aa6d74d9c9b585308897056422585388697432c1a5821ea94710fc7b754a186c246029a5c35f2695527e2a79072a7c30b7c9f0549d9ede18fc04b549b81a6434a7d6c7491f5a025aa4cc3190f2d21268168848a92f109c24654958a6205d429c512984a60ac4894549382b6157c239549182b63ddaa47cf972421417e202868b20bd52361c09480a68b1a042ff93451f15304e2be8c12a917485c1f784270d61522653a934d17a5521e7208f5b09c23d428c7d467231d18ae38d862aa90b46949ad54838cae3f62a40c67f1fb551fe7fe8c1e89a33fd42688536a8fb056c8b1522582b64d1a365c6770ca643da360d20910dd18ae31586cb10c240d444192248c5718ac360534ba696215aa3dce0d034e3aa2505ca0b16160d8c53b4a0b86ca0d9c50550138d0e404aa3ccf311e56138471a54778cc20d9c87b5475885649b2a39c4250a0d51c63688508a8df3b0c78f83b71e2151b611f82c4a8d706cc7065469a6423b5aa33c35b28cb0d6453b5463887e15747b754618cde159ca2fc36b0e7951760ad8f64a8b738340dc8e58a7db17fc35a44d189a2134c9f6864ca8b319a425293bca8af129421d8478a8ab109c1f75453857a0ad44fd545183860efaa27c36b21954e9e15a93a6a89b10a41f7544b8faa5102a24c6f50cd6175a9a6c25706b24d32a22c2b52889511e0a693aea88b19e43505443808200fc2eb544183860dec1de543f80ca00baa1ec43f08f550ee2f98b1d23922e7a13ec66121fa0ac4129827d10ed50e67cb93e8a86f21d487e511586f24452a1ac7770ff950ce2a78545179950c687e902d242112ce23d84b308f950be32186e0a85b128c2d0540b86b6502aa15cabf0436311aa14c68b0bd1509e37387190edb13149e9432d865a1db405247658e9a1d928c8c519232150962788860a84716f41ee5421969a0de455f538f8a8a4e3aa0fc6d10e25507620d875ca8371a4c249541984a6488a3e0c41b09391db63e0876ca82f0d9c51a5415950217d4541428f808e010c147541389324b42a08d02d21f9503e1ad940d8dce1514a05c72f10de1b267cb881906b61b229efc04f00a217c2146c2b50cf20cec9ef828ca8131cb4a03d3e510dd1b262a286c8957b29ac1588abca80b4c2c2814d779aee1272a01c19d275d50061bd9213a1fa20a490953ff8ab2056c7da53fd82b611ca9fdc0e502054fe601a803909d14fde33685d2a4270d9c90953f58be61c4a434c1ff10d14f4e2d693d2a7e70dd419b513d9f2e44f29f8c14b27dd4dd616f9374a7df111429a503d86ea05349d7903d22c94fb6130825d005d42fe85f85c2a75b1bac32a93ad1ecd3e7638f82db21061c047ce469787b21bac2d584370a86195468e87f7104e3d9c34b845a86770dcc12d833aa7d70dc488d53e986ea484290dd21b22c14d361ba934ca7cf132c37053e590323e5c36451618a8645829f1c19707794f86170802ea7bf06641df53dd82963ed29edc21b06414f66349848c84fb1e7413e53d784820a8a9eac7a903194f4e37e8860a24307fc89053d18f923e5c3d287d105160eec0ff832706394f3e0758108a79b10a41f353af8a864eba9e5c12f25dd3f462a184371fa14ece21d93b2a7930af41df53c784ba085c0ef53c588fe107c23b53c3815602a405a534d898e05342a18437269a3dc29e0c44f0d414efe1e693be896712cc1f553bf8856) (q (ReplayFast.packedGroup 6 0x16d42d98c6918aa316c586939714f1505616782bd03d23452931cc690b6616d4a0a8c5524c6316aac2c1e91a4d50569358c691b660cbca0a82bd1aaa0b3c06d8ee6aaff4a0469485bd245e3632935c6cf2ae232a4abe8711086255fc0e5926aab0734a46aa8271191155fe2da85b70d9e1c4428c92e92afe560631d8643091955fe367871108621674935557d8b6616d4abdc07900ee186aabcc49b14f155de33a9236aaeb01e4167557391163fd2ab4c1c318a950562d985b52829559e34c8d54a61f1b7414c8297063931a658a8c6925024c3aa1cc1e9150d4c3e2d98c65150e07a46944c6998d22e842d98c650dba55c42f99567063a0e5c5668ec7150d31a62d98c650b6a31a432186dd0d9e1c7ca1c8b150dda0b54ab88ca92ace1c4418e832108620dbc30d926b00ee072cab485190b3245946078c2d261e53bc9e987c6aae31b3c387556f8d9e1c42ab6c2d50dda095c0f490a71d1a0bdaa1cc3272ada16cc6328b150dda0b5454381e905ee50e43d6556d86b22a1aab5c71108622caa94fc0f1253d55a60a5814d189615647fa55678b6616d436782430e225596218861aaac7356c6a283b71a0155861cc8748aabf14648ae54c18c72190435950ad8d0e42b29f0c0db276d41162169044a6733a446e582711d354b66761858b1eb1164e7618f5b0b263d621d7c3af1e214b365798c0b14aa303c9cb8c06875f3d041d78ec2a0f718c499c50338dce5472812c2b1057a23527e4c42b260d24ae1ad8730924f4f84370491f8c2e1864040468f8da252d2173c2e70d1e24bc028804b0de2123c2cb87370c624b62173c04b00a21a3c49782e70946123a173c939123e1a3c497804b00a2123c2ce8597009a0b9c49585471247386c737819f1d850b9e028804d1f0a248c493854f05ce39ba347c051009a1a3c4958fc90afe3f92347c0510096409448f856d127a1a3c21d8496a04b0144025848f089a15fc032806b098215b480b893c9fcb01ac03385229f271a14028804b087640925c1c92f0a96248a5b1c6f116c526ee211842d091926e615a8fe52889264630185e8931f00fc96645d18ba215c42bb8c348ba330842b68c1888e7094c819415f8df60df483d415d9ec62e0c2e8815d02be11cc2be8c2a88e70dac0ad84730aae26e42b8898f132209924dcc9b9137609920aec15d02bf31b44f489e528b90576265872527fe3ddc0ae815f0aea26e44dd8c5d1fce1bc48a88f930dc117465c194910ba152d602680510a11401e4ba86e7200d3e4e7d480511f25401e4aa900713a13e4e1718f931f5152b67bb84cb296a440ca5645d19ec62e0c2e894c12abb15f42ba8c20a98355645c145d182b61742a13c555094611fa2e8c9e513d209941aa8871181e4d1c5ef8a870a9e17441749163159a4034aab8c5e8ba32c5489388750f62303c37382fd05a60ca48ce94c103c231942d986f30ba231a4a1391c518592e0e7b18ba1170615d45ca4b838ab23d8c5d08f850afa2e0aaadc2df0dc155660ad95578ab24fba895c0e922554bce02892f2aaab10ec23483c909214dfe0ad937eaaa7132ca5a5551a56a1d5c9af554f838654ea184c2d30dde0ca4184554d86c2095c1c6954b8cfe32e2aa4c54720e5448e05a90d32245506e21d941aaa8f108420355458d7e1cb2a17c725285e14e2315c4c50df218aa87dc4c721f54f2e06293caa9ef02a423e4ff18b5619647f88832a74f4ad4a7b93a6a00b40144375543a8ae36c48b3554190ee3474892535b8dca4d6a8d1c25706c20ddc65cccb92a821afc8d155419fb61af465c524987124922a9fc6530e5954f6171826306a520a64148f80a41319fc81195390fa21af49045515887a5452a9dc37b1f1d4f9e3d8919ca693023401751c58e4a4f9a890c377234a530c9a4872c9fcb47141df482f8cf2194c39588770f4a0acc41791211fc954e687e8829204554de23a818908f154c6a988f66aa6b3c1c2de8ed2aa67034414b946ca21b0d6c1bb90f6a1e70f64a2b90f3221954c66d89456a00b3dac802552f8a763e12a96c57b2a5715f45f155298d0a1232a93c27f018609eaa4fc445293d0b2e80d94591dae035c16551758a1a45d21efc43b0d0a12dc334848d0ac60f7c810426b8c5a09aaa92cffd170145c6a628405220a45c408a9002a7871a2443a880510ee1fdc26383d9264a161c272432d894a10ec342908d091a4f0c1ef9368838b03040e2832caa47131c1ec854309d11e0607181230f01486e1ec921b22cd4e2636893890a014dce1bb93729fc73f8c8395521829a3f12a8fc14b109154762a78f671b621ccaa73c5f529cd546e16383671e0140360e1900caa331beca4255178d0e3eaaa50c14b1f8b4ebc7e2945690932124a50440188021422a8ac6692025544e43b882525651a0e379868284d709ac22e46838d0640e2a88c6f121b52e7e7888fb91dd52e3630686b097032e045c6857b173d543e2468b938846101a5c0cb81172615d45cf4b818ab23e145c0857d173d40e6332860d25ae42a42e786b120721c3aa86c0db059d3f8e7f19444aa1709cc6f555098126058296fc42f25bd428e33386f121450b9e27b8f5483bb07741734b9f9ec62e7aa83c6fb24554bc69788108aa0b1bc439b55038e1213ec37055019e1e38bc2708f069e370ebc78d54ff9ece0f6490d54e38a161384a7154fd8876) (ReplayFast.packedGroup 6 0x36400a8108a10f00ec19382af01ae421c8084d61992e10ac13990ad0c2e05ac19781410c8a1b740848183002a0d4406b8d60a15b42b41398c97085616cc2db832f06624b04938926b25d642d2938c63b0c661ada856c273192e10ac31d8633215a42d4359926b81ae05c4935836ca16b469c6ba836506ce2842856c273192e10ac31d86450dba18cc856927121960d4430b870b24ee42d435b527788560cc4127803b0c76190c06b86af26623e9c2485271a15a325c139842b0c7618cc30b870b216a1adc06b817124d7458c9db50b5992e09cc01d80d9202221044bf50ad86da325c127827300760c9c21585b30662185c6b082af01ae40448248909117624f4770956c9ac3325c139803b085618ec32286330d6e3b8406c8d432022358415890ab11b935a663e8d6908aa35ba770c35b282d374632c951c908349c46624273992e09cc94088409ac3325c8d3842b0c6622ec1b68a892b3a28146ba484190820db46e88a8890830db46b083671af509ce64b91a70856191436e8273108201b403292811dc24c8c1a883530626560c1aa806500da190c36d86dd0daa18cc36780d101be42f40c3847b037e18ec2d986330d621c2c2d492772ad231845eb8c03206719748194ee1992e10ac8d38273108201b403281bf0db6191436e90ad01a2037cac981c306a20d4c85a8a79062603ec77081870e1616a2856c63b0c66070c53c84bf0d6d210642090ad192e4edc8d3842b0b664a04198926b11b223745648a8b123e5612935cc9706620cbc8d3842b0b660ac49358d510c2e4122935cc97234e10ac3198ec705622424ace8d50a15b09cc64b91a70856191436e86331176564c1a983132b3a3b8666d819719e5210636e839722c63b8493586dd072e3b848b18c97085616cc8ac815b264652fc940890513d627344d6895d03d22102139c42b0dba09cc1cb916321963b848568167192e469c21586331a1a56761989200a15b18ec31982c3215a565e06986b6a87f31d467e827119f109ceace8c970c8a1b74acf835102a6055ca1f9597276e31d467f827319f9565e0a98157287e325c8d39597085550fe2dc85b700da50faacfd59d192e469c21586450dba343c0b383530626565c03680652b3d565e9f081450b6618ccacb824f0c2e480482489091d8e2372acecc97234e10ac31d86450dba18ccace88bb116e564c1a983132b3e34346658ce103560cc448f8c9301a6034435b559f8db61b7436a86330d9e05e485e80cf1f464edc84e559d8dba19141a89593917649ae45b9322992f325c9358fbc99933324648819f19c151b6121821ea61f338c673827118e549ae64b926b1a1e35ec1d98d62a4d70db4935904b109e325c65a91a70c76190c32286dd0b6a16dc98783532b260b145c280d701be42d408a946d25d21242ac9c24d28db33cc0ce8d0ca61f32d436e834126460c74036946ca4d70d5465a91a7085616cc8b19323297e27ac48289cd12ba1ba432c951d12f5325e2da85b92b3a325c11f821f24d60db40b39162a4d7567464b85b9109e4b0cac98645244235846e8ca051af535862d98a8924d62c5a64bd59d01b6564c65a91a708561b7418e8d61058a564c36e842b2b3a0c748d38cb5109e04e481d8d612b3e036c17e8283261e432c6e8808120ba325cad1ca052b432a241ac8ba2992f102464b8d751a3235646978c9b1ade10c401b8233039a081405f8d710f1e04d43a7559f81b64d041b64d6186de06fc32286dd0b6601c4160824d074a4c8c1a881791ac228445888b1715161b94a9c559d996a56742154dd193d624146e89094ab3b1b3cace81470e21567631d86330d6e1accacdc0dd240156666a78d2504e23212966c7e907e549ae5d1926b2599565e31d86330d65564eac9842b0c7618cc93992910d69564eab795932b2b1674906559388561b3c38786af1f79469e36785f3234e1c3a69ac5b50b6e13f42034d139a2616f469a55918c8618cc29d847518d24182ac7c54b0a9a2eca773d03b1dcd56367c092051469469e2f98633085618ec8d386b2aaff1b94abf506f8a7631a483751a7855e0c9c8d3842b0c66421c00b958ca10f1b742d98909139e3b841b2836f210e20caac6c42b0be65052ac4c1c3078155fe87e883306ca2842ab9d0fd26aa4d7aa7bd32306a1505631d86330d62415406f9010a34f17cc695c42b0c7618cc36789ef13d61ac43598fcf0e1e415406f8d2a909f1b742da85b9063e213c8d34d039a0633e29ccd39918cd4b361ae8d189a4f349c1388c86a4d7319c0f48a88a0df49ac2a0906ea4d730e42a68bcca4c7190c31994f6a3d709244c7843123d531a62dc85b72ae510ae63485b30b6a49ac931957f0be6433c385842b2b1a50546d48d8d0b6616d4966953109ba36bc2b19588a82b31a493592632afe093cabe958d2502436c58b941515115636abf926b0b6616d4867842b0e16498c2d98b11180e436c63383651b5236346bd84dd09c236bc0c38cc4a1b718cc36790daaaff49ac93186cf2b1a1c34abf8db2ab1b0cbc31d86430dba1b542d985b50d9e27344e78c631b6642bc28f8519187e0f3c6cb85df1a7e3dcc25780b10921562e16a835f05ed562652385b30b6a2f6c5ec939715cd351e65984e11a8d561e31986cf02fa05fc39f5263a4d616cc2da92631952433c385957d085e561c0e59266ab0f))))) (q (q (q (ReplayFast.packedGroup 6 0x48bc6c69475215d49d63b580a2a4e31b3c389526f8272072a92ec5b30b6a1b3c25b859d219e1c428f0c5b30b6a1abc5955193862a47828becda509ea3362897c6590dca3ffa6c8cdb32ace3682669cd9109de13cc6694d919b2213dc66b50d58272455284ac04d01e2356a69ac4231a69421e36d9033809a01442824c09a3263164604853d18893dce025912e9dcf10b42914d838b6a16dcaa34d759ada4a4a6adc5b90b6e00ec9a44d51847e0a5c7b94d2b810a030c05145bf8cb616fa693c29921a5327617a8102992f190c319818908ea1ea2546c00701452a160718a8492370a648be48dd86fa2a323a2c6ed0dd229fa25ac6330d9e4e821d0cd83032e0664647422587420dec11242738d9e1c3c3888143123d089613982250b6612d2112c27307420dbc2da85b90e8a08946938a968e8b35d41d0836f04e618ec32286cf054a327438743a19aea18cc36788dd192e3ef46bd83a103021cda1d0c2730b660e845ae8b67192e356c2f986e51aea3ef42da8b6112361b3c38881470e8a2d94abb8a2491bb09cc1d08917123618cc36783550e7223745b34c9784e616cc1d084b596ba4a4425a8d2891bb0d6c6d68b1c8e8b18ec319959b0d6d12d651281e915a90e8625a874506da237425a8745074234ac6ba8d51192e358a6a8cd5100ce3b9c4e14d51a10e18cc00b82731ace35443678d750e1e1abc38886db0dba1b542d985b72402424c0a192eb2b224c8c42c90bd031236ba695c74511ba421c1398d67096a0d541d08d750b6616dc367870f0e221abc12686170a424bac8198d2b1592354482450338c8618cca9b4d2b8d9e35d438785f31a562b3c5558dd1156534ae6ba86cf0e221484387824d0be618cc00b82731ace354461f8d2b13de25fc8198960a10f35d4816c5b30b6a1b3cab5870e9acf16d42dc823f044134ce0a3903a992f0ca454548dda10e35d46998d670c7616cc31985b50d9e23745088b1316221b94abb8b150d6e3ef42ce871091bb34cc46e90871ace35d481682730b6616d45088b13162255fc43b882524522c5464b8c9d2ade3ef46a891d6992f1b3c6868713192e475a843c5f31ab540b60e18b0c9b07332c0d58c929acf1d146998b169ab735d4ab84d45aa8220ca699cd750652358a696c257205923761d08a010b662b246ba85b903f6237454547459aea1d146ad84b504e643523a2c7451a2f18cc36787368e8b35d42d9832916221d142b3926d15ce49d45794c9d8b6a16e41218220896b12d46b38d751ab2327468b8d2d212a36b2696cd751ab232744828dac9a2f09cc1d14c9d809a013c6c144b59aea16cc25a801d00ce3f0c484810905dd12d625a890514220d646d68adc896b0d8c1ab88b71b5a28d21d0c5b50b7209cc1418225096a0e8469982031aea356c1948b12896b327494884b5040616d42d98c631aea2c4c54188dd865207a468b44b58dba191446e835106aa327415785b50b7209cc14182251aea16cc696832906d628445898b11162e094c33e828b096a1e8a46ec5b50b7209cc141822524ba0a0c13985b511ba080c4ec9322993b0a0c6ba8273210e49bc1d395631a8a49441438c9ca4df09cc14186450dba0e9c1a950878b6a16e41398283044a49726c1ccd1060234ba693cd3f1a4e360a6bacd75210e1b3c917870ca4d74a8466152699a0a33ec2ef8d0ca33f467c6d9525d874e34ca8f0c5b50b7249728d3c4f525dd361e6c385bd1a3d421e6ba8633210e18ec35992910d62037c125827323c216cc8578149216a41228cfcd3f0bbe365a46ec91b13ba080c46e50878b7216cc8cf9086a2f3092c9c650dba4de32b285acdb31b1a16f46945087a10e42d46ba85b31b66363469485bd215e31540a48ee6a16b421c2da82730b72092c1108d750dba1b542d986cf215e147c28c83cf1b6636346948d3f1b2e177c2de8c62a15b340c68650879aea16cc6d98d8d1a5235542de8c65057a2a026e8c6eb1ba1351e6a38d4ca0df33149428cf49f9f3194a1c8b149b5b191436e94f69aeb35d42d982730e1616dc97588410be629546038b3520fe2bca6bac24f04e605041994d6180ea0cca6a8c63b0c8a18cc1619597054d349e1428d5499bf093c2d985b50d9e433c66f9270927b4494215d4a9242109ce2dc85b304e610ac3678fcf03f218ec3218d27127a32d442787450e1e1c4409e8d3524da1abc6a8891f01a212426a8c6430b6618cc01d89cd116e24148bc81e91a36257249ecd2704e61b3c31987391ac20dac198842b04e618cc31d86b120aa16cc3678fcf01be41246a88327055e1ce41aa893d282a24ecab68904927b2424ab6893c9ac3349c6a88327055e1b3c139863308561ce41aa87370b661abc38590db03020dac9338b9918aa55b45864d5188561b3c1398fcf116e22eca0a86af0c2e1c2c66f926721b629e2693c5b90b6609cc21586cf1f9e07e431987370e7218ec359861724da349c0c381811f7a1c2cac1884114a934ae45b88bb123d349e31986cf0e72062439b4d1b9a4231dc22a8d1a992f18ec31986b51aa216cc2dc807701b207e469344b58ea220ca139c4b513de09cc64b842b0c7618cc695959d01ae49a2695cd2b096b09cc64b91a70856191436e90ad02d6358484384b524e249ac6ba83511dc112d6035803b097a12d483781851b59421e1978141085618ec31990870d6a) (ReplayFast.packedGroup 6 0x130c4788357294d1fc61ce804d009601443f88f99088a26bc2bc856f13364cdc4e147f180a2012c7cc84450f060144026857b0aea4cdc4cf47838afa15ec4c145c59aee4be22d8c3c500c21f848dd83f287d3107c1f445378066010c94145058b6246b414043a987060dd455142078cb6492a02bc08b1b1a1b6c36e85b30b720ea402b8ccb02fe05dc0b2817d19b232ac07d8cd109c6213c64780bd040e333c66d91a1199a16f4946420780ae02fc05e8cd523c2333a02bc3a900ae022c0bb8d0e80af0ea4045805700b63634103816502e205cc6568d0b01c6138c08287730fd2141467e80bd0196324c68384871a0a0f1427b83f28a0b022c67f8cad1b1a0f4c2d985b92342171467c87f11925081e1d4808b0db61b7407d884f15a21b6c36e80fb0a0a0ea401d8057016e190c2d985b902fe05f4ac385370f0602fc05e8be70b3a10b452491a123c2081c47681ab19e123b66c683d30b6a3024830844d24c63f9c028926b00a2363407184e323a623b46b582f51a3d29260d58ce68f07213c0d78c908a0b0ea401d8d8d0c861b6c32286dd0b6616e42db85052342171452480fb177605fc0be95870a6e0d443c18ca3191a329464d8c9509c20bd44768ad715d22bc401783610a8e02a451b4783875214142e28a49177605f40bf85b90b6646846c680bf17ce47843c18da7197e348c6b88da50b7a0bd493c4be7835633ba3c1c5b90b6646846c6927b1b0647843c18cc1195e4a1c66184dd17cd1e0e6c683d30b6613843c18d951ad6347c6c3928c8f07038c3c14bbb81162b461d08ce0949316e42d991a11b1a0f4c045816502e234246568cf9192633fc27087f185ea02fc5768d0723c242b22e2c5b9075216cc8d0808b00ae016405b86db0dba213c07d816521a60a642e245058116141467e8d09195a02f406580e31926341c2438d050f0713d43f845058752190c36d86dd02fe0594ac3853701f6213c2828783194613d4524478389d602fc05e8d4b1a9a360c27a8d488a0b016c2828a49017a49ec3c14a499932327c637928e8a0b1b6c02d83f10a0a1e0c05e8c8d01c61fc4651484f807616e42db8f728fe3016c6c684e10a211e0e6c683d31a9a32cc6a38d4f01c641c45f5854117c50ea604580571b1a0f4c64480c30752213c93d8d830f06352467e8ccf1a9a13d43f8817b1966351c07191d3014229223f8cd8d07a6190c319847d18e6353a3c1c84f075249ec6c18bbb011602dc6c683d30b6616d48f08ad10f060bf46b38fa31996342468692691a0a13d4613478395a22eec64480b9011602dc3c18d511f46324a3c1cad1109e47841d4927b1b062eec045805700b6016405b8d8d18e23e8c6848cfb24d234141e284f507ee1e0c3f8800b255d31c65688bbb011602dc7d18cca95a3213c8f083a924e1213e1d48bbb1912030c05c80c5011602dc6c68d0719aa32846a58d9b1aa234e47d18d5d109e0c040e5813f197a4a442708d2105e62b421d4cc71191203140458d07028e2eec1d44c71816e2eec8eb8c89018602e40458c9319fa121c04591e11aa249a46868d05199636341e986db0b6616d428484f7184f309c9488d029777322406180b9018a022c6c683d30c8618cc2da8c7118f231ec2ce8d830b2e332c6498cfd1a0a342c8f08d5109ee1164934847d177531ee0628da098f3368436d859d1926121c2844c718db6140c64480c30172022c6c68c7118f232046438c7b1996166c6698c7319b1321e6c685b51a12328c6a6859b23c235446698da51a7611645dd4c819b1a0f4c321863308fa166c6874c7b8afe030c05c808b00ae016c6c685b30b6a31ec6498cfd1a0a47846a883c509ea49a41fb8bbb184e1fa41ec880d0a1d31ee6c6859b19a631cc6d74c7998e25602639c45909ba2e92638c5b50b6e4ba48574c6fa4f6360a1d4c0b70395022e060808b0752068c6384c05885a480a1d4c0c1011631ec94491e1190e02ec6378d5118f2121c64085df180a012c94f83a8980b36342d985b5007e27142de8c7687530304045819d18e5022e064808b18f6363464e83d3192e35bc05b891b075235fa103c04f1ace410c427408b8176329c243863318f6081c0b886cf02e61cfc6c6804b1c321b6c3218531212a00ec0458fe701c235448f085b90b6646842da850919c633946028cab195e32c465d85bd0bbe13dc6134ce583463362602c05700b636342d984e3020a1dcc3bc87e90fca33945f88c050a8e0f82672cd8d07a6361c94d8d1299c7068c66d420798f64784103819d19e5081e2dc8c7b0b6646840458487016e06746a88d8d0c76191436e85b519ca338c676929b039a4bac2ef87f10e960d4c6758b810f2a08941c68206a5d70a6405a51e1885e4782960c3c507e531ee0638c7b0346333c84a819d19cd34561138239046a3452950c40d20394a76208901c9a2b16cc2dc81f91a29349e0688d26a4fb4c143ac50f19a6e464c93e501f81ca1d7a120c4bb2af90886127901e843f18ec32285b50b72090410f82211f5e0c4406f90f0a4ef106424e904d0a1d31ee06380c118f5335e099812519ad015627a80549a6f01240238d36a2fb28f45e98ae5179e4e5c5e84d93870644ba680d17d1b253276064929c8b8b340467c8d5119f60734070808b019a32b436d86dd199603ec18181710b8a33fc3b98c9c9d6f093c75b4d8d9b1a)) (q (ReplayFast.packedGroup 6 0x1042f188f512521c5c37985d511fe23f42f9888f0dce19dc91b45e38bc6229c13386ef0c3601bc036803f008201c403989290de617542eb866d0c02243444c88ab1162153c56b8ad08bc7186c2f18671125225049b08975122919c630d867110a61f14a5785e313961bc4498890f213626c2487c5e31396186c33888530f8a52bc498890f0e462682487c56d0c3519c62f186711396243c30d806f00da01c403995050abe268c2b685651361243e32786670cde254430d806d0076010403882cf139219dc15e86a11e0e11546eb46718c3600fc02089290de617544a085f31491178e01f80411f0221dc41f882512d619c437985d70cda178a338c96b0c3601bc036807100e627249b0890e8bc71ca4133861b007e010433885e30de617542a785f3149225524b5c06f00da010403880730e2e25ac487c019121d178e31c86310e52186c036803f008201c416786710de6175430085f31492401c4e8836f20ea178a524c6771fd125de8938db11ef5099e133897580e201bc0368073003125ae1b3861b06fa19847c086e910ea3ffc3dd89c502be07fc29749418082272c38b89de921b01044538717115d099e133861b007e0104486896f0e2e1bcc4ba85d50be6226c33b8fe91fc24dea133c61b00760104524896b121a2eec5f389770dca2fac4a0826708fe25d424c889b0cee4b425f5c83306aa1964372803d007655244b3819302b64d6c4904be78c365414333889b12ea4d844744bbb949225ac29d86890aca25da4b5c96b0c35292630d896b10de3dac30d890d0df648ac30d86730cee19ec4ba89730a5e180c25686b10d7218dc14b849293031d04524857d13012bc6457852f1155174e33285d2952b0df454a4ad7803240ba2adc66f007601042ad48e386d6238a2adc43f0ab611f2569c2ed09d127661ec81e91dc927060228ad2937b07a4a7c421ba2c60b74807821b10d526b692b8f7a935310ec23e49978b5641424bdc1af1bdd186e862861a92bb05d47bb461b8c36245e4bd88b712522734482806d007e01c40f4891713ca24ee16782bd1da5245e49489cd007e010433395050ace3bc44ae472384be1c8a30dc97b120a1bbc01e803b13d61c6445b8369137a27342d581e90c3626b44d485591276064c7da899706da13148b189170e02445a49dc1e906d2052c0ad893b05aa095ca6f887c935307a4330836912f61bbc037803d007e01cc4e0854b0e6621dc68e8f7b226e25742ae8e2709c2518c2918ee88c3722dc0f4866106d21c64377803b0082131c2a2873310ee347489291370be625749b4861b1352453448b899705a61c0488e49bd920a22dc377803f00821c5c37985d513ca17cc300957713b126a62f991c90c3526164988929126d23b63308d2c8fe31bac86146c1920a23cc2b688f08c3727942fa89d8898722dc2b888a2885744941ae94b086730b54377854f0cbe0ce200cc7f10102130c47686c1088a3fb44c284c3002a1fc404088ed0d8204642158559073a265c2228725007e010429a85310da21b7c00c8499095a279432a89a9079e276430d85d5139a0f642fa8f4709ee398a30dc9e513b219d430d892913d61b9c96888b69353052c1ce91c922ae4f6c385836f072e24ec2d1816710ba24144f586ef21d900663498019091a101c8e493db0e16167a4c2c7f10102130c47686c113260e744ae857d130a251a4c9c03b0082509a215c57d088a1b042ac853529f6052c492838f113e26a44c9892913120f64477842b1ef526a62a78f70930b130c22287f1010223b47f686c0925b0f647bd46c1935215f42ba898509963ddc7c288f30dde157c360924712991b064de853b0296197c0ad892d071e0b5419cc35f0d820ce24d4c39d138215cc4cb8f771f0a157c265839d13d61b9c4d4924712b926a61ce89eb0a76052c32f815b1276241416a835f0e6621bc7cb8375067123b63f88081073a25ec3f8808111da25ae2ba896a91db0e743f88081098611144bd857d1fda258a261c7f101020e749658015098623b44d4857b12f615ec1ce856f138227ac373854515ae458ca05893a8c431b24310886f22812b5e2a2839d029605848ac825f24420d540b388b71ed2169443784a310324ebc4ae4ad18ca640024d4c39d0fe2020426188ed0af615bc4d489c0949315ec2bc899693531fc40408929002a4b2ca278161098623b401e8041073a15ec49d897b139a05341ba8e7f1c3e138c1ec8e810ac22572494c6f529d923b61ce89ad0afa260447689a9289e24a24d4c38f11e2228480789a50f9b1f3490848ed93520e744d6900f134a19ec37b88f112ce1bbc476892904be48841aa88a10cc24222476c38f05aa0d7ca6144c38fe20204020839d002a0dbc1cb84c311da24a44d6857d0aea26044ce900f134a1bdc33d8a4913520d6c8978fdb134222043a8871711e24b244d34a498a322922476c7f1010215ec4764a498de2501438847a79fb61e9c8a348ed873a15bc4e0897b073a0e5c49d803b0082241481e895d0946158c23f44c3872e0dbc3f88081073a1b4436b86db098623b449d856f13821a4c4bd8905029a40f48b2895d206a4384a34887b13d6472c4f248ed8fe202042bd84c38da20e5c01f8041073a24a44d6857d1302403c4b389a5098626842ea85d70be6199433588a1134e26a4373957689871bdc4b3836f0dd6) (ReplayFast.packedGroup 6 0x64036803f00e209dc1668ed284ef004c01889df056a0952133c0130062277c12a82b5002623fc45880130062277c12a867f0e360064036803b008201c4129865703d20b244e58f071bae354c379827704ce214c4ab8451108d09de01f804128861754327937884b3115c782408384aa094c33f88e5123a429c1c687430f2d00c600982550ce20e0412c82530cfe0ac434e948d110a1e9414588ff051e11cc00c904b007a00ec018803f0082130c1aa8ed31c5e3c1c6eb8d5310c608cc13b80b9010604b47ba8451014a1da43bb87890eba041c1eb81ee8d3b19c400988ff0dee19c400c8667244e23ea338c25904aa0ac41c0867f002619c437b869d0cce24a400c904b007e489c76981e913891a7634a89d5128214bc9af81ff0f2e1e845cd467184aa09641b183810d2a004ca46888511021e743e2935f10ae26144a085d786d6130a12cc259002622c4261c66722b5096600988b1111e199c1aa825500320e0491388ab1ffa22043e2885706d6225212ac019117a09541b1888c84ab006400988d712522344020825511923cac1ec903f118d095600c801311ae0dac00c88bd0026235c49488d1111a07a432e88c505aa52bc7cb86f11181004e00c85d70cee19c43608013119222f400c888d1f0221dc412879d1a3a0da4444806d0d2a01c41648653007a00ec018803f057a48dc968869d0be6096412a84c311a207a47bd8dcd1c460f5497180ff0ec9130e01f804127ed004e4508671008200ec2eb86530cee130c15986c1113e14eca5e8877104a1a8424c91ed003201b40098575016a15ec9d9899c9143130c2eb88a126ae194c33b82b30ce21b0444f853b297a21dc41286a1093201bc036803b008201c4039843f0aaa11e43368575209d22862eb8677098619c4360889f0af623c42aa857511e5227e01d8041282611fa261c6710e8215ec45088a7113e264c26148a78ce215ec45093590aea228a30dc35f0c351a7600c803f00821a7485385f327ee2342360c6e30dce1b94133896e8ce31b041c085750bae19c44a688e5114e22047ee8ffd0df2254c4a3857b2212252a453c5d70ea2472a338c5d70ce222043a89457239623a2338c6c10bae3f747fe86bd0df219c44b1898d0a9e2604329801900da004c05a868b09fe12647f146718ce215ec4658973114e259a465c8cb134a45342f986012a622682465c5750996232c7ef89b4919719c4453c5b529591b0633885d70ca6006446388c90dce515c2a7886f1ed60e0c8008fdd11a61be42da88cb0af652b4467467180321b0446388c5117a422c00c88c928ae21bc7cb86709127194c3e146c18bae194c36087c386b6186a360c6c10f860e042eb892128ae21bc7b58877104a1b9c32990011fba2e0437c8925256617cc8a6461b871a186a360c5d70ca624741c6932f11c9178e34089908baf178c2eb889a8c37096caa545e38cc2175c00c85e3119223a433f86e906d20e0487e90f710de1be47b5861b12c5175e2eb85e28ce3484444645d7803200ec02087170bae21bc7b5867111a222f49b488c709ae22322ebd4570dce1ca487e85d7002d19c6338948d0c361be4477467180821c5c30d948d0df252fc4c4894709ae227a30dc61b0dee523230dc013003201b405a85750af6186c818949f1369186e81889a48bc7006446a85e310de3e5c47e861b02ba15ec4d3461b871a45222f1c8fd1f0222ba101c20302bd175e334889889b70b4c4cb44d787b2153c4bb4309916224a44534267807e010433685d680c71bec1ad94848033099c30d871b0bc616ac37584db00c6006444788b112ea224c37d837d05a6157c45084c727060c2444081ff26f63ff457840198bc6136c031853b0d1221d43dd886f1ed6135c30d806f00da01c403988af26f6006444944d78c361a54447836512ea224c1be815f225e07fc578406389b6099c2f1806f00da00f4020807100e6135c0318671111e0f64aa1854f1c720bcc78e80190665018e2f184db09ae1b04031861b111e22bc2fa91cb115621bc8e48f6b26f6224a360c65904ce1bac30d9531111e0d943968877104a19c401d8041113222bc23f849929a919c601d804126d22262031c6590e52099c375861b00de01b4031803b008217cca98888f06ca1cb443b8825113211fc24c94d5115e19a490044d789b6223c26d867100de01b40388073115e006426d82670bc61bac2d5861b0e3601bc01e804100e20ccc44986fb06fa0b4c1948fdd1106218426b8f1e8ce322c42adc6672a09136e037806d00e201cc00c85e30ab60d8c33881e904ce1bac2d5806f00e20ccc26d86c1297e242a360c267007e010477844db84ce186c38d803d007e010426d46718ab60d8c2f181e90ce2099c37585ab0c361c6c037806d007a00fc020807100e60064199891309b71bec19491171c4a136c76a467180da00fc03886951275156e2f1861b0e8201b4038867111fe237c16788fd057a243c472855b12221b02487c267008224361ec8f0691bf01bc036807100e6006433888ff0de2199c39c83550c3601c446f890d11f619eca5c88e2921b180c84746718bc6099c30d806f0076010403883670ce223f44ba833311be0df489788fb0c064da48a688e511de43cc28587148ce3099c37590fd10de3dac43b88250c3619dc914923726f623ec2f991c911bd178e133861b007e))) (q (q (ReplayFast.packedGroup 6 0x1f143a8872f0d7e21ca4efc03913be3ca24eac0330072150c21b865521c6275256bc5cf21fd2b46076939c93d7183483249e5864e1c524efc033007200d46f281831c71275626393f893a30bec746827e939b1b9c2a284c727f2201c3fb80330072197c8b049cb848e20c24e4c0c3045641a4695421fa3ee0bd43c587790205004e009821e84e7004c13949c5802641124dac0131b5926c60099414934f004c66f49a5802631a248fc013123d268e00992f2924f004c49349a180263fba4cec01322e11a0e00986829327004c81c4991802651721f1c01307c509960098264931b004c9b5444980261122268c01309a12626009936e930b004c9c3498180264db24bec01320b925e6009905292eb004c99349738026410a4b7c0132589222e009888a92d7004c7cf4871802621c24b3c0132265258e009917e92af004c85c4955802642ea4a9c0132161254600990bc929b004c808494b802630fa4a3c0131a612136009884c9283004c7b2493b8026400a49bc0131fcd219e00988669263004c7d7492980263e9a017c013005d0206009808080ab04a402a425988b20962492c4551b8116c620585b09243377c1388edc836f004c2169036834b3f540db81a51ca1247637593c2922f197c7f148c58092231248ac71d21f5188e36f8fa884d7188c135471b80921c6a489c727221d243e32c935a921b0d74ab6490b8dd2562a482c42f24b923fe2dc955a91fb1baca9148fb8cb653fa47ac65b243523561ae88d491e7196c90e41038246040a478c0e51b1523be20592c0813b111c04e48e981a24baa10dc3970435239611492f491c716dca8a43d1899a0f42146c38b0519237e334923c8c4b1b9c31248d98d0a4c8246bd26d1f612356376927e91a71ba49a548d18cca4d12467c65724451a5e38e869691970df49bb409b8c86026a464c01308620934698410381c6040a463c31521a1231606492a09183230475581bd1c0123060d481a71c1d22f675483ad1e3122de3a887c505aa481431183369163401483948af8df24482455c01326fd229e3378fb2914739bc0d58e1a914306646f9489f913e150429e8978913f25a42a589aa913718c431b84909133138c071812323a52256032801b0159223e6e48ebd08aa3ac2446cdbd08ae397a444c06700ca072a42bc53d12fd214e251883b091e483c8ea4847a036129421d86850b6e16d4974848c8f13004c80d8ed7049a1294342843b211a1234a3480d11f4e1b3c36d851d2126140a282c1cd0a091dde0678fa28ecb004c96f471b882209f2360c03324f91abe123924326a51aae2098039019204c43ac469d878a138c9694671806602e43a745d3865e0c72239c0130e1a4264127910686470c8c8a1831e88a3004c7cf86af1ebd113e01a80331b71110632b94188857301c16a830906ba095c60381e90cba17cc2159551156611043d9879d04f64d741578c0f0cce1a1c359444185aa301c37682f7064e3e1a215cc070cba304419a897d2b1a0d7412b82d503d21bb432e887710ea21bc68e879d0f623e5c7bd827b2a4e562c17d833d082e08dc096901e86131bb41ae8257085642041d5893c859b095c1ac93f285930b2475583ab1d3d0b261db8f1a851710541ed427d806e45a2130c16902ce04e4078811721aa494404990cb1f0a058204ec26101660272133c0130102410c126870e80e7004c06f8f9f20861c3a038c6650c1a46f2037c013009a411a036cf3d1bc6115479b40418dce1514863938e807f009c2208feb24be11f201ed51323950066318874a802f1ba4a5e40139ec6004c00b89e5007a27ac00c88d900da472c43b8825256617cc01f804100de273437985d480df004c00c88d9007a27ac8e588770f3a4d7c45b406d80263d8c482401780de00f403688ff0e32006445e80410e2e180c47a801711f61b9433486ab0cfa2394447825305620d9c13e8ff108a23c1a037c06d00de006445e904b111e0ac4789406f80da006445e803f008217cc03788f52096223c158953480df00fc02085d280db00f4009801900821c5c03689eb11ae272c3a386ed116255449af81e906c624dc3cd83990f62467448a406d80821c5c009801900de01b40388073202e23648248267116d09de90881e91f2e2302133c6e92ae509567808dd704ea3b4a01ecf630079020e376913a807b004c48b403b8cce5442018d2cf21221b82009c255007a09dc15a801900da01c401882cd002600fc020803b0612223c3289535274d00ee12a803d04b60cd413b82b504ce24a433f865706b20c6490a879710a210d49c29445089e126401d808312a100ee01d80410cde11e201ec28b04aa09dc15a801900da01c401882cd04ce19fc00980410612223c44a82c9007a244444d890d113100f6451836b0ca200f401f80411d9238a477e82f30b7a070c8e342c98de201b401e803f00e60d548208899051e228c260849b1c560bd4766428f8de23de2145c25504ee0ad413386f1003201b40388031059a0a2c1aa836320823de4472806d007600fc03988f30982126c6ea82751d990a2e00c806d00e200c4166825504ee0ad4780826700260a3c145836b13090a3e4718266851709dc12a82b5003201b40388031059a00fc02095351d8d09de00c806d00e200c416682671252095401f8041139223f44578ec7204a54d2133c2670062) (ReplayFast.packedGroup 6 0x24da691c1ad1ce519c63388f15076a3be2667ce95199e3a72203c493091e110c2034d1f949e07ec2dc86e08ee3009c203426f8b7a09bc312467187660edc77f40af8ce21dc40574d13809e08fc0404d0d819e49ba682d1551cf1340e74d81971ca906960d28e0f1d56067c72e4a71809629c267dd2cb01592a5e1c38a9699e73a6c78083b31df533be293855099db012c066808099bf109c66f4ceb838e07240404ce79df63a6c1d68f0293f30af415a89f899bf036466f49a993521302672c8330dca46221d8c2af0761338e7428ebf032e39aa1d8d0b3076a0ec474f411181c6044202ac04500a9337e965930099b73b141da8f3499ab012494e4b5f81a62d7a667c3b11d49046e078811a847b0a8411e4ccd81b21302355c7750d5532f633494fc99631bcc7c54caf889a15a2656c453256132ae20992ec8edf18cc3218478822f1dbc08b4ca39de608ac77d4acba32e02b24bdc23b2839255616e89548edf13ec18b400d801a06cc4bd400d9bee06e47224005a0da1384002800d0edd24864908acb1bd6114c6f34acb88aa115c7a849219e9a37a422c8f5884ab095456589209943095c1ac90830eaf1d5c4674c13a9ea1d2a5afc42709810cde1b082570cc2551419b49938de6264a4fac2bd13e92cf628c85a69633195441287f708b6539434d4a8d8b46167c4e2c14501ba1d923f1c3ab214d0fd6330954c83e7012c4e241f1878a1f6c3f191d107e9016608187790ed61e2c0f981f100b22a323fec41d04764bba000c4530826031424e87fd0ff61f8c6b68001258d07560ea81f48923190c31d84908553008c05a40998126026415445c9806a470a212c051084a3ada288c5c903ed13d627a80e30a2122be16a83570dd222ba54fc1e9214e41f48b34a938aae2d7a540c10b1dbe065c0cf8df894ff3abc22c8dc694fb29f42b6857114ad29f6537856b14c529ee37d86f70df22cf2538c0d1010127f64a089fd184a15e461c4a67809e090c04043e987d2525c1f74a5b8dd63e349d74a4f83ae07ea51fc2d504ef0d7413b4a31895e12a40404a1f8c6e18c40258051092d283637586ef162127f62bd8c12908f0d74423433f85b6095c19f4839810620e47bd49e584ea16f431249ad9cf23a1434c8e8888572bcc52a842b16f525062ba85730ade3072495c58b0b123d5a1c8d4730e190e261c48b9916ae0e14563438987122a7c1c88b1887130e341c48a92922b237455148a98c0253aa432c5f313c9211e16a893d242217cc3e487c70e2a34743d883271359206e2de84170bf90a7e14f84830c991e261b5828e8c4b3d8c540862519451d163c48847297518966668a710c4a28c47b18ca1150118ae34284fe8c4b3d8c5408cad0c5618941b78f631502283440d8a7f0e8a22dc1af88812a323ff450f8a7b10ca212c4fe48658c4a0dbc7b18a810cfe096c3a1886f1955206e378862b0cce3d8c54087370aae328a315c62b14fe29f489c8f631502206c52d86f90cee32bc886462b9036296c312836f1ec62a041478355141a0b5452786ef0c55206e45488811036219453f8911147e4324533814d275e293a432c8a911021d443e2862506de44e48a9892b10ca299c29d93dc91533d8c540862506de15f452d857b14ce442448a46259152333c6588a310c4a0b744a08a671ec615ec54049418ab2056c4a0835299633d8c5408377196229fc1ad833506da3c9a658cf63150232c42be8a5a99633d8c5408ccf0af643245334cad8aea29c248acffd14f5189648a8a7f1ec62a0450f8a0d0e8a018c51882d306fa1bec65e8a670c4a293a48ac91514fa32b46588a30995b24542eb8a7c922b333c7b18a81143e1bec1be8fdd1106360450687bb1ec62a0450f837d0df60b4c1858cad0216296c8c88a4f122a299a667ca71199b3d8c2ba8a80997b22a44554cbba80e24aa659c4ad0b4d32c6851855b14ce159c5278a3f207a2832657c6e7149d32b6087830a995715ec2ba857d14ce29c452d9359219228fc527945714fd328e2bd8a66994315f49ff8a5a993b4c4492444d5805a00a426a485f83fe3fea264c37b05a61c74264810f10be1ee4185430985aa0c2264cc5f52249325e5439579148d1a8e32a849b0d453256263843707b2459c64988350b0e1fe422d4c9387b243048b34c918aca29e239dc73b0e7a1b4c8b64c8f8cee095c15e837706b20c6461386c710a24f02646c37d0df60d6c16d88cb234a21bc49542098dde0b54315400f801e0822643c07d2225320673584551b85265e6e58eb508aa3afa44dc4b1058602c444d86b687ff198c7ec431585aa265a111c3771fb63dfc8b240ef81de042210ec23f062a01bc11183ff043931ee06292e0916f0d7c45b4c7989963ddc39895528edf4b8c22a876e98e716cc37986e098e325cc9eb4c6f82e63e12634c6f10c06425c92093df1f0e1c34216814900e530fe1b58568984f095c33b82bd29324e125f5c5ab05ea0bac9d585c28a030fa4831944d0a012f9e21b95490a8e48e2146c35b05192eee10986071915267621784c0888f1a2c9ef8ffb080a453410c82430e62255c2239105092e10bc069909f01011cc68a68ffb04860864202868b27be267428094c5022a04f449d89c5092d0a36329873110ee21bc43d87a51f2e1f641464af186f65142413c71d104d0cce123833290e70d6c1bb8fdb1102)) (q (ReplayFast.packedGroup 6 0x150c52d433f870e0cfa634cc6f1eed30263338c6891371a1c44d4b638caa323a34ec40b0d392b461c0920895030d6c9b94111824604424efc24703e9110e09c903a87a3110c1e846c189be538a039c42d00e51a3e03e92f08c47030436045c5818a1712284c71d1fa1134639284d088df3a1c0da8f4088c33c0c0da8e78875f34440ce8cf683333b0c0ce8e86819b386c76181991d0d00c66ff81a90346396a00ac51d0a3600543858709006203346c88dbd1f0a371c44f846102fa05c4055894d075e3eec5404461819a00c400a870b1f0a362c6e343459baa3cfa066c031002a1c2c28e851b0d2a482c06680d9199a24c47c2914d075e0d146d7889f1812060c0b880a9233e13f449b43af8e4e060c0b88de4868b0054066851d241606940b88df6819b3e1401880cd1cc60d0e8308dae819b005438480cd06862b42066c0cd06871c9c72740cd806214749058015034a0c3c0669060861f3b0c0d18e6e834b1c2428e9503061e3eea066c51d0a3600542538931241600c4384889f129a02040c692a7048e1e340668487012602d4284862302c2255c12f81de819b14749058031031a146c2538015113e0204498870b229a1c246e28343068213e463883ae817b38e47184031aa0a18dc7b780150e1600c405e817d02e237e205ec031002a541431b8631017a4b7424940bdaa0a18dc31880bd1a2e1c84384848d068a124a018c0150e122d8ca8286370c62345c390870b0a3a146c34a920b098201dc06980cd0dc200c4847830f0349033627c91fc802b033400a817902da37da066cfbf002902f63908d171b85005605e8171017a05f47da80151c92005405e86950f52392a00ac0bd02fa00546fb84fd2572033424740bd817a132c230853302b60db2230c0bd0996541431b8530817b02f400a846120c23c7c2378167199111be0c692dd091e13f44514461802a1a543908d172a0a1bc431886371c96123496e834589f206343c683432a11083e8a88fba817b362c00ac51d0a361a541aa920b1ce2005406c925b199a11840b8846f015211347c2820f0d9e379448980b50d1e02041138df709fa369c4ef80bc841f39c434a851b002a3334230925b015211bc0b8851d24160db410792971f7a244a107c72707a237dc27e8e6b0c76125a00ace710a3a482c00a8f851c91005628e920b031a398c25380150d9a37640a98157068a0d0446081f3090e4aec05a9389041e36b200ac4a71f0a398c28e920b031a146c3878a67002a055c1a18345068213ec9ca80b5034900562538695002a34b430a93a91c250ebe6f183ae9ce3146c34a8b630982034c7254e6b8a3a39aa106c20d06410ea61bf83a89cd701347dd84fb124d393e390836c9c27393c1b64dc596c60db2664ccc91e2102f67098e411e3e3c4470d8f55017a3d426d3cda71b89384e02480431c2502f609680bd0b61371674d8e0f1b89359e0248d669ccb18f432384969cc748bc6a946158de61854387489f913e25b44df8545133d397e21493069c9f10b4260866f1351392e3908f8721ae54145b186310c6618dc31c8493092e478c202957a9c934184a374ce78592339a722c48f210a37ce321863b09250d0e39383429bc314f4626443d9ea610f47834d8ba77a475431a8d8a9bb340641b64dc59cf238bc78492b11e0d0fae86b842907d6513253fc5b70b6a190c31d950e911f29fc4474dad8c6218e41524a7f9be629fa4fbc2b5057a27da5e7d2591b5a07ea51ec347074524f65b78a3d17ae2f3c572837712790eb622984571b8a37641d68de09c87390c0ce81a31c91390e73a81af1c9d37de6fb8e77035e39426fbc19d1bed38f60b683b090db1ea443680ac9c73069c0d18df49c6339440dc8e009c57381c0de8f029c530a7c04a4e27818603147854e258ca64c6ca9f4e23a18a0b1a70fc4370081386620b84111e91383e09581311c6137e64d6819d1b7137de0d18e4a9be7115c2298dc49be337c475441d583aa172c3264def98e64ea26f4c1490a4502ee05d80c11b6d00c6018870e887b1a647a643eb88fe19bc86b847b087a0faa6f1cc091b4e378c7894cc9876e3b0a4a8c6cf0dba1b6c4a843a1874233226f2c36d031d369e34a8da69bc73bb42ef8f089bab1a647a14dcd8e1e03b49a94dc78ad2371a679c06904cd228e4518e8687630ec46794ce381ae099a540cdb9135a065c6718a810d3239c20d6cdcd1cee39440d68eaa9b9b373474181a11c9537360cd90dc9b9338bc72186991c79371e8308dbd9b7a3d626e1c6f115a136f678886991eb9225637880d7112a099a0cfcf111c5e138c783400d801a36f46fd819f1c95370621684c09b7b06640cb8df49a9b03441334d039c420edc7184a819a0639e2450cd4d1502228476f4dbb8c1602026dccfa51d3536c61a08952813713fc04d84929b5b00b497f4da7a8a627fc2a089f89b2b111421d85689b1711fc8f3843b0852235c1e4848c9b0f02340564d81a45e35726bfcd5d030a1dba6b3c0451cc93576319864308e9354e319864308f924de36e86db126d0e7e9e3839e9a9b2a047244d4b88520f3497b411b827a046a667cf9b23ad29c61268a70873f452c1cf46718ce2333a6a4c24d2701005600a92cb02c1351e3b492f89a77194c32b94d29a7304ac80f4d31806a00e40198dba9a5b009c9dd4d2ba15a50fc312493781f6) (q (ReplayFast.packedGroup 6 0x190c31986cf0482494c13342418c7618cc35986b70482480225dc3eb03e61ada14dc1a5202e00742ba8224841f069428d801d24da18ec32186330d9e14742b4820f0976112c4ae41a5803a069432185b0834b005430a801d0c76025a00ec1a5003a157c7c241a58ada007600e836b034a0a6c49982c39ec6300a14dc2c3202e069416183550a160a6c2ca8c3714ca1b9c33090891a65165628581a5058615ec14dc3551872318453c84c70a8a1b9c7b48875100a13941e9871718aa0f645eb8669094a10ec1078cbc803b0b0c14d851d0a360db4378855b07d606040ba801d0896179c247401d809a012c00d801d02c20032282c04b00a2123a164c219005d0b0e0d28015186a0b0c2bd8c5e834b0b241b581a4859306942828595202e15d40d2851b0b2a1d4c16488790ade34523a9c7272975179e27e800c8b2b06942ca8015066a05722cac1a50536271c7fc82c6834b069480b81a50587388c14d41a58b2a0db42ad81750536060428e851b0de20fac0d242c185820b0c04045958536165437880150ea647142ba82d1055e2e840e1837506aa2a1c2f382cc8ea700546474595802a15b430a429b9ec60a6a282d0670a0915b6a318504853716542b690a30b2a141414d85958ada146c3a985951a621d4c1b5851b0ada1d4c2ca8a3f0aea30dc1c18cf710de3dac7fe8d33a06230ca67bc355228e46048ff4a3f8a3615b43a9857b0b2b33dc1aa836b0a1628fc6268c390386152c2ca4a3f8a16131c2b78c610dce151476b8a3e9a6315d4499c57b17dd1d4e3a9856d0a3a0db43338d310af6267c4994d318aea1d4e3a98cf7980621e62b78bf88ea715b428e87530cce21e42b789c3126521e64d789328ea715b428d83550ea631845cc940d18711d4e2858cf70ade31340e185958d0a3b5c8a38569179a21e43a9859509324c1c38b8c4107b2374475885f323ae033c99d4d2d8dd22baa68acc4d179a29bc58184d7188124ce34289330d65344e5e383d9187524ce499891e9a2319a47f94cf78a963782663c37329b928fe5eb865f0e6621d440284e507a60f6438b8c5492bb247c359456d802a15b419a815d0c2915b651f8015198e1bc42b6855f0e6e18dc2d8456d802a33cc999895d0ada52245ca4cf3981e2e846258bdf207a2c52663c5050c29323e2ba8c8e814f15d40534c8f98be15bc6254a3f8536271e00a86158c2a312c4aec575186918562bd856f18bd0b2632486f30cca0b249528614912b196431247dd8cba28fa282c95d1f090b2603886f30e2e43d488040a78af630d200ac0150592029c367851b0a3a0fac6f940a7802a0b2494891e11b1a0f4c85a91e10b6616d436780a708960144237d19f138d0a7621d829d283506369dc818c85931a5400a846f0de2146c7af82c907d7012c6a642c98d2a0054237851b0de21f747af9019112a0b1c16490c5034a05d439b850507d618dc49085b117ae15ec5e147dd9ebe036c679950c88df1f7400a8d33059211bc0b881751b163e148308ec303523d02237c0151a6637dc7bb87dd0d2a005416484fd058e1a4c246843b0ad2418423747dd859200546998695058e0a6424784fd017916c626594948a0b4b642c185851d7d0a6e265843f29290a46148829b0c99112e28e807285931a5400a8f5f0896483400a80bd01be10b402582c888971a5400a842d0896037c09e8d13009a25cc27e91df0876483428282c70d263e64059829304ce1b343698acb1f7e0c74953818c8a0b483434a8015085a477c21d844b027a013427e80df1a2625cc235850504ce1b4c18e9389004652ac05a88c08a0b25cc6888dab1ac9112e27e8695002a10b48ef843b058e0a647cc42c9890e51c4133420faa6e15a2053c42d0d9e1474009870e802b00540538181041e05d467a8d0f032e3372107c0a7041e364400a81810d2a10b46c68039245e18ec32184eb1a6a061c8fe844d1aaa36cc6878cc51b2e031c68a8e1902561f72107c01502ea1a5400a80a7195210c4abe8a670b6618ec8f5870b030e06246b18d3f1a5233d466295830a09029e00a8181014d06960d2800c822f034c6e040a7802a05d405387051bee005427d820f0e16147422585690e42045c164444f92764f62225c04d0e4a47142248fba841f029c00a844b0e0a13ec2b381750a3a0ebc107836c83e307cc05e41a5875e323a053c0150302147428d80150d2a112c27d84fd034a36e466381870d2a36e48ee844d08ca029c7568dcb1d8a3ae475a8e0103e2351a053cdb903e6089c756844f1b9638847628e9b1d723ad406181f10b621da40968e9f014e091c99c4cc79b8201dc0698e6512ba1bc47c391b9211d1f76024875900c21f743f08d2c8b6301242d841a58d2a005467b844b09fa331c6e080d31cca06947c3895d92ba15a2663c6950a36005467b91dd089613f40c384eb089a11ac2328d99198e36b46988d57034e06a47038da71e0536b66da81a7035238746d38f429a6338646984cc78256383c66381a49a6308e406380491a62473c3a787590ed21fa43ee8d2d1bce0af489f4d999b32069c0d48e151e76369e06984891c5134b61e291d107ed33de00a81751bf1112e00a81751bed1126225844899cb345c664cc711b5d0b261648460991f230408bd1f1022d31c64d29060807f02a401f45c5881a171248ec547123931be32c8ce494b7) (ReplayFast.packedGroup 6 0x1b743198d8b06a2456c8c7895081f71b7436d80fa909f022c68380cb19f91d6e6c685b3129225941ec898a82d71b3c388816b0b6618cc2da86cf0e1a41548f0909d219d12d606c80ac81f703ec42783a0833736341e98d691ade31f464d85c51ad505ae3678711193e05ac0b785a082d736ec0b584b5193e04a6367870d250205042098fbf021204a40118fa1049e191436e83510eb60c440cd8a33940a28cc56d475b85fa1b741928d9b00ae18ec31983a1170a1adcabe80b505061d6c69f416b993e36341e98d7f02d63efc3d483a09b3734a41148d3e99ff33fc0998d70993f15fc64f8cdc800b104c6c68d711ade31f40028cb69a4341b46604c9f8b5205cc64f4cd79b1a35c48368cb6993f15fc63bcd8d20de36a24a8cd8d1ae232dc9428ce88253335c09440438092010c64f44139b1a104c20a8d9a8dab1b540278d5123262542472d29925151d6e0238d8d00721d643ad8d6d0f2a081447280071a424b8c63b4dc19b1a36946ce8cc1000a32126ddc5a9030e16a42bf8d8b831233766c68da9082a36346d48da1198a001464448419b1a0f4c86d44f58c2610246c683d31b5221046cb8cc509ea3372685cd0b19e2065c66c4ccb8e1a2a3438841299a1204a46654d2380d601942604ca3a16a560c3124acb9596328a68acd15063d066e6c5819b1a4639322c6cf331e621634797419b8342066c7234d8b9d42395c0cb8e7a805b3f5c46681f5005a0f9a281c45510f111ce08c811d005203cc91643918a0e362c2818051072211ca66ac22f19a936e628c91449b6b1bc48ad801d0e2136b6256859e9b5718e483c4da78d0a41ec35b4d998a06362c36f8966880300bc4ab840092c7141c02889629b171b442814d839b1a330467892851b49353620c849d209a35326b2c601196135861be86fb20b2541a304c6091b7523761bb88dc9a9b10642894d4780ee3582276c4ed284934d60f4865d04fd30263408c08971b19945c64d3380e231022b6c04b00a215b226dc4db18312a461588a5e90770e04a408fc117351b1e1c0837d1521136e52b8af526c22cda201c70109b50b26a1491b108060b221bcc3790cfa44a2305c2b104a609ea2f5d2150d42027c21a94f288ff096c1c686c687fb475423f8d4110750fa634583fd0c1217a2109c60b04250846108860b0bd50f2e1e583e8917b181445e4d31827647ca46ec38111b934b638f82d50dde462a68ad39b064933de79884f31cb1333620d87f2990f1bac1034c0d90661cb4330862497bb1b9c6964b058dd21b9458248bd87fa50a2171c25f0589098e45e8f2683bf098c17181de979f373c22a8ed8815f010c0574b798c76360c24b4213842646c231fc6370c7e1ac2576c6d10e1d0d161a28f028ce316043384acb845a08dc7764a97817602e4700476f9b1a0f4c3b7492b846e08e478b4611a762448a1f6c61112560fb2308c92b1d81183e308860f0101298621393a49453013409d894d02391a9e24186ad0d4e4c7a4d0c93125fd25c606e8fa2927b180ca364933891a4cfc247420d8dbe083248acf332a163c42148c2910749225638386e087db161c75f407f87de0fb403f92ac8e7f138c71f46719e1a162474c4593a4322f3a2c7c6e715e5143654b891489a7563ca748c10875b1b9c37286e915d90896330889483b718e4153409b813626d41d6850d01361b3c319873f044a36340ed8d711ae61374600893316e90eb64d2809a873f36bc6d4858f1a1d026e4fe89a101350e2653c818f8afa296204dc18f11d61434261873d0cde18e431b86310de21c849b385310a6a26041f684d3071206542c987a901350e2636f816b021201ec6438f5f028207f4a0f867103be17cc4b88217043224f41cf8389075a01b24a0c5ab0e3e0b549d58f7a8a1b14344a045e78de245422c9c5e7199a008c2c9450d9342143218ac71f0629152e1ba8b1c8a1b063c2a588eb0a1a15d46168b871852298c1ba936315f114364758571085614340e18a6114523a9a530cb9d15ba28d45d081e906c60af47458fb91d2528a61ab83591421164e03c807d0212254a2a5c4c3031f27f44d0854b231e2b2c2c98b9914f20dd40c78c0c929f194c33b91a28b272b2c8c7818f0afa2f745bf418f9d52052c0cb818f026e39622a5c9fd1342164c0e18ec3129e0d9c1ad854b1451253e0e18ec1129e1434530494f94a60d645bc4593929e3cca2c1c5830b25323e33d8c838cc2468a61bc25d2a2d24ce4998be4981b21246014bdd86ea15f452c884917c92b2e611857d18c126ce5bf857d173125764ae89b2947f1b4438649c7923e1c3240dc235103526ce76185891eb5160e2c085850b063aea4b6c1e100e125762c085851d81253e798858f1d51076ea3381db173124ce4578aea91a7234c2a5854d175d234e5ee8549181921e61798271140d1d4e6c6845908a6320a359cb9506ee317a2f3c0d91595165620684131e8915b63428496889710c421686b885370dd445b87d32a7506961c588d2803b007436d94b5034909064b689b307b2253a0d2c1a5003a345c0d2801d0d9e147428d81810ace090414d83eb089637ca14dc63b0c661acc133c70b1f79090600e8d8d0b66005414d8bff041f31441ec8bd2838334a46d982350382206a0d2c01d0db652d400e820f134a069428d926d0a3a09041a1420f803a190c2d8820e8483)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c0398147003a030c2ce8ee6818701cc00e8a7e80e742bc00980730d9e271438840738d9e1c44009817900e6004c36780db028a271c95b91990afe3372039c073215d022e0c0801280e701cc2f9801324e606040bc8d8d07a6357400985b30116030c3a980a917562b7c51b907f06123b1c0b38b1f16d2458c55240c39b1a0f4c6ae8d4f1abe34946ce8c850a063302054cc9b1b19022e0be801280e7093c00989a70c66059c0bc81812a0a0db44c584f4803736341e98da11b2e322449085c5194d004e06186cf00261c3c8f0801b0087012c6f9401b81861b3c009870f23c2036400d80431b1a0f4c6ae86330d9e1ce4664404381861b3c009870f23c240b406c86330e72022c6c683d30c86010c929847904e6480409e80a902e624da021c0c32522006c36780130e1e478406c86330e72022c2da85b90b6e01cc28e81430ad22e4c445804280e7030c00d86cf00261c3c126808b086240b406c86330e7218ec25d8ce301c205bc7df83a08037030c36780130e1e09348f0808b086240b406c86330e7218ec2da85b70afe14642908b930976338c0cd89b51465004e061808b0d9e0524385824b2502006c21680df002601cc4d18d8d07a616cc2da90b508dd006e094808b0e16006c0b5808b0e164a0406c86cf0292030c075808b0c661c2c31d86b10186092caba416b9a1e18ec31986b11b6636846d78591136d03ae67181408037022c28f81290036052406180d90d9e4e748c680eb19c60642094c01b011603643859281030a050200dc0d90c66022c061824b0e1605246c683d30c86006c0b592531aba10b400981f30496052494890cd02520b3a0b5c01b018603644c241419b1a16cc6bd8db319122794694401b8036030c0458149219a4a4406c863304961c2c6c683d30c86494c0a08479085a004c0f9917902530b1415681288283030c319808b0292433494880d904961c2c31d846d0d623f4c86581288037030c0458149219a036431986cf0e721c2c00d818b0282165c3af9178828318cc125863b0d624e046f9401b849620ac9dc801b136104a631986cf0e7236341e985b31af6331469490b515b20bd458740fb946635ea061c0d90186343a070c5b90b6e15a4445818a81b30364070808b003a36341e986cf01f636046a991e10e1e10b46f484b7256d03ee070808b003a03ec7f28ce481f7022c06c85210d9e147c1f5801d0282190c5bc40d98252022c00e80d9180a03ea094c08b01c203ec21680d9003a3f94291813d025236341e98d5302e2498c49b41298116007406c80e11fca18cca828c7101c236ba07dc6330c7603ec35a80e11b1a0f4c6ae80d92a0a36446d788d303822ffa07dc0d90116007431d863308621adc654852281b31b3c06c816b0e1e060c940812881b3022c07085b7003a190c2d98633028205ac06c84b9096605c4367870f0116147c51480fa81b305ac367870f250204a42da808b003a050428f863b01b221b20b5c267011505062d280e1830e038200ec5190039038636780e102d605048f0870e82d70384367816b0e1d07066c685b3041d05ae04581c102ea05aa0e0c63b0b6618cc2da929104921adcab2416b81c2022c0a085b50b6e05ac00e8b930087010c6c68d0f1b4234a46628cf51ac608cc355828082d7050404584310d9e14841f58d0f034e329a0a0cfbd01c305d407041299b1a0f4c2d98ca281c3022c0708597085a00746f440e181161c2c9408d8d07a6190c31985b50b6e038400e8b9321e20624a9b81290daa34f46c680391a1e36846628cf5191204ac6554129a1e2022c385863b0c661ac46c6803907a616cc4278d911a5607046c683d31b1216cc53a8bd318a24c3c68d83d90b7a079469c8cc281c3022c28c8a7e8087010c6a88d36811755bc0458141279e0384094808b1f7e46346c683d30c8618cc120847d1fea05040b586cf0e1a54143b2906101a62282120c1290c66022c0c1873d01c203647fa814102d61b3c3869055073e093c3b2842500de421c4c3889f1a0104a604580e1030a4a040c386450dba0d440a086330d9e1c3482a873923c2004c5198d8d007235c46748cff18fa34646a18d2f082a09c402389c881c3022c0a093cf011605ac6c683d30c8616cc31985b501c211e409492611fea3efc68590610ea6156c8be412981c2090431986cf0e7204a40454241830e022a070c08b02d636341e98633030a35747fa95050685022e36d808b01c205ac1cf82410db60e7c045816b032a18cca82909514162102120c6cf0e1a478431995051b1a0f4c32185b302e211f412089a520c2369466084e124e6566452646db8db6343a420ccb719ae038c668475f8c8616e42db85690ada222a36dc6cf0e1a03848f0808b02ea030e0618d54811731dc1cf86330d9e1b6c39c80e111ca36342dc86cf0312277c3868cc523c2022c6aa89511a123384420943f19f21054072889d04621d7a4a8c1c318ed030e1da8d7a8117022c67e80c318e91b6e070816b0b6616d4367870d20aa47848678ed70d9e1b6c36e942f0ad103860b58d8d07a6104c4a88d5d24c22b6c0708dc10ea62ea464dc4dd09c632fa070cd8d0b6609044d2863302e2356c39e80e120c234846d24adb92a23fd46c683d31aba05ac6c18d1720c12546933895102e633724a8d26712a1262e32286dd10620d4a4a8c16b0c8a) (ReplayFast.packedGroup 6 0x42c00b85590a7619dc01e86550c1252f443b88250ca619dc2d384990d3617cc38a8331065e28c232ac6bd0dce21cc5b94609a97a2a544378f6b0afa182201ec6530cee156429d803d0dce52f454a887710de20947b5857d0c1245642d384990d1e1a82304c2ef166e0e1e59e84af0c9a453488190930c1100f629d838305b64564556803d15d10b6e597937b11021d444218a4a8217005c085855917220dd45fc8563179a515c4378f9716064844537410b8ab2005c5fc8563179a515c43b882518960b6c8ac8abf16060dfc08592b285b7156400b8c4b169a0dec5fc86e716060ca49098a6e84e31a2c8829233080a45bc267893a802f15ec00b85630aca14ec16d827118222f845d1903d162d09c61388bdf16e2194c140427184e2197c21b86a70cbe10dc352865f086e2b741b291cb1f8a21dc43d814b033a06d43fb87d91bee3b041df8eab06263efc3608d0284e32ecc32f8270867f053437382d506be1ccc020886f0c5a44f216dc0170ac6159429d833f17c22ecc5968b710dce0b6c1c3814d21d10cfe00b85650caa2d9c6088ba3288e208c81a833f1511195600b853b0cbe0e8c32a82708d4f2e84352c14d06b6010232ad521163a0dec7e283b9833a3aaa138c28116f5005e2bd85630aca14ec00b827122b20ee45f08bdf15561b9c32994bd10ee2094a709444877309c48ac80170aca14ec2d38499086e0b7439383b9162e1bbc25784a9129a426438a8c730be6081c63343b98b4e10dc32f83b9162a15e41b28c2d008212bc254819d03662534700848705550ee63738499122e3f14a2b8a8b033a06d443d83650fb24e2c1df4271802e15942b1827117c22cb45ef837b0dce2b9c1949213148d09c600b85590aca409c29d85a709321a9c636827116ce0dec32a8437098e2c5c377832905a61aaca0193af029606bc352835515120af41dc87d50f7645ac183885f18d51aae377881f103a1fdc8b5845b18d60f648a6860118cd1a9e00b865f086e3f14a2b814b033a21dc6fb8ec10fee44ac3608e208d4b1c9c6cc8b3f0da6424c26440178aca3044607801722b22acc1bf8af3007b00f4085c86526a1005e60785650ac62ecc608853b166a15e42d38bed0c9a042c1bd8af3002e1ba48e68875033a1eec5f386c306151a3e4fc8abc8ce30ad44fa446f822628c2171c2e308dd1936283848701791916a4d80bc800b00143524643800a34c231dc00511290c5e0028316852300141484633800a1a9a309c005186d179e00285e6853b001414e45c5800a4b522dec0051c51075600281d48b7300146e145b7800a373214fc005053d118e00284628b6b001448945b3800a4c7a2c7c005124d140e00291c489eb001434744c9800a3eea25dc0052a0512e60029012896700149964491800a3eaa23fc005265111f600288d8811f00140474479800a1e32237c005249d117e00291f0889f00148fa4449800a4762212c00522a1104e00291fa874300148fc439f800a478a1c2c00510210256002809481db00140764373800a19321b0c0050dc10d0e521937b14290bbe5a383831ff90ab65f88d9317e5005ea5e80170b1d0a061ad8cba84ef18e432086b084cf099c1384273888a4f62138cc2f0af23132133c57b2995090637386ca84231b4c388420f8cfe11fa0fcc67f10750706285867083571bb44a0419b8dbe11220c8c505089d030e29e80c2831736e46da4187813e2a5a054c679015106161ac8c2682d71b446a541418d1a0842094c45f14c103ee32e827681d71bb45f540e18e02132206cc0371035030e3758c9481530dcc7e3408b8dd6324a02bc1392415010e5d5912f1759006e07190708027037c2168972800b190c0028d8d07a6010c319805700ca01ac00d80130b3a022c2b689a88117006c00980430b3a015c3199505000a012c02681651fea227c6788cd903563292021c0430009015e009801b000a05ec29d863b0c8a1b742d986330d9e015c045873902d20d4417380a9196a1c3c7e191e105de42ac47c88e11202224445f82db070a1b941b088ec8153022c009817f0186006a02bc6330d9e022c39c808b0036191436e801302d20d4402b800505ce05fc3b7817b0b3236341e980a925220bbc473890111220d846b440a9a332004a00dc0eb00261b3c3868005210e0144026801b120a036200dc0130afe03840028051009602a40bb801a815303846c683d31aba00140268051210e1d6c68080a9128a114c6d040e181c203ae002888900250386002908700a201342b180d999a61d6a002c0d90026565400240d9aade036400989710009036606c86cf1995036600980050b364834ab78013000a01ce2cd8970800b001403986330e7a26d407d400580e626d40098005028e166481d8057802605ec0bf80c30b7218cc2d981fb00ae1b3c39c8a3281871c2c9408140800b0014ab740578ede36341e98d43196e346463e8d6910f2356202ac57b147500166c683d30186357403986330e7a3324367870d0026269c30b824f2a1a004c0618073136a15fc367870d134e184c12786330e7a104c2d985b901b207e40028d8d007228cc7df8f011ae235ac6688d191ae6015c11884dd00a9036600980c30d9e1c344d386131b1a0f4c6ae87a90921030e367870d0026269c03c8fa30d9e01cc3198739002615fc0bd89b502fe0016519800480e7)) (q (ReplayFast.packedGroup 6 0x146e2568b3c89f3186425b861719d6133e25b851907fd12de28c84968157158c05584b70b3d02ae267901b0c323e4c055894a899f406c306856311bd133653d90f687d70074389403989f613e426684cf09961b5c28d851d07d6007428c84eb091a18dc325843b0e72235c83085691eb23c447aa8f511cde359c2ca80cb11de00e43f587e11ada18bc113806102464e74720462f8a3a007428d8ced122a367c6f5450f89be143a311ce05060237d222fc45f1f950ffe1ff85a289b30ffc2d0434b8cc20d2c9aa827a892f0134850434390ea201443b87f71a3a131c2a7865f0dce0f648b38f6711fa4c948b084e5046a106c9e5411f88be047a161c49716be123215fc2c3012302445ba857d0af62f94a488bee818f2d8c26c409195d62934161825701222ffc1ab8bfb06ee19dc5b18cb91752406460040918e3e2fec0488f630cce300c52694af04ae40d4a828c0917fa16b433d90190abe18bc5d4843717dd02466008bdd0d2a0d5c16a8bfb240a21d4437887b0f623e5c3ec8cc7018e2cc41b8832928223e3c88d919d05f202441dd40c785aa0d5c7cb8cc7155e0e741a18c02812308c406382bf0ef602421a1c35b071e3dac4658ffd0afa2cc45fe8f61080a2f92111c5ff191649649814055857a0ad44f98055218a291a02ac2bd0cee187407d8055144e281c2bd8a3b0996187c50a86230296088c37b83428c4715ec7bb8a3a8c3f0b541ab83770cee0ca44658c9d1ac21f449f143438e62290202ac2bd056a27cc1a1872300a90d0e15e82b513e61a545228d3b140e1ba41b291cb10de3dac1a1821b2112290230ec4eb07990b26a1480510591178651b84d98cee195c1ac8257030a0af488888cf07761a841df8233083604c431143cd8afa03ee1e68ae116d60b547b18bc107262efc1bb86f10a1a159486b80fb14710f361c98bbf0f1214321c9c5e103db15ec5da850d0ab207b45b5838f27de2e94a8f8a3883db14342bd95591769073616e815f8e2e31cc85483cd279904361c986fb0e321ba4169836506521a9435590fd10661cb4397861d0c3e3f6c6b08883110e04343d887bb10c21f648ce82f902be3e3c11881cd03da13648d691e48d570e4c37d887510f61eec3ec830b03463e3a352c32906ca1ba47b683bb0c3a48c43e9463d802e168207dc0fb177118d61ac83b88a1b2edc31a8bbf0c7a2f0457083650d4a2c8419494410fa61d4428646a583862b843748a39073a2a9c326c37f2a7118f62ba8bb68b2319dc15e865706ee095c18c91a910a24f242c886a08c6b2b845db89490c7a2dac4c886348c7b0dd41ab82d50ade2ed42af8a390ab60b345de8f970fa20ee231ac56f176917867b18bc08a1b466c5d243b983864f221d7c3771799098e3f382628697198439642db86ce43f415e900a84c72374286410b9b560a9a01ec4310c7e26ea013c10b004e005c29085190b2e156401e826322b2558429d834b05b60ebc1b28af90af22c0a1d7cea9033a068c73e91551cb10b6e329857b0afa0e0ca968af50dce0d9484482db182d0d2e3938175058e1932131d56109a900f6013801704c614642b185591ec60e941a5803d1dc20ea4793817507520ee4741403d8a7615f42bd803d16f9098e01380170b2e146428f85210216158c2ac839d04c614ec1a585e11dc235f40ba83ae8bc3191c31e86350d9a368ca968e5f092612343738d8f07d602c41f894bd1aae020443b86990282495441f85e10af6344a131c39d0e520d2c3528ee104c61c242e2836d0d4f39641c2c1a31d51098e77083850762098c14c947a8d4b15ec2be8bb516fa2d8c52b464d9bee17143828df886970d2c67943858e520db2085c559004e005c28c864d1ec6165c285853b22320e142b1810b0d4a2fb460e8bc1294237da352d183021e15e429d8bcd17f21b9ca5e8df710ea05cc352410b8af6042a1c2c385168215e45a643858af60e12352c80519021392326c027002e156428c8f6309ab135460c857b185913562be85791895101e1c18322870b15f459b434b8af615f460c43239d56068c72e4027804e14bc30183ff0b2e490435c953320f5009e01383ff0a42147c28c85970ab20c8c16084d506961a14203838501a218dc05a87712a510d2e16e864d02ea21ac11f834a8c9b0b74324953d06a6345431c86410b8a1c1435844d58582405c1d284d5080f1a1420344d581a20faca99894d0da60c72191c6490d721c14385891f0b8a0c8c8ac82dd084a0c8426a893c8647192435c87050b8a1c2c30c90170c9a0e94191464d8162369a013c3ff0a42147c28c85970c9a0b04013465595562b9c5ec935f148d009e342840701a229c405a863f004e2e4ca94464d87fe165c35c8521123e1c2c80b8da701620e9c673460f8cca183c358460986ca0d9c50442178f7e457a0c8c4cf042e0642237c65f0cb22f121ffccb3002d0e1e2d68784851b2b5c639403d807a1be4146403d8cee21ca00bcf630aca156400b803d189231341c38885104a158c5e586770b4e12641ff8a6c870f0e0c7fe857d26f6311460d8b4b04262cf4237864c85df2ed4a988c14851b0a3455a42db956a1a2c4178a568217042c4408751297a1b9c16d410ba6f615f41778b2f16462cdc8a685f30c0254c45a2403d8216005c2ac85630a7600f45e48bf50cbe1b9c1c19001188615f41c38c18807b) (ReplayFast.packedGroup 6 0x46346f6812b0ef2337c4628e168177013c702804d1bea36dc13a821f034d014e0278e05045200dc0268df5024a014470a80530816049c6db80bb04ea21fc3ac821f08b235b46f68e1b252a05bc6fd4127834e013c7028229006e01346fa812500a23854033806500d201ac095877919f623142268e1708da226470d40e7809e01346fa862303de08f407381731bd9039e0c18db7006607bc0288e1500420964700818701ce10442058e1d1c2246d40cf8e0281cf07bc027804d1c0a37d4093813501ce0ecc6fd816d1c1909660268df502c609260d78dfa830705dc0c18e010766383211ec01f00d246346f682f3040b07d470141ef80a2385402684f71be9067e027804d1bea188c0cf81a7a31a37b20cfc2f302e71e040884135845a0c044e0412b85ea040a02cc27505ea0162049c01d1f35017e31f95288017024c74d805f0016069c72a400b81263a6c24580931d36017c72a81b91c0e033c11e8e2f001604ac26f91d71e1d04ae0498e9b00be39540dc8e07047a38bc071800b03763c0c3bb8efb24a20a847768301024e2b2c14181651bae04143b9877d0efe1e3c3e78111041613ac27b85730af2176478485511a82121c12c412181aa475a083d3b5076103c600e8522817346bc3f540b78e22374c155405f9f7e38bc01a81390016355c68680531c0e02e493792fb241602dc06a88311e16375c77d812d01e239e40b48f7d1e220c6c97e8acb0ed2017c4bd8f0f07423c4a078c00b1a1a127205cc00b1a1a38aa02fc0b9006641dc97e401b8d8e5082005c01b1caa002c0788f0f025e38bc07481351df6017c985846081e3017c230800b0036395428c81370fbe38bc0968efa80bf002c00d8e5500be03c474d81631c5e04bc78784fd0b3a067a078c12b0015017e00d8e5501e2002c0908118801705cc0058f0f0b3a006c72a805f09fa041c73c819f84c2123a083c01b1caa002c787805f09fa3c2428b84eb0b3a3c2c0cf8f110afe06cc70380cf1f7e38bc6568f070012375c90792b9260d017e0058f0f0b3a3c2c00d8e55027a067c788804d0afe355c86a8e790a4e041c71780352476047401480f51302118418b831b06263bb45658efb1ec6011c0f782f105e63c04769817d00be375c78984571c4e33320f7caf50afa2c0a083c01b026e3952005c00b062238ba005c173020e067c78884df0a16006c72a804d0afe167c5468f13083a07bc27592a90a1e39e440a880f01e24ed43ca877521a2231c78182fd1dda08bc082800b040a0a24141949b1c0d07be789841d01ba067c788801b1caa15fc86a8e79255213bc7848421027648ec01589a0820f067c78884df1df607bc8c28e7902e6041c17881671e0107be0b98efb08ee375c0cf8f1109be15fc3be88010a2a3c4c3bc878b0036395409c80d50aa61654217897914ce089c1248eed1da6011c17981ef254616ec7838469268516560cf850b0b3d154e77d84771bae006c72a819f1e22137c2bf877d10021f3c02d850f09d6435473c819f1e2215fc677844d0f5212760d98e0688ef067c78884df0afe1df440085150f9e1de43c5876b08ee127402d80b90a1e381c24384ef1e111276789842f033e3c4404f801b1caa15fc0498e9b027203744bc849d14ce092473c8eed0a4e3b4c67792930aa60bcc0f7845904ea31ba24ec42f027203744bc8a6704923bb476982f322f6059c12a44778efa20043bc876b0a16067c788801b1caa15fc78585a90832115c09c850f18f613ac682419f803639542b180931d36166c2cc816902fe05ec0c08f0b1e1e39e46eb8e2f1e0202140978461033e1de43be876b10024b8c78392e526323c220cfd3fb11e20bd477d89cb1da5006e0b981a70b2a18bc00d8f0b0afe05946eb81631c4e38bc09180e3033e3c242068477091705a4788447788ae1274a1a8104833f0594245819f1e0e107c00d816908ee4b92317c19f1e0e006c0b18e2f02d23c4426f8f0f085216540b292510d264c1c21d847710a516560dc8e06833f0f4c0b185952a0216640cf459582c638bc091801b1e1618bc2bf81651bae389c0008f110b321654787462f88aa05946eb401b803606e42438e06803715fc2ce8f0f0b363c44784840f003608f4717401b89e6137c00d431186223efc72a431181263a6c11ec163034f06bc73c417381263a6a0b0c3110479024e04981a31ca9024e0df8093033a06a473c8f0301e24c2c71e80f126163c3c2c481bf1c5e0ec40ba8f110b46137c15f409383523c0c317813d034e06747038e7901e23df48aa91c109f6024c94b81731f0a0e5ca8440939e1213ac0d38e07033a39e404981bf1bae0ec40e1834102c205d4a4a8f1109060024785462f83523c0c9da819d1cf104ae098812502563bec72a8e2f01d24d4a2cac4f324ed147612789288687153c39a415f8686057c1fd90170af22be21a1d01702be0fec055851b02be0d944e6854507f615fc39a89eb0af226641a18c288a3715e41c9415fa02e057a10bc701042d057e373871907f602ac3248c1d286653bc5e68b030cbe0d94399887710ea3474402851b188e4f4c168815f18820f6456991668a372f344d78b030d02264c62084d714dd13e6574810d165d0fee28d851909f2230c368903307f5010e56f8365008512f61a9816724410fee38a851d109a12f431f83fb2a51147627c84ad0d71))) (q (q (ReplayFast.packedGroup 6 0xab45fb8561174e292c5b184ee855b14ec0958b73191a2cbc1568ae889b33d8c25b449d82562dcc5b1849c89830dd431a449d8ace2e9a095c4d90256130c26042b3858e1a3c005412b893a2ab4525825317ee0acc57486e906d204ac0f081e900e22fc2159cbf7093a2ab45258bf505661364a8d44ef89862fd226cc49d155a13645fc867f06aa0dac5fb8ae914960ac47b682ad165d136680b84c089a30ad424544c1893a2ab452582b1091512de15f857517f112767fc8bf9093a432c2ba82bf0f1213e45fb449d94960dac5fb8ae90dd212741aa866104362fcc8448bf90d220e5c3a5449d86d62fdc57486e914962cbc19484f906f62fe4909839b0e8e2fd2156c3650dd2292c330908917e6292c1b382ad17e21bcc1c193150c022ab456881c3057e54b428c83fb0e262fd4193935115d10ab62dd82ad092e15f45f18113880a00e40898506892f15d415f448d866e292a245c2c7001500e62028038836f04f40db447783c2233a0b5c16b0ba9007e00f84d888db007c31e43ff803e0ffa234c01f0c1d005e00f8016804f007c0134013803e004a230c01f1389100600f84008137007c04d42c1803e0b020cdc01f0335114600f8ce28863007c675442f803e264a210c01f1461088600f822087fb007c45541b7803e06da1fbc01f11910f9e00f845087c7007c48f43b3803e1a0a1d0c01f07c5099600f82648627007c4c642e7803e1342161c01f12a90aae00f898884e3007c4c04259803e25f20f9c01f12e907b600f92bc8383007c4b741b9803e222a05dc01f12d5024600f88708103007c4b3406b803e255a034c01f1299019e00f894a80cb007c4a34051803e2132027c01f10cd00be00f802e809b007c040404b8ca2539a00fc2710742007c282804b009a01940288965132a013c2cd88a30176153c9a381ec80a3012c28283a1003e014402685070b3a0032032c3a10aca06e2029c66f02e5013e025804d001900862ad81810985007e027806700a6007c49782e7004214ec282806500d201ac2ad86f1098224d4820938d112e059c15e81c080cf013c02980210a761414032806b28be156c33784c0809f0084029804f02b6227a027c01f00a600845c18938803f007c1bb80210a76052c028804f012207cc81a888704b219bc0338ffd0556274c0b988ac80cf019c04842598122014c28280671a45024600f837700a600840a58259058622944248090858715d400f425986ee01444df88b306b244442c8903513c2221c7fe825880a7008429d81b9004209c429d850509460b0c02981ed0a9e25947c2896883db007c25b81ec858714ec4ca89591f0a533c4d542718afa007a0f9d1652222224205dc98304e22652033c55b02ea130a010c04b009a008449180bb009a007c02880670a0e1e0a033c04d0096248c00f85050b2e15ec2ba899e8043007c282806700ca0144010804d00d6058c0b495950396141c2be84a307ce521c4b240bb8a0a15642ae852d0ada348a00fcf63003d014e2a385451289007e00f804b0175007e00f85050b3a125c4cd8051009a014c27784f31ccd06e650f950480a7012c029801f0a0a01342ce81b91cd9061e32d8186803f3d8c4e183b3135e007c4f7854107ee24244e183b3135e007c4f785410a0a1264032806b0dd20b0c18989dd07fa13044f48465297a194c33a8877104a1a6c2f981f287fb007c16183b30a0a0ff42b4846503e50ff630682c28627014402783130bfe17b2189c50500ca01ac260846508d63592161c9c3076626bc00f89ef0a82141424c89cf0cb21a2443b8825195e25847c989e929ce0b0a00fc3b3135e270c282849900a2013c010806b10ae007c2b389611a460f9c4bf84370cce0c4c4e78a0d07b2439c1038ef71e92266c2ef8ffb13b9007e00f806921ae22ec0fa8909139e07a477543f780961414033804d2416248a1d9c44513861414032806b0ada1304a31857313350e860338065009601340e580bc8627007c01090d70dea159c9be43118a9e0afa161c051009e2774155c68b0be10a2618c8851149109c62a2896484b3178c4eb4249888a14c40b494d08487132c3928c7283e719b465840398a321a2c8a68ffb048600e4a62813d088e1c1412481f31cca117a124c48d0c8e132201cd14d08623fec121868b27be0924040860309f600e425381f3265602f2124c4fb202900e63688039091d044e8a68ffb0486125c0898a3104e108f6163938b001508a65488ab88383070478685851d2d087e6a082c2840b128c1fe41ef880a43ba0d3c6ef0ed9067e3908744830f131c21b90e483070daca6d41738cee195c15e825706320d640c288510bd5003e20885df001e0fda0b7c1b5035e395a09ac38306ea2dc204ed0330b1d023e047809c8033006439b40c78cee0ddc0638fe882570ac41a54127a33a1ec4a1b41258562094c1a540e78cbe387a029c0531c1a01346fa80bb02ce092205dc04d017901664ff800a80a7014c700805902ee37b40278e05009a37d400f80690176087c10240bb80a6380402c81771bda0d540738e0900ce019400f806900d6277c67d8e03207e0bd41b3890080b346346f68db7009a37d40278e050176380c02c8fc2817709d410f4059809a37d400f80690b7601641024053803e01a4102804d1bea04940288e15009e38140338069006e08a40298e110176) (ReplayFast.packedGroup 6 0x7ec2b28bcf16ae418c2f340eb81d6061c5d9818316e2081c5f0878903c9081e2a282748403151419f41838612291a075c579030e060c15c871d098e23ec2a187f10dda10dc10380c5093610647b3882d10324ebc41a880911fa0fd41ec80ff010a20dc3cf89d50b56144c40a880d101e20043f48d6d014606d40d781e901d61104134878705a60b5c10083f9078e1d344cc89db11b6403c48c42019ece20b4328820084d33d9c2898815105a194483f8703040319d498b8269275903ae3f487b70ca209b407582eb05e24c5c38183f9060e0f1c023874d0402018215cc2b9030d12762b782be857314942dd81cf057107ae01c92328307061c0c1804303d60ae66088547137a29520f5c1830b7614940e7c3b30855060e0f581cf17be061c292818302be2f820c1cbdf0cce060c523830916e109d64de8a4683d7073c0f2c56f17ad073e263843711f6061c3768543040e3d9c41a87f10832161c40481cf10260fd40f541cf818a1fbc24f41878b762b9c483890315e610dc1ec8543141a131c0c3857f039e23ec7b387f1040e031441688350a16106424c881910124ebc47e83f5010a4fec3bc87ef0ed64074051822703ca07f424f82270d2a0ae4236950d1da2485c76541cf95ce061c2bf8af3098e16ec506854307b2073c403881f11fa13941fa93af083a4fec3be880103d715e428941cf8be62bcc32d854307b210dc68e87f722ce116c8b08235018a106c0f5808704d646dc0e741eb95e60f6432d87f722c210dc2a1845b018a126468e91670afe16ec5068903120e16ac41386970ce62c5424f876703d61fec58b8d6d07ea200c402881910ea4e3c399827525250fd6263854307b223f409784e483d7199c35841cf839e09ac0f5418795e612745738b0d098e16ec5068543030e1fc424c83f50be6247458a8b170cce1a14358449d95ce2bcc58685bb141a150c1ec84370a16161c48e85bf162e17cc8ae448d84ae0b541ec892d153e20e441683ab291d122e263825705aa235419e87c90f9634744108f7b09c614a21facb0d09362b9a1d9c3b30f120afa1d9c56f07e90e4e21d85b4821714fc2a182be81630f8c25880b111363acc085437d8d2a0af424543719ec62a8c1b8857d15350dc654c8f6315460ea41be8c79170219ec37b837086fb3d8c551857b15390dc67c2853b0abe2a8451987a6866f111c4fe420f8dd642fc27241cd8ade0afc62a88f317ad05ce1ab832906e24e42098c215074901be127806e821315fc2e88c4b0ad630b2076c3cd17bd031e07681088153159c0b94043808602a455282b50d2a122a054c0c702622ec40218f63176619dc42880a91ed62da4a8381cc818f04c45d88f631766031ca49848c818f3d8c5d9820f110e1f6444087c5110a1e74021894316d2031c51b420f80863d8c5d986772a0e2c7c19b820f16d10cde0218f6301522eca107c131289e2ec2098c0431ec62ecc33b865302622da456f91cb06ca1ba443b886f104a3daca838b1f041e2a9412f8397205642245d6420f80862b7c8e5887b0fb221bc7b58877104a0d943298f6317661a5415a8381288a52341df84990df206fc2c580fb057e1464236420382b6099204bc0970c6254420e6d44f163d02061b580808317034c2de40438726083c5d68337154a19f45d78bb30dee0e040c58bb102623f6c5b488830e4e1eec56f80430406073458f418b975e0cdc5528bb3041e2eb437b84c306aa199c30e80fb03160c9c4318a36866f0cdc24e837d17622b7c5d7874707663fe4378836f17562da43ee8a3686fb2b7c19b8ba5041e2eb45d783650dd212dc58f8a370cc213645d9867b06fa133226cc68709b22da41cd874689b322bc04b8bb2896f0cdc5d2839d176604c45b4947d0aee04aa24ec3cd17650cde19b8bb30727405c5d74337975e0fec24b420f841e2eba144c7b12895083e10790171765083e6048bb1041e0afc1fd857d0725083e6048bb10c0645342b8839282630ddc09888811ffa2eb42778baf093a083c5d5413186ee1f143a88336815302a451b80c18cee0a22054c377128602a45d686f701822ebc0988fdc818328dc24e8bab09b20ddc3ee8ade815302a45d580c1175e30245d8820f921e19643e184b7163d03060548bab0bf219442fd85f306ee250c0608aa523922c7c9248131910a2204443879d104a1f143ec85e081830ad412d867706ee24fc4a18a3706b206148d483bf0776083c0608089026246aa054c5f306ee250c24e86f3175e13cc5d8866b119a3fdc97291c90bde2a940ff80a90f461e943aa87c50f321f5c42d85e089e712745d784ef929e28da26cc6f115be1b8c24e8bab06ee2ec402180630cb22c7c30d84b790962a9224ec49d11020ddc7fe8bad0de6234224ec7c509390cde19b8a36893b2b7ca578a36891b15ec095c12b07ea0db415643f582562dcc7b18bf906ee2ba45259211206a221c7fe8bf318122fd45b18ba70cde3d8c5fc812b16e612740b942ad87ea2fdc156931287eb04ac5b9848d096e292c26c8b2f1ec62fe41fa8c83155a19ec5f9900f2a5513660958b7313d62fc44878f6317f112de5fa812b16e6292c15e894f17f24314245448d891a2fd480b84b6891b04ac5b984ef09b21f4c3e28751091913be095837516e5136626c82bd149513660958b73057e0d6ca2842ad82562dcc7b18bf909b2)) (q (ReplayFast.packedGroup 6 0x24e38e85bb01d628342638015007e021c0358545224e21d443b8d1d011626f42f9836903d24f9c5b0914d0ad62d02045cc9922d62d92035c4c70b76283438e8a87144a472c43a887b080645ac3ec8a63150644c4aa78a78807f021c1c9864f002a16ec0758a0d22c6432c0a58355007e1514399804110ee18b43ce806b0ade15e453c8a63094614640b3846c80d7432c1aa839722c61a4c12f852512ee429c1e982af054a026410a806b09aa00741e88963022a00ba035c1e9119d00fe10d80150b7631b45449399224a205c42a8c6d043631ac33a93991fd22a2200ac03f002a004456e80eb010e244458b85450b7628344888b17162a158c508806b04362c4c2fa957680d72b5458b8b1506ce0af41bd8f3300160b6c7a0910b037e0a64066403f8ade2c3200aca1106fa2c52008c0eb010e03fc0088015057a2a2448882bd040d005604380eb01fe005458b803f12222c3201fc0151422021c07580110a7a0d649f287d10981005604380eb0022194407f85bb141a0d5c07e8a890e4219bc2b3803f002a0784045832706520bcc51289110de229e429e806b058e280471693a70b724fd2035c53d098e4dd4049880309d245d427383d314c6142c1e8806b0139022e1ab891114f2024c3e89588802b021c07580ff01fa2a241ab82d50022194419a85bb141a022c17d80151222170c53c882d012714f49f2408b8ca21ecc3d68d1d1f2e170495a85f30bea280454191c902e6289200ac4e309c2022c2b380a10cde1cf4049801481fb021c075801101870dd49b1408b8ac62e7a00ac36d0ace022c050801523b502867868fb91dd1022e0fe82cf1d9d004607f85bb141a11342928b15150e3f3c63689e713c60c2433785670be60044486832712221bc439e8c5f07d60422008c3092aa2095c1ab82d5098e16ac38e82b70576053441c808307ae0f543d987ad01fa1e747cb8787020234d4841833d018602840a787690f22022c008414d85760adc184865d07560cac90880fd0f920f5c9864127875609ea07fc545066a3b842dd8a0d0cb25022075c5bb0a4a028c0758b7b15e60d7c32c82d50dda05345a440eb95e6021c0758b350a4a0ecc6088a5506d207a4376812681d714941d98c1114aa03ac60780ff0bea302c10d9357156503fe6088a5506d23512075c5250766304452a836903d21bb42dd80eb0be64dc440b8875181903ae29283b318220da40f487270dda344423f82af04a20d2a052c2d506be21f2051c1cf1821022e0c18760810f03ac0c386ed0b7616ac38e80870856131c045895f12b6291c5b8865d03d20b541ae8257014603fc853952704fe08e407e80a1014a04043b482fb11aa1e443d987ad029e34747cb87870b8648441ea80110ec20c14142818281ff0d7416a81e90cba17cc376879b0f3a205c3d888770b860bec17b84e3064e449c7c38be081fb095c1ae82d503d2197426386ed0eba1d3c3b4878f018603fc07e827f0f361e5c40b87b1062a3e5c17b833d2422054417f95510306170c0e883d50e99060e2ee820a81fb028405240c384ae0d7416a81e90cba1bb446a89d102a20292051c4c7083a105c2fb85f9041e2f6c5ef854518122f82050c35d010a10e4245408b8b76021c21584c701d6061c37684370cb60f642a180a30afe030c0f484d7125a23d404588350066028428587f91012116c1fa80fd0932436207ed5a3174627b416a81ab107213c43fe40c3810e28d40c385bb207a10aa051c0c314f2028c07e852514f903f637885f3229a2a0c2fa8a870986007438640c38cb607a40618b99013f0d742464087810e027a051ca551512247453c409f830e291c5d984c701d617cc37685bb0b561c741b1809f17c20dac3c48bd70bae2f7c2fa8bdb01462cb435d8701229a2f02051ca4721962aac32a837f0f3a1f5c1dc409f948e061c1b181e9176603ac2f986ed0b761514893887710ea1e743d88655233a2cb48b191c902962f6c2fa851b039a0fec5ef408781d617cc0c386ed0b7614940438a55076630440f483690a8e449c43b88750f3a1ec49af919d15662cd48b191c90296302c2bc85f5039a2fb41fd8c0e810f196c0758187030622d445c81e515120dac043814b013e028c0618a790aca1cea051c54307b2196c21b82f511fa201c3fb845b0bae1e2464b4087917222d42a183d90cb610dc37685bb275e23cc52d881f103a079c20e87f7100a117422d83f5018a1d646b680a3010e175c34b8fce813f060c0c380eb116a22e40f28a8906d6150c32d85bb029647a40fd809f0186324476d409f916a22e40f28a8906d6150c1ec84c70cb610dc2f986ed0b7616ac38e809f08ba1fd440288fd09ca0bb42768a630a02557c7948ddd14f205fc2c48ea2813f052c45a88b903ca2a241b5854307b2196c21b809f03c6116c3fa880511fa03f40c98565040f15bc53c41e3810a079c0f1814b07b2131c32d84370dda16ac38e841b018a028c3b487db0eba0cac08083f51006202c3da82f905a20b641a8801104a216bc2bc88450bb60fe20f2c54307b2196c21b86ed06ca1ccc073887710ea34743fb880522ce117499283f503ce021420d80c520d5060e2a183d90cb610dc0c386ed0b76135c0f4892d06c6030c47988f5106a20dc0a5809f0ff220243cf87b508b623f49af919d01fa060c567916316cd060e1b591e90326) (q (ReplayFast.packedGroup 6 0x6bc332807f1cf901260018e5900ae38d40718123017100ce2138227006605140264009800e3cc40048f2d00ae38d40018e5900923aa40cb8e7d1be206847938d27001602bc0354049800e3cc402b8e350092027426f8f3300ee0402004c0490006396402b8e35000e3cc4004809d28f2137c79992e508ca3cbc20c84711bbe1134091851302d2203c9828e7c8013015c003809d28f23cc471a84df1e664b942328f2f089a0024754409d800e3cc40018e5900ae38d407181231afa41c40828419082a107420780cd0ee63cbc7958f351e5a119c3bf848502220bf404e8ef506060c047938f19031611846f84049800e000c67b4007800e0122057c22b046e08c477a8f1902c23b72003c0a10afe000c72c80571c6a048c01a8045028e16742cc8f2f1e66516c0d781bb019e39f4793925102ca349c1508ddf00163bd40628457000208ac3f98f2b081a106c7968f350ec6263c78c8edd04aa001a050c0031cb20e1496e808b8006516a03fc0031cb235f49288489053e06ec7934077800606bc72c40578092058c007c003001e3962024c0030d4d002609980c91a99000e0018ea928f606a40ce8f271cfa349c08340038006058c73e80091e62015c79784190b0e05ec0bb8f331bbe115c0628d7725c1000e0048f311c6a04bc02b8f2f0832161c02384eb0a26203c6b680031cfa059413081691bbe383497e8f3280073cc471a812f09d63cbc20c85870a26203c6b6881302960394024907102fe51e46ef80b7018a31ec0019293089a095490f807f0b96173a030c4871e59012671a8e7d1e620124799405780ae011c0048f310b363ccc0308e7d02c638d40b284df1bbe128c02184591e56109c90f406180123cc4023859b1e6601247df8e348093052c7da8048808f002479890d51cfa48ec09b80f51c6a03a4023859b1e6614cc024c4df0115011e86a8e7d28d6435473e80eb21aa48ec074802322e600247988f2f0832167c2bf81371c6a04bc01a8e7d0fbe0c6c47480a11dea002c02380cb02fe1d9c3ac8ddf057a35d2004c0610b323ccc00490d51cfa149c91d8137005603cc07a8e350a6635f415684e31bde3caa004c0610b3a3cbc2cc857f027213ac28b84fd1e5a103402480510016032c00480d503da24c41278ef51e6a1a642ef849f21f20fe2024c0610afe16642ce8f2f09d613f4796800900923c9c0b281b51cf9012678c84fd1e5a018428b84eb0b323ccc2ce8f2f0afe04e47df8e35025a00240b281ed009239f2004cf330012377a024c22700ee3efc71a8035195a00247958ddf0092032c05f8f0112363832024c40d00921d3c3f987e9089a4b9c9e64061ab2a03a427e8f2d1e5e1034057804909f613ac6be8fcb08be44ac01580f31c6a110c00580cb1bde3cac47787e1006a35f4209870912563c64096806081d706d479340af824202bc73e81b325ba3832057c0af02d23cca057cddf1f7e14ec0c98fbf1c6a03a408a84fd1e5a13ec6be82611c1a06f4793930b06360c5c2218f191dea002c565812d050e02bc20887051e6903a609c811921aa39f407a946b019e0aa486280e1849227f2050cf19045a08cc77a92591db900ce78c823300663b72042c0170b4500ce78c822d04763bd42888f34801f06bc73e40039e5e377c0a280db0fca000c79a851d04420fdc7968f2b1e62115424a80a11c6a13740bd8f3280071f943f687931e5e377c06280510496000c76e823501c203ac7988e3525563964074883102c63c9c73e808500663cac20f8f2d026e13ac463837b001e3bd2019c76b25c5000e6ef8f2f00a200cc00189df00524d4a019c7e50ed63cbc6ef80c500a21024796803308523cac22a83c507ba16ec3578e350d3a4b840808f3280673cb42f98d7d00a210cc0198e350b6e173435740339e623cbc6ef80c5006604bc66a8ef503a63edc79380fd08ae3ccc07f810182d239f207fc1b12a66383207ec76b0fde3cbc06292e11cfa1f040b4858c80071f940628e350812108c20f8f311e5651e4097845507c20a2c2dd8003254607dc1178ef481d71f9406280510812036c11a80e11e6204bc955853704fa1c6c72c8e0d008e3cb477a829704390386204842308523cb479583c508aa508a066c40f082a3cb41e48f2a81430f1420583da813b0f2424284670bca07642408372813310b42e3409389c6022e293812a80cb08fc032406b824600d4022840f234d01762f98868807f0d9c1204007808a08cc17985c9020601743bc800724e900565ce90d71745004604380110156021c008819f0b76021c008801501d615bc5868c61173219641004015887619a425c832c802308f401f801128c2021a008c087007e1c8400a80110b7603ac5068ba1146a01ac1289397114e2e02035c1e906c6233c3cd88170f623264892919d287500fe00a801101d600fc5d185451742131c38e8a35224e26f443a85f30bea2e0434691c90bd22c742018405170d01068b190cb02960d54020403f802a03ac26385bb141a16ac38e803f00d631b45448b6705a6022c6358c9920b64eaa045ca89247e16ac8a680e1185d01ae01f801501d6131c2dd8a0d010e1c742a2806b03d20da4893887710ea3474045809327ce2d8489885791681024e38e85bb01d628342638015007e021c0358545224e21d443b8d1d011626f42f9809318b62d5c8a684031849) (ReplayFast.packedGroup 6 0x4bca7880250f120464147856501a2045401f801d0b3d04be5358aff179212345c74115822a2c0a068c5650ab60094a788789023203445818a6f1722030c62540d18706034208cc11915f903462b2931306aa541432789110f12156c01294f101a229ac57f8c3d171e04c409540d1893219dc0688625141228b430f8a1b0272221441286a129aa012c34785f3025d04e67fe803f022629a2068c67709320df415e9483001621449c68f6b06320504a924025804a2a4c0b3885c804b00942ab85a30a42155ca4985a310ba09c439086f12a0a14642e28637080e0344a4a83a3065e0832099d24524322bb2012ca930aae4c4c2ab95050c6e3dbc2ad86f102660d54012865b02ce1134a4994f1085604e451a8ba115ba2e1c49682bd03d220b441b8817153e1edc3cf88550c52094c8af827906e22c747c4814d170217d434f849929910536496881710aa196c86f8f612392164c2f989d908ae1a7a09cc5570ab600940a58133292653c42158375029a123412b911102721d5c58a414d86ea1c7c2ab95050c6e3dbc2d5815502b2052c09994f1292610ac5068a1114c60b548b284c50f921f1c10b8d1d034e28947b38a830be60b2209cc5570ab653c47e795050c6e3dbc099949308560f642d5815502b2052c50681e922222be43e484c51a3a3e747b3920715aa17cc1648b12804b155ca4994f108562e7458886250e3e0b5412b82cd0f921f1c3ce87bb0ab6541463286370c72233c7b781e11852069c8af8c63004a452c1384133a9e204cc80c8bd8826704cc80c8ae68267524c2ab81330ab624445ef813526c62dc2099d019148d04c6246936317910276a4583ef267a0272029cb6300a60f3201fc57d0af600fa097d1c914d104b61bb87cc824304c419041198c4a2e2c1ba9211206a3e5c44387d1023230c42608c3d181230ec7fe9017188104665c58119007630f208cc911178a18945b18f63188104565c880c314dd0446014802308f2013a04ac72702220e9c16e83510c7219043258095092504461a786110c82192c24940f78dbe0b7c07b8312821306ec0d48e50820f15647c241059ffa044c62141038f6e457a080cab10562294207fc005002e0e7a054d3c525c901de312801114dd00e63498076804b00e45a7802516b2405c2ba8b5c807300945ac8039202e2d72012c0251ec62d72012c0250c4a03fc58d8b63164e19bc05440ff81fe15d45a740ff8f1200960128b5a80730fec2be8b3a804b00942bd8b44804b19dc012862519062c6a012c5752ab22d3a00fc1131ff6101401c905f091e141c012801e806b048c01a40fd8006002c1da8cdb1d2209bc75a40f9890e141a07ac0df048900d60228035150903ae1f186b8811b4d6422287250aaa19b492690092042214c251847b26ce023407c83e5089e0e84984825d252d003e007871481d30b7ca5240e59896004463240e38c62076a06ac2a3241e0a92068c1f10b49033662f815d014d03261e6851b179902fe0ae84d4816b3e540f9852b26cd021e295856880bf02fca434047810e2f62007c3ff028a07241f184ad0d7202d413b802107f6003c91d91730fbe0b8425e836d00be011a05dc24b2682433202fc355219a432c519400f87fe12b40a281c907c602d431f86b9147e3f7c7b1802107f6099c05b8dad26ca0d9c0b481810532003a024c0bb0a3e012402f859d0862186435c405f8a7612b42d24049817612b429d851f0a420fec2d2804900bd02fe26f8e3a817714ec6d640b5a7c21ae2013c03b004d017e35c863f00be0b049b280d12a6602d42978770804f1664013901707f6156413340b995da14e201fc9fd017e099c05c84ad0176033460b80c9007e1ae430386050861033605f826713fa02e42568685017607240e38469182a1b9460e83830cf61bdca3b80b6819322f45dd84308177009c2d240b9817e099c4fe84d5019200fc06680bf04ce27f460e8383182e1bdc05d80fb0ac602e442940cd87d2084c21880270b4607042d240c989aa002c15e80b6807f2cdc60e89fd007e306c01d84da807f307437d838313fa00fc26a86850c9211f44f580fb0256305423783cb0dce153c17783d9116240042f98f39156a305c062c295236100fe60e8383025600fc05b40bf8e4227f405f84d5095a531c34286670e8a1ac407d8fc90aca533449040bf93fa244407d8c1d016e2d8c3c48b7c81773f74440875128ae04aa05cc3f1182e350441e90210bea19b460a40b7816e15ec2be8a56816f29bc2bc8a62802f165c2cd801680b30b1c02c40af86da28cc001409da42e515435c408f8b561ba416a871f098a1e1c052408b8da61c3a03fc9f7045101de259808e80d709341f182ce80c307540fe405b98ce004462640578cd211d2026c2110da60fdc387404987ee02ec2cf40339cba06bc741400f82de39ec0dd8e46801319942d993ec800f12240c54003800639641c28007000633dc004805b000e3cc40018e5900ae38d4071800f02d23ccc26f858120e100260458009000e3cc42c38f2f0066103c0304033800e3cc400485871e5e034c2c08f330b123aa40018cf71cb2015c71a8123006a0114024947908ca46cc01992e507861d3c9668f2c8093001c79880090b0e3cbc24185811e661624754800319ee15fc72c848709123cb4283804907f20fcc47785d907863cac232821f24ca))))) (q (q (q (ReplayFast.packedGroup 6 0xcc04a83a480670d341d4803283ab14cc033814103a7081434980c91cbe24820e0c1c117ae0c440c140c9819207120e8c71108c21c3203fc57d00fd073e3738c0c80bb0174517836702f501761ad805c810f1c648964015802a021a02dc01500b5073600a8d94838b005413341c1802a134a0dfc015146506ee00a95a0836b005450541b3802a41820d8c015214906ae00a89fe833f00546294197802a319a0c9c01518b9064600a8c10831700545aa4187802a2c2a0c2c01518b1060e00a8c6082ff00545b3417b802a2e5a0b9c015184505c600a8bd482df00545624161802a2b3a0aec015185d055600a8ba282a300546354139802a30aa099c01517c104be00a8c6c823f00545444119802a313208ac0151891043e00a836c8217005458b40d1802a2c02060c015141d02be00a8568813b00545e54097802a29b2044c01514ed020600a8a5280bb0054a3240598f4a07fc5cd404b8096289402c8a1d00ba2864083857b1435017e0f58ffb080a064202ec04b0afa2892025d0c5202e012a02cc01501020164511805f0112025c51086531f0a286c02e8ff90502284a044c01500b2288c2a68541142a528c50d405f8112157402f4097a02e0202044c015142e15fc50a8569002a020402c8a230e923ddc1b7814b02b6284c19c8a02810315d4512405f8ade286a02ec695009501662b98a188097288426889f080770054057402d83861932010c015004231842b98c2e804300542ba857d1845006602c80159ec6008400c803b002a00b42ba8a64805b15ec010c019007629bc00a82068033006401d812b002a127200cd01900be043c01d80150032012c2618355005a00845e18b8915f6123461840218076199c016809d0042130c37887210386046402e81e901022db41ec80d11d1d02061aa801506ea1234423801d0a19017601d8667005a04640e1809d00422b8c1ec8eb48097006402f803b00ba012c7b185751895012e15e805f0032017401d804b1ec615d45c8404b80be006402e810f01023d8c5b1849b0a92195c01d8c1d0096310408f8b4d0112535c33a81328113216c3ec84c0810300ec5b68f6304ae0d645e683af0cee030418c80890be61e5c5e284771fad017601d801517862e2461a8b631ec630e200cc05f0bae00647fc803b05650066087805f0032175c02e803b002a020461a8b4326c22bea040c10f00be00642ba805d8bae00ec00a8721183a30e45e68c4b169a1524331849b057a017412f804b0d2631043358373160610d41b181390fae2bc2025c04b188e45342f993ad0c4e321a02ec03b002a30e45e6849b0cc62d3400d8abf288a21443d0837900ba311a00cc5d700be00ec00a8019289e020461c8bcd18962afc331849b03860dfc4dc8363160502062eb944f002a00ec2ba8c35025e2aea00cc6f10076005400c405f8076005402f80970de2020400cc399182630fc00c4081812e175c02f86f10af60b7400a8151021e15bc6128c5f06d6513c0408ac7161a052c129867906c635e428440978ade05447b18015269a15ec5cc405f8ade05443318015021610dc263871d0de23d8c0aa83630dde15ec08a8b570cd6025c02f82d318be316c2d6867522d61bfc1c391170fea07848a7826a82ab00542bd8b0c82a300540a7c56f1ec615ec5eb414d96de3d8c2ba8b7082731e743fb849b1632116c31486730cea0f4c4548a8328920d8c23b4133988e126c15e86a3288a17cca1591b0823f0d6412b82bd205232843e481e1104a3f5c2f986a2822b00ec00a8c3900223152087cf63002a13ac01d89fc81db0dec1c1854a81d30e0c1bd8b5681870e9c2da83a28077157c01d40a3961a15f457b4053888a1a4c173403b9ec600eca498f85002a26cca4985750ae62e1a01dcf8500763d8c00a83890ae615d4531403b9ec6156c7c2803b0146014c00a8af90ae62c32051c03b162a3e1400a955c8077157c7b1855b0de23e1401d80152032435c98980ed06aa05740518a7518a2123415f40a386ea15d4023ca870fba319201dcf630abe3e1401d8047002a028c53c80c321ae3152051c55f1f0a00ec02382d5022a15cc53140478abe014c2ba837706ae005452c8209057d00eea49869500760b1c1b882b5001500ee0999493008e00ec8628a34808f00548628b988077157ca4983631ec63e145c384450d26011c3de915f163a1f5c1dc836f038600ec19380e904e1011e4128d1d06c6524c39086f11ec62e1c0238b81115205040fe8b9d03d2028c08f8b1d0746043c1bd8e528267157c7c29493002a15d42be8b7e808f524c51a82bd002a2e642af8c990cea2e74a4194d70cd623ac24c8047287a05c4173413186b61f143a88cc70d7e1cba044c2bd0cae19dc12b818501822d8c8d492151f9a4d8c04485fb077607141df405d9ff601748a6412f85060df208ac2cd18fe1302068c1331a3d017e335805f25ca3592051c1e91a3a1e7489284410be647241b840978ab6159c016405f8c0217bc92c8fd6805b0054261860d0e2e42a400e91db085200b2025c5f51ece1ffc0254047879a2dc201dc363057a0f0200ac0970029009602f94870e7e3d3a00ac02512220054a78857b008d005601294f10e5200ec0518011162215943c4903d0029028e2bd802480770094a7885250e5215ec0514025804a53c4147812b06aa1e2401d89110232) (ReplayFast.packedGroup 6 0x2064a01953b162902867b1809d0126312c0bc814d10de1b245d080a106fe2b348b1814b01ce2f7c056c3930cda0392050cf63013a024c0bc814d10de1b245d08545047a0e5c8ac8f40813b024c0bc80950af6027405688810ea20282056c10707060412053c17901434604004409d812615ec04a810705d2043457f4095813a2e5404980a1158602541c581790262451c3e9886f1f2e0cec0ce902314e9028604980a102f202745ca8095228e21bc7cb839d16a64fac0ce829b1611028604e8b95012a024c62f86b302f232340a9914716a62b0c4378f6b1ffa315c98a91c918a217cc5408dd102962f4c9a380a6813b0cd40668095012605e48a3887b0fb255845a9874907362b0c53a911506522c2204ac53b0126151461a854f17a6528c6108f630afa317a047c1e9011d024e04981151ec615ec0974093812a024c2ba81070325024e04980959ec604ba049c57d027101fe03f8ea1037a37f203fc1a91c15016e0178011180e057c02d40678af6027201cc2250e5500de0cb811f03d2042a01ac9fd088a24ca019c18f0129006e050801b048e00d200dc0a10a3200dc00d8045006e02840a3851f039224c4218859d0e16014400d80330b321c9c7b181df074e09c40a0806702ca01fc3d480ad01c600e203fc6b91ec60e9c12f81df04e21c9c19a869308c602fc6e4843d1b7a024c4d640678b3a16640e940459f5a0e8a00dc01b006f028419780358a3e10c200dc0a10036036c12580668037006c14180a10066167403f8ee31c6e002c11880371e7e032c6c283270e121c2c32183451e86397420d8045024600d42fe80d90f560d8c176883880ff02843a485990b3a051c076825f07fa4b6c8f780d503a5006e9f080a10e92166400d800b1e82012403f823c80374f8405087490b3a098c1fe812500361d2438586b90aee08f2080c101001502866678147039602846a38709003a00ec1619220831f223422c84531b7d02860c780a0839f0fa48a685228143028400e8cce819f0374067418f8eee475c06e8d470e120c340df87271c8a333a0b6c1a900163aac1da8002819f036c0678da682af012478f800b076e3b0c0e381c907c64d3a084cf9b02ad00960848322803f1bcc3884009804a007c0048496803f00247b18a548013007c7b181790012466c1a181cf02da29e40468a4682db05e40048343228e1b9ca9f816d031e0124521418f82f2002400f81cf011a05b60bc801f0012466c8a3853b1f0a063a004c01f1ec605e44378f97001205b42b98a632922079c51a8f7702960e54508416d80123d8c0128a7880ef0edc1f3800a804b007c0bc80032ab2043a004c86f1ed61b9c00f872507063ff42be8575004a041c52e84450d1605b452f8077095a527c004862507be0f2c07d83d90a9e15647a5416d8afa0e0c00f810702f2194c36586c5088a1564aac853521d628aa03bc86f1ed615f41c1801f1ffa15d4012810714ba1a2c24c84ff088a3d8c3928a5f001218941ef83cb01f60f642a7954303c21564aac82ab0a6a3cdc1d19375232a434a012ca5918f229ca00fc1791ec607ac012802f070604ac373807710de3dac7fe857d14d2295c089801f009612b498e8a6a80ef009409586e703d605e41a1953f147602ac53540259ec605e42bd8a550dce151401281e70c4228d2012cf630af629542638179004a012c0b6814d10ea284403b808703de2a0a0b6cf63016d00967b181eb0af602dc16e872714aa05e428c83fb047a01dc001916322b21bcc639816d02ce230c012942d277d07ae7b181eb14f215ec53241eb9ec615bc2ba802e835f39bc0d78e8683cf0e0c1ba8a3483cb11142d841e385aa076e2658f771f06052c29d90e883b305e400141d5815e026a0bccf6302f20d941b38a090af628420bcca0506aa080a0bbc37f06e105ae0ad80ae82af476c162415386b619fc09f887310de1af4397414d8a8a451a063cf8110ee21d4437879d0f623e5c0639210827f096c1c6867f0e8504063388100824f19146fb412586fe0dec547405f9ec62dc402f814d020e0f3202fcb6d1ec615ec5b8401f80be007a077c6e7008500be581802f14dd031e12b866106ca049c485402f827e21bc7cb802f27d22e42017c11906ca04fc43a87b110ee1e740178b4d05a60ca40418c41018e03ba017c13f10ee1e740178abf26be3104063823c805f2c0c537813f10ee1e748658355160629bc10d8c47005e0464374916302ce0e5c8ac82dd0e4e049492c80c718960af433a8e2509320c74192886b097616842c18c38824b086c6238b03024a00be5378c41005e4e5c625412582322c0c3748a6f0436311c0638c4b2aee1bcc2f9842502d61c32077c119189629bc3748b4d06525002063ca6f018e2afc343842e805f29bc09f88750f6203bc5a6886f1f2e21dc3ce81191882054c092802f1721054e0f4836504ae48443f1890a827f3e0408c402f90ee21d468e879d0f62031c0778abf169a4dd48b1815702a600bc09588e3125a2f32092ca6f188207a408c83650dd207f492c8a4f0ba60dbc09f8b91072e049455f413f82321ba4a1840ef82320d9437482d30652467404181e11a65031e08c866106ca0ac49af8253188225b413d40959cd224947304033806607247cd403382ee04fc077813f00661b4c36c80c68067475c0b1813702f23d8c2cc859d03aa)) (q (ReplayFast.packedGroup 6 0x2f3402186e71ec6018c0ed82d515cd022e2b98bd680cf503c02140638aea019c031857d0af603eca488bc280cf019c10e83cc80cf022c03380ef00ce194c06685750afa00045e88c7901f5022e04580670e8205e41c1857b178a1b94050931d178e0f345918113066d022e1c1804300ce018c373857b0afa03ec04580670ca605e4066931d178e111c591408b82b6024412140638af60f34031808b00be019c000821d11262aa2031c08b0002018c02f8067079a15ec8078bc7191e0022045c05f06ee15d42be80fb00be019c0458bd11ffa220445b8ae48117111c031c0630096022c031c05f00ce03bc031408b80ce017c4a78c8f1652022c2b88577164a0004591408b834a03ea033c0670aea05c2033c00100cd02160bc810b06c6047a035c1b100d501a617281ac80cb167400081cb043a07dc28f80eb0192019409291b1260e21b449040018116039c00080850116128c25785592aae55640008521279e01a2045d4c900033d8c222857f2ab2555c2ac8fdf03923fb40b3816302ca4354368808b017e0e8c0768933015206fc7918f251e42376c0008e3281173d8caac855905563f7c04586d1017e02c4090831e8163006c2cf408b812a05a40cd408186ea05da039c0b10222082a034c10f12a501562a6831080a3071c0fb800e809f1b4c16e845e808b42640704017836602bc491400b802601cc00980dd12e212a4034801312e2002caac80448017004c0a289710842091c06e84a912620144251801b009e3d8c1c883a3074e097c34982a7016612d400b910b001606bc00e800900a9005e12a80b68027013c7b18013002e12a425785a3099e01a40a4870925b60ccc1d180bd1bee1c9c1a0834703be120c1b080b503b20712009c04f0026020404580bd061e120c0698201147e14c40d9408b81023d8c6fb8127011605ac1d1408b872e05d40df80028103004c7b1843b094e1284034808108d6030a040cf63017a37dc07c910b0135004e7b1804f0e1210b404084a700d2004c21683a3074e37dc393834106921a4c23c939d03560652009c42d0102129c034801308ca1c2c0a48333237e03c407e4081809e045c05e405580aa02042a18096809f039c4b880bd01163d8c1d19187024a050410781bd074e120c92281df016603dc0738971018a013c03c40c582821ea41d18971221628f40ad80c50e120d8423c8015273d031607c81d48117039c4b88127072e00ea03cc0af0366390a003c12b000d01ae0c1856f023101360f0807118a9009601d82bd06fa002c00e839705ba458c0b380250496080c4604025863a0a5c460401d86fa0af4005803b019e041c00e8f7d009a442c0b38024809b00ec1be82bd001600740ad80cf03b2000c1b180d10af6042a00ec03b04be041c8668727009a0d4c14a885906a2033c035871515da031400e811d001a40ecaca818102fa14cc0e9406b820e01ac03c80db001a047426486f31ff6064a026c1070da6022c02684c9040e0032113d4b90315089626594b324690566a3e801881ab3ddc0ac8400818b03141d340cf8d2a0352023c0cf008d055e0ab804680b7016c023405780ae011a00cc6950031088e7778046810b1a5404240498092011a075c0eb008d003e0078046804f009c023422184ee011a00bc695002d02c60588046843f088c023421d87f6011a0afc15f008d024e0498046807b00f40234005800a011a10dcb8d008d085e31f8046842b18ac0234213a9b2011a107c633008d0836309804684170b0402342098896011a08bc695022d081e34a8d48840b32f402342038d2a4e02100c695133907f64f5804680e301c402341fba982011a0fbc3e3008d07ce165804683e3406c02340ab8156011a0f7c4b9008d07b63a2804683d7516402341e78922011a0e8c259008d072e80b8046837b4b5c02341ab8d2a11220d4c84b008d06968188046833b415c02341938d2a2caa0c7c717008d054e3a38046829b14bc023414b9dae011a0a0c649008d04e630680468263180c023412f8d5a011a095c6a9008d04963428046824719a402341158cca011a088c617008d041e34a8f5e820b12c402341018956011a07bc4a5008d039e256804681cb12fc02340e38d72011a06fcac903d22a2a06cc0030016007408440d59ff20b1c005804703560af400440d18c12034205ac0b504c900f6342803c819b05e484440cb82f23ffa05fc59d03a102b63928110814305e4897409d81ae4eda04ac0f7033500fe3a0803e8127037c17140478126011c7b18c0e812715ec04a804701263d8c577810d181d02560238095013a0ba40508c0f020e125a050c04715de0e7455880a12ac22dda050c093293a14ec0d2409d808e04aa04ac047166602740238c0f008e0e7404a409d808e15f45f44095858e0402023cf63008e15d40498179012a15fc30a8c2d03ca000a04ac573008f02547b1857d008d02567b1809d012a011c2bd8c18812b3d8c04e80bf012a024c2ac80091ec6011c1c7809327e22122046c67f19060022023c09d09aa011caac8094808f2c545d080950ab20dd40508bdf1fbe023436880468143024c9f88338813b02540498f6302f202740509359162a2f7c1a1886f1f2e4ffc5d0837527464592050c09d1ec6312c0498179029a21bc3648ba101420ba40658bdf015a08f2065c09302f20534437887b0fb2) (ReplayFast.packedGroup 6 0xe0c0508b8103c62c1a015cf630052007c00c8021002251f45868b99057e00240f493e91f2e0292014cf63003e0064010801128fa00240148b0d1732315403881e1018d00a60048661003e00640108011004651f40d483830052140c16882bf17ba52dc0668b80805300243308019003e00840d486e30de6033462740239ec6008400c8011003e008ca3e8b0d173200a462a807103c2031c00440299ec6008c586801f00320084008947d173230940d48c5b0dfa0afc0478008804705e401488810ea2008c00440298706006400f8021035215f4a3f40219ec600a40158f63004205e4014803d161a3094374915f0f721ebc0198008807b3d8c0108029021a028a010cf6300520082015cb570afa2ce2014c02b0032004401e8009008254bc01440419ec600ac01e800902f22d5c586911f0dd21f1c3d88032807b3d8c0158019002200243309491034a2e645c08bdd019900ce7b1832905a60064041804d233900ae00c8011005652440bd402b9ec60cd41d180e90032004402e94631eee3e1463481e5005a089401e92e5090e3e42014c019191a323c0d28b50803f3d8c019802b003e00a40208c5b00862e04a48857d183d010e7b1808d18b5010600c80411ec600a400f80330086013c5cc800918aa5544586404f9ec6010c00c8179244a00240168b0d04a60ac40208c55153e0afa021c37f003219fc0048041160a43f443b805902990106379821e80673d8c0158ac1158e00a42be8c79156d00ae7b1801f02f200a40158ac707063ff4440875100660dc49128009005a01548bb40339ec600ac00f8ac7191e27ea015c02b003e05e4014837f006500f60ba816900fd00ce7b1949111ee07947bb83a51d4201fc998816c80570dfc7b1801f02f200a400c802b244a002401682bf0cc20d0c3738877019634743ce8b0d125a0134032402b9ec619f42d6801f02f200ac6128b990dfa0afc2628d2d161900ae37b8fdb11021d4405382be803f3d8c0c1816f070200a4015817b006606147fe88870fb222143ce808904a60ac40da81870776429c193819f01b2007a019cf6303060e0433f8019029a07fc0448253056207e45cd86fb0df21e8c0c581730f320b740da81870486429c0cf402b9ec605bc19a81830052006402e8089027e1e5c015855d005a01940f08071033e4d7c0c3402b80560b540c3402b9ec600a40c1816f066a017433f8091012a0224158825b0702331c1d293d080530064008cf63002227f2011d181057d004615f80111ec601ac373857b14ca198406681a5186500467b182bf030630e4a078b99001204940d28c5b1ec6060c15f81790a8a3da443b879d10ea198439384c7161a00440438c5516ae045403886f3058607841b9860b086a010456340178052006c00b803d02b6008c6fb40178052005c0198f63000214840738031232a03aa00bc01701ce018a00bc0290296008c00d80170056056c01ec10f076100ae011800c805300ac8ed803d170a00a201ec14103d900ae7b180010a42147c018820b074900a60148023042a005a014cf630282008c07380f7025e083c8ed8017088a024c1484023827a4afc9c98137005600a401180190282104c0f8804f007a23a4961814d1726123caca8099031900f609e801927260504209804f01e6446400d831d047e010c0db803d199d013e10480e301ce148a021d11900364e4c079831d0032050420981f1004604dc95f813d031a08fc01381cd01323e6c0e789a308e60a5c109403d807a10c201ac0351ec6008201acf630085006e0a48019006a1c2c027822101c6006c0138f9b007602ec1a982dd2199006e00c870b009e038c125821700a2050438480350292006c02b802d1242035c22889a309ea4f5499a809c809f006401a8149003610b404c85230092066201ac0190292006c01a842d0132148c0e88049065e046c187403580a200640a4870b01c6092c7b1804f004e3e6c4d1803480a300640a484290a4602ac0fe944c809f006438580e3042e015c016892101ae361a023c0730e2900fe0e48050806700640e589fc8063006402381530062333c0fe803f00b500c60238019009e4afc03380ab0092009c07381fd005a00c4a2687a90066223c0d0806c80cf054c4fe404f808e1c9c00c81ad009e4e4c88c83530826458c31c81fb033a0422032c6630c15011e00c806501ee041408080e7008e019c29181b3028604f46d88e4280cf006403280e701ee02ba032c0470032072c4fe8063804e1692023c019028e1c9c0f6804723ae009c032404b803204e40388115024a088c07a821a804b044428f800e803b0a340c7401980c6006400e80670076009400c806700c615ec04b85590aea0222012c04b26f6220c3dd80c10df60e0c1858329110e1f640d183bd06aa4ff4045401d80ce00ec0ac801900ce022c031401980ce00ec00c802506aa432c00e4091844e0222045c57b012d018e01d806300cf05e4012800880c7033c08f8085004b0094001405f8afe0082021c001038900b601680631ec604ca016c04300023d8c0318ae700ce017c021815b17ae00b48b18b2d2a9e20a4523402d9ec6018c5eb8ae70dd22aac0168a468087010c7b1817900c6000c0128a468087018c045815f0085022e7b18063029e2f32033c09101f63d8c0318067179a00040454091866a3d8c09a806300ce))) (q (q (ReplayFast.packedGroup 4 0x1c54198814521220fb409d81450022257401d80132269007e00c8141024a01c40c7821b0252018200ec01f004200640a081390de601c408a801d0e1e075c95281f48043006400f813903e1007e00c8057003e013c01580370dda0084021821d0022019c194828923390086033805700561bb400f804f006e467408187ac803f014401c801f292200d200fc0390002004402f8041037e00e401581e511ee00040088021005a070c1ba8ea1003e015c04f80328043006401c855d004208341384021807210fc2ae8f6f0032010c0268039244a010438f855d00560b5495a87c7034e00f401082708073006401c8043043a019201cc4eb006900361d68038801705e402c4007835a002c00c80f7001a01e400384830171001e0068141000d017e7b1805e80cf3d8c04240459ec60112032cf6300d5018e7b181c080bb3d8c06f40379ec600da017cf63005d016e7b1809a80b33d8c0dd40579ec6065a02acf63074901467b18190809f3d8c0bf404d9ec60582021cf6302b901067b18154807b3d8c0a840339ec6047a015cf63021500a67b18ac880473d8c55940218432053200fc7250de6132c12188ff062e0b8406a40119ec6008c0c3801f00320084008947d02f6060c0d48185025a0222011c019003e00840d48011004651f401486e50056) (ReplayFast.packedGroup 3 0x79c0a5820503d607cc149825d2aaa06e40294007802215d4003400b802215d400e4007802215bc0174005803200440a08013000e018c00280450016160c76180771e3d002e00c807b003e004c008807d0282001c01680050422011400583ef00ea07340c4810f04be03fc0e189968017016c00a800b0005005612f816b06a1001e00c812301ee0a740a540058032004c03a807d00220cc40378145000a048c1c980f7021e002c85b400580321c1c0988141000a1b7c1e78021015e0054003827280432574008400580321c1c0a080110c76257400c8141002202bc0e683ed003204ac00281ef015a0772009c07b0022)) (q (ReplayFast.packedGroup 2 0x12c004900d00ba008caa18028800700442ba8019000e0074008800b002a11142da8115001a21ec3ec825f22b2056ca48812502f2070c001818100d20dbc00b83bd000a0c9c023401f810201547a0401d800e00740ad803a803b4fbc003401380320494091855d0025005600c81250a76153401681230027) (q (ReplayFast.packedGroup 1 0x82c00f40078032000c007800701ca07da003c003003200fc2d340058006148400c8003038e039c2d340038076001c0058011000615d4009802d002a) (ReplayFast.packedGroup 0 0x180010032000c10e8003003200140248025000e00c400d802702ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30129 : (runProg 6 (evenMask 217) (s30129,get4 s30129 0) p30129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h90 h96 h103 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30129 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,(R Z5072 u86 86),Z919,Z919⟩,⟨(R u103 Z1802 103),(R Z5772 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2694 124),(R (R Z6945 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3882,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1102,(R Z5182 u86 86),Z1102,Z1102⟩,⟨(R u103 Z2004 103),Z6002,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2833 117),Z7366,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z456,(R Z4308 u90 90),Z456,Z456⟩,⟨Z1349,(R Z5395 u90 90),Z1349,Z1349⟩,⟨(R (R Z2236 u111 111) u123 123),Z6314,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3015 57),(R (R Z7651 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4590,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1562 32),Z5554,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2455 47),(R (R Z6597 u64 64) u128 128),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R Z5098 u86 86),Z967,Z967⟩,⟨(R u68 Z1851 68),Z5798,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z244,(R Z4158 u86 86),Z244,Z244⟩,⟨Z1172,Z5233,Z1172,Z1172⟩,⟨(R u103 Z2057 103),Z6078,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2883 u64 64),Z7444,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z546,(R Z4382 u106 106),Z546,Z546⟩,⟨(R Z1391 u123 123),Z5445,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u124 Z2287 124),Z6378,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7733,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4626,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1601 u96 96),Z5583,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2502 u111 111),(R (R Z6670 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3792,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5133 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z5827,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4194,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1215,Z5293,Z1215,Z1215⟩,⟨Z2082,Z6154,Z2082,Z2082⟩,⟨(R u57 Z2920 57),(R (R Z7482 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4474 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,Z5480,Z1476,Z1476⟩,⟨Z2351,(R (R Z6448 u64 64) u128 128),Z2351,Z2351⟩,⟨Z3211,(R (R Z7793 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z765 15),Z4670,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5679,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2582,Z6760,Z2582,Z2582⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R Z5163 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z5852,Z1954,Z1954⟩,⟨(R u53 Z2762 53),Z7268,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,(R Z4256 u90 90),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5354 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z6234,Z2151,Z2151⟩,⟨(R (R u121 Z2945 121) u123 123),Z7535,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z651 u79 79),Z4512,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1509,Z5502,Z1509,Z1509⟩,⟨Z2388,Z6526,Z2388,Z2388⟩,Z3357⟩,⟨⟨Z864,Z4716,Z864,Z864⟩,⟨Z1738,Z5707,Z1738,Z1738⟩,⟨Z2634,Z6848,Z2634,Z2634⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R (R Z5080 u86 86) u90 90),Z941,Z941⟩,⟨Z1818,(R Z5781 u106 106),Z1818,Z1818⟩,⟨(R u124 Z2700 124),(R (R Z6991 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u1 Z182 1),Z3907,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1146,(R Z5192 u86 86),Z1146,Z1146⟩,⟨(R u103 Z2013 103),(R (R Z6026 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2843 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4312 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1363,(R Z5399 u90 90),Z1363,Z1363⟩,⟨(R (R Z2241 u111 111) u123 123),Z6330,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u124 Z3094 124),(R (R Z7672 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4598,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1566,Z5559,Z1566,Z1566⟩,⟨(R u47 Z2461 47),Z6606,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R Z5105 u86 86) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z5806,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z7108,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4168 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1179,Z5250,Z1179,Z1179⟩,⟨(R u103 Z2061 103),(R (R Z6100 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2897,(R (R Z7452 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z555 4),Z4390,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),Z5449,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2320,(R (R Z6398 u64 64) u128 128),Z2320,Z2320⟩,⟨Z3158,Z7744,Z3158,Z3158⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4642,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u32 Z1609 32),(R Z5665 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2506 u128 128),(R (R Z6686 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3805,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5148 u86 86) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z5833,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z7184,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4214 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1231 u86 86),Z5302,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u57 Z2095 57),Z6170,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z7502,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4480,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z5484,Z1487,Z1487⟩,⟨Z2359,Z6466,Z2359,Z2359⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z7802 u64 64) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z799 78),Z4678,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),Z5683,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6789,Z2602,Z2602⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1079,(R Z5167 u86 86),Z1079,Z1079⟩,⟨Z1963,Z5865,Z1963,Z1963⟩,⟨(R u117 Z2782 117),Z7279,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4274 u90 90) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1293,(R (R Z5374 u90 90) u106 106),Z1293,Z1293⟩,⟨Z2161,Z6254,Z2161,Z2161⟩,⟨(R u57 Z2953 57),Z7557,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4560 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1518,(R Z5522 u106 106),Z1518,Z1518⟩,⟨(R Z2395 u106 106),Z6538,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3375⟩,⟨⟨Z882,Z4720,Z882,Z882⟩,⟨Z1761,(R Z5757 u106 106),Z1761,Z1761⟩,⟨(R Z2660 u123 123),(R (R Z6873 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,(R (R Z5087 u86 86) u90 90),Z950,Z950⟩,⟨(R u4 Z1828 4),(R Z5788 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2705,(R (R Z7015 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4128 u86 86) u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,Z5214,Z1157,Z1157⟩,⟨(R u103 Z2026 103),Z6038,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2847 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z517,Z4350,Z517,Z517⟩,⟨Z1372,(R Z5407 u90 90),Z1372,Z1372⟩,⟨(R Z2266 u60 60),(R (R Z6348 u64 64) u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z7684 u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z702 78),Z4608,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1571,Z5565,Z1571,Z1571⟩,⟨Z2469,Z6634,Z2469,Z2469⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R u4 Z982 4),(R Z5109 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z5817,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4182 u86 86),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u32 Z1184 32),(R Z5273 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u103 Z2066 103),Z6118,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2906 u128 128),Z7464,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4398,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1430 124),(R Z5466 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2342 u111 111),Z6412,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3182 u64 64),(R (R Z7762 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4650,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1617 32),(R Z5670 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6700 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z5153 u86 86) u106 106),Z1023,Z1023⟩,⟨Z1931,Z5839,Z1931,Z1931⟩,⟨(R u53 Z2754 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4230,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R (R Z5317 u90 90) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6194,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z7510,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z619,Z4490,Z619,Z619⟩,⟨Z1498,Z5489,Z1498,Z1498⟩,⟨(R Z2370 u14 14),Z6486,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3331,(R (R Z7814 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z833,Z4694,Z833,Z833⟩,⟨Z1706,Z5688,Z1706,Z1706⟩,⟨Z2608,Z6797,Z2608,Z2608⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1088,(R Z5172 u86 86),Z1088,Z1088⟩,⟨Z1968,Z5962,Z1968,Z1968⟩,⟨(R Z2805 u86 86),(R (R Z7292 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4282 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,(R (R Z5380 u90 90) u106 106),Z1300,Z1300⟩,⟨(R u47 Z2195 47),Z6278,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7586,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4567 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1554 32),Z5531,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u47 Z2407 47),Z6550,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3382⟩,⟨⟨Z889,(R Z5058 u86 86),Z889,Z889⟩,⟨Z1765,(R Z5762 u106 106),Z1765,Z1765⟩,⟨(R Z2665 u123 123),Z6907,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z5093 u86 86),Z958,Z958⟩,⟨(R u4 Z1836 4),Z5792,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2710 124),(R (R Z7030 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4142 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R Z5225 u106 106),Z1163,Z1163⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨Z2878,Z7430,Z2878,Z2878⟩⟩,⟨⟨(R Z541 u79 79),Z4367,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1381,Z5424,Z1381,Z1381⟩,⟨(R u124 Z2274 124),Z6362,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7696 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4619,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1592,Z5571,Z1592,Z1592⟩,⟨Z2493,(R (R Z6652 u64 64) u128 128),Z2493,Z2493⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z5129 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),Z5822,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2741 117),Z7148,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4187 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1195,Z5281,Z1195,Z1195⟩,⟨Z2071,Z6140,Z2071,Z2071⟩,⟨(R Z2910 u128 128),(R (R Z7473 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4416,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,Z5474,Z1470,Z1470⟩,⟨(R Z2347 u111 111),Z6426,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3206 u128 128),(R (R Z7775 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4658,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u32 Z1627 32),Z5674,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6733,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1033 53),(R Z5158 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1942,Z5845,Z1942,Z1942⟩,⟨(R u53 Z2758 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4250,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1245 57),(R Z5334 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2143,Z6218,Z2143,Z2143⟩,⟨(R u121 Z2941 121),Z7523,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4508,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1502 32),Z5495,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u78 Z2378 78),Z6494,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3351,(R (R Z7839 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z849 65),Z4706,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5697,Z1729,Z1729⟩,⟨Z2613,Z6831,Z2613,Z2613⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1097,(R Z5177 u86 86),Z1097,Z1097⟩,⟨Z1973,Z5978,Z1973,Z1973⟩,⟨(R u53 Z2810 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4292 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1311,(R Z5389 u90 90),Z1311,Z1311⟩,⟨Z2217,Z6294,Z2217,Z2217⟩,⟨(R u57 Z3011 57),Z7637,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4584 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1558 32),(R Z5549 u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R (R Z6565 u64 64) u128 128),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3417⟩,⟨⟨(R Z914 u90 90),(R Z5065 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1790 u39 39),(R Z5767 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2678,Z6928,Z2678,Z2678⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,(R (R Z5073 u86 86) u90 90),Z935,Z935⟩,⟨(R u103 Z1803 103),(R Z5773 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2697 124),(R (R Z6958 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3883,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,(R Z5186 u86 86),Z1129,Z1129⟩,⟨(R u103 Z2007 103),Z6006,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2834 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4309 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,(R Z5396 u90 90),Z1358,Z1358⟩,⟨(R (R Z2238 u111 111) u123 123),Z6318,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R Z3024 u60 60),(R (R Z7659 u64 64) u128 128),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u78 Z695 78),Z4592,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5555,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u47 Z2456 47),(R (R Z6598 u64 64) u128 128),(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,(R Z5100 u86 86),Z968,Z968⟩,⟨(R u68 Z1853 68),Z5800,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z7083,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4162 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1176,Z5234,Z1176,Z1176⟩,⟨(R u103 Z2058 103),Z6082,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2885 u64 64),Z7445,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4384 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1392 u123 123),Z5446,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2290 u106 106),Z6382,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7735,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4628,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5586,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6672 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5134 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5828,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2747 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4196,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1218,Z5294,Z1218,Z1218⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R (R Z7485 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4475 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1479,Z5481,Z1479,Z1479⟩,⟨Z2353,Z6454,Z2353,Z2353⟩,⟨(R Z3233 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4672,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1659,Z5680,Z1659,Z1659⟩,⟨Z2585,(R (R Z6763 u64 64) u128 128),Z2585,Z2585⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3841,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),(R Z5164 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z5856,Z1957,Z1957⟩,⟨(R u53 Z2763 53),Z7270,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4258 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5355 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2154,Z6238,Z2154,Z2154⟩,⟨Z2946,(R (R Z7538 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z679 78),(R Z4554 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1511 32),Z5504,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u78 Z2389 78),(R (R Z6530 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3359⟩,⟨⟨Z873,Z4717,Z873,Z873⟩,⟨Z1744,(R Z5753 u106 106),Z1744,Z1744⟩,⟨Z2635,Z6852,Z2635,Z2635⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R (R Z5081 u86 86) u90 90),Z942,Z942⟩,⟨(R u4 Z1822 4),(R Z5782 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2701 124),Z6992,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3935 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R Z5207 u90 90),Z1151,Z1151⟩,⟨(R u103 Z2016 103),(R (R Z6028 u64 64) u128 128),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7401,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z493,Z4322,Z493,Z493⟩,⟨Z1364,(R Z5401 u90 90),Z1364,Z1364⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨(R u124 Z3098 124),(R (R Z7677 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4600,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u15 Z1567 15),Z5560,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u47 Z2463 47),Z6622,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z5106 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z5812,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z7112,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4170 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1180,Z5257,Z1180,Z1180⟩,⟨(R u103 Z2062 103),Z6102,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2898,(R (R Z7460 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z557 4),Z4392,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1406 32),Z5450,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2328,(R (R Z6400 u64 64) u128 128),Z2328,Z2328⟩,⟨(R Z3179 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4644,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1611 32),(R Z5666 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6688 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5149 u86 86) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z5834,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4218,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5308,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u121 Z2121 121),Z6174,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),Z7504,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z599,Z4482,Z599,Z599⟩,⟨Z1495,Z5486,Z1495,Z1495⟩,⟨Z2360,Z6470,Z2360,Z2360⟩,⟨(R (R Z3263 u111 111) u123 123),Z7804,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4686,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),Z5685,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R (R Z6792 u64 64) u128 128),Z2605,Z2605⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1082,(R Z5168 u86 86),Z1082,Z1082⟩,⟨Z1964,Z5868,Z1964,Z1964⟩,⟨(R u117 Z2784 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4275 u90 90) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1294,(R (R Z5375 u90 90) u106 106),Z1294,Z1294⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨(R u57 Z2954 57),(R (R Z7563 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4562 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1536 78),Z5523,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u47 Z2402 47),Z6542,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3376⟩,⟨⟨Z885,Z4730,Z885,Z885⟩,⟨(R Z1762 u106 106),(R Z5759 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2661 u123 123),(R (R Z6880 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z952,(R Z5088 u86 86),Z952,Z952⟩,⟨(R u4 Z1831 4),Z5789,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2706 124),Z7018,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4130 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,Z5215,Z1158,Z1158⟩,⟨(R (R u103 Z2027 103) u111 111),Z6042,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7424,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z529,Z4354,Z529,Z529⟩,⟨Z1373,(R Z5411 u90 90),Z1373,Z1373⟩,⟨(R Z2267 u60 60),Z6350,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7687 u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4614,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u15 Z1572 15),Z5567,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2472,Z6638,Z2472,Z2472⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z5113 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z5818,Z1865,Z1865⟩,⟨(R u117 Z2738 117),Z7128,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4184 u86 86),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1186,(R Z5276 u106 106),Z1186,Z1186⟩,⟨Z2067,Z6122,Z2067,Z2067⟩,⟨(R Z2907 u128 128),Z7466,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4404,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5469 u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2344 u111 111),Z6414,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3183,(R (R Z7765 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4652,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u32 Z1618 32),(R Z5671 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3827,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),(R (R Z5155 u86 86) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1935,Z5841,Z1935,Z1935⟩,⟨(R u53 Z2755 53),Z7206,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4234,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R Z5323 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4494,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,Z5490,Z1499,Z1499⟩,⟨(R Z2371 u14 14),(R (R Z6489 u64 64) u128 128),(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3337,(R (R Z7817 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),Z4696,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5689,Z1712,Z1712⟩,⟨Z2609,(R (R Z6805 u64 64) u128 128),Z2609,Z2609⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1090,(R Z5173 u86 86),Z1090,Z1090⟩,⟨Z1969,Z5966,Z1969,Z1969⟩,⟨Z2806,Z7297,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),(R Z4286 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R (R Z5381 u90 90) u106 106),Z1302,Z1302⟩,⟨(R u47 Z2196 47),Z6286,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7587 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4570 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1555 32),(R Z5543 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6554,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3412⟩,⟨⟨Z890,(R Z5061 u86 86),Z890,Z890⟩,⟨(R Z1787 u39 39),(R Z5763 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2666,Z6913,Z2666,Z2666⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5094 u86 86),Z961,Z961⟩,⟨(R u4 Z1837 4),Z5794,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,(R (R Z7033 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4150 u86 86) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1164,Z5226,Z1164,Z1164⟩,⟨Z2044,Z6062,Z2044,Z2044⟩,⟨(R Z2880 u64 64),(R (R Z7433 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z543,Z4368,Z543,Z543⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨(R u124 Z2276 124),Z6370,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7704 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4620,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1594,Z5575,Z1594,Z1594⟩,⟨Z2495,Z6654,Z2495,Z2495⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3786,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z5130 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5823,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2742 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4188 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1196 32),Z5285,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2072,Z6142,Z2072,Z2072⟩,⟨(R Z2911 u128 128),Z7474,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4418,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,Z5475,Z1471,Z1471⟩,⟨Z2348,Z6430,Z2348,Z2348⟩,⟨(R Z3207 u128 128),(R (R Z7781 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4660,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5675,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3832,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z5159 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1945,Z5846,Z1945,Z1945⟩,⟨(R u53 Z2759 53),Z7261,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4251,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),(R Z5338 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z6226,Z2145,Z2145⟩,⟨(R u121 Z2942 121),Z7527,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4509,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1504 32),Z5497,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2382,Z6498,Z2382,Z2382⟩,⟨Z3352,(R (R Z7845 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z851 65),Z4707,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,Z5701,Z1734,Z1734⟩,⟨Z2619,Z6839,Z2619,Z2619⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3879,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R Z5178 u86 86),Z1098,Z1098⟩,⟨Z1974,Z5982,Z1974,Z1974⟩,⟨(R u53 Z2817 53),Z7353,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z436,(R Z4294 u90 90),Z436,Z436⟩,⟨Z1313,(R Z5390 u90 90),Z1313,Z1313⟩,⟨Z2219,Z6298,Z2219,Z2219⟩,⟨(R u57 Z3012 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4586 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5550 u106 106),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u47 (R u15 Z2417 15) 47),(R (R Z6566 u64 64) u128 128),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3418⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5066 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u103 Z1796 103),(R Z5768 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2679,(R (R Z6931 u64 64) u128 128),Z2679,Z2679⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R (R Z5074 u86 86) u90 90),Z938,Z938⟩,⟨(R u103 Z1808 103),(R Z5777 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2698,(R (R Z6970 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z180 1),Z3884,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R Z5188 u86 86),Z1134,Z1134⟩,⟨(R u103 Z2009 103),Z6014,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7387 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4310 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1359,(R Z5397 u90 90),Z1359,Z1359⟩,⟨(R Z2239 u123 123),Z6322,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 Z3092 124),Z7661,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4594,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1564,Z5557,Z1564,Z1564⟩,⟨(R u47 Z2458 47),(R (R Z6600 u64 64) u128 128),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3749,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5101 u86 86),Z969,Z969⟩,⟨(R u68 Z1854 68),Z5801,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z7084,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4164 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1177,(R Z5248 u106 106),Z1177,Z1177⟩,⟨(R u103 Z2059 103),Z6086,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2891,Z7447,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z551 4),Z4386,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1393 u123 123),Z5447,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2295,Z6386,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7737,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4630,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5663 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6674,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3801,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5136 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5830,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2748 117),Z7173,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4198,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5296,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2086 57),(R (R Z6166 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4476 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1481,Z5482,Z1481,Z1481⟩,⟨Z2354,Z6458,Z2354,Z2354⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7799,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u32 Z777 32),Z4674,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1663 1),Z5681,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6785,Z2598,Z2598⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3854,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z5165 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,Z5859,Z1961,Z1961⟩,⟨(R u117 Z2780 117),Z7274,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4266 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5356 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2157,Z6242,Z2157,Z2157⟩,⟨(R u57 Z2951 57),Z7542,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4556 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1513 32),Z5505,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u78 Z2390 78),(R (R Z6532 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3372⟩,⟨⟨Z877,Z4718,Z877,Z877⟩,⟨Z1750,(R Z5754 u106 106),Z1750,Z1750⟩,⟨Z2649,Z6859,Z2649,Z2649⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z945,(R (R Z5082 u86 86) u90 90),Z945,Z945⟩,⟨(R u4 Z1825 4),(R Z5784 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2703 124),(R (R Z7000 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4122 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,Z5208,Z1153,Z1153⟩,⟨(R (R u103 Z2024 103) u111 111),Z6030,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u117 Z2845 117),Z7402,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4330 u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1368,(R Z5402 u90 90),Z1368,Z1368⟩,⟨Z2243,Z6342,Z2243,Z2243⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z7678,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z700 78),Z4602,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1568,Z5561,Z1568,Z1568⟩,⟨Z2465,(R (R Z6626 u64 64) u128 128),Z2465,Z2465⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z5107 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z5813,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z7114,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4172 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1181,(R Z5269 u106 106),Z1181,Z1181⟩,⟨(R u103 Z2064 103),Z6110,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2901,Z7461,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z560 4),Z4394,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u60 60),Z5453,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2330,Z6406,Z2330,Z2330⟩,⟨(R Z3180 u64 64),(R (R Z7753 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4646,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1612 32),(R Z5667 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6694,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3809,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5150 u86 86) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z7192,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4220,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),Z5309,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2123 121),Z6178,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),Z7506,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4486,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1496,Z5487,Z1496,Z1496⟩,⟨Z2362,Z6474,Z2362,Z2362⟩,⟨Z3317,(R (R Z7807 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4690,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5686,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2606,Z6794,Z2606,Z2606⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1084,(R Z5170 u86 86),Z1084,Z1084⟩,⟨Z1965,Z5871,Z1965,Z1965⟩,⟨(R u117 Z2785 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4276 u90 90) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,(R (R Z5376 u90 90) u106 106),Z1296,Z1296⟩,⟨(R u47 Z2190 47),Z6266,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u57 Z2955 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4564 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5524,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u47 Z2404 47),Z6544,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3378⟩,⟨⟨Z887,Z4731,Z887,Z887⟩,⟨(R Z1763 u106 106),(R Z5760 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,(R (R Z6900 u64 64) u128 128),Z2662,Z2662⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z5090 u86 86),Z954,Z954⟩,⟨(R u4 Z1833 4),Z5790,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2707 124),(R (R Z7021 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4134 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,Z5218,Z1160,Z1160⟩,⟨(R (R u103 Z2028 103) u111 111),Z6046,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2859,Z7428,Z2859,Z2859⟩⟩,⟨⟨Z535,Z4362,Z535,Z535⟩,⟨Z1375,(R Z5414 u90 90),Z1375,Z1375⟩,⟨(R Z2268 u60 60),Z6354,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7691,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z704 78),Z4616,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u15 Z1573 15),Z5568,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2480 u64 64),Z6646,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3782,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z5114 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z5819,Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4185 u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1191 32),Z5277,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2068,Z6126,Z2068,Z2068⟩,⟨Z2908,(R (R Z7467 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z566 4),Z4408,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,(R Z5472 u106 106),Z1447,Z1447⟩,⟨(R Z2345 u111 111),Z6418,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3184 u64 64),(R (R Z7768 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4654,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u32 Z1620 32),Z5672,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6712 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3828,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1030 53),(R (R Z5156 u86 86) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u53 Z2756 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4238,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R Z5326 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),Z6210,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),Z7514,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4498,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1500,Z5492,Z1500,Z1500⟩,⟨Z2376,(R (R Z6490 u64 64) u128 128),Z2376,Z2376⟩,⟨Z3339,(R (R Z7829 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,Z5691,Z1720,Z1720⟩,⟨Z2610,Z6823,Z2610,Z2610⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1093,(R Z5174 u86 86),Z1093,Z1093⟩,⟨Z1971,Z5970,Z1971,Z1971⟩,⟨(R u53 Z2807 53),Z7303,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4290 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,(R Z5382 u90 90),Z1305,Z1305⟩,⟨Z2198,(R (R Z6290 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2977 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4574 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5544 u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6562,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3413⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5063 u86 86) u106 106),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1788 u39 39),(R Z5764 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,(R (R Z6916 u64 64) u128 128),Z2667,Z2667⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R Z5095 u86 86),Z964,Z964⟩,⟨(R u4 Z1838 4),Z5795,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,(R (R Z4151 u86 86) u106 106),Z225,Z225⟩,⟨Z1165,Z5227,Z1165,Z1165⟩,⟨(R Z2052 u39 39),Z6066,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2881 u64 64),Z7438,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4374,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1389 u123 123),Z5430,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u124 Z2278 124),Z6372,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7708,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4622,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1597,Z5576,Z1597,Z1597⟩,⟨Z2498,Z6658,Z2498,Z2498⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3787,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z5131 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z5824,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4190 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1197 32),Z5288,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2073,Z6146,Z2073,Z2073⟩,⟨(R u57 Z2914 57),Z7475,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4420,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z5476,Z1472,Z1472⟩,⟨Z2349,Z6442,Z2349,Z2349⟩,⟨(R Z3208 u128 128),Z7783,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4666,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5676,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2576,Z6756,Z2576,Z2576⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3833,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R Z5160 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,Z5848,Z1949,Z1949⟩,⟨(R u53 Z2760 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4252,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1274 121),(R Z5339 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2147,(R (R Z6230 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u121 Z2943 121),(R (R Z7530 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z644,Z4510,Z644,Z644⟩,⟨Z1505,Z5498,Z1505,Z1505⟩,⟨(R u78 Z2383 78),Z6510,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3353,(R (R Z7851 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z854 65),Z4708,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z5703,Z1735,Z1735⟩,⟨Z2622,Z6840,Z2622,Z2622⟩,Z3621⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1100,(R Z5179 u86 86),Z1100,Z1100⟩,⟨Z1975,Z5990,Z1975,Z1975⟩,⟨(R u53 Z2819 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z440,(R Z4298 u90 90),Z440,Z440⟩,⟨Z1341,(R Z5391 u90 90),Z1341,Z1341⟩,⟨Z2224,Z6302,Z2224,Z2224⟩,⟨(R u57 Z3013 57),Z7644,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4587 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1560 32),Z5551,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R (R Z6568 u64 64) u128 128),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3420⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5067 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u103 Z1797 103),(R Z5769 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2692 u60 60),Z6936,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R (R Z5076 u86 86) u90 90),Z940,Z940⟩,⟨Z1815,(R Z5778 u106 106),Z1815,Z1815⟩,⟨Z2699,(R (R Z6981 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z181 1),Z3886,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1135,(R Z5189 u86 86),Z1135,Z1135⟩,⟨(R u103 Z2010 103),Z6022,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2836 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4311 u90 90),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1362,(R Z5398 u90 90),Z1362,Z1362⟩,⟨(R (R Z2240 u111 111) u123 123),Z6326,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u124 Z3093 124),(R (R Z7666 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4596,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u15 Z1565 15),Z5558,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u47 Z2459 47),Z6602,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3481⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R Z5103 u86 86),Z970,Z970⟩,⟨(R u68 Z1857 68),Z5802,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z7091,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4166 u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1178,Z5249,Z1178,Z1178⟩,⟨(R u103 Z2060 103),(R (R Z6098 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2895,Z7448,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z554 4),Z4388,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5448,Z1394,Z1394⟩,⟨(R u47 Z2299 47),Z6394,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7740 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4634,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5664 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6682,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3803,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5137 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5831,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2749 117),Z7178,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4206,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5297,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u57 Z2089 57),(R (R Z6168 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),Z7490,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4478,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z5483,Z1485,Z1485⟩,⟨Z2356,Z6462,Z2356,Z2356⟩,⟨(R (R Z3259 u123 123) u128 128),Z7801,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z797 78),Z4676,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1680,Z5682,Z1680,Z1680⟩,⟨Z2601,Z6787,Z2601,Z2601⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3856,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1070 u86 86),(R Z5166 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1962,Z5862,Z1962,Z1962⟩,⟨(R u117 Z2781 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4268 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),(R Z5362 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2159,Z6246,Z2159,Z2159⟩,⟨(R u57 Z2952 57),(R (R Z7545 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4558 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1515 32),Z5508,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u78 Z2394 78),Z6534,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3373⟩,⟨⟨Z879,Z4719,Z879,Z879⟩,⟨(R Z1760 u106 106),(R Z5755 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,(R (R Z6862 u64 64) u128 128),Z2658,Z2658⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z948,(R (R Z5086 u86 86) u90 90),Z948,Z948⟩,⟨(R u4 Z1827 4),(R Z5785 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,(R (R Z7008 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4126 u86 86) u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1154,Z5213,Z1154,Z1154⟩,⟨(R (R u103 Z2025 103) u111 111),Z6034,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7403,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4346,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1370,(R Z5406 u90 90),Z1370,Z1370⟩,⟨Z2264,(R (R Z6346 u64 64) u128 128),Z2264,Z2264⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z7681 u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z701 78),Z4606,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u15 Z1569 15),Z5562,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2467,(R (R Z6628 u64 64) u128 128),Z2467,Z2467⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z5108 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z5816,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4174 u86 86),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1182,(R Z5270 u106 106),Z1182,Z1182⟩,⟨(R u103 Z2065 103),Z6114,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2904,Z7462,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z561 4),Z4396,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1429 124),(R Z5465 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2339,Z6410,Z2339,Z2339⟩,⟨(R Z3181 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4648,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u32 Z1614 32),(R Z5668 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6698 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5151 u86 86) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,Z5838,Z1928,Z1928⟩,⟨Z2753,Z7198,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),Z4222,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5312,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u121 Z2125 121),Z6186,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z7508,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨Z1497,Z5488,Z1497,Z1497⟩,⟨Z2365,Z6478,Z2365,Z2365⟩,⟨Z3321,(R (R Z7811 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z817 1),Z4692,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5687,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6796,Z2607,Z2607⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1087,(R Z5171 u86 86),Z1087,Z1087⟩,⟨Z1966,Z5954,Z1966,Z1966⟩,⟨(R u117 Z2787 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4278 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,(R (R Z5378 u90 90) u106 106),Z1299,Z1299⟩,⟨(R u47 Z2194 47),Z6270,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2956 57),Z7580,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4566 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6546,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3380⟩,⟨⟨Z888,Z4732,Z888,Z888⟩,⟨(R Z1764 u106 106),(R Z5761 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2663 u123 123),Z6902,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,(R (R Z5092 u86 86) u106 106),Z956,Z956⟩,⟨(R u4 Z1834 4),Z5791,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2709 124),(R (R Z7026 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4136 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,Z5221,Z1161,Z1161⟩,⟨(R (R u103 Z2029 103) u111 111),Z6050,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2865,Z7429,Z2865,Z2865⟩⟩,⟨⟨(R Z540 u79 79),Z4366,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1379,(R Z5417 u90 90),Z1379,Z1379⟩,⟨Z2273,Z6358,Z2273,Z2273⟩,⟨Z3105,Z7695,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z706 15),Z4618,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1590,Z5570,Z1590,Z1590⟩,⟨Z2491,(R (R Z6650 u64 64) u128 128),Z2491,Z2491⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3783,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5128 u86 86) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z5821,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,(R Z4186 u86 86),Z334,Z334⟩,⟨(R u32 Z1193 32),Z5278,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2070,Z6130,Z2070,Z2070⟩,⟨(R Z2909 u128 128),Z7472,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4414,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,Z5473,Z1469,Z1469⟩,⟨Z2346,Z6422,Z2346,Z2346⟩,⟨(R Z3205 u128 128),Z7772,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),Z4656,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1623 32),Z5673,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3829,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z5157 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1939,Z5843,Z1939,Z1939⟩,⟨(R u53 Z2757 53),Z7248,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4246,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1244 57),(R (R Z5330 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2141,Z6214,Z2141,Z2141⟩,⟨(R u121 Z2940 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4506,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1501 32),Z5493,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2377,(R (R Z6492 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3341,(R (R Z7836 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z845 65),Z4704,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z5692,Z1726,Z1726⟩,⟨Z2611,(R (R Z6828 u64 64) u128 128),Z2611,Z2611⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1095,(R Z5176 u86 86),Z1095,Z1095⟩,⟨Z1972,Z5974,Z1972,Z1972⟩,⟨(R u53 Z2808 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4291 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,(R Z5383 u90 90),Z1310,Z1310⟩,⟨(R u47 Z2207 47),(R (R Z6292 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3010 57),(R (R Z7611 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4582 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1557 32),(R Z5547 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2413 47),Z6564,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3415⟩,⟨⟨(R Z913 u86 86),(R Z5064 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1789,(R Z5766 u106 106),Z1789,Z1789⟩,⟨Z2669,Z6917,Z2669,Z2669⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,(R Z5096 u86 86),Z966,Z966⟩,⟨(R u68 Z1848 68),Z5797,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),Z7059,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,(R Z4154 u86 86),Z228,Z228⟩,⟨Z1169,Z5228,Z1169,Z1169⟩,⟨(R Z2055 u39 39),Z6074,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2882,(R (R Z7443 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z545 u79 79),Z4376,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1390 u123 123),(R Z5444 u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u124 Z2285 124),Z6374,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7729 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4624,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5580,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6666,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3789,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5132 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z5826,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4192 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1205,Z5291,Z1205,Z1205⟩,⟨Z2076,Z6150,Z2076,Z2076⟩,⟨(R u57 Z2918 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4473 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,Z5477,Z1473,Z1473⟩,⟨Z2350,(R (R Z6446 u64 64) u128 128),Z2350,Z2350⟩,⟨Z3209,(R (R Z7786 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨(R (R u32 Z1630 32) u64 64),Z5678,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2581,Z6758,Z2581,Z2581⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3835,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R Z5161 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z5849,Z1951,Z1951⟩,⟨(R u53 Z2761 53),Z7266,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4254 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1276 121),(R (R Z5353 u90 90) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2149,(R (R Z6232 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u121 Z2944 121),Z7531,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z645,Z4511,Z645,Z645⟩,⟨Z1507,Z5499,Z1507,Z1507⟩,⟨(R u78 Z2384 78),Z6518,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3355⟩,⟨⟨Z859,Z4714,Z859,Z859⟩,⟨Z1736,Z5704,Z1736,Z1736⟩,⟨Z2623,(R (R Z6847 u64 64) u128 128),Z2623,Z2623⟩,Z3629⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3881,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1101,(R Z5181 u86 86),Z1101,Z1101⟩,⟨Z1976,Z6000,Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z7362,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z450,(R Z4306 u90 90),Z450,Z450⟩,⟨Z1348,(R Z5393 u90 90),Z1348,Z1348⟩,⟨Z2230,Z6310,Z2230,Z2230⟩,⟨(R u57 Z3014 57),Z7646,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4588 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5552,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2454,Z6578,Z2454,Z2454⟩,Z3422⟩,⟨⟨Z917,(R Z5071 u86 86),Z917,Z917⟩,⟨Z1799,(R Z5770 u106 106),Z1799,Z1799⟩,⟨Z2693,Z6942,Z2693,Z2693⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30129 ok30129)
