import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s32965 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 88521357615255) (lf 125356808634426) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094074925) (lf 7010429357724455305228) (lf 4094074925) (lf 4094074925)) (node (lf 6107619359) (lf 7969876227838769135638) (lf 6107619359) (lf 6107619359))) (node (node (lf 7379454317793767374980) (lf 3375481) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 127005338427555) (lf 747674510601535500) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670170696942895236) (lf 7674737324360576057356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108407095464) (lf 7969741125347505913888) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11879456909) (lf 14630469639) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486564) (lf 882787996981035030) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 990895281644470286) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 6936804525309719674918) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 6862999537914772619308) (lf 12416393365) (lf 12416393365)) (node (lf 33538661720085) (lf 972868785621631014) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 7010591491709087449108) (lf 134704738771093) (lf 134704738771093)) (node (lf 3178765) (lf 1044953873959813188) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 10625473221738958618640) (lf 14630469710) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819226783) (lf 6493947545257412608012) (lf 12819226783) (lf 12819226783)) (node (lf 120960776274080) (lf 6789149501329412243482) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 7453250302387237781643) (lf 1089564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637749927) (lf 693632414584619022) (lf 15637749927) (lf 15637749927)) (node (lf 963880284776317062) (lf 7305577264003856629774) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958115) (lf 990893083829141536) (lf 1958115) (lf 1958115))) (node (node (lf 12013723795) (lf 94565516541980) (lf 12013723795) (lf 12013723795)) (node (lf 105015240155303) (lf 1130507970409906202) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364581849158054887438) (lf 6936651393026784149524) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 991349) (lf 7674674293757002055728) (lf 991349) (lf 991349))) (node (node (lf 85232590957988797898440714) (lf 125355869110316) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002857885867424759972) (lf 882806688678707256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839052823) (lf 7305793440084505690132) (lf 5839052823) (lf 5839052823)) (lf 3326229))) (node (node (node (lf 1613957) (lf 3440987) (lf 1613957) (lf 1613957)) (node (lf 11476983971) (lf 14362214486) (lf 11476983971) (lf 11476983971)) (node (lf 1515697) (lf 990879888347234316) (lf 1515697) (lf 1515697)) (node (lf 134705812644005) (lf 7969840201240773361690) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 918828891648401540) (lf 1026915281966759980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745468587) (lf 720657310883774484) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 6493947546356924235790) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 7674728328156437577760) (lf 7315693645) (lf 7315693645))) (node (node (lf 954846693886673028) (lf 917532) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 62125695688745) (lf 882793494539173920) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 6493974571253223391252) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 7969930285327948841008) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477275) (lf 119858445107246) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 891817186468347966) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882133) (lf 6789122477532624715798) (lf 66526426882133) (lf 66526426882133)) (lf 3195173))) (node (node (node (lf 598057) (lf 3457383) (lf 598057) (lf 598057)) (node (lf 125906229436579) (lf 137999715950628) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 6936804511016068513804) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288199) (lf 6125057710773940551712) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187857) (lf 13690830853) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651620) (lf 120956211978260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 1044925283033186318) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 7010555471708161441828) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 918821192918990878) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 1022421580024102948) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 990882087907393556) (lf 48933972369429) (lf 48933972369429)) (node (lf 208914994790460) (lf 127558114279480) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 18144022421519) (lf 119858847760436) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399648923) (lf 6493893502061884063756) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 6936768487716607623190) (lf 1794139) (lf 1794139)) (lf 3244337)))) (node (node (node (node (lf 286727) (lf 3195205) (lf 286727) (lf 286727)) (node (lf 105014166282383) (lf 112157702864972) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685107381) (lf 990873291277369356) (lf 12685107381) (lf 12685107381)) (node (lf 192420575363102) (lf 6125039693076896153626) (lf 192420575363102) (lf 192420575363102))) (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 1035923583082487942) (lf 846753702403866636) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 47834058006599) (lf 990906276626694156) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 6936768493214165762080) (lf 892971) (lf 892971))) (node (node (lf 14027202705) (lf 15436128358) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488437388) (lf 720660609418657818) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 7674728318260832927758) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 1044936279760240678) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 7896044227642150830124) (lf 14564139161) (lf 14564139161)) (node (lf 101716973740181) (lf 846773493613166640) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1044936278552281108) (lf 134704470204565) (lf 134704470204565)) (node (lf 3293453) (lf 127558114394182) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3260753) (lf 1597579) (lf 1597579)) (node (lf 1297054836638023696) (lf 983118) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819341489) (lf 7674539165976971395084) (lf 12819341489) (lf 12819341489)) (node (lf 811043) (lf 1044926383350136858) (lf 811043) (lf 811043))) (node (node (lf 42333143965709) (lf 783713205641134110) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416589993) (lf 1022408384407977998) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 5903633721598635327502) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 7305757417884556427296) (lf 1859787) (lf 1859787))) (node (node (lf 7748434236364146507923) (lf 102262098051100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015105904783) (lf 127558583795738) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434569) (lf 5903651739295679725588) (lf 62127843434569) (lf 62127843434569)) (node (lf 958565) (lf 7231970450385677025328) (lf 958565) (lf 958565))) (node (node (lf 120407194820747) (lf 810743595673223214) (lf 120407194820747) (lf 120407194820747)) (node (lf 9002857885867424645268) (lf 127558584041528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 990900779605344276) (lf 135804250415303) (lf 135804250415303)) (lf 3277079))) (node (node (node (lf 581639) (lf 3162463) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 7231862344203410636812) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 7305766421785276301338) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 81604190059559036492267526) (lf 11678031918) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11745452195) (lf 747678908648046612) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 6125039686479826386958) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 7674737335355692335136) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 6862972508620426952734) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795094032) (lf 120957017284640) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430150867) (lf 7231844334202947633172) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 7010609525898806263864) (lf 974935) (lf 974935))) (node (node (lf 18143888187405) (lf 11677925422) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 891820485003231300) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865689) (lf 7674566193072293806102) (lf 66526426865689) (lf 66526426865689)) (lf 3326245))) (node (node (node (lf 1384583) (lf 3539307) (lf 1384583) (lf 1384583)) (node (lf 125906229502117) (lf 138001460781118) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 7010609501709550452748) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 7010501426313609642016) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957263) (lf 1089614) (lf 5435957263) (lf 5435957263)) (node (lf 103915460059301) (lf 693636812631130134) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 7231871352502177021966) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662171696) (lf 7674674287159932289060) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5972893719) (lf 954849989938020382) (lf 5972893719) (lf 5972893719)) (node (lf 12550840499) (lf 120957285720100) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623764) (lf 6936723450620822208532) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260675) (lf 7674737350748855124028) (lf 3260675) (lf 3260675))) (node (node (lf 2214846479) (lf 12080513076) (lf 2214846479) (lf 2214846479)) (node (lf 9224227824150620029098) (lf 7674485122781442850828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 6936804516513626652694) (lf 121510733373595) (lf 121510733373595)) (lf 3522869)))) (node (node (node (node (lf 548875) (lf 3342661) (lf 548875) (lf 548875)) (node (lf 105014031999119) (lf 119860458373196) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916332548268) (lf 6124994649384040972300) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832836769) (lf 7010483408616565243930) (lf 14832836769) (lf 14832836769))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 3288670247) (lf 882782499422896140) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 5682263785514463297550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 7674638256163890004000) (lf 811051) (lf 811051))) (node (node (lf 1812111379) (lf 1089648) (lf 1812111379) (lf 1812111379)) (node (lf 26941189316623) (lf 747682207182929946) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 990900779202691086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 990895283255083046) (lf 2023603) (lf 2023603))) (node (node (lf 50029859676187) (lf 918828889500385324) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916265447589) (lf 882802290632196144) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 7969840197942238478356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1319071) (lf 8486529211176512684116) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 6125039685380314759180) (lf 1564849) (lf 1564849)) (node (lf 1859747) (lf 990888685379911706) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 86870479208478) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 1022420479036063758) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 6936651389728249266190) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 1044938478380875808) (lf 1663147) (lf 1663147))) (node (node (lf 46732801187861) (lf 13690830876) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010555477762724118670) (lf 792721501991600160) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 6936669407425293664276) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564533) (lf 990895283926171696) (lf 7852564533) (lf 7852564533))) (node (node (lf 837756402512576650) (lf 7822338317239982850094) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3825524759) (lf 891816086956720188) (lf 3825524759) (lf 3825524759)) (node (lf 135804116066455) (lf 6125012669280108625942) (lf 135804116066455) (lf 135804116066455)) (lf 3277083))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (node (lf 88255274414891845003001860) (lf 15301738596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 7969741114352389636108) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 7969876230037792391194) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 96216999387275) (lf 12080021511) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550758539) (lf 828743701940862996) (lf 12550758539) (lf 12550758539)) (node (lf 5167996995) (lf 7010483402019495477262) (lf 5167996995) (lf 5167996995)) (node (lf 130307430383788) (lf 7969930276531855818784) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 118207768879251) (lf 7527082316872943042590) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526737) (lf 138004279853088) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698602707) (lf 990879888884105236) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264583224) (lf 1044938479991488568) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10478020867438799962132) (lf 1035926877187457076) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638710399003) (lf 120959567421510) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384981) (lf 6125057705276382412822) (lf 14564384981) (lf 14564384981)) (lf 3309863))) (node (node (node (lf 1384581) (lf 3441009) (lf 1384581) (lf 1384581)) (node (lf 8412526040113556504708) (lf 666609717308719116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 990895281510252556) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076843046387410583718) (lf 1044925284241145888) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 14228168788) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 1022407285433204758) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 6936768483318561112078) (lf 114912724082885) (lf 114912724082885)) (node (lf 958563) (lf 990895283120865316) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 119857371365406) (lf 3825475609) (lf 3825475609)) (node (lf 12550824083) (lf 828753597545512998) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 6789194534027151147028) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 7969876249829001691198) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 12482887738) (lf 2080595991) (lf 2080595991)) (node (lf 9224227823600260169882) (lf 5534689831825006821388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 7010609507207108591638) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227961)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 855771900802187406) (lf 13691191372) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576082975) (lf 990874390789013516) (lf 34638576082975) (lf 34638576082975)) (node (lf 1777873) (lf 990879889286758426) (lf 1777873) (lf 1777873))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 3825606697) (lf 138003474382860) (lf 3825606697) (lf 3825606697)) (node (lf 118210990497987) (lf 6789068429939049660430) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941731) (lf 6936804522011184791584) (lf 1941731) (lf 1941731))) (node (node (lf 10403094675) (lf 1089656) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943850287122169894) (lf 828747000475746330) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465223) (lf 127558113935374) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7969930279830390702118) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 116559775957036) (lf 50031738740763) (lf 50031738740763)) (node (lf 134702591025301) (lf 138003474677808) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 7674701299961603538964) (lf 48934106587207) (lf 48934106587207)) (lf 3195157))) (node (node (node (lf 565253) (lf 3277145) (lf 565253) (lf 565253)) (node (lf 3422855203) (lf 14228062292) (lf 3422855203) (lf 3422855203)) (node (lf 1548473) (lf 7010483400919983849484) (lf 1548473) (lf 1548473)) (node (lf 134706081112293) (lf 990893083426488346) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 774698310208405636) (lf 10604306462) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959808043) (lf 127558583697422) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 990874390923231246) (lf 14027399367) (lf 14027399367)) (node (lf 925805) (lf 7969849211738563002400) (lf 925805) (lf 925805))) (node (node (lf 83418980840616371656237060) (lf 14362001436) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715618958) (lf 1130506871300915232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912656949392) (lf 990876590349172756) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443416757) (lf 7674728336952530599984) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983751221386) (lf 11677581358) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515577) (lf 138003474776124) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 990876590483390486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244321))) (node (node (node (lf 335889) (lf 3457381) (lf 335889) (lf 335889)) (node (lf 99517145063587) (lf 983152) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 7010555458514021908492) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 990906277566218266) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 711647915559436422) (lf 102263507845178) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538393350181) (lf 855765299705135124) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 990879888481452046) (lf 6107521091) (lf 6107521091)) (node (lf 7584210991) (lf 1044953871543894048) (lf 7584210991) (lf 7584210991))) (node (node (lf 7895918115861830975622) (lf 102265185058846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686289) (lf 828752498033885220) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 6936714443421567451156) (lf 14698569875) (lf 14698569875)) (node (lf 25502318700) (lf 7969876246530466807864) (lf 25502318700) (lf 25502318700))) (node (node (lf 18144022454295) (lf 116560312827956) (lf 18144022454295) (lf 18144022454295)) (node (lf 11584834534455803985946) (lf 15571058787) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564384921) (lf 7231871356900223533078) (lf 14564384921) (lf 14564384921)) (lf 3457327))) (node (node (node (lf 1646737) (lf 3359091) (lf 1646737) (lf 1646737)) (node (lf 88859811084653856798556166) (lf 1022401787203895308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 7969849200743446724620) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108541542600) (lf 7010510433512864399392) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10805715087) (lf 14362001415) (lf 10805715087) (lf 10805715087)) (node (lf 130304812884133) (lf 828744801452490774) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 990888684574605326) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7231916401692590342182) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 126454441230366) (lf 10805780631) (lf 10805780631)) (node (lf 29140480991253) (lf 1022421580158320678) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007239381) (lf 7674638249566820237332) (lf 134705007239381) (lf 134705007239381)) (node (lf 3227913) (lf 7969885260326791331908) (lf 3227913) (lf 3227913))) (node (node (lf 34636696838159) (lf 117660227125306) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064438813) (lf 6124985642184786214924) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733455565) (lf 990895282181341206) (lf 121510733455565) (lf 121510733455565)) (lf 3473723))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 88521357615247) (lf 126456320278586) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094074909) (lf 7231790286609372577804) (lf 4094074909) (lf 4094074909)) (node (lf 6107553823) (lf 990906277297782806) (lf 6107553823) (lf 6107553823))) (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 783718705347707014) (lf 1022408384273760268) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8412670172895966150788) (lf 7969885229540465754124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909421) (lf 990883188224344096) (lf 909421) (lf 909421))) (node (node (lf 14026940557) (lf 15301910628) (lf 14026940557) (lf 14026940557)) (node (lf 8707655931444491223180) (lf 972859989528608790) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1044938477172916238) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056437) (lf 7305739406784581795878) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 810742496161595436) (lf 14563877013) (lf 14563877013)) (node (lf 93091568025198314593337380) (lf 120957419937830) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 7674674278363839266836) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195149) (lf 127558114377796) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 10625473221738958618640) (lf 15301640270) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911243935) (lf 6789095450437302304780) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 7010510430214329516058) (lf 827491) (lf 827491))) (node (node (lf 1155085) (lf 229383) (lf 1155085) (lf 1155085)) (node (lf 11879653541) (lf 1130488178395004942) (lf 11879653541) (lf 11879653541)) (node (lf 1035937878814244998) (lf 7969660050658608447502) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056431) (lf 1044936279357587488) (lf 2056431) (lf 2056431))) (node (node (lf 14161207443) (lf 11543085084) (lf 14161207443) (lf 14161207443)) (node (lf 97318524477583) (lf 882790196004290586) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 7010438369321756573716) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 990893084902883376) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008776339) (lf 126455380754476) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002857885867424759956) (lf 891813887933464632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 7674728321559367811092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391))) (node (node (node (lf 122887) (lf 3473755) (lf 122887) (lf 122887)) (node (lf 12013854883) (lf 14362280022) (lf 12013854883) (lf 12013854883)) (node (lf 1515681) (lf 1044923083875680268) (lf 1515681) (lf 1515681)) (node (lf 128108474179749) (lf 990895282449776666) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1171471) (lf 94566926450732) (lf 1171471) (lf 1171471)) (node (lf 11611234467) (lf 1022405086275698708) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 6936669404126758780942) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 7969876233336327274528) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230218758660702340) (lf 983068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688721) (lf 891800693793931296) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839151171) (lf 6789122476433113088020) (lf 5839151171) (lf 5839151171)) (node (lf 991351) (lf 990906279042613296) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 125356003328046) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 936853182742134846) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882121) (lf 6936696430122569564182) (lf 66526426882121) (lf 66526426882121)) (lf 3227941))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 99517413531813) (lf 138000521257008) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 7969822179145682452492) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288167) (lf 6493992592248802672672) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1140973581) (lf 13691297868) (lf 1140973581) (lf 1140973581)) (node (lf 90673421238059478307651596) (lf 138003474448404) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 6494001589552452780046) (lf 14698504331) (lf 14698504331)) (node (lf 16040902830) (lf 7674638258362913259556) (lf 16040902830) (lf 16040902830))) (node (node (lf 1677910037) (lf 918821193455861790) (lf 1677910037) (lf 1677910037)) (node (lf 483379) (lf 882795693562429476) (lf 483379) (lf 483379)) (node (lf 48933972254741) (lf 1044925283435839508) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 990896384243122236) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121431) (lf 8486529193584326639668) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399583387) (lf 6789041407241773760524) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107521051) (lf 7674638250666331865110) (lf 6107521051) (lf 6107521051)) (lf 3260721)))) (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 87421577519247) (lf 13690847308) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107373) (lf 1044916486805815308) (lf 12685107373) (lf 12685107373)) (node (lf 192420306862110) (lf 6493974574551758274586) (lf 192420306862110) (lf 192420306862110))) (node (node (lf 1812062219) (lf 3219847) (lf 1812062219) (lf 1812062219)) (node (lf 1035923583015338118) (lf 1022420478901846028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151028807) (lf 990910674673270796) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 7010555469509138186272) (lf 909387) (lf 909387))) (node (node (lf 7674638256168252850316) (lf 15435874311) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1433647) (lf 1022405086678351898) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 1044942875219492878) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056439) (lf 7010609516003201613862) (lf 2056439) (lf 2056439))) (node (node (lf 7969822190145161576596) (lf 837764096207568940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995749) (lf 1022420481317765168) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 7010609506107596963860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 1044953874765119568) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 1297054836503805968) (lf 117661971955796) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1564861) (lf 7969687071156861091852) (lf 1564861) (lf 1564861)) (node (lf 1876195) (lf 6936768489915630878746) (lf 1876195) (lf 1876195))) (node (node (lf 42334217805837) (lf 837756401169678366) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637815465) (lf 792711606386950158) (lf 15637815465) (lf 15637815465)) (node (lf 4899528773) (lf 6124994650483552600078) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 7674692299359418548256) (lf 1859755) (lf 1859755))) (node (node (lf 1220629) (lf 12482723868) (lf 1220629) (lf 1220629)) (node (lf 105015105872015) (lf 738678306463055904) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434513) (lf 6125012668180596998164) (lf 62127843434513) (lf 62127843434513)) (node (lf 958549) (lf 7305757426680649449520) (lf 958549) (lf 958549))) (node (node (lf 120409073901723) (lf 98967723868206) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825623079) (lf 855787289937690684) (lf 3825623079) (lf 3825623079)) (node (lf 119311441649815) (lf 990906277163565076) (lf 119311441649815) (lf 119311441649815)) (lf 3293463))) (node (node (node (lf 1171591) (lf 3211615) (lf 1171591) (lf 1171591)) (node (lf 55528894341157) (lf 14630649946) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 990882087370522636) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 7674701303260138422298) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81605370651179753903570950) (lf 11678048302) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550791339) (lf 1022408384810631188) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769540) (lf 6493974567954688507918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676941) (lf 7969885240535582031904) (lf 15906676941) (lf 15906676941))) (node (node (lf 5838725143) (lf 7822203200455068467230) (lf 5838725143) (lf 5838725143)) (node (lf 11216124826914660876304) (lf 138003474546720) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698586323) (lf 7305631310497920057364) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 7674692312553558081592) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477269) (lf 837768491972378676) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 972885278296047684) (lf 12416622745) (lf 12416622745)) (node (lf 12691760790363645214744) (lf 7969714098252183502870) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162407))) (node (node (node (lf 1646727) (lf 3285391) (lf 1646727) (lf 1646727)) (node (lf 6641602578041397330052) (lf 138001863434308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 7231970430594467725324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 7674584212968361459744) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 638983) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 1130488178931875862) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 7305658328797149446158) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510795824) (lf 990893084097576996) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 116558836432926) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 127558583877668) (lf 12148170915) (lf 12148170915)) (node (lf 12544308434414017740820) (lf 7010510426915794632724) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293443) (lf 7969885255928744820796) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 12080578612) (lf 4228128799) (lf 4228128799)) (node (lf 9224227824150620029082) (lf 7969633027961332547596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020867820241098) (lf 7674674279463350894614) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 7010483411371519295630) (lf 125358016593996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 6493929530858903093260) (lf 1564735) (lf 1564735)) (node (lf 1810641) (lf 7231844337501482516506) (lf 1810641) (lf 1810641))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 3825541159) (lf 891789698677653516) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 5903624714399380570126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 7969786161343779700768) (lf 614443) (lf 614443))) (node (node (lf 1812127763) (lf 917511) (lf 1812127763) (lf 1812127763)) (node (lf 34637904994319) (lf 1022408385213284378) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 1044943974731137038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 7674701309857208188966) (lf 2056403) (lf 2056403))) (node (node (lf 32437539397651) (lf 918828890037256236) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447573) (lf 891809489886953520) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 990895282047123476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223))) (node (node (node (lf 106501) (lf 3178841) (lf 106501) (lf 106501)) (node (lf 1319057) (lf 125358553464916) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 6493974566855176880140) (lf 1564833) (lf 1564833)) (node (lf 1876069) (lf 6936804518712649908250) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098436) (lf 10603446277) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3154485291) (lf 855762001170251790) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 7010438366023221690382) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 7231979448788838760480) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83417800140907063963435012) (lf 639004) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 828750299010629664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 7010456383720266088468) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852433461) (lf 1044938479454617648) (lf 7852433461) (lf 7852433461))) (node (node (lf 981871590588432522) (lf 112161863598126) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4228177943) (lf 936852083230507068) (lf 4228177943) (lf 4228177943)) (node (lf 1108004270019068102) (lf 6493947550754970746902) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3490077))) (node (node (node (lf 598023) (lf 3514795) (lf 598023) (lf 598023)) (node (lf 88255274414894044026257412) (lf 15301804132) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13624713411) (lf 990883186882166796) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 990899680496353306) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 96217938927759) (lf 12080701492) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 846758100450377748) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 7305631307199385174030) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 990906277968871456) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 810734801861902366) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702697) (lf 747687704741068836) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 1044923084412551188) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466033208) (lf 7674701319752812838968) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478020867438799962124) (lf 98963563331636) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 34638576050203) (lf 127558584156230) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441764553) (lf 6494001593950499291158) (lf 119311441764553) (lf 119311441764553)) (lf 3375405))) (node (node (node (lf 1646725) (lf 3457393) (lf 1646725) (lf 1646725)) (node (lf 8412526040113757855876) (lf 1022398488668962828) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 117111747289283) (lf 1044938477038698508) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 6494001599448057430048) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 14227767303) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577765) (lf 747680008159674390) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 7010555459613533536270) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 990906278237306916) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 1026907583976079390) (lf 5972959257) (lf 5972959257)) (node (lf 837768498751226002) (lf 1022418281623388198) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510330785989) (lf 6936768486617095995412) (lf 121510330785989) (lf 121510330785989)) (node (lf 3383707) (lf 7969930293024530235454) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870927) (lf 8412670162993851039802) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 5682263784414951669772) (lf 1548349) (lf 1548349)) (node (lf 1126020317460381850) (lf 7305757412386998288406) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 855771900802154638) (lf 116555749425230) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228243487) (lf 1044917586317459468) (lf 4228243487) (lf 4228243487)) (node (lf 14564335777) (lf 1044923084815204378) (lf 14564335777) (lf 14564335777))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 11342766245) (lf 127558583681036) (lf 11342766245) (lf 11342766245)) (node (lf 127007083520195) (lf 6936642382528994508814) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056429) (lf 7010591498306157215776) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 983047) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122169870) (lf 846761398985261082) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 5903633724897170210836) (lf 44535523106831) (lf 44535523106831)) (node (lf 1728691) (lf 127558114132006) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 117659287601196) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 127558583975984) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401671) (lf 7969849205141493235732) (lf 5973401671) (lf 5973401671)) (lf 3227925))) (node (node (node (lf 1155205) (lf 3293529) (lf 1155205) (lf 1155205)) (node (lf 11208532131) (lf 119861129461846) (lf 11208532131) (lf 11208532131)) (node (lf 1548465) (lf 7305631306099873546252) (lf 1548465) (lf 1548465)) (node (lf 130307766132933) (lf 1044936278954934298) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 918813498284261508) (lf 783720902088310828) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468875) (lf 675621314609987604) (lf 3154468875) (lf 3154468875)) (node (lf 14564270279) (lf 1044917586451677198) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 990896382364074016) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136283283) (lf 14630469660) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959233624260750) (lf 855771896774901792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1044919785877618708) (lf 1728595) (lf 1728595)) (node (lf 134705476960436) (lf 7969876242132420296752) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 8043618172539877081226) (lf 954858786031042606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639465) (lf 127555966099516) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270018969750) (lf 1044919786011836438) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3277089))) (node (node (node (lf 598033) (lf 3359079) (lf 598033) (lf 598033)) (node (lf 125905424130211) (lf 137998105337868) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161633475) (lf 7674638245168773726220) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 990910675612794906) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 783705509597364358) (lf 12483338298) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941055082509) (lf 882786897469407252) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 1044923084009897998) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 127558114082848) (lf 7449927759) (lf 7449927759))) (node (node (lf 963853893275631750) (lf 7896125284738862252062) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 797232803100295312) (lf 1022418281489170468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043744303020015894674) (lf 7231862348601457147924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 208914994790460) (lf 990900782021263416) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 18144022454287) (lf 117659824472116) (lf 18144022454287) (lf 18144022454287)) (node (lf 11584825526706189451290) (lf 5460875833932270125068) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14564368585) (lf 7674593214670058078230) (lf 14564368585) (lf 14564368585)) (lf 3522863))) (node (node (node (lf 1384601) (lf 3424627) (lf 1384601) (lf 1384601)) (node (lf 96218610196643) (lf 720652912837263372) (lf 96218610196643) (lf 96218610196643)) (node (lf 125908377247941) (lf 990896381021896716) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541542568) (lf 7231871362397781671968) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11879456911) (lf 14362402902) (lf 11879456911) (lf 11879456911)) (node (lf 130303739076749) (lf 1022418280549646358) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1044936278149627918) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 7674638259462424887334) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 10604118046) (lf 12416393367) (lf 12416393367)) (node (lf 33538930286629) (lf 882796793074057254) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510599237781) (lf 990888684977258516) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260681) (lf 990900782826569796) (lf 3260681) (lf 3260681))) (node (node (lf 2080563215) (lf 119859250413626) (lf 2080563215) (lf 2080563215)) (node (lf 4094124077) (lf 6493920523659648335884) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 1044938477709787158) (lf 14832804045) (lf 14832804045)) (lf 3506491))))) (node (node (node (node (node (lf 548869) (lf 3424579) (lf 548869) (lf 548869)) (node (lf 88521357582479) (lf 12483166266) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094009373) (lf 7674512144379207122956) (lf 4094009373) (lf 4094009373)) (node (lf 5839118367) (lf 127558114000918) (lf 5839118367) (lf 5839118367))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 8486285992611741450374) (lf 792710506875322380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167501956) (lf 990900779068473356) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 893027) (lf 1044926383752790048) (lf 893027) (lf 893027))) (node (node (lf 11879587985) (lf 15301927012) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 120956346195990) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 990896381156114446) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007267) (lf 7674674288259443916838) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 8043591158634331406380) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025198314593337364) (lf 127558583894054) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 7969822183543728963604) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 990906280519008326) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 1297054836638056472) (lf 15435874382) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 105015844126878) (lf 6936669403027247153164) (lf 105015844126878) (lf 105015844126878)) (node (lf 843875) (lf 7969741122048971030554) (lf 843875) (lf 843875))) (node (node (lf 42333143932939) (lf 1105948) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416524453) (lf 720654012348891150) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 990873291411587086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 7010609512704666730528) (lf 1958091) (lf 1958091))) (node (node (lf 12013756563) (lf 11677319196) (lf 12013756563) (lf 12013756563)) (node (lf 105015240155279) (lf 120956614631450) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 990874391325884436) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121131093) (lf 1044936280431329328) (lf 8121131093) (lf 8121131093))) (node (node (lf 120407194820755) (lf 11543642156) (lf 120407194820755) (lf 120407194820755)) (node (lf 9002839869819446395028) (lf 972878681226281016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 7969876226739257507860) (lf 119311441748167) (lf 119311441748167)) (lf 3211543))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 12013887651) (lf 1026940569861783642) (lf 12013887651) (lf 12013887651)) (node (lf 1450145) (lf 6789140486433576091660) (lf 1450145) (lf 1450145)) (node (lf 134706081079461) (lf 1044938477978222618) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 43432789811215) (lf 11543814188) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550774955) (lf 738671709393289236) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 7010456380421731205134) (lf 14564335817) (lf 14564335817)) (node (lf 893005) (lf 990899680899006496) (lf 893005) (lf 893005))) (node (node (lf 954862087049461892) (lf 6641602572536254922782) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 62125695672337) (lf 936836690067718176) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586627) (lf 6936696429023057936404) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 1044949474571059248) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537051025429) (lf 126455514972206) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279119913) (lf 972881979761164350) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882073) (lf 7010483406417541988374) (lf 66526426882073) (lf 66526426882073)) (lf 3260709))) (node (node (node (lf 1187975) (lf 3359083) (lf 1187975) (lf 1187975)) (node (lf 125905692598437) (lf 138001058127928) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 990893082486964236) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 6789140497428692369440) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731791) (lf 13690830855) (lf 2214731791) (lf 2214731791)) (node (lf 90673421238057828838834188) (lf 127553281744916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 981896882577490058) (lf 6789149494732342476814) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856716849) (lf 990888686051000356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797335) (lf 112160789856286) (lf 2214797335) (lf 2214797335)) (node (lf 417827) (lf 891802892817186852) (lf 417827) (lf 417827)) (node (lf 64327403610133) (lf 6494001592850987663380) (lf 64327403610133) (lf 64327403610133)) (node (lf 3195139) (lf 7674728343549600366652) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 125356405981236) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 7010402336126691033100) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 7969786155846221561878) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 105014032031895) (lf 116561923440716) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399665325) (lf 5682272791614206427148) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832836817) (lf 6789122479731647971354) (lf 14832836817) (lf 14832836817))) (node (node (lf 2885902347) (lf 3375485) (lf 2885902347) (lf 2885902347)) (node (lf 1384489) (lf 1130506869958737932) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 1044953870201716748) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 7231916398394055458848) (lf 909355) (lf 909355))) (node (node (lf 1204243) (lf 15436144742) (lf 1204243) (lf 1204243)) (node (lf 34637904994347) (lf 1130491477735243802) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898132676) (lf 7674737325460087685134) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 7674692302657953431590) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 837764096744439852) (lf 1269787) (lf 1269787)) (node (lf 103915996995733) (lf 1130506872374657072) (lf 103915996995733) (lf 103915996995733)) (node (lf 8117540287063797563540) (lf 7231970434992514236436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3211535) (lf 127558114476112) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 10805829785) (lf 981901274516242516) (lf 10805829785) (lf 10805829785)) (node (lf 12819308705) (lf 990876589812301836) (lf 12819308705) (lf 12819308705)) (node (lf 1892579) (lf 7010555466210603302938) (lf 1892579) (lf 1892579))) (node (node (lf 80999653353768227677749252) (lf 86870478929950) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637881001) (lf 828740403405979662) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 6493929531958414721038) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 7969840204539308245024) (lf 2056395) (lf 2056395))) (node (node (lf 29139004497941) (lf 963882476215304220) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 747685505717813280) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 6493947549655459119124) (lf 62127843418185) (lf 62127843418185)) (node (lf 958517) (lf 7674692308155511570480) (lf 958517) (lf 958517))) (node (node (lf 120409073868947) (lf 837765193437495342) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228325415) (lf 1022421581634715708) (lf 4228325415) (lf 4228325415)) (node (lf 135804250415255) (lf 127558113984532) (lf 135804250415255) (lf 135804250415255)) (lf 3326231))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 14630715482) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5570601027) (lf 6936723446222775697420) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229092) (lf 7969849208440028119066) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81605370723237347941498886) (lf 12080021509) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11745452171) (lf 792714904921833492) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 6789122473134578204686) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 990900780410650656) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517438318590189256710) (lf 783713204634501150) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 127554087051296) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916739) (lf 7674566191972782178324) (lf 14295916739) (lf 14295916739)) (node (lf 16577773782) (lf 7969840217733447778360) (lf 16577773782) (lf 16577773782))) (node (node (lf 33537319477261) (lf 102266661453876) (lf 33537319477261) (lf 33537319477261)) (node (lf 101716906541208) (lf 120959433203780) (lf 101716906541208) (lf 101716906541208)) (node (lf 103972048106303450790821912) (lf 990879889018322966) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3211559))) (node (node (node (lf 1187973) (lf 3375473) (lf 1187973) (lf 1187973)) (node (lf 8412490009117514285188) (lf 16846127203) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 7674692288364302270476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 7969732118148251156512) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 1105998) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059277) (lf 720658410395402262) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386380) (lf 7969741115451901263886) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657386792661942320) (lf 1044936279626022948) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3825410069) (lf 963857189192777758) (lf 3825410069) (lf 3825410069)) (node (lf 12148170899) (lf 792724800526483494) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237843) (lf 7674593213570546450452) (lf 121510599237843) (lf 121510599237843)) (node (lf 3416479) (lf 990900782289698876) (lf 3416479) (lf 3416479))) (node (node (lf 17044242358287) (lf 112162668904506) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 990869992742436876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020867820241050) (lf 990893083158052886) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3424567)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 720663361889681550) (lf 126457528238156) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228341807) (lf 6936651388628737638412) (lf 4228341807) (lf 4228341807)) (node (lf 14832771233) (lf 7674566195271317061658) (lf 14832771233) (lf 14832771233))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 3288670245) (lf 936825694951440396) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 6124985643284297842702) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164704931299370) (lf 990888685782564896) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 82814444134824463330082835) (lf 1106032) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 61027123601455) (lf 792718203456716826) (lf 61027123601455) (lf 61027123601455)) (node (lf 8707854107422429315212) (lf 990906276760911886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 990896382766727206) (lf 2056371) (lf 2056371))) (node (node (lf 32437539397643) (lf 112161729380396) (lf 32437539397643) (lf 32437539397643)) (node (lf 101716973625493) (lf 972874283179769904) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 1044938477575569428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3424531))) (node (node (node (lf 172037) (lf 3211609) (lf 172037) (lf 172037)) (node (lf 1335331) (lf 126458065109076) (lf 1335331) (lf 1335331)) (node (lf 12685090993) (lf 6789122472035066576908) (lf 12685090993) (lf 12685090993)) (node (lf 13134604257418382426180) (lf 7010591495007622332442) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 112711552835723) (lf 10604290078) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959791659) (lf 882783598934523918) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 7305586271203111387150) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 7305766425083811184672) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 116556286296092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781442908838841073806) (lf 846764697520144416) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 7674539170375017906196) (lf 14027432137) (lf 14027432137)) (node (lf 16443547861) (lf 7674701315354766327856) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983952621714) (lf 954858784151945262) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437512784544570687510) (lf 972880880249536572) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 972895731106496662) (lf 6936669408524805292054) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178785))) (node (node (node (lf 335877) (lf 3391845) (lf 335877) (lf 335877)) (node (lf 88255274414894044227608580) (lf 15435956326) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 6789194529629104635916) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1044942876024799258) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 1026922978548154426) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941055131685) (lf 1022420479438716948) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107553867) (lf 7674566188674247294990) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 1044949473497317408) (lf 7584211047) (lf 7584211047))) (node (node (lf 118208171532435) (lf 98966650126366) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702673) (lf 1022408385884373028) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 6125057704176870785044) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 990896383974686776) (lf 2056411) (lf 2056411))) (node (node (lf 10478020865789331144716) (lf 98964100202548) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584834534455804051498) (lf 120960775381080) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 119311441764505) (lf 6789149499130388987926) (lf 119311441764505) (lf 119311441764505)) (lf 3457325))) (node (node (node (lf 1253521) (lf 3482023) (lf 1253521) (lf 1253521)) (node (lf 1368103) (lf 675616916563476492) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 7231979437793722482700) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 6789149504627947126816) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436219409) (lf 14362001413) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511117) (lf 1022408384944848918) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849541) (lf 7305703364793423233038) (lf 121509793849541) (lf 121509793849541)) (node (lf 958515) (lf 127558114115620) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 1026907584512950302) (lf 5973155865) (lf 5973155865)) (node (lf 1482805) (lf 846767996055027750) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 7010555462912068419604) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 127558114328638) (lf 3178761) (lf 3178761))) (node (node (lf 2080595983) (lf 954865383637680186) (lf 2080595983) (lf 2080595983)) (node (lf 33539064504349) (lf 5903624713299868942348) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853205) (lf 7674692293861860409366) (lf 14832853205) (lf 14832853205)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 855771350710796430) (lf 14227767374) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 5903651734897633214476) (lf 12819325103) (lf 12819325103)) (node (lf 1777825) (lf 990882088310046746) (lf 1777825) (lf 1777825))) (node (node (lf 11476885643) (lf 94566925828124) (lf 11476885643) (lf 11476885643)) (node (lf 11879653543) (lf 666610816820346894) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 7010429358823966933006) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941707) (lf 7674674284960909033504) (lf 1941707) (lf 1941707))) (node (node (lf 14161191059) (lf 1106040) (lf 14161191059) (lf 14161191059)) (node (lf 91277957943849737030778894) (lf 1022420479841370138) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465167) (lf 6493929535256949604372) (lf 5436465167) (lf 5436465167)) (node (lf 9224480056518695862450) (lf 6936804530807277813808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707979) (lf 981879284820557868) (lf 50031738707979) (lf 50031738707979)) (node (lf 134702322458773) (lf 846777891659677752) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401623) (lf 990896381558767636) (lf 5973401623) (lf 5973401623)) (lf 3277077))) (node (node (node (lf 1220741) (lf 3342681) (lf 1220741) (lf 1220741)) (node (lf 11476967587) (lf 125358687682646) (lf 11476967587) (lf 11476967587)) (node (lf 1548449) (lf 7674566187574735667212) (lf 1548449) (lf 1548449)) (node (lf 130307766132901) (lf 7010609509406131847194) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7527046280383705464964) (lf 837764097616855084) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959775267) (lf 693635713119502356) (lf 3959775267) (lf 3959775267)) (node (lf 15638012103) (lf 5903651735997144842254) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 1044939577892519968) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136316053) (lf 15301640220) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 1022421579755667488) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 6051252713483388846100) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1044942877501194288) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 116559910174766) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639449) (lf 127558584074300) (lf 3825639449) (lf 3825639449)) (node (lf 1108003719927611542) (lf 6125039690877872898070) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326241))) (node (node (node (lf 335897) (lf 3408231) (lf 335897) (lf 335897)) (node (lf 99517413499043) (lf 137998642208788) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 990888684440387596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 1044953871141240858) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 783713206245908614) (lf 12482723847) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 33538393350157) (lf 891794096724164628) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698520779) (lf 6125057700878335901710) (lf 14698520779) (lf 14698520779)) (node (lf 7449927727) (lf 6936723459416915230756) (lf 7449927727) (lf 7449927727))) (node (node (lf 963857191877664902) (lf 8043699237328807100446) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1466419) (lf 846766896543399972) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 7305649324896429572116) (lf 1744981) (lf 1744981)) (node (lf 25502318652) (lf 7969930289725995352120) (lf 25502318652) (lf 25502318652))) (node (node (lf 34636831121435) (lf 981883682330198068) (lf 34636831121435) (lf 34636831121435)) (node (lf 11584834533905444192282) (lf 5903597691702104670220) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564368537) (lf 990883187553255446) (lf 14564368537) (lf 14564368537)) (lf 3178801))) (node (node (node (lf 1646745) (lf 3473779) (lf 1646745) (lf 1646745)) (node (lf 127004935774371) (lf 1022405085738827788) (lf 127004935774371) (lf 127004935774371)) (node (lf 7822338331541218279556) (lf 1044939576550342668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1049465172316979368) (lf 7305658338692754096160) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940559) (lf 14630469637) (lf 14026940559) (lf 14026940559)) (node (lf 130304812884109) (lf 846759199962005526) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 7010609502809062080526) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 990888686185218086) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 10604183582) (lf 14563877015) (lf 14563877015)) (node (lf 33538930286613) (lf 891803992328814630) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771141) (lf 1044931880505704468) (lf 134704738771141) (lf 134704738771141)) (node (lf 3293449) (lf 1044943978355015748) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 1026922977138868282) (lf 4228112407) (lf 4228112407)) (node (lf 4094124061) (lf 6789068428839538032652) (lf 4094124061) (lf 4094124061)) (node (lf 121510666338508) (lf 7674701301061115166742) (lf 121510666338508) (lf 121510666338508)) (lf 3522875))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 105014166282391) (lf 12483231802) (lf 105014166282391) (lf 105014166282391)) (node (lf 11658617006051033448476) (lf 7969660049559096819724) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1576309353374924830) (lf 6051252716781923729434) (lf 1576309353374924830) (lf 1576309353374924830))) (node (node (lf 1812045835) (lf 3449251) (lf 1812045835) (lf 1812045835)) (node (lf 1035920284480454790) (lf 828739303894351884) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 7969930265536739541004) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 6789194540624220913696) (lf 893003) (lf 893003))) (node (node (lf 14027071633) (lf 15435874309) (lf 14027071633) (lf 14027071633)) (node (lf 8707709974640019669132) (lf 127558583762966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 7305793436785970806798) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 990893084231794726) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 98967589650476) (lf 14563942553) (lf 14563942553)) (node (lf 101716973740197) (lf 828759095103651888) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206549) (lf 990893083023835156) (lf 134705007206549) (lf 134705007206549)) (node (lf 3260685) (lf 1044949476047454278) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 1297054836638056464) (lf 917582) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12819341497) (lf 7010456379322219577356) (lf 12819341497) (lf 12819341497)) (node (lf 811075) (lf 990883187821690906) (lf 811075) (lf 811075))) (node (node (lf 24740957921293) (lf 774706006386376734) (lf 24740957921293) (lf 24740957921293)) (node (lf 15637749925) (lf 738668410858405902) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575395639430) (lf 5682272792713718054926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 7231970441589584003104) (lf 1958059) (lf 1958059))) (node (node (lf 14161240211) (lf 12080021532) (lf 14161240211) (lf 14161240211)) (node (lf 105015105904807) (lf 138003474497562) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843434573) (lf 1044917586854330388) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 7010609521500759752752) (lf 8121131061) (lf 8121131061))) (node (node (lf 102815008776331) (lf 11543707692) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857884217955877012) (lf 120958627897400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1044942875622146068) (lf 119311441748119) (lf 119311441748119)) (lf 3227927))) (node (node (node (lf 319495) (lf 3539291) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 125358956118106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295642878112) (lf 6936714439023520940044) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 130307497435301) (lf 7231979445490303877146) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 43433863667727) (lf 837765197128482862) (lf 43433863667727) (lf 43433863667727)) (node (lf 11611234443) (lf 1022407285298987028) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 990876589946519566) (lf 15638077641) (lf 15638077641)) (node (lf 892973) (lf 1044942876427452448) (lf 892973) (lf 892973))) (node (node (lf 954862087250813060) (lf 94568603549726) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11215841098488869093392) (lf 972865487086747680) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586579) (lf 7010483405318030360596) (lf 6107586579) (lf 6107586579)) (node (lf 974951) (lf 127558114213936) (lf 974951) (lf 974951))) (node (node (lf 33537051025421) (lf 11677859886) (lf 33537051025421) (lf 33537051025421)) (node (lf 11511308765289616048152) (lf 127558584090686) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865737) (lf 7231844335302459260950) (lf 66526426865737) (lf 66526426865737)) (lf 3309861))) (node (node (node (lf 1253511) (lf 3457387) (lf 1253511) (lf 1253511)) (node (lf 125906229469349) (lf 138001326563388) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 1044936278015410188) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 6936714450018637217824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473615) (lf 13691314252) (lf 3288473615) (lf 3288473615)) (node (lf 97318390292645) (lf 127558583746580) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 6936723447322287325198) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171728) (lf 1044931881579446308) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3825410071) (lf 10603839518) (lf 3825410071) (lf 3825410071)) (node (lf 417811) (lf 972867686110003236) (lf 417811) (lf 417811)) (node (lf 12544308436063486623812) (lf 6789149498030877360148) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227907) (lf 7969876248729490063420) (lf 3227907) (lf 3227907))) (node (node (lf 34636831121423) (lf 126455917625396) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911211163) (lf 7305550241306580729868) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439131) (lf 990888685111476246) (lf 121510733439131) (lf 121510733439131)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3293509) (lf 286731) (lf 286731)) (node (lf 105014032031887) (lf 117661435084876) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685058221) (lf 5903633720499123699724) (lf 12685058221) (lf 12685058221)) (node (lf 1810649) (lf 6936696432321592819738) (lf 1810649) (lf 1810649))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 2751782949) (lf 855760901658624012) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 127558113918988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 7305703374689027883040) (lf 811083) (lf 811083))) (node (node (lf 1543675923) (lf 917509) (lf 1543675923) (lf 1543675923)) (node (lf 34637904994343) (lf 738675007928172570) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 7969885230639977381902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 7969840207837843128358) (lf 2023635) (lf 2023635))) (node (node (lf 32437673631771) (lf 102266124582956) (lf 32437673631771) (lf 32437673631771)) (node (lf 99517816152213) (lf 855780692867924016) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 7674692292762348781588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 127558114541656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 10805829777) (lf 119860995244116) (lf 10805829777) (lf 10805829777)) (node (lf 1564857) (lf 1044919785340747788) (lf 1564857) (lf 1564857)) (node (lf 1859779) (lf 7674638252865355120666) (lf 1859779) (lf 1859779))) (node (node (lf 81000833945388945089052676) (lf 963857190736281630) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8560118009301034123428) (lf 846754801915494414) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286983) (lf 6789077437138304417806) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 990895282852429856) (lf 2056363) (lf 2056363))) (node (node (lf 46731190542357) (lf 981896874993221660) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 1022408385615937568) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418129) (lf 6789095454835348815892) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564565) (lf 7969840213335401267248) (lf 7852564565) (lf 7852564565))) (node (node (lf 120409073868939) (lf 102266258800686) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228325399) (lf 882808887701962812) (lf 4228325399) (lf 4228325399)) (node (lf 118211661586583) (lf 5903651740395191353366) (lf 118211661586583) (lf 118211661586583)) (lf 3162395))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 126459138850916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97322144410151951708749891) (lf 7010510422517748121612) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8707908163813707907236) (lf 990896381961420826) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81605370723245044590043142) (lf 12080685108) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550758563) (lf 1130500273425743892) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 6936696425724523053070) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 1044943975939096608) (lf 15906480301) (lf 15906480301))) (node (node (lf 87421443301523) (lf 95668115193886) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 127558583844896) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 7969714097152671875092) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 990895284463042616) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 33537050976269) (lf 112162266251316) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 127556502970436) (lf 1531963) (lf 1531963)) (node (lf 12691900403601361141784) (lf 1044923084546768918) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227943))) (node (node (node (lf 1253509) (lf 3408241) (lf 1253509) (lf 1253509)) (node (lf 8412526037914533249156) (lf 639588119544446988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 7969840193544191967244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8781695141208057757862) (lf 990882088712699936) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 14227767301) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511141) (lf 738672808904917014) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124496039062568972) (lf 990883187016384526) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792527724592) (lf 7674692301558441803812) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 5972893717) (lf 117658348077086) (lf 5972893717) (lf 5972893717)) (node (lf 12550824099) (lf 1022413883576811558) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 990883187419037716) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 127558114312252) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870935) (lf 102262098214970) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224218816401005428890) (lf 1044913188270882828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867820175514) (lf 1044936278686498838) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771900802187414) (lf 13691125836) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341791) (lf 7010438364923710062604) (lf 4228341791) (lf 4228341791)) (node (lf 1810593) (lf 7969714100451206758426) (lf 1810593) (lf 1810593))) (node (node (lf 10403045515) (lf 3506557) (lf 10403045515) (lf 10403045515)) (node (lf 3825541157) (lf 972854491970469900) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768159698950) (lf 6493920524759159963662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958125) (lf 1044931881311010848) (lf 1958125) (lf 1958125))) (node (node (lf 10134659219) (lf 983045) (lf 10134659219) (lf 10134659219)) (node (lf 34637770711055) (lf 1130500273828397082) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 1044949472289357838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 1044943976341749798) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 11543363628) (lf 50031738724379) (lf 50031738724379)) (node (lf 134702591025317) (lf 120958091026480) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 7231979442191768993812) (lf 1761367) (lf 1761367)) (lf 3178773))) (node (node (node (lf 303109) (lf 3227993) (lf 303109) (lf 303109)) (node (lf 2617548835) (lf 14227996756) (lf 2617548835) (lf 2617548835)) (node (lf 12685090977) (lf 6936696424625011425292) (lf 12685090977) (lf 12685090977)) (node (lf 13134604257418382426148) (lf 7674674281662374150170) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 112711552868493) (lf 10603446279) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468899) (lf 120955809325070) (lf 3154468899) (lf 3154468899)) (node (lf 13490512069) (lf 7969669057857863204878) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 7674701306558673305632) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980840614172431630340) (lf 14227767324) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959783715651726) (lf 1022420480244023328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 7969687075554907602964) (lf 14027432081) (lf 14027432081)) (node (lf 16443547829) (lf 990896383437815856) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983952621706) (lf 95665565319214) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11437512784544167936022) (lf 120958896332860) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1108004270019068054) (lf 7010456384819777716246) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211553))) (node (node (node (lf 204817) (lf 3424613) (lf 204817) (lf 204817)) (node (lf 95119098552483) (lf 15436021862) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624729795) (lf 6936768482219049484300) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 990900780007997466) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 6420178585566483398790) (lf 102263507779642) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 24741897609229) (lf 1130506870495608852) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214667) (lf 7969714093854136991758) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 990910676015448096) (lf 7584211023) (lf 7584211023))) (node (node (lf 711652314142883974) (lf 8412553054010376405022) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879686313) (lf 792723701014855716) (lf 11879686313) (lf 11879686313)) (node (lf 14698569923) (lf 6789140490831622602772) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 7674728341350577111096) (lf 2056379) (lf 2056379))) (node (node (lf 1302559) (lf 12080234548) (lf 1302559) (lf 1302559)) (node (lf 11584834534455804051482) (lf 127557845147736) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384969) (lf 6936723451720333836310) (lf 14564384969) (lf 14564384969)) (lf 3522861))) (node (node (node (lf 1384593) (lf 3539313) (lf 1384593) (lf 1384593)) (node (lf 6912598055) (lf 693631315072991244) (lf 6912598055) (lf 6912598055)) (node (lf 125908377182403) (lf 7674701295563557027852) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608659625) (lf 6936723457217891975200) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9731956877) (lf 14362386518) (lf 9731956877) (lf 9731956877)) (node (lf 103915460010125) (lf 792716004433461270) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 7674638246268285353998) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 6936768496512700645414) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 125354929586206) (lf 10268893333) (lf 10268893333)) (node (lf 31339638579237) (lf 1022420480646676518) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510599237829) (lf 7305703368091958116372) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 7674737355146901635140) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 116560715481146) (lf 4228112411) (lf 4228112411)) (node (lf 4094124085) (lf 6051198665889813790732) (lf 4094124085) (lf 4094124085)) (node (lf 14832853197) (lf 7969840199041750106134) (lf 14832853197) (lf 14832853197)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 14362001486) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 6125012663782550487052) (lf 12819325087) (lf 12819325087)) (node (lf 1712289) (lf 6494001596149522546714) (lf 1712289) (lf 1712289))) (node (node (lf 13624369291) (lf 229381) (lf 13624369291) (lf 13624369291)) (node (lf 12416524455) (lf 675618016075104270) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 7231790287708884205582) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 7969822190140798730272) (lf 1941675) (lf 1941675))) (node (node (lf 10403111059) (lf 10603446300) (lf 10403111059) (lf 10403111059)) (node (lf 97318524510351) (lf 855768598240018458) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302181903) (lf 6789077440436839301140) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 7010591507102250238000) (lf 2007157) (lf 2007157))) (node (node (lf 85231410240267290920763402) (lf 119858310889516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6936804533563976614036) (lf 1022420481854636088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1044939577087213588) (lf 48934106488855) (lf 48934106488855)) (lf 3293461))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 12013838499) (lf 126458199326806) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 7969714092754625363980) (lf 12416589985) (lf 12416589985)) (node (lf 134705812644037) (lf 7674692296060883664922) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 918828891447050372) (lf 918828890909671468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959775243) (lf 1022401787740766228) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 6125012664882062114830) (lf 14027399365) (lf 14027399365)) (node (lf 893029) (lf 7305793446681575456800) (lf 893029) (lf 893029))) (node (node (lf 810731505810817156) (lf 15435874332) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62125695688749) (lf 1130507970812559392) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 6125039689778361270292) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 990900781484392496) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 117659421818926) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 882809987213590590) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 6493974572352735019030) (lf 1777753) (lf 1777753)) (lf 3178789))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 125905692565667) (lf 137999447515168) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1044931879968833548) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 127558114033690) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 783713206178758790) (lf 954875276826345479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 59926403915789) (lf 972858890016981012) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 7305649321597894688782) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 6936768495413189017636) (lf 7449731119) (lf 7449731119))) (node (node (lf 963857191810515078) (lf 8412634118803669221406) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 434227) (lf 1022420480512458788) (lf 434227) (lf 434227)) (node (lf 48933972369477) (lf 7674584206371291693076) (lf 48933972369477) (lf 48933972369477)) (node (lf 25502253116) (lf 990906279579484216) (lf 25502253116) (lf 25502253116))) (node (node (lf 2214846491) (lf 981883682867068980) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 6124958620587021942796) (lf 105016045559963) (lf 105016045559963)) (node (lf 977398781112287384) (lf 1044926383081701398) (lf 977398781112287384) (lf 977398781112287384)) (lf 3211569))) (node (node (node (lf 1646761) (lf 3252619) (lf 1646761) (lf 1646761)) (node (lf 127005338443943) (lf 738667311346778124) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 1044942875085275148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541313192) (lf 7674593220167616217120) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10805715085) (lf 14630821978) (lf 10805715085) (lf 10805715085)) (node (lf 6936768500368374268044) (lf 1022420479572934678) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 7305757407988951777294) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651122103079349665842) (lf 1044931881713664038) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805780629) (lf 95669054717996) (lf 10805780629) (lf 10805780629)) (node (lf 31339638464533) (lf 1022425978204897318) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 6936804515414115024916) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 1044949475913236548) (lf 3326217) (lf 3326217))) (node (node (lf 4228112399) (lf 1026922977675739194) (lf 4228112399) (lf 4228112399)) (node (lf 33538661785629) (lf 6936642381429482881036) (lf 33538661785629) (lf 33538661785629)) (node (lf 6107619407) (lf 990896381692985366) (lf 6107619407) (lf 6107619407)) (lf 3309885))))))
set_option maxRecDepth 524288 in
private def p32965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1282253c051094d0a26027828884db00fc13645ef8eaa17ba2f6c7550bd90fc63ab83f08be71d542f945eb8eaa17aa05fc03b017d02ee01d80ba848f18c4123445d8c5e11720a2c03d0289050601e8140827f00f409f40db8096036a06fc04b01bd19ce31686729f5f00f47d74159809a05620adc04d02b5057e026815e82bb01340ae40dd8096037206bc04b01ad036602580d8817b00ec05e40c1807603020a1c03d0285055e0268156828f00f40a3464d8c561932328c62b0ca119c631686708cdf18b4337466d8c5a19b2335c62d0cd509ae01f826a84e700fc139426f807e09ba138c03f04e111fe020847e88fb010423e44838082120a240c04109011216020848487d31d5c1f443eb8eae0faa1f6c75707d90fbe3ab83ee8c9f18ac32746538c56194a850c04b21411d8e3b18016a14f026c35950a58d560b44167871d0aa7154c2aa803081431aac35480a12039428e77b8f1d07623782850c0fd2139427e22b84a2a13b026c06c509b8096013c19a509980a216d284bc5490b21425663d8d9d03923aea849c1bd039230b26a5cd4d1926146c6a550919d6a334428d8eb69f37189436e874704ee1962710c7290d7e1d6a3eac8750fa92c2e0e18b0a9c13382c6a081c31865367e15c8f9a9863382461881c31a7d365e7108d67037a39d2411c875104531f66cf8c7d03923af263ac03d007601046cb8eb3039231d27ddcc25186e070c7074c25837a072461247f39f761fca847c3730e39423615c841507a9422e3ec87f8a0fb018c83e80b290b321d442c477990fe1de403147bd9056088c40087bca0c7418c031506780c6419c126508990ae221c449508782f60202842c5ab04351e8e44487a2a107088c838d0710f4d420641a879991161e6283fc98707ee263a83ed06d0eed41ee3f2884f0f2141e6087814c9fe705f40ab47839fe61e0a3f6c8870fd941de398887b910e21ec37f483790fe20da83ac7b50f1722243c55073906e41c643f87b8a0df21843fc506d91161e0a835c187020a0202834c1070101419e3e087768ef7018c3bd8838a0c7418c3bc5065906e418e43f8826a0c3012c19d505f808600cc04280e30192094482ec78f0f8721fc3e1505b92062414040505981fa02020dbc189010106d60db80250369165614a824c8b1b16343838594a0af1164228858aa0ab0dc41b79020a0a704240404fb9832e3ee23fec8030ff941461a7833290c321d4430504f86c6105c1ea504d9f522232825c33d0665412680e86b2a08f03ec06c5045891a195a821c70906de162c2398030a08336740e58eba9f23130c04045f18eae3e441f785f106de0dc481247af91121eba81fc7bb207b1dec0314f918eae1ac416782d11f211fc643f87f0a0770a9c33f50318ba240c281cc6650cf9219e4338694a0471d5c38d836f06e2408c2f9488f8aae00c23b6c76d111d40de29386eaa06b1d5c165841d07d940ce23d850ca06315242db502f8e121c6c2c7483f913620fa7d3c757035e138c7d3902d8eae0b440d783eea057047c0d95029823e057a813c3b9067a111a80dc54d0a9e00c23edc757203516ee3ab87da8b6b16ec38785b490cb0a8414d864c8ee71dcc43286948ec31d84422c695111a226c432476f8ede2112812c4e320471384018502189be136c018501f805a06ca22dc09f08b6049c018501d8c5e18c4018501b883e0fc280cd015202f2254410c8751041405635e8527099e02ac27650138dd24046447889110dd403e3678fd2a01b10c4180500b85960cda804c62b0d9a3f4a3edc1ab1f2d1dc63b887da90bf221c42f50078d2a210c43a8866a00b0d8c1ea50038d721d62800c83f113622323ecc8750fb13ffe06f80dd004a01d40ac4ffd85061b841434ffb809e0a0c3708fbe8ef721ac3bd4ff988a2128a1d4c03f053608ec137439f873e1c241d44321809e0a7419082829fef05ac0888133044a3fd63cc8ff391161eda7f8c5510bd93fbe07582209fdb047408d871c9fd70da41f44fe9897214e27f3c7110e3616ca7f0cfe11d9612b47684fe59d2e0a647514fe39db212d476a4fe1895e12d47644fdf807a06040404fcb8cca12f47e54fdd8c5a199c3594fdb8e6e0e8a7ecc23b04d93f5e1d1839f0e6e0a9c33e4fd587461ce431f84809d7f3afc25684ab1d813afe76484b11d7d3b1e76784ab1d8d3f4e3ab82c50d653f460c484c91fa13f2e0278fca9fa3013c14f80809f9f046409f4fcd8232060409f4fcb850e00bc2524fc980a212f40404fc7824e00ec0a08fc58a9606ca7e1c119072a04fa7e0c0b901761b3c18040b9807602e23e0c88b0f813efe14d8fbe887f10b421f84371e4d3efe027823b050d204e44488129f7b14d40404fbb8ee622343b04fb987b61bf42f24fb7898e02027dacfb50ec222343b987f310f20f5434886fe9f6b1a1434486ff07aa21ec44387f69f6706ac7d8c41f1f493ebe08b81449f5b06940d480309f5715443aa85f309c2128a7d4c89b0fe53e9e38d85f28cf719ec2f94fa58eae0b1420583ec85cb1b241724fa386d20e9a325c62b0c953e8623a80309f3f09a47cec62b08f6194a3fac8910fe90b9605582e49f370d841ea4f99898619fa412c78b111220927cbc5510be53e5639086c50eb53e4e1b183da8be317c438d83ee9f2317c433dc5570ab200c2253c457094d19e633c807f0cf5) (ReplayFast.packedGroup 6 0x12a422884a10b56371475e8ff90cca39e42cb805f00b601840c6811303e2085c0a691ad0f561e9461c87d120da46bc05782370762070c0e38e691d363aec6a38ea5072206242bb8146a35f12a42568eb51d7a3fe432a866504f239e28d6c08f01ee03628d5c0932353040c05d51a7854609ba809d0130eb14696152826c9f2301047c851a38c8612128d0c83d0ea1467e39c901b0b2146768448634a337039c0728e90a333022c065519781e603a46654f3b896a12c479d5195806a00e401b8d5a993f00d401c8c9e8e6746544f5873314714656392872713b1464e864875c900320043d651918aa616da8c7c7110e3616da445c4b71115463611b824ca3170bc41365189880a461e363875ea30b060c0a35183858a0fb28c0c37107dd45fe07f80c0a2fb05e40ae517b81f203728bcc0a3060945de04881b2a2eb09241725173812e06ca8b8c1ed19a145be3f38384a2db04c41c2516b87e20dc40af51698e421d728b3c72b216145963c3879ca2c70b2c1f844ef89a613ba8b0c6c50ebd056608f815886370acc18d515f8492117c329515d8e721c728adc075028145662648680a2af092c3988636a2ab0d7c43d4d9f87ee367a8a9c40b21f5454639f887a8d131a241ed514f85820c128a6c2c1066d452e16086b2a293092c1c1514788ea14424c8c6c51321451613483a6a2870da48528feaa2830f8438e40c7818e133c18e87710d2942d639b90b4a27f42941f7513d87fa250289dc74b0e3944e639b864aa26f023c01851358d8e1d62892c41d2249434e39690d2a2671d0c52c45678b82159a898c6a721d544be0bb8156a25b09a432649918d8e2642895c6250e8e21ea894c36907d5224636f8890a24f0b441f64f9f8e6a3e7a892c2cb21d5448e201872d0eb90c6e06386df063544863be888ca23f1be4427503fa07e088288ec7790f1d446e2288590a2331ac4182511786c60f5a88ac17d02b9444e14f8288a09306bc0d683e7209144462c7858d0e6a11fa887c5490b1d443639c83a2a21711cc2c55109831e0f5a883c3690745441621d8332a2070be4359510182f2055a87fc4e903a543f613486cd0ca543ee16283e8a1f30da438e50f78d7e1ca43ac50f58132037a879c2c521d543c6168901aa1df024c05c50ed84ba0c027e3c4dd1f8d43ae2048feaa1d3107485c50e79006209a872c02706e5438e3b68758a1c316fc3a750df8a96162a86ec23f04d520be4178896a1b7114425050d98eb641341eb50d78a92162a068c2cd01a20cda86ac2a10505434e201875aa1a31cac82150cf88d6204403150cd90d61d3c4188880a197025c06b50c98eda220a863c11f218b05ec0ab50c3805a128a860c2ad0cfd42fe19b833905920a1a85ec7e50eed42ee0c0813ea1730b2c1f450b7812e037a7d5cfed027d1b063608faaa16b09a41d050b3a0021d6a858c6c70eb542be3b2878ca15b17ec23d85490ba21cd42c550338d9640ca855c097208d42a604b80d8a0fb047c0d8507986aa0d4c04050458bf2152c2f550438d8a1d627ffc6cb0e6a11ec3254ff7a09a0f627eac0fd01b93f1e2fb85ea8ec30ae41fe87609f870d641ab80809f83047c0ab4fb98aa217aa7d5c4690c693096315864b0c9e1c0c39b82a30d660b9c135489b855619fa448c2b3109d222e22884a4911315dc2ef48878b821d3a442c371208521fe019907c90fb01047ea487989a63ee243ac1bd1fed19ee3aa867a90e700ec7e0486b8e8a4112434c0511f55219e0e58c2490b7011483c4595806e165242bc04d1ffd21560c08fc290a702447e346358c4618d2099c0350265195e312865684a700dc129424f806e093a128c03704a1093601b824c88db00e4236446b807211aa237c03908dd02c601980b0815b00cc05640af806602ba059c03301650536022814c826f00d409b40c980860322066c0430199032e02180ca819f010c0674279808e09e209cc035027111c601c847084ab00dc12a4135806a04d2248c0490921124e0248492891f012424744978092125a24ac0490929214644888548efb226c3be48319136216a414c89b10611fae44d87ea802f21ac00b480d90d620323e2c86b0f891e1e43587868fc721ac3f1481990d620a240bc86b10311d9e43f8766901721fc40547cf90fe1f3a3d3c87f0f4d1e6e43f879a900721fc40b47ef90061fba3f4c8030fd11f5e40187d6905f214c41747b390a61eca427c87510cd212643a8872889f221c2274115910e045241ec88711091f9e44387e6905b221c416482b910e215a400c80110a120464008810903b200441e4809900220aa402c80110391ffe42787fe8fcb213c3f247d1909e1f423e3c84f0f8d1d9644587648f97222c404476391121d8a3cac88910911dfe44487ca8dff21f437f477d90f21bfa34ac8690d29113e402844e822b1e5408a40638efe018a3bbc77d00c51dd63bb80628ed31dd403140178ed2005a3b5c76b002d1d9e3b380168ecb1d9400b46598c4a196231bc6230c6d427e028909ea13b012c84e4ff3809a3fca823c04b208d3fee14d8ffa9ffb013c7fe48658c5621927fcc0511ff140a602690289f2f1d547cb4ff18eaa3fc27f5c7571fd53f6614d8fd89f9b00f47e64fcb85423f2a7e7c03d1f9d0a0e0278282850b013c1424287809e0a1a145c04f0515129602884a48947014425144a180a2)) (q (ReplayFast.packedGroup 6 0x417412687c7101d472e1968eb4a3871b34326413981d600cc0b581390f3a1e1c81e8007015d46fe01980ef0ed146f631d84fd08fd46e632e84a28b5319842d484a4a36f03ac0198045021e1dd43cc91b5839204d28d9c111037a04d28b2c7370ca5452e40287aca0bb158c225846a8047008c3df504589ba4112809c7010e1e163a75ac6cf22953ace40887a0967b047c7f9488b8d72404a3d5c69d0d620c023d3c3c9088d140e27985030d6515ce281853887230ab48ac400d801a3a2c3d581091d6e12c47598101187203ec6688085072212b475a91b71d7215cc8d987a71d751eae8ec800d1d1615cc02091c31d6e12b475a8ebd05563f22006d1b71d72003475a84ad236915e627f8103005202ea006c4a9001a30e42bc91c31d6e12c4759845108fa141c75d45a5824a02441f081b88af346dc75c91c31d6e12c48dc41bb86da0f32011c77f04f1003675e81bb001a39a401f857309520a9c8eb8eb3234615bc0118451239e02022b7c643090115b6092871c88b300b425041bb83763af21c5c10f026906ee8db8eb9037615e475d41bba36e3ae40dd8eb5095646e20ddc1bb236e3ae41c5870f0cc216a4445860f0b250e2e0068e69054e15cc01f8fc90aba46dc75c84a9167a2cfc2b791bf1d6612c475b80fd19a215b422c871d07160c2c18882831cf1116622c85a509410e2e1ba81bb1a8e0034734805f07163a940e787ab02721e6c3f0456f801a39a415391b71d722cf459f91d71d6615bc321871d0fa308fc137456d801a39a48db8eb9167a2cfc11f871d0ada3aea0ddd1b71d7247540068e69236e3ae42b984a9167a2cfc0dd8eb309563af475a87d102820e76153802b1fda0e7463ac64104dd1f462d485de837700340dd8e688f3f0a6c14141bb89523af415380b38c861a02006d1d91d7a0b6c3e8800d1a8e02cc1508e79046e46dc75c857f0ae6016c03084a90282051c016811906ea11f4708824d09ce021c3e1879e816700f48db8eb90ae612a47e480811d6a00842558eb3003b15fc0a0400d9d7a1f4416d91b71d7215cc25480b31d76073c0e18ea51c22007473c823723ae3acc63a8577001a3344042831103763f240408eb5004612b423e84fb1d6d06ee8db8eb900b60184156860d1d363adc1bf8391049a4174066400da36e3ae42bb857300b60184254804b012e3e441568e9b06fe09343df87c30f461e143068eb7095a3ad4228857d08fa139c0dd800d01611e7e3c280b0803b15cc254804f0542020400e8c7509563ad433284a281673af43e88573016608dc73c804f05423e448ec40b381663af43e882db0ae61e7c1bf8e9b055a475c75991651f211e7e02f805b00c209343e3879f0f1204cc00680aca2cb016c03084a90096008c6688481010a18cc8e540b385b615748b280b31d6a12ac8df8eb2a2cb017c02d800f00264592059c7d11d7a15cc02882db237a3e44759805f01661e748e840b380b601843c387c50166119412751bd80be018415082ad1cf23a6c11b837f027246f412651db8b56056a3e8cebd0fa2476675991d78962470c75b51d58af63aea8e3c6610cf91f4616d857300b6018425487d1010600340078085010e334470880fd1d6e12b475a8451237e120423e863309ce093c3df87c30f461e1405991c723a704640a051c7895246dc75c84510afa351c75d81cf1d4a06ee254845108fa46dc75c857300be2cf459f88890b2e16ac2d285a90bee371438e814d07c204940eb81ba8fa346dc75c87d1238d474609c837506fe0f3474d51c7a38e12a4240848508a2473e75a84ad0a6e3ada8e3c07705b6016c03084a90c66471c27380b10f0a1f0c12782371cf214dc75b84ad1d6a4736332867ea38f46fc254847d08a23ad48e384ad19a203f475b51cb815a472612787c70f11471e19e80a30186042c8e1d1b71d72183475d51bfa36e1f4475c5165815a459409a51b789663acc25a8eb709523aec27d91b719a203f429c51b789663acc25a8eb71d7613ec75e84b31d6612bc75a8451095211fc3218e690c6612d475b8061094614e432a86650206042473c8c391d1608dc18882db04f246fc12751b1812202ea2b9d1b71d7212cc75991b1238615cc75d51c3a36e3ae42548ebd09663acc8d891c300f647142c791b71d7212d43098eb6a38b18fc34051c3a36246dc75c84b31d66161475d51c1813a06ca8d8d1b71d7212cc75984af1d6a1144254847d236e3ae42598eb3096a46c28dfc77f0f7d46f63e3879ea37741b43c651b98fa23aca8dbc5d9236646d630c8eb6a36712a425684b11d6a436c75951b19d6e13ec75d51af810a03323d5c05b00c20b741a347a7810a017c02d85970b5637140fd80cb0f1e1e9c0a6885b021a351c292c57b02810e462548b3d167e12b429284b51d6a3ae475e80511ff2114425086610cba165c2d285ab1b8a1474668857d0e3a0e443d5821701be026c04c86b30c7612043e8c5771d751eae020805f00b642dc04b812503ae036c018807501f603dc1b5823f1d1630e473482db01621e143d3885b1a8e15fc0a14391967e2cf42568eb5096a3ae425484510942169475e8ff90cc215f438e85ab1b8a165c32e866500a2010402f806106160e447088097024a00c411a82c9235e0ccc3e880fb208e0aac3d581d70102216c0c18d468afb18fc2be8480872312b475a84b51d72) (ReplayFast.packedGroup 6 0x12f426384c909863cac7968f2f1e52158c09b879d101a417427384e9266702ec62b5331824600ac8f5839718e94cbe0f081db1bc2047c715532d8aba158c23e8f28a657114425b847ca653021c057532788863c72992c4ad091d4c8e0b281d92106053298fc2ad01014c5e1958f26925b075c0f08889a35a33c20acd3170c3a3a242ed85d10bba15740ac8f310af6183444485f50bf635cc7968f2901e612c44968c57263e37849908e2b037a04447fa5321823e056a98fce89021e3fd40de8e2b23624c760878045006a3a2403b931d026e0dd411487b90ef20eec1e68f1ca63b1e643db8228925f023c98e492d896213a40e4892f0f7a17fc496531d81ee02ea98dc5a1091d4c661538fc882b3075c0ef81e502b14c5e30e8e890ba217740b581651ae6378408b815a82b337840ac8e2aa62b152c2f65313917222d4040531185260a3c78e83951dbd4c3e0488872a61b0464292530b803600840405309847e0dca00cc019003e0202983cfed02810e5e1cb83870e394c1625685190a614c0e229847ea603141c2bb847ca5ff012422590cea5fb0e1c137414382860e241cc871ca5f7079494552f9872642ea8d9c16b23654bde093854b03714bd61c98fcca5e7024c04a86b2a5e3190c23f52ef8a3a07a4065456f898615ba92cc31701910a6e14d9258a5db146c06552eb83da0c4406452bb806a4aea974c03502de12d495d52e7840a46b2972c20f2195007608c801ca5c7021427480b082b305f40ac52e181ee02e296fc03b01fe0202414c7cb1029168e3a0853d0e4a1d4c44088290b454b76390875aa5b7115424152d9895201e4403905d09ce02ea96bc59f02994b56088837f02654b4e16d80b0a39b01ec03e91cc8167130c0595073a0e6172a968c6410751420684085caa59f00a406d452583061492966c28f046e0942965c2ad054a1932964c817207a0014247527f81e249fa18fc099063e036a7fac2231fea04d286dc4b721b53ede0848fb6a58f00e4259903ca58b12fc27d858508f92fce04580c890cf219c5f981c117fd4b0e31b885190a22172960c09720394afe3558307255e0c1295ec30f068d4aee81e92b98f3a04d295bc0f7011e035a95ac1cd15354ab635587190c5618c43828305060249dc95652b381d64ac604380aca55f18ac31891a6a55b0e8c1374b5f82ee045c0a04ac796be2b541bd8ac696bf0df41bf8b5ea5572ddc1be8acaa55301ec1318146a54f112c87352a58a0202ea951c23720cd4a8695081cb03822afa950cad5037a2c723ffc7ff0eed4a7e00f806501754a769468140a537023c06d5217a42e1ba2948c0eb010e4a4294cc84f0ff20f6a55cc31115714a5e0bf8146a1cf166c873529582320512949cfcf00ce49da935c17724d54a46056928f8f06088a946c02501754a2e0b2814ca5131c3438b862d0c5e128c2dc52878d261792942c62b0c620a9c1375283897e11fa93bc03d24ed2b9e5b58ae706fe2ea2940c287066549fe3bc925ea4fb42f41a3527b87520cca93cc1a9034a407293bc11901224072344c895111a21247d486890dcd44b639b912ca07312f481c477b8ef6172a873c4b50a32123c8738530a4eb1a5c34f8336a4e712bc22585630926173440b8838a4e3090c1b9526f87524964936c6cd0c95476e0be91daa4d7045c09f526982fa16ac25d85dea0730a8481c526788a21202932c5cb08de498e40688388cd319a414352618b5e16c438e525f8f7208a292ec29f050d496e08b817702b5496611d826aa4af040405c525584de0ea4153866ca4a70dbc16783e8a4a319cc86a866aa49f194c153864aa49b1b2c23a8652a4971b3c1835249835e449a923c1831f9d49163918634a48703e4865421d809a012c10e523f8356408c91f488f8d620b3c44785eaa48313742fb85eea47f06ac91e83f0a0471c6c811523d8d620b3c168867aa4771d2c3f752398c5a1d2c8ae52378b22141c2c7515d8a924572435c62510d548d680085e4a1931d64864874ea19b1b5c31290cca46705ec0ae523190622232917c89510921b9a916c07502ad408e2f984e3204548ae2a885b2a453097490252278e9616ca912c6cd060916ee2dd81ab0d620fc2911c09107d948860d583ea9f3b1cd47ce51fba3f618da90fc14b1be148760768347015a41b43ef521b8fce20f443d83850ac21d4a90cc751242f20f443847d38ee61f4a37fc84f0dfd48561538272a4270d7c3be515f898611fa170c8210faa13ac8af82e0a4230cf4374520f86020c1c1ac80baa1e31c6c8ea90f107dd3e7e3678f9ea41b1c441d0520b8d721d7a904c47b0d96194c1cd8592a40f0e6c2c6520586d23e8c1d081810281480e3218590a40309a43668300a3ff214443751fd8c6e1d448fdc851110521de3eb8876a3f30c24182825d058e00c28fbc3fd0ebd47d639683f70eb5450e23d8592a25b1b3489647ef8eae450a1dbcf9b04ee218c3f783b6a3e700ac0128151232147c607281db044147be1bf824ca3db056c8f5c12302421c728f4c48f0f2720143c9480381d202bc3c288030a36123a8f3c2c923cb0a048f1c6e1066547860d8912501ad477e2bd91d0a3bb158c8ecc10f026d145e34b86a50a21143e28b869d0a1d475e28584f90d651ef607987bd0a6147561b782cf07dd3ace255844b026a3acc23551d182fe05028e7c4b306fe))) (q (q (ReplayFast.packedGroup 6 0x46e42818538a21b155432086331ae62e345c580c51e5621f4794856302c6011401a8055004a006c1ba836d04d247741d1879d101a40f423880e109ce3f2405e818518ae03ac7444555818a3cac25e8149005609bc1b685551fae19948514555805609bc25e802d17162e3433e8661072e15542505073804a008400d802b233d21f625e80250042006c015802d0ade190c80d826f06da1ce48e3871c818b35cc0b18045006a015408680250042006c015802d077641cc79780c51e52130c2b7864325e2157480d826f06ea1ce409b858f246e1e7427d8c57207a21d60778f2c818b167c0b18045006a015408680250056112c2b187ad23ba0dd4137863308de201c3e588130f4603143ba47ad8b3e011402a810d004a1e5c3ce88130f4640f4062c48f25ae0384062845983ae4cfa21fc1490042006c01580e1010206240c38f1d21463a241d7828301ca4c5a1ddc4af09563cbc0dd8f28873b14047984399a296124a0ddc4c9005600b42b7864304de0db40dd887c8723058c0228055004a131c2618f2d1e5246fc96c8c5680ab10fc6f083911e3a3ccc02a84bd0992130c7958f2f1e520e646b983bb26c90e661c88f1d1e660a5c76f82931dee0a340158b8b171a0e6202ac3911e3a3ccc14b8edf05263bdc146802b17162e3402a8399a6ce0e7202ac3911e3a0a4c77b828d00560a1c01683911e3a0a5c76f8f3308b215bc7948d7305263bdc21f8de100ba19543328f2b00aa3cbc9b2859f078a49ca02ac02d07223c7414b8edf1e6611642b78f2905263bdc3328f2b089600ac146910d0cc6195463a8d73087e378402a8b8b171a0e642ef81871d1221d438e81270f5921d61c88f1d087e378402a81250f5b38ac0ec83bb10e90e661c88f1d1e660a5c76f802b051a09bc31e8c7504d60a4c77b843f1bc2018402e810d004a008400d8b8b171a165c2a9849307321c744028305024a1eb4715814d03b23a24901c18725bd443601683911e3a0a5c76f8f3308b215bc7948d7305263bdc21f8de106ea0db47eb86651e564d9479790738c1e3cc222cc39108b20db488644598042006c015802520360e4478e8f33052e3b7c146826f18ea190c0ac8590873300ac160828287233ccc010801b005600941c8901b051a00b45c58b8d08b235cc1cc8f2b097a3fb477b828f1dbe41cc39c83970cc216a4901867ca0e74cec1378c752405116609d935a873310fc6f0828d07320dd499d8f2f0b3e0a341c8855d087e3784030805d00b24cec79783cd030a41cc744439982560e442ae843f1bc2018402e828d021a04dc3d0881d07323ca40dd8f2f0b3e172a0ddc4c3005a2e340c493470afa4cec0dd83a72472190c33e4399821a01741c8855d026e1e74406843f1bc201841468b8d08964d942378f2f0c6606249a384c9267619f40dd9238872310fc6f0805d00b20a34086802d08b23cac9a8837506da3ccc1cc8d7307220e9c2b78f2926ca3cbc0c493470992165c98582331d124bec838d07126a50e461cc8d731e664d441ba84591e5610fc6f0802d0e6e4d24794936507223cba1cccf3326a20db4146802b17162e3408e839926221c749b4cef726cf198c14353658b3e018402e91dd0ac642029b1c20323594d868d6914ca6bf1844798535d8a0e3cc29a8c45926a14d6e0c083cca4c7498c2e55351887e3784795828d26763cbc02e8059021a00941e68075030206146b98e8926a61ed43d192d7269f075c997933ea67706241e64829892620a42374fed8cca0a1a334c597094111669a886691ae6116499d4669851a00ac5c58b8d03023fb41e693110cd23bda22cc28d0056116477b82870cca3cca22cd34f1e5e11642cb843f1bc2018402e8059005a0a3c7998edf0ade3ca42b19073a0e64d4a9acc4bd1e65116621f8de100ba016414693530f6e1e6422c807d096e0f34794837523b94d5625c84a0a6a34d3c1469351079a01f49aa8458a6af0a0c77b53558e0e1c0421f85b6a6a708ac11481c9125a315a9a8c7070e022e2c5c683970e6e3b7c1478ef720723cca9a7c43f1bc2017402c828d021a008400d8189097602042ef82330b2e3a240f292fb269b41c4114534b83864ca29a4c4c309014d1e0ac9158a68b09ac936826ea683070c62b80ff2673141c05d5159831213242ef443f851a456478e817b087d4cde07f80baa2b33ccc146802b05263bdc14386651e5600b414b8edf17162e3433191eb25a21ce42b78f2908960dd432a81171ae6018402e810d22b23cbc2b181370f2e204c2cd8492a2b30a5c76f8f3317162e34146802b05263bdc143866323d619048ac5335837a3a2221fc3cd02f63ccc99a8375022e35cc08f8e2b02460a34086802100362e2c5c6843f1dee0a3c76f83970e96057499b9339010208bc744443f86ea045c6b9811f1c56017402c828d021a00ac141843f1d1206f409987990f6e088499781dd262f4c5c678443f851a00ac7fe828306ea009421f842d268208149a1c0f901b14d0618581171ae6047c715805d00b204340128cf1229a07cc5f9878f0f3604cc0e18c57267b03fc05c53359e660dd408b8d7300c20174146810d004a2e2c5c6933d23d61cdc99a867ca67f0364678533d86ea045c6b9811f1c560484086870107464ce499dc4431d114ce602e8059037a04cc3cc87b703be088299bc06100ba0434012933580f2) (ReplayFast.packedGroup 6 0x3a246f085cf25f6165c9a3437989ce12a4319846508fe3ca2184c1bb021a015495d84a9026a1e743c380250042006c0168b8b171a02bc0088087010a38ac678811f024e04946f0871d06123cbc2d48f2b095a3cb407e808103123c741d78f27041e0362184c10d00aa4aec2548135006a00b41848f2b025f198425140898376029c0628edf1ae600d402a810d005a2e245c58b8d0aba04bc797816f0ac615942b08f291e62130c240847d0c7e139c27d8f2d01de12d481e87750ef221fc3ce906d104e0b7c16b8133015e0de404380891c56049c092871d0e7a1bfc29986d70a6104be2ae80a7018a3b7c6b98f31099200b45c58b8d025e378408f817d1c56177c30892690b5a18347448f2b23d63cb40b5857d0a32077c2568f2909d21ef2097c163099200d408686111d1203ac1c8813306fe3c740c49071025d0e4602284c900aa043401687970f3a1e8c81e812f221a3cac25584ad1e523cb427d847c825f184474485df0b2e4bea053c0c51dbe35cc053812f02620eec3d68c57038638ac798811f024e04946f085cd072201142ae803500aa00ac0168b8b171a158c9968f2909f6120479686330c7e03bc25a871d0eea1f0496693688f5b009401080ff01761164797856326ba3ca222cc4c924050eee097803500aa00940168e89037a07247158c571e62047c3d68de1008a0e4409c8f2f26023ca41dd8f2d096222221ddc1030a0246ac43941398ac64cb42838f28814f031476f8d73004a04e41dd8de1014e3a240de81c91c56315c79884591e5e1eb449684b509663cb479484fb235124b60b18045006a0154444d03d0f764d4a3d6c0e101e646c42808f2c88b33a244968163006a0154012802d26023ca43d68f2b111202ec03a8458911312ac273850125fe03cc79647ad82c6043422c910d03121e9478e879906fe04da22cc02d26023ca40b1930b01c2040c79684b12639029e6b98139077637840628edf1e62029c98584590b9b18447974459820e3cb40708163008a00d402a810d096a40f43ce813706fe4c9a053cd73018a04e41dd8de108b2315c7988163008a3b7c01a8055021a00ac0c381851e5e3c741bf81370f3a1f14053824d231a005477b83091fda3caa184c4af0f59029e02a80a7207a12d430a8f2c85ff0bfc34f830888b3058c76f8055021a0094010802b25be03fc05c818510e60b4c78e82c106fe04dc3ce87c5231a4d5a1ddc021023e38ac0de81c31d12315c0bc92de827301e425484bd098e13242618f2b1e5a3cbc794816f0722378408f8139266a38aa1c8c4c91e5e05bc2618f29097a3cac22584c71e5a12a403c810d004a167c1c888130f464c940a7d2d70a36116209cc03500aa009408f8e2b0386315c97380bb19e2139c63a40c59ae600d402a8025004203146f0811f1c560eec09c8e8902f21734444814f0386315c79892df01fe4b9c05d8501268212f467884e71e5a3ca47958c7581d24bfa444c02d0aba15bc794856310fb4d7c797414f9ae603146f085cd037604e474481790776015408680250042006c0a792bb1e5203840408fc9098e3cac7968eb301de139c99945cd97162e340b7816d1e5e3c7499884958b5a4d1a0ddc02b18e9053e0628de102723a240bc83bb1ae60154086802117162e3443e8f911e56038402492ba82730eec0628de1023e38ac0918d7300aa00ac01681bd029e3ca4261856f0c864bc40dd855d04de139c1ba8739027248dc62b414f9ae603146f0811f1c5606f40b583bb00aa0434010801b0056173424a8f2d098e02040be814f1e5e158c63a92bb01d603944448c5698eb01240238f2b1fda3bda24ac5cd077603146f0811f1c5635cc0798c751e5e05f4264849498eb03cc0de816b00aa0434012856325763fd402184588b9b35cc0628de1023e38ac0de816b0776043403c807501c2173479684951e5e158c0ef8ff4892b35cc0b58159018a37845c58b8d077604846b9803500aa00ac93485df1e56165c2d6804923d64cc43b48c751fae1464409865509291736070811f1c5606f40b58055021a03f46788043257615562b18f2f0c1a3cc21ddc0c51bc200b45c58b8d09520eec795887d1e5212cc79784638b561282062cd7317162e340628f2b10fa3ca42aa84b31e5e04342588f2d097a3f6c74485cd03ca12c4796805b02c603f40818cf118ae072404284630f6e088a231c1c900b641b43cc80af08c646d27edc187020e4c2a2aacb8d17160314795887d1e5212f46b98163008a00d402a8021005600b42aa85a90b9a01d407087690ef21e8c3c2919f0b9e3a2496f810701f2315c7968cf125c60b4c135826d06da3f6a8cfc0250042006c0158b8b171a4d1c2a983970799173600d802d0b9a3f22886c1871d1206242e7c10d02924bec2cb8fcb2145173625e85d9094115565c68b8b018a3cac43e8f291ae63cbc2b18555221a467c78e85cf0c66158c25e8163005a471c23887cb102220d43d091dd0942165c1df85cca38f009427380bb18ae13a479886131e59173e2b18163008a00d402a80e100c640f440e879d23ba0efc2e7519f805609ac3198163008a00d402a919f00c6204423884e7238e4b6603a83cca4e701d496f810718ae13a479651c782c60154012801b1f9202ec0c28c57236e3a228cfc4bd003600b45c58b8d01c23f240c28e8901d603cc62b8f2d05d6)) (q (ReplayFast.packedGroup 6 0x53c7158127024a04646b98035018a3cb407981ed207a1ea49a7885a818b053c71581191ae605940868025018a068494587a50f3204d42ae85551e52022403f802d092a11f20a7c165008a04340ec928b0f521e8c3da814f02ca0892184c503017506ee01c84b12079053e044807700aa009401681bd037e35cc62b8f31023604741dd80bb1e52140401c8f2d01e607b481e408980aa043401680890232045c7158de1008a053c74481d902ca0c24796839d19e203940dd8f2f0f2e040c62b80330b9e3cac2d0928b0f5240f425585cd1e51173e0a78e890112046471583091e5a06ec79787970206315c0df86ff073a33c408b8de1021a00b433480e5264506ee37f814f1d120e7467880e506123cb404481171bc2059408c8e2b03b2011402a810d005a173c7958f31258a3ca496387a90375173e0a78e89073a33c40728089022e37840b281191c5607640228055021a4b5c3d492c70b9e3ca237fc14f1d120e7467880e506123cb404481171bc2059408c8e2b03b2011402a810d0972131425f8f2b1e5e3ca496b92c70f510e761848f2d01fa1bfc62b839d125d1bfe04481171bc2053c7448165023238ac0ec80eb037e1bfc11147978042006c0c184c501011bfe2e78f290072022408b8de1029e3a240b2804500aa1ee43dd8779258e12a479781832615173e1848f2d011200b42e6d2c51e6116a694780ae86130c247994459897602021c8c08b25d90c260168089023604740f6814f1d1203cc08b8de102ca046471581d9008a015408683910ed21e8c184814d1e56165c96b8f2f030613240ac4391811200ac0168039006e3ca476f856f0c8604ec1374309897a043404481191c56045c6f0814f1d1200b40b281d9061107b625484ad1e663cac5c58b8d096212d479483911e5d053e044811d023600840168b8b171a05fc22c8f2d029e4c2c96f8c5703da12c425a84ad1e663ca47978f2b072315f42d4871c83db046471581171bc203e467881ed010e00cc070804500aa0e4479592ed0f1e3cc43bc81690b990e4608c8e2b022e37840f68033008a0154086802d26be3cbc0b48390829f21f40a793591e55053e04481171bc205a403c84591e5a0464715810d004a053c3d192d70acb075c0f6933e829f053c79481171bc205a42548079008a015401291bf087d053e08b8de10b3e05a42548079021a0094225856510261e8c0a7848e8acb112c01c81171bc2167c0b4804500aa04343b491bf01d2315c67891ad03ae146496b914b264902260448f328a6707cc97644d18b363caa09cc55d0ac63ca479884b7265604e427d887518ad125627d8f308913216c0eb81fb267d119679684598c2a3cc2227c4ff017510fe62b83bba6723cc21c8c76906131e8c0ddc669029903160eb80c48343072462b8f3102a3040c95240c5804a4cbc67880a781fa0362044cd7300420224053816b02de3a2422c8f2e814f02240dd80a7018a3b7c6b9803500aa008400d81511e5e132422c8e89034202040ac80e101ee040c2cb8cf11e5a4cbc841885b1bc2047c2d58e2b1e56022c256911d25d90b5e3da82228343008422c8e89099206ec01a8055021a00ac0be81891bc23c741bf81330f2e1e743c587a30b9e0ebc7958f27214610fc141903d06160cac678932f019e122442d4151811206ec0538d7300aa043400d802d025e04d43cb879d0efe20340a881a109ce4d7479484b3258e4174238846b1e5618cc00a84bd1f9240e433e8ef70caa09e418582d71d12039494d8cf085af05e40c290a2834335cc05381bb011200b4097928d02a3015408680e102064ba4796412f8aba158c7948f310986141c23e40899ae6029c0dd8c57011204bc0d08f2f02de0e4408681350e020154016830902a20b5c95d84af05bf128479542d7a6163cbc0b780eb01c63a24678817905ae0b7c795439180aa043425484c710ea4aea0a8c59718ae0224053810d1ae604bc0d08f2f02de04d43cb87a30e121c1c3808309261605446f08129029a16e40eb802b21523fb467890a3265e06147444309821a05bc09a879d0376015407092c7238a3ca20d0c1bb00aa0434010801b005a13242be8f29034237840b181350f2e1e8c184808102b203842cb92bb09623cb47ed92fb1d110c260b18055030e44347448f2b095646da0acc1590bbd068626481bb00aa0434010801b02fa020407081a1257612ac79582e182b249a20d0c11f1c56021c00d84c9004205f4040805f02d605b47448f1d1fb649cc07c93471e5a33c42cb85ab1e56112c401412f9ae62e2c5c6812f02c605bc0b68de11e5e3c7424a91ea825f315c04480a71ae60434010801b005a04d40d080e101d603bc0718e891e5a33c42638fdb01023cbc0bc82df1e5604bc16b42df9bc21e5c3d1810d004a4b5c0eb80d885af008400d802d23e612820d0cc570112029c0868d73026a1e743c387970f5e1e8c0dd80c51dbe00d402a80250042006c015802d17122e2c5c692bb09520c24273839125d212cc2578f291e5611f423f901b0c7604bc8f5871d1bc204947158fed010e3bdc056823705be0b5c00b84d109d60b8440f87f9089e150c2a2814d209e06821c8cd73014e315c044830909ce06ec0868055257612a409a87970f4600b479783911e5211f42bb8f30872312a4086802d17162e3425584b11e563cb42d48fdb23d6) (q (ReplayFast.packedGroup 6 0x1932956d24f0cfe192a952d28f00fe130c135864ca53700b40a752998c9a3e6432940c58e4a0312948d23d20460fc27d0c2611f414a3e329924f04d549ce165842307e149a62698695109e1ff44218878a4cf024405f51a586d2499c08c8fa3234a0e8a933c369240a09b403d82a502820e8a931c4bd0d014836380920ca1db0b0c87652118dc248441995245a16e037c04c83eea46f48cc0ae81770745488e35f87290c6d409638d836d204a17ca2acc5ed0bde156490cc4e3006148262ab84e10bd53ef629b8fbca09f1d6c826904ea3bb47748ea520385721b7494c51f5897a12828f9c731237147c62a88fc6a34f1b3c92591a706094776013802b0365473e36c8a368fa70cfc15987d305c5471e90c86e8a38b009c161920e812702fc0499222a37f1adc9618f9a9b3f47d48268d9ea37b0d841fa9108a3730efc3a18750818f1b7c06351b7852e473a89fc757227d41263ab9048910b1c6c442443f896610fa7fac16b1fe9050e0c08142911f0b4444751b58d324ab28d7c049259142963ab90a49d671cdc75951a980ea474a406c4b5101914ce0748532a347022c97545a38b82168a8cfc1bf2521466e03791f2a32f05c48f8512f822e44ba3a3c73724110ede3a383b688cb0134232518d82da4b521c8c0e90721462e07692d2a29703a4976513981d24bba88ec0e925c544360b491dca1fb0a5c8f74573820615ca5c6c17d1719209615388248c77131c31d50f9898e46f22b6c4bf0ad941ce09d9072a19b0a9497e401d83060072059c2a70165428e156933aa107130c9784fed85423fb2840c28f231941c635b9244a0d31a6495f505d837e4aca7fdc4bd237121ae36d886a8afb130c2be4ff981c646ba7edc2a323153f66074919a9faf03d48cb49918d72264242dc16310b5215601e88549f6f023c9704f9d82fe474a18fc0fb063d3cce25b92669e5f03dc94d4f2d8e6e43f2795c4b9213d3ca611d8ffa9e3b12dc7fc4ef7807e3f622e6c36d0b993b7e0e48d7e9d6709a487e8507249506de15481b699e30a8c1354c7585561a025c6c5ad02b5053e23e814f090124b625a80f50ed1222608180c090ff1cd4328487d8e9619c2066c26b227209b2008c011019921d626191a2904b190c137480d8a3a14c2401c1750ef11fe6080811a8f7b03ec86547af904a14c23c1c78304551eb6081850123611e7e0ed8bf28f2f1a5c35383008f0f1f8c3dd463b89fa18ec24246ff81fa036a0acc10302b119de1558fb68cd3027c04e86b28c8f13ec2bb932a889f040c22745cf90ca0a1a2e6c36b006115b627e864708fd1596017826c8aab08ec3cf44d188a24b1224ac67b035a00c2235c6c509a613aa232c17920d110fe931846a873b1d5c87c438b899e13aa1bcc62f0c5a1c5c38685b3067312e425142e185c225bc4b383318bfe25c2170c2e1143e180c51d42e18c0a180451041ed86721a9c19841a185820d3c93a8304827303e4854413587ea0f5a097c0ff0237024405c40c58e8a170486640898d7247d202dc4b10896146498d405582c60e2a00ac08900fe01ec00a85970aca005426880150b2e155200ac11b018a378408b8d730112043400a8f2b00b63ccc15382ad026a3b7c78e8f2f06fe0154840813680ab022479982a11dee011c00a8f2b026a3cbc02d811b018a378408b8d73006a047c715807f00aa00b409c812f265a1dd462b84e720da4d2a091c02d08c5016e799802d018a3784091812103da3cb402d811b022e35cc08f8e2b011201dc02a810d004a0a8415382ad1dee3b7c78e837f026a3cbc24a81370f3a1e1c3e2918d259a0b4c1bc934b0966315c794815989fe02f209ac0c505c2378200ac0c51bc2022403d807f005a2e2c5c68015095e12ac7978f291e6615f40ac85ad23d5005604481350092022403b8025002a33c406c811b018a378408b8d73006a047c715805503ae081474481bd1e6240fc744808900ee009407980eb087e3cb200ac51f018a3784024811b022e35cc01a80550342005424788130ed2039407484651d110686024811b018a378408b8d73006a047c715808900ee0154012856d091e112c7998f29054e0ab476f8f1d073a40f43bb879d0f8e4b540d081c318ad0e760448077004a03a4071839c8adb03146f0811f1c56022c024811b022e35cc01a808900ee01540868025102a204c3b28769089603a40718f29073b3cb42278c56823703146f081171ae602240b6839d1e390316062808900fe165c03d811b0acb05647974555811200b403f84a085bf049c2b6411b818a165c044807f005a167c16f40c58236031430f8e888a071b2c7ce4495811201fc0168563265a1254794443fa54a315a08dcf2d0236059c78e8089073b0ab4799414f8d96193208dc045011201dc02a810d004a00b40a78d730232046c08e8e2b03da0e74281814d0f521e8c0dd91bf087e3ca2281c08900ee00942b2448985d61aca09ac1351ded0e760748cf101de315c0448077004a02e494d82c110e60a9c799414f818a3a241ce80ef01d2315c67891ad04123c9c0a783b31ded0eee28c9324873b01140448077004a12243d287a90f3200d402a81bb207a3ca4044807f021a00b42568f331e560a9c15684a31dbe3c7433b837f2692157409b41a186fe463416980b8829f022409ac2a11e650316022808900ee0154012802d02ca) (ReplayFast.packedGroup 6 0x20f43a890271115514606a82188efb18a41b2877ca79f1d3c37385bf279d50162a99021280a00c218dc33f0635510e3659021288600c23f5c743077e0d7c3f5544f8e0e3f1a912c2c5244951363a585b6a8971f9c8b654498e961544904849f0c1e16caa15c5510eaa1d2c89d942b0b65511e44389f8a7f31b549fc542980ea50a2871c6b921c55116449883d110d510e23a850ca8830ffca06c2b3067e4d929c3c83d0e4a188ca06516d8e4a45b2833c5c920cd44ee316913aa50f09a4796850705fd21463b690f687eb0efc09883f50709211e7cd8851283106661b18199108e4e1c94342278c4e18a41138b48a87f04840af47f38fe60f523f5c7eb25e14ee635c87250eb250d444a889310b220f49dc543da5da19ca9bec72526f950ee347883f25ad50e61548fdea86f01d41ad520586d20e9c08c9204a6bf11049af54358c46448487b516d877e0d7c201916ca8670dc40d683eaa86301340258212a2df45bc449542f877e100c90d541d869e5072a16cb5f0b6950ae1b59025093e3eb289dc55122754b6e7969371225a09a47cc802900ee0aac96d542982a608b49f65427805606c2a12c74310be20f432c83ad0ea1508e15081ec844f005c3dd8225844a015c11353cba75e0eb432c42c985924f2aa10c3fd1f69438e44390e31105507e293922ea83b0b049005287a50e0f729dcc7252771459e15a83fb22ce41341ea541ba52a05141b883eaa6b70ad4267935aa8331c94360541785420a22811c2770cb116ee0d590230b75211e20b83630332211a334c66903714db61fc82b50d7a4db2a0ac091266d504e0c685eea82319a40d8540f867e1ba21bbc63706ee1d42a06d3b910f5502e0f48cfca00f401c9bc53bf89aa4efaa04c0170f75501e35383048ad3224c4168568a80b4bb4a01c47508b9486690492190bd550063fa83daa74718949d14ff79fee1d729ffc2b907b54ff61fe875ca7f70bfc366826ea7f34ebc81386e8a2cf0fec8b352b3912643da952c26b254a4aca901c62524054fde382862b1dee0e823d5c33d0f554b6e05d82fe8907120c96d85f290032004304504f856a413a9fac1bd1b214fce01f803d074d4fc62e08f4ca7df1d2c89f53ed8436085c04b80da8163021407180b0a7d7189426a93a2a7d30f8c35953e7897e12129c8c66927214f960e78c1ca7c74bb492853e1894616d2909c74324254f7e020803f0ca54f760328030a6fb14f49be4d9b986e3aac2748ea698f331e475c81c91b354f6e44389daa2a318948a847e98fd22262094c0510aa649840945373a5e602fa289c51326e614529ecc6a90e393ed61b1872b1f694f5e0d59240a6db4db41ed502586d640929eac1970bc94f4e2e6871ca7a31a4437d83d49f6b14f47da53cf8a4618829e6c199031e24ea9e5c28124214f260e18c40a78f04c446753c583560fb29e1c2cb08460fb29e0c4cf109d4efe36f884ea77b146432b4fb58e923ed29ddc19726f14ee63a7855f20e14ede3588302a76b1b5437453b380fe0a1290dc74306be486a32cc6d50e7e19622d4c08701d606fc2d453b1904e202c23653af8e7e1d429d6c6cb0c9d1d163128744a757065c526818d24814ea603a928ca11f00b4017908e8717149c1c553a78ac63b5a069c0d302154e962a8871ca7471b6c3b953a18bb2062a9cfc74b1e554e760178475251d221e39288868d27179434983d8a5e31c9497845678a7a159a9cdc6d727194e6634983da89cb026c272539788d241c200ac015037a07247158c57272b02440dc4d8d9d4e07246c65393804a0502443c741110d21de43b86eaa7230b7c0dc538f80fa01ec340538d8a4e1b9a9c5d07123ff47fc3735389837a38e29c3c7f7270b1794347887aa70738e494a8d86a70309a49b88029241d4dfe0cb8970a4c719b493186728e8b1d1443d52178d6e485c8f9476b8f8e1daa9bec5c10ad1211e420884710f61ff434883dca4371c9490d537b898211f29bcc53f09aa17929bbccdb03f6373a9b7d16526de19329bac029005a06c29b9c53509014dc6796912d26df130c23e51458e6e45129b6c6fb109d45563a19154a6d73a5467c81e11bcd4da67db8218a6cb02ac36482e2817b040405e535f873e0e8c151873704d94d766c98c7103923aba9adc6c9109d4d666e581fb19ad4d5e66781fb1b854d4e0e78eaea6a3114c272534f99b207ec6e6534b83ca07a46584caf995e37040fd8ccc995f07940f48caea69306048e95347838a38329a0c2c506d210341f750378dae40da99fc2cb07d948f691e902307dd192e0ef8e2a8a131cdc32544f789ee1424359533b8a7e4cc299ace391d4206fc63251fd8d6e47f2999c1cb039a302a998c4d30bc94cbe97980baa65b072c0e68bfc8fd70ed43f58880a64f47c40d95325a41e02441835323a3fe1ba298ec10101814c5e34b86a50a19120e22984829f431b64374464b8d96192c7d0864ca5ff4bfc744501f8052407a988c45308f94c0670581c718654bfe62b81bf1c554bf603188090a614bc63a085c10ea54bbe74a8d7b037a38c2976c051093e00c2975c29f05094ba680385e490db040c08d4831906221b2971d0a903d94b8603c80daa5bf01e425152d78a7e179296ac04d0096086a969d32b0c964b3625e92aca593293451485ff14854b0e2e089daa57f17fc52052bb9fce3fcc2de52b38cfe))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc1cf91a90175498e2aa826324c5487e19e9037144524163ac86b914a1240e39b942f226a107c204942f12ee24144819433247a291a800d33b2002434289ad135290e1cdc3848701291a2804875840907d61a9c4bb9433243e291aa46c737079e50ba89ac737285e1cdc38f90f3134244d4446883f0e6e1c2420483eb244206345239379144550ce3018a22a43f43cc4d090eb05a210249298977224a270c4819433127a4f8c20d8405147a40a490f49fd8eb21ae44fe5221883e4882a43d4870e6e1c7c5278a5104ee50eaa45cb5f073d522620483eaa90f1cdca4389c2812b02542f954878e6e4494a1754658e7e432635c90c8a8771ae432c92310eb150be0578a00a84b1b5c36c89b8a0fb025c83e541f812e06c2a0ec73508f6143c9278fbca63f131c98f54198a9617d42f554138e6a1932951c027005606e2147c28f25454ff604280c8a7ef1c7416f85e703714f46177829aa62b17d498a8621278305fc7e7539d86e20fc29c0ca4723e228f29b8c0bf24ce0b441f747b1804a01d409f419f802e1ec40cf536f8daa195a04ac095017d0eae1d59150a6a7488c96dd08921ed486e25984b508d5481e281847b240d0896112875aa347134c4274023851e008a8cdc71927ed465e39593fca2eb07249a951578d964e72406c0e9101914ce0458532a277039c8d1512b80ce466a870c1c1232d4336207941c8e5f1d5489d46c18e5e1b02837c6c322ad409e11f90cc8c130f243044eb3869e519254ac0770d01239e9f680fb0435212e846906f20451fde20b894e8fd3105c20a894e8c130a9c1cf43f580fa43820ccc40f1d6502be0cc87250e860d8c05783f50a761be429e8a4112721fdc9dc8895112628f4410883d285e276c7e38609141d0fd639287e92902224c41e888706c61c943a187e92902224c41e87e7112a2084a1a8199148224e45078a3d07ea276c304c6091336405450f47e9815e1c9426e85f70fd251143fbc75927fa1ae44a047e983321c943a1836312724ff41fe8893111a21ec7d4869128263e4a34ac6d9204d171e20b83dc815f1c940cc80af147624eca2293fc815f1c943a18363287602bc87189408333212c392921b0b8e066435d83fd27fa225444688491f52089c9cd89668ac31b5ca0f4199909606643a187250e9e220c3b693fc8333239c90d85c70d7606648f8884b0aa21c942df85610e9616cc028849d093e1a549fe8895112621243f383f52736275a3ebc84927191a562ae873726e250ac01d806d118a23a429c93fd056a02ac36b8527152a4f0444a4561a436171c35d884b0e4a158434a86250daa4ff444a8893109250bc373852713ad1a5639289e727fa1fa48b645618aba212c0cc91f111ce0ff490d85c70d761c9439b92db0fee189436a912b056a15840c68f970d3a1334270869526de1f5c8ba512b8d76265ca0f93fc8fef28944d1901927f915861b182b501560f6c3fb87fb22561ecc2b081d4a5b7103c96d51678ec624b2473d21b0b8e1aec425872511ce4ff444a88492736288a473c74306c64ee22e3d21b033247c442587250e860d8c47388e307fa4ff49dc8893111a284c3f3883d1f520fd411389cf12ca18242e38995142a50948b3521b833247c442587250e860d8c48a8911142e0ff49fe86c5112a224c44688590fce20f47d483f5044e27a44bd941914a218242e389a514aa0ad41ed818d1f2e289c26693a2a327499c05f84e31f2d2d1652789a3225a279a425cb45033247c448f84171095438603a8538968b0664392874306c647c445288a1128224c43629043112a224c9dc88210fce20f449e884b284a24fc2e38927077e0fdc8c983850ac60e2c49945c78e6e171a425c9410e860d8c49893b9127a1c94821888d1f52224c41e91671246182449383bf07ee4f4490d46098d9a1c942ae840f2701171e870942a844b41348464199833224ec1fe872527fa22347d48227044a25c2113c363082e4422112c19914961d0c49d872527fa224c41e889510921ae447e89010b2e075c51086d70e9e1d442e483c1125a1e5430441998b2e02be1b187430e4a50ec29f8199123e227c451943512821ae43ac8893111a21ec41f877d0d1e189c96b819d03361d943b187b710961e0440386270aba08c4112860b044e17f4307861309ce2d1c5a285c70a5611b40578b410a0e29eaa42c415135550ee0cb853f27fa224c446943b10f5520e87b92311f35464e3a183bf07ee464c3a94199882e0662846c363211952063ac904328ff1ae450b547d85720f5281bc6bb206d4e061348f2d27024b6c8e2932b0d4e0b043a8925107724832a3dc45108fd51e621080d8a8ef1cd423d90e10b1551d641e91b8a8cf1ce42c5858f08f2519aa39c54b0bea17b2a38c1cb1a4904d60cb8134a8a708ec41253c18d8a4f02965d2cb07994a1e3528514a3731c9c8dc4eb39d6609a494382c7249a1104a29546fa0e251ac22f85bf0b1551b675d81cd18f551ae391874ea8d31dac1275467827a0202a32c2c10601518e3a58f1ca8c315242e885b50b6e1c043a58f1d0b21008e11b802304a1517e37c85e4a8bb065c9985385832e4e121fac72506c60fd2a2dc421042d51663a586e10cd94b6603b92d8a8af1d2c24e85b285cf0b9c17986b2925b1ba4373892d0e9d515610a821708423cbaa29c5cd2169409e35c87591126) (ReplayFast.packedGroup 6 0x2afe0e481bf157d4d963158631262941fe83f840107f62732585c6310c5e01b49ee4ac396162b0a9afc29901e20d2a4e2c6d90daa271299dc6d50dae289298cc36107ee0e0a126c62d0c5e0932050c11701414c56151826ca583047c9604ab995722e12778c37d06fe3bc2981d3c711414b6e4a189eb026228e23f7c08d27e61fba803c6250db6401a82cc4c520b145be11893ec845f45bc3ad40d3845e034a95dc6c50e4248bc82152b3836a06c42a58027243148ee39094648ab348247d68558a38b100c3bb5181807e4c62091c4bb0246476a61dcc3b181e476c61f4013826e004c128500186d240028a2c6cd04be4712063ca05228a25ec0638847a4762902063d1f11282285c063808d22ce28dc0468846900b1c4495d40c7944e47c450b86c5128225ec4028a37018e211e4f484d711261f9c8b68a58818f28dc8f88a17122224542048369224a48f43978a59138e481452a841b108e09dc3128a51018e09a415989a4900b15443aa85f50ba2459c2c7858b06d248e48978804a2cf152ca3985f5283217448c0858f0b1a1cd48b3523b8c0a289a8a2ca0503ae107c8a250afa15e032a914d44521a1473e1a78302a30317448f8926b1f9e4c542da80751fd1459e2e88ff123e21544981807d096e3f3c8d4858e8aaf40743aa808d0e3a155c2a5922900614516502897b122a244491f4389871248e222cc05108b1422e07c900da5b2111a496c369291123ce1068b3c900b3c742da401180c61de4402878f0022124218cc6dd063123be36384050eb5220e0e48c6890ff035c865912690ef1aec36c833f10ee4d92428c08d0eaa1aa427193d2908b1d549ec85f28f57188c35f88451c4119f6316862b0cf91dde35c875a8e7319cc336845723e91b0e23b873504d64a3c43f869d0cfe12f422e46c18faa22543af4319882a423413b908b06311a56046855505060a7c1d042cf86de0b3c1f8463584962d822e4c4e108b9157e0a292952301135e36290d288d310349a08369228a42d47cf934888cf1d549d242d585aa1d6a230c217012e086a226c08d007e00f41d24367811a0da49f9923a868319cc1f3866c85ab41341ed428f808e0a3a05dd04d1c4102360468739126e0b5450680bb06820fcc1fe840513ee266436782c521e60d9c438882b244609248064367811a1ce449b834107fa27dc2028999224a26f48e782c505aa283436783f3146e02ec35f86e9067a0c0412493528683023439c8461145e02ec710889510b2488c12486bf0e3e18d44468fa9112620f44248a37126e0b5450688f311de11a431187050e861d44441844d13ee449420489bd0682473c1b389990f561ba2226c83d0e861d441e1819706c60f6c43d868d057e0af42a3844d22cd118639c808d05aa513c5064367946e0d048e7908d13321ba44fb840f201e0cf43cb4341a39e503a16ac0bb0e72023451b90f7112a1afc424939b1439093625e84a28473188c361408d817643dc2348743068202ec35f871f112a216431a846108ce488c01b8469112620f4424888d0d82023431183750e9e1d442e4855f110650d411c869510a2222c37380f506ce4acc3a785c9110e0b5412691f111f10b563a785c9049a240430188b6849b1b9c07a8037125a1ddc3b187c709ae093416a8772a56714c4475906290a3214434ac469112620f41a08887011a1a52428c469015e1b5ca12912513e11a564bd8a4123e2487c525434181761b041a04365a5b618d2046c46901761ce438f87092676023452088510e8602bc3a88a050772102420f83eb0462419c8799253088e474c9af408d8176214405d92b3017643dc38f80bb0d7e20ac31b824908d241c4230803906ca224431187390e0e1c0444a888d109220fc3a1874f270e1d442df85c904720ee444185b7015e0d9c34a89ed11ba3f1c4f889fb0dae13549bc892d109e02343b146958812522a1b2c46926760d943a1871f224a102420f82310d2a26fa99dc0bb08d22144443522188120fba803c4d5200d487e3018a26a0cf1c1c38085d902a616da470c0af14090d9605789f88273080c09c43418e7228342348341068702bc4f64341a24a26cc39c8a0d08d202ec38f8341142e1b6419f888a86831d0c47088e506ea285c36c888b277243dc1a1834106ca22544498859107a41c4911946b08ce419a6c6c603141531ae6c68c6aa11308c410b4891a72e42248684883852e488a171c0f501de0b8a428c85111051b0e3618890a3531c1c38085b2a2f30ad47c9513585724efa800c40924411b06868889510b21b0239bc1090a7111a605d873914721cdc4be8469149a250c0c890f7111a20fc9bc8a28920b225487b4903a77a1b9a39bc469149a1ce451c80bb21ee225439b8a07111a20fc51493bb12851cde05d86bf0c461c248928409083e0fa44e482b1277e28a2234c7391472296405d86bf0e3e1c1c7e38a19290211a444a8821071628a205dc73714a61ce439b80bb14650f9e25e82a70d0102ee39b942f226a107c4bb80bb1446180c302938081771c7c39b942f0812241444a88490faa208489a890307ce44944e18a130d8a400405d869714a2288c26790370a4e0cf48bc84eca00324f450989a1056610149b2833f14a102ee3848737285e1024481818d14264004523902d0e3e521c4828895109244d489287390e02294490f842f24c6)) (q (ReplayFast.packedGroup 6 0x28409a867d08261a843558699082e106c4d7830d0dba234e1a7936106051b76050867d026a105c4e686dd06390936500841712ed04d633e80a10826497435587190c5618c41f4840b04e2293c20d8135049a23344f241358c6219f431582710142104c92e8a83026a1fce1db89aa849b0284527841b0d561c6420983f10cfa49743508a8b075e09343cd88d313561fcc58387f125820cda126c0a1075a0ebc527841b0d561c6420983f10c6219f431583e9081609c41df8919123a27244d3824b15e22d5496087f104992a2e92e8ba895071a8435581372209293e318867d0c561c6405084130d560fa4205827124ba25544bb8863928e092c5ad8845877e25f218ac6a10d56012c027833a861b1a84355862d1f7e4abc19942d996de0284209925d0e1a1c5c38c862b0e0a105420d830d062a0c4c50089591552082c1028b13108a111c4fd83f305b1178e12480a10c5618b49b285e3082a280c5008a050e5246fa33ed3bd24ba028431686310cfa0a2c3f9467d8142104c92e86a10d561c6431686310e0a0c2c431909b06660cdc1438fbf026e0a341d083a5081e19f47db843d014249745cd813516522a6c5a7808705b606fc90e48638142104c92e834f0876218a468c6e920221dda466cba915ce0ebc9ee431d931e18ac500925d0c6209c418e89cc90c71a8435587190e0a466c1d0936506651fce5d483ad170904d65ad8b6b075a04dc5aa40a1814210ec09a47f18c5a18c414e828688471fc402786a10d56108c83087f18e324f623cdc44d119d1b761df8a068cfb00f4318862f012e0464018424d8d421aac2158336826b04d4050842b049918d635c86bf14a10f1e9e6937f123d093635086ab066604dc5e34135849a02841e3840f13560d7c492840b135e18ac4e186bf0e520fcc38687170e321c143ad888d1f5204d41eb89c1031a21121e3c6350142093431583c713560edc2158b60878f09344bf862b13861afc39480a107e60f1a31ac24d12fe18ac4e186bf0e5202841f9863104e20f1e20489af06c60ad43f943bd837a08ba1dbc9c3049625fa09bc62d0c620a8414340a1849a1b745d6925d173e1c640508137077e43a44e44137a4ba04dc38c90e9135504de38c86ab07de2e7c31a862d0e0a11341d083a327a63efc1db40a1a4ba2e7c31a870d0d421c5c35587190c5a1c145278aff026e11341d083a31f7e44bc08b81d7041a081c108901d163a211459b8ab10142020c0b880e5066a03244d789c10f16065c16b4137877a26ac2108431171604dc07380ed156246b45454137a4ba2e7c1de89ab149e2bfc2188b8b053210844aa862b13ca1afc39489cd026e1f848278346826f49745cf89ab08622e2c14c8421225e2b540b688d1119a1fc43cd8779078e2ef425480af0cfa04dc03d810d10c5028638c862b0c621c1422683a107463f6c0504a4fa4ba2e7c31686310762293a1dec62d0c620ef4527cb77050e0a845de43bda4ba2e7c1de83750c5618c41d88aff149e218c03d817704de2b1a527c37524ba2e7c08b8ac7250a2ef2431c15703ae08341038211163a2cdc55880e517e61e2c3da8221027e4a8231ac04d009e18d236ec6dd049a1c6443190e9138b232c4e683fd124d232e20188b987ee24aa431c9ab080624923b8c71920fe43a44bf892507fe26aa36ec24d24ba1c6438283a10dba1dc443183fd117210144bf48b98e3243a49c0898e90c71c64431892b21d22492431c77107f6248a3b8c62d0e0a497438c83a11f7e092435086ab0d32098c2f18305236a0fbc3b883350666023c07b94788ee326bc1fe89248bc718ac316833d069e270c4e386bf138a178a36ec62d1f7e1a84355862b0c6201a402588cb04da0d3c19a45e3a646488a1dbd12f0c690c761258b5a85b3178c3d5424d849a18b4318830b051618ac18e827716f210c4219842b165e0b64a418a0085b32ddc5b786ab0e32107c1f786dd05b22a0c16e81cd12450b665bb925d16e61c6431586310e0a0edc3b883a304e2261c16c8b548ee349dc032811a8dbb1c6435583ef16ee49745b98699060a0edc36e81cb159644bc93b8af5009622e40f08aa88dbb1c6435583ef24ba1c144939107114a49da1dbc37525264aaa18ec24d0c5a280c1db831c8c6b2bfc1d88b76876f1aac38c843108760fa218ec62d049a280c3158a4f0c620c2c145925d0d561c6418e83b721d6454c94289e70c6a268a1dbc62d0c56293c92e86ab0e321a64382842b26a643dc124889506020e8442c89a320de279a18ec30b0d561c645d48b85178e2e6c1d8842b083e2ae458383ef2196047c04b8b0a849b50cc15c8363079e18b4318830b0516497436e8277076e3e6c5c28b7316f221744318431086610ac21287f50ee22dbc5978b7703ae0f7418e80f10226438404587b50f161e8c065928b091a09345bf543386c618b43158a4f286602eca3e54338c5a0ff449f542f882a4ad65018277135d497638c84390d5610bc1f486a1088249741998443277a18b45c28bbd17362d3c5e3890d061e26bc46483d107662ca4583811f203a024495a8924a81f4e0449153dda4d62c1a92ec62d0c6249729ecd3d324e52436486827711954f4e0d181a720394f1ea4289cca77b18b43158678a773269c4c780af13310d0e506834314314e969c08923272f0ff44c7538187f610144954ac39586) (ReplayFast.packedGroup 6 0xcc071876891ab113c0a8858c91931d5c1b49238918f01e403b867e9187490449747e981d61fa2460c4b11ef922fe01a803317e922f618983111e2922ee67c8cef061e341244ec54f1f89222e1a7914d03da3ca43cb473186be0efc39847fb805200b40dc4783811a10341d046b5837e076c7f7444d8d9e0b1c05a830287ef024499391b087ab05a40a640bb837e1e0c82e40738ff61ff43b788990bca1a1c3af4071885e454a036c01b009a421a01fc0e90a36033a01ec72b21664b5a01dc03909d212c4867401b87ee006c1ae89190899006e01e801b07f600fa00dc03f007a006c1fe803b1139010634b86a7060d00fe01e80411c4222347d4908d16a900f647188da8037238c46d83f7007e00f41cf840f07e6010445d806d00361054464406d81760f52020c8e300da2364471801b00da231c02083f711aa3cb445e88d700df0cfc36c8721111501b61fb806f00da010403880730d6a3cb482d46b596aa0fdc04686b511822bfc45f88c311d20ff444e48e9a11a22d68268f948d6b1ad41fd8b55116a21bc47f908d0ffa2264474875a91ff0fdc046806f00da01c403986d9067e2cbc82d48b58fea423235ac3f7007e010435a9165116923a63908a5891c72c1c1fb48cf97c2072464b48c599b60c44742403b807600fc21c844105fd2286358851087ef24444748b0b112a2124467888d1f521ae400d88c90db200ec02086e707ee148c293850f11c50fde35c872d0036232436c888b0dce231429388db11c60d841fb82b907b617dc450819711fd2c2e48888cf0e5a471445048c58036232419e833f118a00ec01f8b0a96c310546cf4b5b86fe398a5aac01b11912d3e0e481bd18410c6615c83188e631cc48a448bb80360ae415a88ba8c6318c468485191a0d2cde6ba8c5903923a2a597d3df0d6a1ba2594c08d1f452c762f481b8962704c49be4b0b88160bfa583c03d007e02342048fa295ff00fc02086cb0ca52466046843927e51e6e19b8ffd03d9006e00d879b11c600f401d80410bf6163430c850e8f372bfc00d89190e42410c449883d0e86233c046803d00821d3c3a885bf0772164438d879a95ff24643909043112620f48dc891895f7188c83b4af58e021642578cd4f187e2b9e0e18e1695ab07c46544acb9cca0e0474c4ac78e021c3c2c94ab98e361642558ce1122e23712554cd5127923862545cec5274e354200dc01b15152a6e5ff8d45037e34c247bc1711b0923c670b85631a5122d635f86c71181006e48c88f100de00f40388073224a0f3446783bf003623dc2ef85c12606361200dc91911e2449446783bf06be01c403783cd083a1c94165801b116a2a6c467803d007622849818bfd15620fcc2058aa895630fb46bf8201039a350a45ad125156223c200dc91911e2449446783bf00e201bc1e6841d007a006c0ab88b5260636040fe8d1e956300f49818d86953724644789125119e0efc1af872515360fcc205930315532314363822e953743a4388871b0c1e16da545c8f1123202bc46d40ad810a038c05693fc9507187472d433b809e012c35886a50675293e07e8fe88cfb19f4114490d896e51ea484c0db0052009c04c809b1fba4ecc25148d381fa12e496784a2919b0c441a3486383e62fca401d185011a4c1a2c0c07b00fe051c0a0808d253515c62b885810e391c5ea3a88928c63147c28e8f76862b00ec318862f062916e638687170b7212e494443998732216a247c44b091d1fce078822a8fe312b481e413581f604d23f4c1bf26511dc62c28b5e8dbb12bc3bd46a1855a3e4234cc4b50a6241942e5467d8f0e0d1a2f1c2ad1fbd15ae35b938a85bb0a4416e83112439108e2578802876f0fec3ad43658a7a15aa192c1690b3e1dea18ec6bf0e520d92056d1bb01590c560259136861b02e428842d9a72602e2126c37524d5092e2808888826f00948e84135864a4b92050c62d0c6204d4125831501420b641868287026e01c4211824c85b3092c18582d90cfa0fcc3b840a1862a092c16c81350cfa0284209925d0d421aac38c827507660eb419d831d15f6082c1f8431584960b6433e80a10826497435086ab079e41fc18a8275075a0ccc21d8b9e862b04d433e82d9079e4974050907f061a1fc4350824b0d56104c19b84110826111c5cf8205075e2bfa186c24b0142104c35086ab0dba0cca125c6310cfa18ac16c8271014218b4145830d16aa092c1e78415076e4f1a186c6310cfa18ac16c8271014249741d68b5b0fe618b448681350142104c3558719285e09dc1f8890927a5092e3168631051619f431582d904e204d4050841324ba1aac38c8b7316aa0ebc57a804d04960fc493593d315960dfc467424ba78e0c54125898e85b319f4050841324ba1c64316863122a60c3414593c70d3226bc95a8b73075e2bd416c85e316aa0dec36ec43b16ed1a66050830d082a19f4209871922a64f1c1fb862b062a3884449883d2372272218aca01082a270a186c0a1082604d433e925d0d421aac34c862d0c6218bc1868315069e4534199830301aa0a1c09b803b006201fc25188cd026a19f4050925d0c5a279c4eb8ba917a60ebc2468b0702aa276a126c0a1082619f4186925d119a273209ac62b014204d4126867d0826497436e895512b21fa418688630142104c33e81350dba25643f4830d0d421aac34c88d28dbb))) (q (q (ReplayFast.packedGroup 6 0x3eec54d52b59b6e38440f08cc483e74ad40f981dd03de32a295acab103b6076465950c983be2b5686481f515a9432665e81fb1b5d375614882991ba92f0e2398030916b224c80147ab8e861c84864439786d20e5c49543db82a608b21e9c679097a3c7495643d182b6084a1cbc413256a08c49608943015e24dc3908743082a24944a086b906d21c6c1ae89330dae0f6c4988fc70bf624ec26a83d1072e248c15a938105a90e5e38d87190e221c5416086cf069e0c041cb844687a31c841e883d30f561d6c49e8893107a51da1edd2b5082a24944a089330dae104c11892c1128602bc49b86b90a4e133c1ed818d07a20f4ca398f951276225444691a3107e2edc3098bc287b7139c1b4871b0e321c441ae8715259e111c1cb83db1246222c49782fe87b70ad49c088b507b54b3e19e834f206e248c43782b527025002960c933081e248c15a92b5082a24944a086bd07e608c4452841306d60db438d835d0ebe225444688491f520f6c0c692c112623f1c49d85ff27d64a8449c893f127a514483b52c18dae1af49c652b5a566105c48f52b386d224aa2e4c1b90b9200c2957cf9b201d06160c2810711c54aae160862b8c561b3435952a189aa1b5c3d545d38a92174c2c8529b823245da00dc04b00354a4e256931aa5230bac11e826aa10705bc0b981751a8514ce28d85330f261242009c16d06fe004a2b2c6430aca420a944c50723614a1625893b10a6149e608484c70a7149de08792faa4d301eca1b4db39982382c0f08db29a6734cc70881c9184d367675d8d9d037a393a121c243050d497666a8e7f06223a42725c3c712b1391e7238e4b09d2309a921c1c3037e351a116c22d031548fe07d8080a47b11840dc52378c8648528fec04f054202025b9c17116e5439616f871d21ca06e2441c88318723a940e78d469107220c0e591fca46b01e403f835a8d930fe43644c49807200dc0198c48a45b3a6c734837f1a8d488e00c930b0371487610a945b01b51b2615a86c924d142861af89cc86530ca485086b29107220c6c5515181be037401380770505214627088508b331d0442f883d22a2195c2cc874ea4330dc40d183eaa42712f433f52058e4620ac41e86370ea209241dc83a0a3fb351c0e68c00a3f30efc3a18752a38b073c61a4877856621da432c865050546fe1e780c6a3770a9c15683a4a36b0e4c93547dd85b641722cac0e70fc21f743e1878b0b2a003c06451a585520a9417f519b89fe11f2184d2f30611464620487eea31b1474067518b85460e821eec363032e0f728b8c6fd07ad2dae0cb8b6aa2cb134c91a9042a2b704ac1dc83a297871be45e18bb307a21792360c6631f7d0b9636284050d820b927d0c33f1f41455626d845ca29304fc015826aa27f02fc060802522b531fe019803918fd356e0198037007200d46b08bf70a0e356a859c6c5216544de25f81030a71441e04881b0a20b12fc29c50f187ea1882870c07d2559357601b8039006a35743218da087ef01d41fb50bd883e4092859c033007213ba234c6cd058a10349a0826908d24c9227bc02f047a13dc23f479f86261e7a82cc289051601fc01784a28037006c82c50a580364f4a2abc01b0aad214600d885088b3006c22c509b80364a42845c01b2565156600d8558a10f006ca0e50798036519a83bc01b280941ae00d93e2a0cb006ca1e5061803650aa82dc01b2885415600d923c8333006c0cc4fad80363eb2829c01b243116ee00d85baa09f006c9f74129803604a2824c01b25d9142600d8508a04b006c91f4fbd80363ef2810c01b2049119600d84648b9b006c2e64495803612520dbc01b036d223e00d888e8cef006c33b501d803649e280dc01b23f13fde00d90f09fbf006c89f4fdb803646422a9c01b0aa53f4600d90789f93006c8244fc5803642927e1c01b1f85116e00d845a9f47006c82a4885803622122f8c01b0be13e6e00d90209efb006c80d4f038036407233dc01b0cf5360600d8fd09a63006c7e44031803600c2040c01b0101342614882991e0933e6148829919c933be14882991e05321e18282c7058a06c2440d1b9171622022c0c01b098a414a240c58100f601fc0a08147005a099c2404c8381f6422a00ac1cb00291f4e36c87d28fe301243f846b582e21ad205dc0eb0175200e0c188028847012421147ef86d21fba402c71b10090a3e01b828e99031adc9cd4c598e5250d239cc72d26310ede36383b686ab1a9439c40d386aa034a5f9c72d2389159e392856697a71c84a1d413382c604ca247c4ab091d1e0e1b48782978f0a849b3479f81ca1e7a5dec0e327f92eb60469106873b02341ce43a1811a0e821d3c08d074d0e8e04683a28e77023439d42038406490a5d4c08d23491f4e35e87d2973f023491b4b9b811a48125c5c72724252e16393915496ff1c8c8fe438b8d760e2a5bcc01b09920aac8354b7787364f425b9c29924fd04ce087813296df023496847f181e61fc23f4c4e90fd110062028401124d2dae1fe8ff696ab0ff41134b2f803611ec2a7901b204202d428a48cd852242f44664b0b98823b4c2748ec4960f05cc0b8875295ff047c91690ca874b02341d24919837a4632488c911190e12bc6404911895a12d464148ff811e4cda471c01b263d15c60c185711005118e260845108c5236e22584ab08dd2366274918a91af) (ReplayFast.packedGroup 6 0x6f472145958b2a0d1a5dccbb903822c9a6b0c55505160dac1d04245a6120dcc122830086f7364c6c3837b1ac14f7e35b86bd13414f7690c892d027d4f367d290ef07d94ece9d981df03ca36e29d9ce1903e237329c6cc1d03e2303a9bbc0fd21954c8e08c81b8a51b4a348e8508ba766422a5fecbfd1f09194e12f86529887310c76d4ecf99b6147c7674cbb99764dda1bec52706f93fe66568ff8988b072462252938a324a4a62ac1c918a9038e99180e29a2b3b3428f8cd897fb147c68a4abf957e06fc0de8bfc98534e3469a8c291c294e369c68c29037e30129c6d38d1a993b7614b82931db93ade0d38c5786de00c22adcc571d6d115622a855aa71709041414e098d9e0bb43594ac395863822991c0f126454cce0e181c518e14ca63678304a50f1b3c16183029ebf1a5c9434ab195624ca279acf21075e3cd26cac1c1037a365277ece5f037e323a611c2f526392aa67798f5f1b5522f66118aa8917722f445d8efd1e6d32261ce938a98ef3b4c6d581c91911315e63b81c91b3130ce79893331d292fee6198c5717f607346b94c339d1230cc0e78d40a7930b6c7354cbb83d2079465d5371a412407a62bc1c90396315a450c69f114140ee19b927511410d562818355206537861b493709af74f246bd8c71037e390a6bdc1c12799090e7df82430749310e6d681c9191d30be6bd8e9486ab0a6c1aa4a7d94fa310a5a7ca79185e34ea561cac3169e06fc5fd4c2f839230ba652ce8903ca3782614c1bd039230a25f6cbed194935ee62e81c91af52f0e7cd8bc32075449e9299219224d4cce0e68c5c9dfb0c5c77e5093838a3862847c5cd07453fe66e781f11c353f4e92980309f77060c8e94cb5808a32d262dcc5b039235e2789c0851e2531ce8478ff91e49308e8498d39037e302254dcfd32721219e4338a9b1f764f946944ac3969e34b255fcc23039234ba53ed33318e607246ca4a79837a06fc6054a73958629f455f8a73037a29e29e9d3d30ae14f6636692aca7a70e349c553d1855636ca9e6c1cd18594f267578c41038e3862692cc19039234920f7cdcd1d7607bc70c48bd917a22ea9dec7790fc20d1c187831319914ede0e48c84913b024444e53b3803e06c27b7cedb191e07347b753b19b1e06f471f535d9db63dbc0e58daca2331a7488c51fb8d2e501a8bad1fb22ea35428fdd35d039a072c6045175a2ea3102621ceb11aa6073c621519d9da647ec72c4d1f9a3e46729d3c2c701b54e4e6a98c430386386a881c2e922054e360e18c3ca717060c7d551fb837a36aa5f6c1c917d9470e990821a8e471adc39191fb28d53d2615a83fb25413c0639a91c29bd337a47a483b31e01122617d8488a6ff1a749db503b80623df422e4f1381920c441898f129ddf01240218cf495972b2c69e8d4306f635121bec37d2076363c1bf8eeea6cf05f49904f5f86fe3d7a9b0d3611a992d6e6a08b5b1d0d357e66a851f1d910df681d837d06f6357a9b2c6b9245e4cda9b0ce9d06fe39aa99bc72d0eed40ee7748d8307023d2a675c049008e010c6754f07899240ea601c035007200cc60146ed8dda3c1a7c3c8c11f0e12ac7bf4cb5809232d26abc299052a355a8ced19d1a36059c6a1526f851a0a2477f508f9ff249ba7a9c047008a36f2376c0f10dd93c1e37680f501da30f25fbc035006e00cc5fb4f059d1607f46df4dbb869e239a656c1df03ca36ea377ccad0ddd3bd615283cc83f3336c6e781f91d79230625688c09bfb3bd47b04deb9bd63d4c6fe83b11e2537ae7828deb075a376a782c3af07663c120f9c3af07663c1a0f3c1e703e5368e01a80391b4539d614c82911ce918be317908e995701146554c9783d2329a558c0f1192d07ce55881f3197a07e46d75329a652325a68fc16b1a3d32b60f48cac84ab0dfc12a4e65852a0a64732532981ea4ca2053c097014d3fe614a82991ff23bb279ecf3d1e8949be7738ff9851a49bc77f4f3d89623cf2773c2971dcd235e46b878b1ff132ae023804319553bd614b8ef495972b2c1be837f1ccd358e6c482971ac532b60f28caca56b09841d348f7a10623da91fc085227146760b6816b02c637026d9c04b247d079e0f992b503ce078c6534ccb85460aa41cf46ed8dda03ac0798c5a8ddb30cc0778e9081c71bb466580e318652fa65f48db301de03a45ee4db3987a038c66a4be981d603cc0728be884b309641d24d1f82e2059468f4d77809603dc0404cf7a19236ca64bcfd91fae33da5f0cc970a3e35da377cccb03f636fa376c0eb01ca2f82341c6ef0d061bb2468c6b90e422342853ce210e524672166c2cd214e0cd2994c0e719a94c9e02884b701014c960b58220a63f013c98f4cb5808632d2991c0e701da2f72192c04506494c7e2e6803104760e9a98dc30f0626325298cc20d20514c2e2288030891f045c0bb859702b50e4628d83910f26123a983c20d225d4c0e61f81c71c2d02b618880aca5f715fc5af52f3811a0e3c38e40bd85e202f2791c0470086332273ec049008e39f2772cee51e460a547754ee5852e0a647724eff9dfe4bcc1488f08a5e73c9477fc29305323bfa190c23b06414bb6021851b095a0042191c32325cb0a741415127a24e00c2402c37110094b4637186b290cf2a6c0e688668ea70f0c1da81690ea54b3e05584eea583494c20f91dc9f7707140e38bf49537)) (q (ReplayFast.packedGroup 6 0x1b1447482d5138e0ad414090511349246e39080af07fa08c43bb8893107a065448d91b913b1246e1fe85ff0dae1c843bb8893107a246c597d1b913c1246e1fe87210eee1d24449883d112a212435c89178bea4f3a0cad1b913ad064e1fe8749122e246c52c8a2913d61ae43968b6117e617fc4e488951126223452688211092150c7d4891d14724b6c29e8c350efa1a447c9818d032a064c9d5821704321d8c50c925b125e1e0480a8ac120ba29c248ec6e1123a17d4a0c90450ab21ac481b8a1895f71b3c5974377907a1c9c35b837715f540de140904b206d52962ff8a4a905f20bc9be4a338c2630a22e0c6d7147228cc3a08c81279e17dc506456993ae28745138a290d7214f409885c10ad1528e84689bc93e71cac39489f2a943100c1fe89caa46321ac91892dca93f0d74902549d9f7e4dfa8b8c18d1c1940960cb8693a2e21a4a418d02310621af243dc6cb2049150e313854310f5526e41886e6a9331b3c2448510a92f11dc2c85495a02a208444a920aa51f1534885502588f6409210ec41f0439409639a928e8f5f03a43d791988677138c270833b006108760d5821d2049524e20f90f2a65f1504a2e512187fa482a61ac72b0a7a44848cb4abf957e30d2921d3b71d99391672281c1038a354a722cd3b0396386a6cace451b2a3ac2706c41f125932263ab8c889a6709fc8f14c019a66490c61c81bd180130d66a18c35038638328e1d1c3043135ae6b581c917bd235e02188d681a33ff4068427b84f607b26c5ce3d1b16070c6344eed9dce3bb414a8f2489bb1d5434e86a509ba4cbaa48ce0f03e2370aa47d4871c2207f46d7548d999e07d470742dd810a0b728e6c4bd239a47f299fcea11aa20dfc7374bff806a00cc5ff4d6d921a35b4993527b854a09aa4a6d33f10fd1f6e3ed894c9dd34aac160927a9a130a5414c8d0905363ba2988c4bf262144462c684bf2221522e26191fca9130c3c148927ca90f07c40fb8dc4817b02f4178802719e1334e024804319a552167be910b0061520e3ab841d069e43a422382ff223247ec9559026a90340841d15075a0ea08a2991c0912645422e08c908aa35f46bc3dd46538d9a194a8d2d269088d370622391a507992ee60b481751b812d2e5dc8b4a953747ec54d49298e1e162a490c92907f62482470c8e114b151d6a3a8924a8db51b47b1547d8802248a465c8cb07fa2732a3dc10323612a5603c8a949ec3251c20b898e9e373cf43bc47f78fee26ba702cf611e360ec470254758836247a4c0c405130117c60d585f0a80f0b0c018539182325042470c8e1146d4d7e4be8959015e25aa12cc3c904b14c6ea3a8942929702bc51b49499586399414c8abe8fb7252c05789488d571aac38c90a50fb51ab6356851727212a665a581bf153109661b582589a4b34946e64bed97da33626b7cc531ade07247414787a6be03c43c34bdfa6360c3c1898bdea637501c5f24cbfa6360c3c1898cbea63733141888e229ad74c6c6b58311193926ce4d9841513d951d6a3a8936a8f3107c10b5475815e24aa689cd0b0956344a0f7c6c7056a0b520eec1ef03ba078c0ec8e4e83bb36e40ee8dfe9ef712b42588f7a988351d474a80ed188151d607880eb18b951ae6fe829b1dfd519e69f830f1a8d509e4608f8ca03b1aa480e8f96a83b086c1ef8214a807009ca13505f846e417a26fc4df01b54f2628e851919a54d3ea32934ea71707d46684399895a0e62299c4ad0a651ab634d86ad0a214d5e288825f1f354d2e22584ab092543263da87b70f1641b4a0e4d99837a360a64bc81309250c9e193938a95ab432456a81e5192d2cfe0ef81e9154508863da816504412c366cc8b0d03ee2cfa8ffc33f131d45de08f9176987b30f49e48e90977b0c4c5de5113a22615c28c6d34b26ad444e38491fe9ac3444c6b04eb783463ada47bc16b11ed43260c690c8a14f1afc85350a186c6428258ec09f16393e86074918c8d7b1af47d051d982c64762946c0ff25193b9e14c8ee68acb0a9c2b2519b897e466a26dc4db28052bfe1058afea4c71aec9cd426984d2498a094c02b0251233602388cc877b1cb41de46c38a9a1b0a8e7c2c1239d4e1e4159386807703bc01d422f8e5a08ba95dc6d5257541ae3a5906a833302340cc50658e964192830c08d20c136660ef81eb16412b8e5718d99169551960f281e91971331e0ef81e9198d516e96c811aa8a3086c96a811f00614bb618992eca89f3a1c0b68d40a88b01240218d10a8873cbc10c543d81e203cc7a145698ebe1cac2b440cf8626033aa1dc7210eed033e07380cf20f741ec1a354378cca4162a1ac5ad043545063ab9140a8670c4c064542b8eae50aaa17c7b50f16033c68c542b87c2429438e541d81620cfc5de4ddd875e0eb46ee54078622313a9e9d09d0bdd3826386870b1c1202e28ffc7150e324f4a650c5190a3a328231bd1ff0c6d164e02880311efa11442c951438e6a450a732ce651cc60a5c7434e8b9b7e3a1c1d78e8aa80b1a0433c80770542478c06d54019392105450353b7a76e36a29fec7790fe24fce0218d12a7df24e449d93eb8bfe24ca9f2c42b24d6085a3c3c78704514f8e34b869f06654af607980f11c5d36660de8b269adb099478043519af2366495e8d6c869b0d441a68080a1274f8c8498d51038234e2849d3e30396424a9f1cd931d5e) (q (ReplayFast.packedGroup 6 0xf44202840313090f465258a4d123627821bbc03d05e20ddc8928e0d200206341e88a410b4619c21e8c3d10bfe126c51443d187a21006202899e87a314ac5254377807a0bc420f823108020f441bb93c310ce4f740c091a486ef08c420f82f107a20fcc1bb8a1f1482276c507899b20324cda1bbc3f30462107ca1890bd0d120ddc2b4c5ff144d0dde2ff86b90a8208c451489d71416265c2b4875f0e8202ac44a889310b220843ea947906ee13bca20926b1446117c4dc88bd0e6a49cc3078ab887a302fc0608fb7004a01d41e846898d22292a200c03d05e2100434485a3880a266a200c18d0b460bc40d586db0802267a36dc2f10356292c0d5869194422844a4a899e8d1b1b8419b452b93822884508852b133d1a2652086b90ebe22544108a1f141e40544cd46718d721d7c44a87d5137e283ca06899a89371c8424d45a38936164e390884e893715042ff916514150bc620f8231058a43cc2058fb122a6486492987090e320d741789483069e222c8d88447261e012c36782a5204e3adc95783cd08ea1b84870435d86b24032178c41f22a61c64384840b24a648647d88fb321e60b1411892d51d6e0d7424d92af1f361b4c178868d28361d12178cf2f016e470c10d807d00f601b4223833d05e2493452092c913b6485c51e449b883e454c7d892d51d6e1c4420592531f6643cc34485a30d1a126c2c98a408b47506c36d45939486287c5078691147d0d7620f91531f6208c496a8eb70e321c441ae87090816494c90c8fb321e60b142c9941b0db64abc7cd86e30e8a3cbc05b86f52386086c52c807d00f6052403687411ffa111c178924d0d0219c424385a30a82316452845a393ba28b41df85a28e8b1b3c8d391fb091a451a37acf2f016e470c10d807d00f601b4223833d05e2493437a92c90e82150462c85ff14451bd6a128a4d13c2485c52346db8bfa1a248ba4593883e454c7d8823125aa3adc38d87190e221c240d3840b24a6486436d85fb22162f0c64485928db7107c8a98fb125aa3adc388835d031a102c9298fb321e61a24346849b0db6296452585410dea4cc44208a550e421d1237ac5ff14111b6e36d85410dea4cc442188410ede218444b87870e8a213c811886b0e4e26a2427c72d13d51e1e5f989e68deb150450a8625143222044e746db9492270413b8bd32591126e20592510936115c804925505fe0d5c63a82830cd91a3638d870923f601041ab88e70fa2496c9b394968d1324bc8d880752385195e07792fc8b3302bc526452b8a4e21da253c219042e2d7c4618c00891b10ec309917487871c843a742258e561c844fa4193945202bc50e40c5a02e0e2a01ec03d018a29044fc88f511f2287c51f933b07fa290c35c87210e7e1ddc468889511262184424883d0cb2195c37393af0e9e0a44245852b02ea02bc3bd40c5807a031451394a5007a03145138a55091a28144708a5907fa289c52a86db0c4a075c2fa9419208a129c50b8f951eda225421c843b26b608c47ad8f3f1d9a0f0c3c340c5832627c450185ff13f6281c390886b018a21744fb876d208a410c4f6419387fa064c11285990d7217fc9188a4c8b3317fc5244225844a0ff40c985990d120ff48cb87770e4228e22ccc22507fa064ca39818d283213342cc90450a9608c421092d50e9a2144346884e8b331ae42cc88950eee1bd439092031391213e4f589cf0d23149c95d468da66e1a2644a859990c221aa112c3fd0d724cec52b87410e421d6c44a8893107a221c51a82311092245a0c9c6b92676289451487210eb6224c1b1859881873dac2ce8df2807b064c1128a4113f223d447c8a1f14761ae436b83fd032e135401e8a2b14861c848b48895112622344108823109220f441f8fa90bca1a4c9b686f70df215142a38413133644d442789bf057e0af43708763100e08c41a7914d0186170450785fb279d170636b852719020e2c46d8520844b29044fc8a43044a02bc51542258d720ff4390875b143e1b5ca399045031a283c1b185270d11064e0c989f1140a1d2411885c08327064c209942107fa1084346869111c228e44de86b90e420892346c68d25911a461fe8413208a51cc0c691170ffa22648fb86c528fd1a3639083fd22d20d8c3a483fd111a1a447d4853da11a27020c9c1930e9208c429e89f1140a170650387210bfe27ec2e090e313ed170639086d70d7217d482289ed208622544498849107a4f3a29ec3fd06c61d2429e87210b82238448a8a4b0d2245a22e0c721015e0ff41b1874904621ae43bb8895112622344108849107a3ea4348868d145e528c50e85c1219a266415a82d5031a490480a8a0c8d1b1d241b1872107fa1ddc34888930a8620f444a88490d7202bc118868d11fa240451086d724c628442fd88d10e9e1b9c3a8833d0b7e17142e1852b07720f048678447214e481c5234691911a20fc449854127091a361fe87210eee224c41e889510921ae411894730bea063416a868d279d14f61fe83630e92296451486b90bfe293448e8a390e5614f48cb8c351f6a316444a86912802294c41082d5219a4eac50c8b61a02a269a48ec3fd28e606349058895111a21247d4891d2802445a0c9c193139a2814503840312371cb438b877683270ff485082310326246c51388e1294a245648a87210bea5064a3990450ab21ac4352818d142e) (ReplayFast.packedGroup 6 0x335a56bc6c3085e10c4210806f0c2e183c2da812d10ce0854435870b0e96232c433806f15ae287a435d03110d52b5e5dc82ff223247ec37690690b2e075c56b85fd25520514a4c810d1f323ac411487b50f4605346fd4ad78b2e075c2ae858515ae04fc016802525c2128a56bc07d1acd1b0e03786170c1e16d4028812d08c2085c1ae89cb0e161b0c440c34f27d91b0e1ae91fb05fe446477493ec825b183c30b806f0b2e075c20886c302aa49ac3a08ab9025a3edc9ca821914a61084218842f1fae234452384b515ae17f42738c2104521eec40c88810a612b5e7db8fd70aba17ec06080bf00ee009c13582830d3218b44818e65052e0a6400a8d58948f291c756462d806a00dc6ac412d8c2e1044361926b0c1e1d0455c806f02a6055402681d710ce083410592a303722c745f4808313762ffc6c284470b4633c4096830b01a63f441a984a90c5a17f42738ad7093a30dc14b8d591cce07246234c37986e08a43da87b90f16108c0648cfe986f3aac6678cd30a3a4bf256bc4111a1e1444546cf9114f918b62cb81d70aba1524a2b8d34825b185c20886c324d61d045468867254608340eb806f02a6082c0aa8d85088e33c42d1860f0b2e48d4697862d0e9629f463a82ab0c660a0c56b85fd09ce1b2c33489931dba1a645ff89bb17d22ae409682290f72108c3bc84b51ed104b65f48c37123639dc755812d199e417c7334ad78a921cd48724a8d951a2ce40e48ad69b0b49ac6b8c3cd055a29f269acbf71376168c55c8d2f1fa20d4c25482870b961a6441b877b0f720a5c14982291cc134be91a8ce7913629f2361c60f0c2e01bc2da80510d863edc10a811b0ff6328c03c89858e96128a361cce7085e10c430786170d86339c21784310842183c03785b50822185c0eb85fd09ce34bc3a5849d10d6219c11692a3041e042c911828d1196347c5fd86ed13762ffc62c8d35130a26c269acfed14f934be376806f0b6a10440eb87411a5e4a8c1079295051631645fd8d1f13762ffc2d189b10532261625a92fd24fe2612697c867028e051403e90c28d871bb403785b50822165c0eb855d20621d2c3a08d2f041e219c2c28a1f17721b0c33c8d34977305cc5dc4d678dda01ec0b0867f1a69287e7568a1f1c8134d675882290f7220dc2e58c5d896a3172361cd430d86487401480251a691b0e03c80770d86128a6a1c02f005634d6251807d027d34be2da82150ff634823a0c4030e813486818874b28c2128c03e8fce99cf183c03785b500a2104430b821b08c2085c7db89cb03721c043a5811919ce17f468783d314f9343e20886cb1a0719e453e4ce7a8c201ba516ca2d1b85064e0c989f099cb145c81d44df89be144266bcf3304ca4c9a0e2ce1b1aa607147584ca38122272a64dcc351d3d322681e927d0f7608a47494c3582da05c46a74beb97d630d466b4c6f89623e02413c8270092010c68748278ef24bf441393050a3a343a636c4af09663dda631c5551e52402a630cc61182635c41498d649827216c60981c91b7d318614c8dd50522216c6b3480d901a340a62ec4b31ec926ee4dd8eac93974a8c7ed815503711a6e87285b30d36272a62cc045008632c261ac1c9194530866678e0f0a3a1eba55ccab91a8a05bc7564c15896a12c47b34699808e010c673412d999e3514756851d025a04c434c4bc38ac61a6255cc17302d63642529d3b11d55291e9fa8e40947f46c41ae92668ccf199c78e49b19e9626c46fa4a3d8e961b8a51dd1c51a8528ce018855308b928b669081c91829288e7a68df707623c3a50fc1bf18dd28266368e3f037e3aaa4facd2f0382350a4eacd4d1b923b0442d8ed113aa1e924eec1c51a8127563cc910c8723383c6678ea707223aa24e8c2a704d5272e3fd84a309723c7405086ac937736440e48c6e93630ec478649938cba1b8a4c3c9870382072c69a49879c2a07146a649858a3a333a4c0ce451b291bd68ba856917da10ec37a491d9e223d8c18b8d009237333c75283171ced245e78e8fe6922b3a7c6c281c918c5240e25a877a91fb011c0218ce491a338cc6bf81bd1d31220628e887b993606f466148778a2e17f2435c147028a4614895485da4a64a8a425c9d313aa272c4d4884b13a1213e4d889bb0a4e26d2421c54b0b1d21060e18d928f0f05e48f6476f856a4e8a3a2d07b01911c9e39391f88e830ff44c0471988763cda37ac313185d1ade2cd85a11bed18de35b86368a7b14f44fd46f19bf23d3c1d88f108db73a5471881bf18b91a4675093891b0d1a266c38ea103923192338d3010382073461045a398c23b7c74c4569917a0f7c84a452b8dae240a200c72120050dde37892e885e3461c8b4916113250ace51988bc80df00f420f82f106ee4f5c1598e0d031a100403784050a5617fc4cd452b880a265a037d0eb056201bc24dd2bf144d01be89294250d72482c446883f00de1354a2f877280df4494514899700de26e2200c401224a292ca128a4d133e270419f88d0856700f417882b307a310142018986856700f4178837727ae0f4424d8a41007a4f5c20f920b11261f9c50f8a4313b60acc8b68a2a8567482c44a885913b6266c8378a3d0dae1ae42fd82b3137e0b2c281847b10f60a6c96093650876148c98b833285670acc19f93bf172e10ec5db449b8ad2482c2ff8893107a275c8dc8a2887a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b40238ef88cd70ba4356856f0cd51ab63568ed109663b02356c4b509623b0a2b7c3470fc2202c93e846d008e39ea17cceed0ade0be476a80f1257a1a6e0de8d788adf0c2c17482d30ade19f41148f3d0f721de4023869b2396387c0de8d648d372c5c0de8ace8adf0c2c17482d31fc62d448e5856f0cd739cc7318b5b051d15be93e80471d09137e1768315011e3f9c26f82471465137e497808f01ee0cb48e58e090d850dce25a8c6e85f303d40798e9684ff3b447648ec11cd646dc6a641a19c6e366474e40cb885e10e496c83cd04320a94047887300830b04797400d85d649ac037815302aa013409682d30c1e185c2cb81d7008210e421d842b0dda09fc10592a303722c74085837301060ba400682f9055e15540d091811dfe137c2fe855d1ada300c33583070ade032a335cc031e7a1ab22b7c3071e4615ba26fc0a110ee3c7428842afa29a3ca40f641a18aaa139437181a10bfa152405085b30e1619a20d0c0a10cd21c0c38587130d350036174809d0106042c95186ed05a601bc2cb81d717ee068422683030bfa1b3493a855d055e1d2c2d9849d121a488c14684df0cd650dc00680cb060e316a065cf231da23b0425980ca801b003479d86ad8196011c0218ce2801b1bb41838f230d5a032c1d6800c8d5b3c8c4818e808cd72fdc376866b0ab63b5411487b50f721e2c68b80c900860c4c78d466b8dda19ac79e8e9704521ed43dc878b106e44e42e58bea8cd731f433582290cfa1ee4189883713aa2faa335cbf71fc615bc021800911022faa26fc2e9122a137c021877b120612cc7ab44df97c632640e48ccc855f2fdc174810b0dda01bc2cb81d7051619e477682af010212a4065804700863c8c67183079ad619f2174c8f72106326a065c6ed0ed21de43bd878b0f722fac64482290196147492e427fa4d601bc0a981550292013410c8c01157e1ab4183874b09be0be417493091362034c06a91e323ca1b8413f83a9209219ac33a8080936329cc2aa84e50b5e21dc2fe89b101660f9c320859093630eb45ff8c3090ef1d2c02685fb10ee19b4059935707cd21de351851724c2192479944e58e9621f42d986730166152443b44df8e962b0c60086ed05a6165c0eb81a10b66127457385fd0aba137c06982c123c609fc04044df890e30a426f9437075a30c411487b9106e275471281bf18a1137e6148a2313610c1e9358ac3053230a4600821914e61bb4037815302aa052402682d30b2e075c18385af15ae0ba47df8f1d1806137c18580d3066619f41a391810a2e3f8c3f085fd24fa20dc2ae80470b963a0226fcf1d05f21b8c26f85fd0b221c0c881845709c9302e12b808089bf3c7426f851100f2427a56bc48715860a6437682d30b2e075c57385fd0aba309456b830b0cfa26c256bcac30dda0b4c56b8c0a984b19e439a86cd07a5302e14c89b10cfa0c3c5ffca791c5126c65fb8299185226c4004856e95cf4dfc367844d250e4c2c2884ad795860a6461486ed05a6505c1458235250e17f42ae89b1144708a43dc883714f239744eac4b50b9526c67f1888118762b9c6a748818b9620ec7388d530f8e47ba2b7c9031db10c1e14c86ed05a615bc17c8fbf060e0c2c33e88bf1fc239f493e43079f7e0b4c2cb8307016619e4463864127b2137c2e985fc860f0c1c01a8033181515be14c86ed05a6165c9bf8bf7034216cc385856f0616473c33e83470d9e3f843f085fd24fa20dc2ae80490b963b2a2b7c2d30dc60b9c1838679118e4e9c315430785320c1c27385fd0aba15bc7f18e7d29121dec74046ada10630d2183c299060e15be114867d0f760c3c3f88f16860f3f8c73e92fd2912146478b42e785160a24013807701b506862a485fd089a4a1c2a9404185d649ac0378153009a04b4307861720d2219c106820b0ff64a8c0d08dc106ae3f0c14182e70e9612742d9867310fa1c1c2a48697008215bc35685fc85cf0bac096806f02a6185c9358867041a37041ab8155037202741ae820b03422c7495182e7264e34c4371830705e6309413742e78c2e04b403782eb02a649ac433820d1b8205540dc809d0416068458e90690c1e1b8c18382e70e161b0e38985b2860f0c1c3668d0285d704b4169860f0c2e01bc2cb81d70b6a0144361880d11020bac21c842b05ee086c230821701ee24bc4e581b90ff64a2427c87010e161c34704810d023246547fd8d1f1e5e128c639830b239612a44d88a2313aa03c479a8de293ab4d844ea4a2381ea03cc74549b19362011c0228f530cfa374a4d8c76924fa1de43d187b9029a08a46df488188620404440480d8b6a01443a58ca328a90bae30b8ad7088e1084361806f0c1e16d4028812d17fe1fec9518ca3041e4e54145870b0e1a04644658d1f156216d451189b1096a32ac69086e31e3a128c2fe91d7097a139c1758eff101a46548314bff8c2e51543614ad78d8601bc30b860f0b6a0144096842f08824b64230821723624a244e587fb2546142c380874b15ae0b0425183d3060201fc9a24ad780de185c307842f15ad1b0e03786170c1e16d4028812d0d8610ec2158461042e272c3fd92a30e962b5c1608d211e3a128c2fe851700fe4a0256bc21708c216d402889cb0e961fec96f916e8d87183c03785b5025a185c3618431085e0bfc88c8ad70ff6083c0858d210bfa4a543678511045a) (ReplayFast.packedGroup 6 0xd268e68665118d00ee2da82e917ee1bb42cb82471fb6154c01890490e0216442fe8517249a0ccc33c926f00763d4c35687690f46354c42d8dce80770ba45fb86ed04521ed43db87b90f4641b401d8f3d18261de40228d1c80770ba45fb8015802a49fc1b98dea802b011c02280071ba230446ed88d91bb1004e1748bf70dda01bc2cb81d702a6082c08580151cca004c01d948b1fc63a5c1a485fd0aba160c33592610f1e334c3bd8beb1d723b44189812c8693139c28284f50216522c7328bf70dda09ec669806310120d2461e93611abe260a1a4cecf0a6109ee22884b71fba128a01dc2470f2e514422986b30a0a09ec2fe40139cca082c1748bf70dda01bc2cb81d70d5a00ec00985fd0aba15242c8866b0e021cd43c785b320723b540968e9704ff336c1898c7c825b3e8466d40138416165c27385fb19ca004c11a812d24c250dc9d6873a825b1ab473282e90dda334c1228c3d04fe3a7201dc6ad0416165c1238f2328a2018c224881d002617f42ae85cb1d8630fc01d8ed0802717ec00940158416042c037815305d22fdc376859703ae08a43da87b90f16005409685fd0aba160c930935104f6522c77682e90dda19ac33389110ab63d145de8d1684f7091c3cb94510d6611dc368412d8416042c0a9850509ea1acc3cb948b025a3b9c6b180d318a904b6105810b02a6522c17486ed03ae08a43da878b0f722fdc09688cf00861de43338c5a825b082c085815329161bb40eb8bf725aa0d2409684a9010209ec13e86e28ccf12d45f5923f191904b6333812c8693139c17481d704521eec3f18bf725aa51442a984510b661d2c145830b0cfa0d24096891105b64324670412d85d208a43dd87b927fa04b23cbd2d503da091ca28855308a228f42d9401585d21bb40eb82290f72082c0378bf70b2e00542fe855d0a92164438087350b661b4428890391dda19ac79e90390b2e1a6a335c8370cd61de234dc2290f7220dc34d86c386e63dfc2598f8a8d3749fc335c5cb00862faa288c1ed048e5144824845725a1005617486ed03ae08a43dd88190416042c0a992d509ce17ec6728013048e0054146806101020a2424e80d30723316c175c531260a147467a40d3852a355c14c8c44802b0ba437682290f72042c5fb801501a63cf43bc8043119d034e8e691fd09523bbc3bc401585d208a43db906d0f6a1e2c5fb801501a6156c09684a9010209f482c8d1312220214a19412d85d249fc0218d1681a708a43db906d06e649fc02180071a16338446c8bee802b47348fe84a924fe012402180071a0e343466f88d917cd004e10592d528a2154c7cd91550a224984365873a8013185c376800d083e4b54037860f0b2e075c10b82cf043205540a9926b17ee219c6148c0108720ba455f8949029e0054069812d0bfa15742a48a231fc62bc448185cb001220ec41a87c70f32004c145891724e5004e561874b0b66243431980131a7a2fd4168c2db049d004e0098e7085070a0c60381bf1a6d0a0e0e481bd185504b635585fb1f3614140964015883e085c9358c01029e01bc0aa82cf002a17f42a485910e021c242d9927307e20a2c1689048829f0bac1d68c30825b1d5c069812d05960cb4359412d85060a2c03f80770e96036c48485b300521c1c0a740d3898647f406990d4802b01bc20f821702aa0b3c96a8f9b24d6300461486ed0b2e075c450851107e21b2c7f3801504521ee441b812d1fda0bae1d681a183422fe40df8d2a834307240de8c1e825b0dcc53c8e5d1caa34ec065c5630b9500561d68c3120724e4a006c61700de04b41758155001a4e5400a8431069e510a00ac06f05d60554006939524d6054c026812d0c1e185c06581a105ee111c21082110aaa00542fe8391016626021c8c06f0a92164438087350b660f9c4c0401585ee0be455882e900de165c0eb84e70a0e02dc4c09181054e33ac04084a9072208a43dd88190a6218c401c81bb0cd600545f0466b96e60a446cb439199d60be455882e9072214a473a8245848a00d401c8d488a53277470542f9930e294a122c82725fa240c6a585630c6106860378617025a0bac026815502a600349ca80cb24d6183c0d0842b048a141c2fe854913020be4366914508ee0c04163803085f324349138678848b04b430b860f05d60134037815502a649ac00693950196068421582111562108417482d30b2e075c8ca82450bfa15742a485910e021cd42d98981097a50dc54a8081051a0be4114866b0f720d2c2588c15096a0704728434b906e1de42e58047008633b217cd19505d22b2c3568f230eea1dec3e08e81210239b2122d26b232a2ac43cb860f05d201bc0a98155009a0b4c0eb84e70bf6142c05a80b70602091478186af0586154c018906b051611248aa849924c2020439d828d0c660be411487b70f721eec3e587e306a219ac79d8529069519ae4c393b08a53305429494a086a31de42368047008633a217cc2e900de165c0eb86ad0cd6232c61041a185d20b4c037859703ae086422380f7011e24bc18a82ed2672139c27c8d5b28860c2c26f82f9097a4734a028d3123c618cc14684a3089206841a880f1257a03cc34d43518cd603d47498d4106a23a32335ced11d8235341a8c563087d0686174866b0cfa08a43db87b90f761e643e587e30d863cec0d083511c5e246477146c38ef2)) (q (ReplayFast.packedGroup 6 0x55416982ed05ee03dc49780131aed04b601a80371a79004e14686210bae075c8b7830b1a66128c68f80131ab650f4114867d0f763d0c3f88f3e8027373475083af1d75003603785a525aa0fcc048818d014618842eb85d1230a075c0d190a508160f8c7db926702365074842943500ee169c8a0873b20b6136c11a80130cfe2ac4a3594451db609c411487b9025a091c0068d5b05121de4185942f048a122c7c2412d8f725114a35829b0c9222eca13942f0ef200e4318401380de18842e8873b0d9618cc842918503ae1a34009857d0c8214342668ab1025a09ce8ca94451dca09c411487b70f721f043bc8f7b15520944779427182e205ac9c142458a321474688412d9a2a2d2499f898313521f4c4e940138caa01bc31090850ba2461443e8c63001900469e48d5e801b2ac476d8dfd1eea356c6d68d191f1a3d1c7c4816b25d9001630980048013086c10c81552729001630b806f0c1e003420f92d50012002c0aa8153000a10ec08092c1279a046c04891531f8600c424c8fe6800b183c00580050025002e20f92d5043611847db840b22a64b043888fda800b107c96a86ab0eae165c0a9926b000a102c8a982fb088e1c249659026800b075c14d8fb70432046c933807725b2139c28384f90a164a4413982e90d6618cc002800b006a00e46d3400b8d863bfc558800b04523c8c74b87790f1e3b54462812c80171edc3e587b90ef2002c1a840058c660ba455888c70caa1974002801105d609141148e7504e23a32175cd091df60a4c79042458f7620643db87cb00c214c4318846d089633bc175401199d60ba455880111fc208a43dd824518da3dcc78c83ad1eb909160dd87f1096a3de2002c035007200146d18d5d21ce3692008cceb15621de43dc8229048a3354764925d1abe0042009c41f0c1e096c223840b1f6e086c935801284b710e496c93cd02360b149874013883e4b5435587570b2e075c22382e908163edc5588219012216941f192670236139c28384f90bf6142c6ad91d700260054327873b1dda498401d825b0ef21ee411482451da900ee02493f2802b197c46340138432055496a824728a2154c288845c8013003430b841f25aa1aac3ab860f00de0024009843b05464b041358fa522a60b141a782f31d6e3f9c22b849f25a1004e004800d083e183c30b806f0b2e075c376834b088e102c14d801324d621aca3c874b252a3f3c2ae858500fa01ec0b0867f1dfe31fc00a8f531fc61dec74f8e81075a3ae200aceff04521eec01d805280270034004834b0c1e185c0098014869710e415292c104de48941354015883e01bc376859703ae111c116840b0536005477f851700070ba411487b50f46000c02984f51bd5014e11487b900a61de2001c0350066000c0a68bf080a7011c0228dde802b0a6c174806f0b6a1bb42cb81d7016646044e892150b22231c11a86330bfa1954273801500c231843d287a30f961ed41148e751a823a34749856308e1005660182e90dda00547a986ad207a1da43d4877f00a609e406d82879826350206dc05328ce0c3c42d8dc480a736f442d8d3e802b08a43dd8015007737ac02981bb096a3d6470083af1ee100563db87cb0f721de40238045001611b46ec40138012003420f806f0c2e054c00984472582370493d4013801a107c00486170c1e004c1058c63034e4b54355875703ae10e41f1840b07c2005401d80db04f73bfc67582e90dda08a43da87b90f1609ec3bc866712223d147898d1684f700d4019800117b644e4602425b918231b47c5403b80de139417486ed0b2e075c0599215054e19fc32084a90ba617f4273803b04b639d47468e9104e33a4c9538e8e84b708a43da87bb0f1620641c88d6b19de33e401f8d088077300c67582e90dda1de43dc8229048a156c74e83ad1cfd00560f6810b00de054c0aa92d52302498400a803b01b731f474283ad1d4500ee06d8c030216460477f82e90075036e32485830e7500ee37681d704521ee4085806f0b2e00ec040825b0e7615741a5869b1e7900ee3db87cb0f7201fc25482730ef218cc39a800b0bfa139c1a84015806209c482484570c8a4b42009c41f1f620b3c600927b0536053c55f4009801a107c037800908764864009926b10d604fc388807b00ea42e487d835a8027185c004843b10ce01bc006841f25aa4b040d385530c1e004c7f385b3217243ec3a58d2e8027185c004843b10ce01bc006841f24324b0496a81a70062412424c8ce68013003430b841f00de183c2cb81d70dda0024009926b252a3f347e7886b0b6a15742c2858700fa01ec0b0874b189219fc6398d43050e00547a98fe30ef63b6200acc4904521ee441b80151e7a1de42e580451bc9005611487b720da312400a4013801a00240d38617083e4b54037860f002610e496c92c10076086c7ed87112172036a01dc00d0012185c3078013087201bc0a98d708027069c0d1841f25aa1aac037875703ae111c1f1840b07c2004c2da803b08a200c4123827b28c217f227ac4b518fa114c1d7891484f7141427a827a807716d42cb803b0692034c28bcea318fa0ebc6e74373906e1de40228dcb1a36032c6e340d385d22fdc37682290f6a1ee43d183730a2e034c6098d628a2f1bb428b45918a922bd4818437386e6156c22983af10b6360a28bc779008a114e60d81c91a4d) (ReplayFast.packedGroup 6 0x3efc1a486c318e6034c60182e906e61f841a38b371b7e0ebc74340038616300c37682e927c60f4c77f86c300063d4c3b4927d0f460a1a00acc0304621bb4174859703ae45bc17388c724de1b0c0018f530ed21e8c14380db24f9003e935806f02aa001410e8411085610e421d860f0c2608c48f89167001e0b0400a8f9704321a9419d88c306660a04a4e401585820c2c17482d303ae082c558927503da1a348a682af001246c403c8077002a3ff4017847d09464654361803b1dda49f43bc925f1d2d003e118843924d601bc0aa8005043a104421592d50876459c00784a71f2e086434e86b109c2138c461830300622afc12f83a9029d06860d08c30801f49ac002806f046210ac96a901d043a1044169843908760fcc307861323e2459c3aa85e10b2e075c2f4820b04fa1b8c88182c3001e2fdc8d4827f04f60994848922d109509ee55882e905a608a43da87b90f2a09ec03f828d08fa121401786cd0b9e33ac18387791222181c0e48be084f73e64144827a84cb2ac417482d31cca3f84132807f08fa121401786cd0b9e0d2a132cf990512099213fd26b17ee082c558800503520ba4037815525aa0b4c2a881d70b92194c33c8eed0d8600ec3bc87b904523a5c13f927c801f082c0858ab124d60ba4037815303ae4cac82c9195001e2cdc17d828d060e1ab466888cd1cf10bee6988c7c801f082c558926b05d201bc0a981d705f60a341a8830704520de446787b5001e1e2c92c91391df50d468ca835085f746540858ab105d24b540eb80811a6212a424c926f04ca3eb411a837885870bb417e86b284fb10ec118861304162ac400285e9035210e4307926b05d201bc0a9815508564b5480e821d08220b4c8f891670aa21d540eb874b289216cc7d6932b093a08d416182fb0216300c040828d04fa095c1bc86ad1e460d443ba8d471cd23a6c3e090fc86f3300c183822905d63cec79c84b31e810d4655882e90d5a0d2e18a8b5b278d0c5679193bc85f72ac417482d303ae0bdc17e91951fba1acc28889930e1231cc36182eb04520bce1328ebc85d71edc3dc87c10ef2011c02188fd19ba43f464a42659e464ef474b425b8e021c1c2db424798e22104721400584620012005cdad1f1e158c7c1400985820abc181400580160024002806f0c32091c6bd909324d621ac2dc8217042a16d4385874b1f6e24bc79588d3065e3ad2123c00b27ca0014037800b117a002430c859703ae10ec21c842b25de0ba41ed8691042e50c410c81551f6e023c49783151f4a0bb417b844f0a6a3ef427986ff1a66137c2d885af094611241238ae30c5d091e45e808f0dfe0c2c2279195125e13cc27388d51f6e0b4c14c87030e76472c319824701e23b5c7628a8b087d091e33e856f1dae12cc762400b80163f3c0379295248e49ac00290670b6a415c690400b80de001412d800922ea51ec279886d0c320de4123841f0015091e123947a80174b5404892c12432002c8a9900f0062082c7f3849f11161b8a12dc42b00120014037861925aa096c935886b252a046423085b50e021d2c82b8d430061096e215806f25aa002430c825b087210ec0028c2f0d120f6c14c82eb221e0bcc169840b25461fec1328c4105f603f41058fe90b690bee84a81d728a22fb404183130e8909963fd85351f7a09944e581b90e9605549f042658d9e027c22682650a250bce037800500121864175825b087610e434483db08564b541f984110eae0f8c1f081a7214a0bcc2da820b18861bd40028009098e425429183ad1ade47f400a900b13560efc52c942526c90bce03792d50972498410d80fd0dfe020429c8d330946455ca028c4285d701bc004825b000a10ec21c861907b610ac96a87010e0e16dc2d9815505d6102c3fd81b9013a027c1799111089a3ef41538c4285e71c0c39d82f30c550bae20881a707c610ec037800904b61c1c30c87010b661c14381800508560bac2c68735121a114427884fd0d660bce7fd8c4285d701bc39d8c430e0e1c042db820b02aa16cc38487050e0619041a486390a21096ea3d886d0816091e9ca87fb02aa186429a85b5101a128a122cebb037e31ea006cc8b037e3b5a004c00500de18842e89185001245d421d800900de001431085d1230a30bc8ba843908561a2484a8299001a0b4c0968c77117a075c0aa91db041609140678bec801b01bc31085d1230a22f43449095001a082c096c3af1a4900368c29175082230bc344829925aa1bb463b88bd00de165c0eb821b210a50d42d3942b0e7600349db8171045212b428c91ae801b1bb445f8edb001a18fc585400980de001431085d1230a0024096843b212504b631085d70bb21fe4020c43125aa3f0a009c24517f90036750800d1da5002603780050c4217448c281d70012424c8ce92ef087210ac07a8691042e08640aa91db1f6e24bc17b84e7002605c411487bb10324c146d481bd1cad004e27392ef0d220a648ce80f5025a00366a88ecd02da0124256851925f9002603780050c4217448c2859703ae00340048421083e10bc106820f272a347c558810d002608a43da87a3251651c46fc4013a5463b6c86a8e831b9a0ec47504009801a01bc00286210bb2175c223945b0026002407b8d77054a010498740139dea096a006c06f000a18842ec85d70ba2461421c842b001a4e543fd84110012))) (q (q (ReplayFast.packedGroup 6 0x7aca47456f8bfa426c20882d305d24d7c28b8c03050630a455f8ac30dda300425a8299083607dc0f5927d1c26307447884e911bd155e2ab81f703d607fc65e45578aae4e2c708455783be07a46624531a6823782294c943127224c491489368a2f24bc56a851382ba4ea40af44e58bf61392288d43f173d14360ef94868a170d8c2e345058816520a27cc4f1262113de1b4855689eb1d0c3a944f3a8a20862192c4af06490ef620183bc89cb1b2c84344e3992e1da2270c43307d1137e08484c5036d132e102912e894f0554037424b85ee092a24ec5f50bee4a7224cc3fd13e643dc4fe40e585b60392245c11f220d12261ca844688e30084033814088af324c0e78bdc88a706d48e08fea889b0bd41254449934e02ac50c43e38d4e1abc34f9390879b06fc62943919efa163a072c0e5062616521bcc07d00f619fa1b9c373075e0eb46088db1037e36f21b9c34b0762313c73c81bf1c450d4e33892fe86a347ec17f9119201209ba1a5cdc5182e06fc6db433b8e8625f218ac403080a25120fccc7d05d6078c0fc407f80fa01fc1e641cb90f6333a06fc0df0f6203720e0c3150a5207040e58d2c862b3a246b981bd1c550c2608c9106839b287c98181cd038230aa183c07d22910bee774829a85e7449c0d3803085d7114c6e741c586260c3c0e242e798be35f40e48e96858716644fd405380a62342157d26b252a46140a3807d019d09ee13d8de91be20ec478542898a92096c88d85b4801349d4004428385062bc2143d1ff135d0a065a7939284ff35d478f837f1dc109f67e981b884f737a41d783ad1bad09ce13981cd03823032139cc0f038e36ba138d0411ec507ce0f98ddd1bd9099621c844322e908d62a485b504b616dca31858a838b35ac66441bb82060c220a7cf4f1c72071c63240db885635ea069c0f10cf901062d1932d0081033e2a885b50b6e1d2c434405393ea072c9a3404194763a6201dc51d250900566268d69039239da007c5b5130a16da002c75727d1000e35484dc800301bc00291f122ce15443aa8231043a00047dc8ff10d3a1a943549295001e000c00a85d70bb2010401d917526fe10ac96a855904be095c3408c42807708c403780050eaa47c410e80011f721a7435286a922ce3fc494a800f0aa2000c00a85d7125e4a7c26e821b0ab201dc21591450d024d7200ac621002316dc9cf85b4800700143aa806f23e208c410e80011f721a7435286a922ce3fc494a800f034a48240268153041608342ac82350006175c30c91db26f62e347e1801126fe042c605401180de3ee4352875523e208c410e869d0d52459c7f89295001e0b4c0d2818d03ae137451f807725b20bdc00886330e761a042338c7324e200548ca8ab1007608a47c382ea80772ac475f82f280230b4c0378ff1252a06340eb8011002b09c402e944f002a352c64980cf1a8d00560b68ea0802301bc7f89295232a2ac40c685e10b2e075c1398ab11d7e334c732903d109a0044303400f88224dcc8ba4003800a01bc000804d0ab23fc4106820b22ce4a547dc86a90d4a1ac410e823123e21d540eb8621262251ec8ba848d212a300c21c8411185e038c19b868905d20b4c9bf8555053208fc12f8257060e1cec18a926109521a047634001800a01bc8b385510c1e00042db85b50e96000c94a814700fa21a2001c06f000a459c8f882310c1e184c00085510b6e1c343a585b52656003c001803b002a10c46dd40158462183c3098003000201bc00291f122ce16d499585970aa216dc386874b001e08744658014807701bc00285b50aa216dc3a5821d0b2e1d0400a844108620f6c10d8d2f01f60d4c6988a7c802b31ac4dd8ab91806219c3768bfb002a083c2238a7d097a430200ac4b303ae086c62c842f0b460a645b9877b0ac63512007c75503ae24bc10a821b0bd24a548d89267084210c4217807701c2231c169828924de003c3718488801f32ac36182e9232a014c74b88c524f90006001800500de183c309823123e2459c3aa81d7009a0554935901d001e3e5c17c88670d3a1ac435284e109c6230c26e9373241e00c403c80e106b24b6412f823b047e13dc1748a950e763bfc0e286c324c208a467587b50f721eec3c58779037600d40008c9f22963682007c00500de013493581530006183c309823123e2083451f800f06ba37041ab8a8d046201340378153041a47c451f8dc11f8606a40aa821d0aa2005491591a90b92132c3a586530cf10056026806f02a608c410691f1147e37047e1926b097a29f2007c2310c2601bc00291f10c1e000c1068a3f24d6013480e8153043a459c2a887550bc21d0400784410b460054995922b0e9634bc1a98f9914f9005603781530416083451f926b1572003c4dd8be9009a165c0eb8c6b096600546978fd114fa12f401d82290f6a1ee43ca88370c0e172c2b18ca11b1d00ee5f480111d5635146cd8bc2802b083451f926b137631ac259806f02a6082c55c800f17d201342cb81d70e9616cc24e8fd114fa0aac34094370d32005411487b90f7620dc01d92c70b960a5c14985631aa900ee86e864124c1005648d8eab1a8a3a9c2b1884e801f49ac6b8844680070014037860f0c26087411891f122ce154421d843908561044169800f042e086c12d85b70b6a4a54497874b265608c4376806f0b2e075c00a830b0006) (ReplayFast.packedGroup 6 0x4c417885d920520bac117d26708160df2098c95512d6171c201813106be1ae411740d18bfa10bc21582cd0932154424e80d106960254212449d92aa25ac2e38131080635fa24cc92f0a2632ec4be895512de25ac2e3840327e10bae63e81fd05d5115e4be8bd312f10b9e1748c0307c60b9c93e81eb1fc90f960f481ca87c7011c5e9890a87c312649054095812a10ac4c0437d925e122c65d42f185e20a02172c45719060362166c42b14f9034649791b100ea3f0465d4095850202542f9892f069e1a948a640bf81824c7403b80be819b10241b48b2907460a94217807121d6494c34f80cc819f1ccc8014095812a0a02002c5fd000a033c0688528819f2d7c2a885b70b6a1d2c25e867f019e01ec8e940dda922077c0f28db481a300142fe806f06fa0b9406880dd23a64e3c79680a123a601ec03e867f023206c404b83e316be0b342c8918d080a4ee2166c3f3085610ec34685b911c10376037837d20422d7c3aa859115aa0024217843108560e8406e81410056009433d82cd11c1037605080dc859b44640c983430a4e28249c093b881bb01d49c780d901ba18f4197832b059908961fe822481a30284046875508120d2c1b48b9b01a2179c8e985e90e3a4e3c3a6863d0cb63f221becb5f028e051494a80750056009433d909d15aa16421a5d0550856426a19ad16912c50b9689f8f2d152a4e3c24e41a99432149c51441a58a1a523c0f28db68013523c0f281eb069500162fe8005217a002498d90bd0002418433c855105ca182426e867f0352069425e8fe7256a1722172c3f30ac109fe1508242801317f485e803d0a5100162ad931b001217f42ad80050aa209fc1bc85e905ca10bc19a83e5083a173c4c98fc90c7a249c498894106fa24ca13fd05526350016004855b085610e421d931b014217f42a8840b0812426c2f483e10b9e0de41a484bd04fe19743978639000909fe463867f25c60a9c4929475124e09fc4a0833f12450de62d985b50e960de47e0455b814217f400485510eaa156c19a85950c120b9426e85d300fa0f2c9d0938f0cfe0e7c1d1811f0c7a3f9c32e94108ba73f042db85b50cc2168e4638d3089bb028404685512042219c2f9872f09b916561f984090ac3238435c8343032615849054335885e10c42158bad07465204304842506da3f9c0d88349097a027404b867f0cba0cd22adc5fd05da17f400485a30ab60b94465935f06860f642ca88830b5f07ac6cd42e58aa241547d381ad24a617a4172455b8e66104c2ad88cb26be42848018893111a1f9c7d48227221227348b689f68ab717f400484310b46154482a81ad07ca10742f485af0b9e156c3668c868b9f1cec39786788b8f21144aa45a38e6615bc35c9003112a21241a1939b0325089e1138a068adf102c2adc6b90e66400c44a8893104221243f385c70ab615bc9cd858fa2da275a2b7d16d139d156e50c8b61145112a60f581ff08ad0f6643382f1925e155a172c03108ba12f4824818ba182226c2234009801214a2068d0550bce17a41784019a0061cac3908934801317f4004801901a218240c5902905ca220c2e9859085e302847d381ad073a494c018874d0cc21172172d1b124ce3cb454a418ba0425204433909b074e11044978517049207042c79353031602fc4a3833f0fb5062e796888b1386255c4ba895f07fa23a2068c009003217f41f984390876102420784a92052062c17680a124ce4dd42fe818d011a1d542dc80d1012e17349fb83a50e9a198c12491e305620bc44468fa907b23d84172834287b3156c1ec85a281a3508c050927501a207b409282430cbe5042254c5910aae46b46148c0103d607dc7098c1d11e213a450640d1874a46ec08581ed0102090c33a8ef6817f24bc05f80c103da009c06840198bfa1d54217843108560ba45d6839f074652043049375084a40a42e685e90616173c0c5809718061bb45fd804102160a648c08019196a12a493e8591083310148c640098ade00242c884190bb1115e22b8cce8bb340a451f88830ba707f40f58dc30b4b346c0e78c0e883315bc00485910bfa10c417684130bfa17a40c68755083210942e787332142232c35c90031376436444985a5140e512c4fb45cfa362499c4638a950dc24aaa20cd029083a10641e885b8883317f42f385e90b5e10648fd82ff215240241249353231a100c4f245afa36210649334595925e122c8c644199f4e2a548a29009092a264c22e40098bfa15bc21d842b00120bb652c82c19296031a004c5fd0bd216441f9859508220bb4399875d112620f43aa85af08320b0400490a9118e2a54370862a85db0fcc399875d112e1ecc4468fa9112620f40c680a3125e46c417681d5118e173c34694a313ed16562c883f3031a102c93382f1112a224c44b8821107a1ecc2ca85c70b9e07ac0e845cfa5b604c49ed45c7941a287480a89988b2b31e42d285952372290a2cac6050b3a28743f58a288833165420c89f7288e281a2dcc2f1112a224c424883d0b2a1af44ca89a7133248a44cd45958b2a26f22d7c55b18f21ccc3ae888d1f5216948de85a3018d16964ec92c313d5168e4f8852713d916564e48887137d16464be896512de48a44b5458f94b225b44b4922912c115be2fe856f10ce415428b935e89bb231c26e458792ca149c4b3456f887210ec215856e8afb)) (q (ReplayFast.packedGroup 6 0x6544d142b783ae290c4cd82b7081617647d2437788120da45948bad016610bc038809314f90bce86990f722c2410c2028721133a291423489de8397219c49781ca819b494c17940bf880a4e5a054c405128d00160668941019a02fc002800100de02348399097025629642fa83771496285c3909043112e1ecc4468fa9107e224c41e88951042075c8598a0507fa065ca2e887903aa07442a38545057a0afc05486f7160e08a43da89130ec50dde0508a590e421524000808d0eae107c89290eb081209f41b490f30e861ac422e92611322239c3ac844711260ee48d040cd819a0b9e4a187212006225442486b912664e6c49840cd819a00142fa8a4d142228843909003112a212493140cd800a02fc000808d03ae01bc84b812b06ee1c8480188970f66033417389ed07fa065c0ea81d1006603ac3909003111a3ea441f8893107a239450584d50e863e4c2f28b07057a0afc2a38545281208a2173c7212006224c41e889510921ae420f88c908124fe450a40cd8e42400c44b87b3111a3ea441f8893107a225442488231042000404690970256075c2ae84d305ce42cc06683fd032e517443c81d503a21bdc2a3854505720af415f80a9160e08a43da87b70f161d8c3e580c90b8223aa066c7212006225442486b9019906563909003112620f444a88490d7248ec5e992bb276a4ebc02382910a5e06521bbc377143109f620f8e0d0812069c13e437780020b9c1bb88951092498c5144377a41643dc20283fd13fe3cb44c642e789a61ae420f91251c1a43ac0c682b1284a0b9c379837685cf134c35c900322ca447c44a40bf817e00142fa8a4b017e25ec90f80bf800a02fc2fa82e59276247c157c6031265052639f936e817f00142fa80bf12e2001405f82af0bea29343909003111a3ea40a487212006224c41e889510c217d45979125119227048118a48855f17d4170414996aa27ea05fc0050bea05244be80bf12ca0b94157822e85cb134c45988b70e42400c4468fa9107e225442488231042165c2ae91650dfa151c2a282af12b20ff49ff8879129e0ad415e82bf128e005c3b28763069e21343c688070c1617047ec80c8855f1c848018893107a225443082e5055e46e44aa42e5885e10ac20e894f204625e4464896712aa171c29384031e95052605f819105761c848018895104221843018a0b216645940a486f70dfa06d41728557125e391c0f58e131c2a13a460e42e58e42165c35c855d082610bc218842b05ca0b9c93588cb05f20704523908300a6436462e852f053223743bd42e7811a44bc84b42e5a06216d406e874b090e0ff49b78a02832b05d44814149817e0aec0a482af0e42400c3018893107a06520a4c0a103221c848b286fd0dee400c301889510421524209842f086210ac20e814911920e745d6920d05ca44bc09e85b51ff20a9c2d141498e42400c44987ed05ce1d2c81889d702920efc1da42e78e42400c44a8893107a218417390232372279a1a9c8390b950b9e8dc89aa85cb407c8ee90b30b2e157483988c9175a00c41f1912f2536025c37682e7195e1bbc90d8bb905321dea15dc603145102fe15d897d0e42400c44a888d0faa20fc4be872112de25942a0932f22ca25640c682e5055e3e944aa8947015651044a79035017e171c21c8a8717150b960c686b9085e10c4215841d129e0b944aa85c708060d7c1de8e9885cb4d04298894705830cfc1a942bb83220b043909003111a225c41f8fa90f66180450782bb036a27e41fe869303d6384c87f8e1485771c848b285450a8e1bf437c86f72006224c41e87ed112a157415b82af2372276a15bc8f911ea212439086b9082610744df86d909ea468c15b82bb002e20e4373852d0b961d3a160c60114850abe839840908a624b2117c1911c9508964b084d712a503369cd89f0803302843ab839d1f5500161128941044a17f400290bd263500160508225019a2d7c09580050bfa250c4988937123e00644488147112a224c49e808d10c220b4328937d071e24e4233872f0b6a1cf449f848726dd08961128a59058217f20a3cb5f028e051494a8075004a036456a4225819a2d7c2fe8225217a000401e85510b6e16d4830873d090e034444a8861045e4dbc50180af146908be9b78a56844b00140668b5f0bfa08bc2a882af0b6e1d2c1128277a6be25e422b912504ee253a117c005019a2d7c09582eb045e0b92175c96512fa25bc4b5882f21a10b9e9ac81e903ca32da112c2e5023208948e942e595aa46b4004842b195a386c75881c7271908be08c91d3252a089603a8cbb012e4782068d20b044a400a066c22f01a20014066931a845f03444a080d11286249c38b801881a317f417680050bfa034485e8001007a08bc53e86b9068641841f9920b112a064c99d87d6845f1ae41a180a3232644b40c984cf0a4e13b4410889507c103462fe800501a203349af8343045e0bc40c6837d18fa0b9c08f81b1012e0b9425442e785ca07ac0fe85a51b350b961f9840f24163d8444b80ab0f6607ac0e9422f885e10ac16683a329020db488340d18bfa034409882f105d608bc63e82e50686232c20d80cf112a22344118fa9044e12642d786c3087210ec20886ed05a60b9a24cc74b2456064c24386d7099e149c0ff852085cb31f409882f1035e15bc0f581ff05c908be1178a3e85d7) (q (ReplayFast.packedGroup 6 0xd9a054ca4d145e02a45268a2f058602840468757224a0da420489c12582408c20d8a4906361d2c1b3904f133e0e7421886cf0aa6116c0488a9a815700142fd80a50bee02ac0678001026225ea067c009017e223441f80cf12f628dc513937922e22382067c009017e22347d4883f112a21244308893019e03bc0a380ef01a21ae49af81930dae4de49dd818d0e8605244d7817b0332103c500949f270d05ee35e898e82931d2c21082c90432085c06a84a70aa641242d941478e961ae4424896b13ee28741fe81970d26135436b841326da1794a518f93133214ec15886cf081e0d3c8a7888b0b6e16cc908808f16be129c24f931e81df02843a5808d06d210241ce8fdf06ce14ec0c6841f0bca13544b340cf8d72031406780d103261d0c9dd852b1405034651493bb140d033e35c8a39146a28743a1852a818b02341b4840904ee4b04706841f0346069c8a990eb019a154c5d4869f09b60f4c28440ab8bf6002405f888d107e224c3f38895109221842fb84e7032202ac30192d70d0e1a2c26c8a2714520314512858f0e96064c050808d03ae44941b48409073a3f147ef87ef258249142a98431085e0244145932916be10644cb40c5a47605249da86e701ea439a05fc8ef20061d6489189a50c6a06644f440ab8c062872054d16d13c1029600285f700de0b82020c08d12a90026390872b14710016002800908be24c44a189410e42400c0628932805701d406c400980560014004845f06862384068889510420e2c0c94009805617f485e802b0bfa00242f3834a80130014004802b0bfa0104995845f12fa0d2c0bd813104ee02341b4872f046d0106995812b16be16d4175402b801200142fa8585005602a4037855d08be02ac0528a4d149628443909003112a208402040a5800202fc39080a507fa2814067901720050296207859722d222544468859104220fc7d480cf032e1a4c0528a17136641c48668a12814b45a4446883f1f522254424882310422ae436284d3216611ac277945d10f2028c07780a50a8e151415c82bd1376486c2e58833106a1e2c3ca87630f96032430585c11225033e50289ed071627c205fca59140e286435c83fd0ebe2254410838b145102ae4c880bf0ebe225441080ab1496010450840ab817e26443af8895104202ac0cb8991017e1d7c44a8821015622347d480cf22f22652067c0bf13221d7c44a8821259e11ac4d28527132d02ae4c792cf13d902a605483fd12b102a622f80cf028d00ae00285850bea002401580a9000201bc1b4934121e610341d381a3034e083412e8289006102a605480ab080625520a3d161066902ae054845f0156033e44a882112ca25c4059846a8157482c11240a986d243cc206842f074500ae00285f50012117c01580a900020c52054c001015500ae00285850bea0024054802b08120a2c20f81a325822ca41e480cd08ee09b2054c0a908be02ae4bd8965128e25c435c920b0156405c27740b38b0e25ea04ac1fd1459014e2548882805710242988866802b292c3008a408013001400a80cf001217f417680090bfa014c068889510421ae43aa845f012a00ac2a885f3099a0d0c0c9852709d502562fe80530906075c383863f012a1094178405383ae4dd423e807900fa130c8d890a9059a3f040fc40098aba17d42c181d7036a117c0048a591496244c50b890f140a1c840c891650d8a0ff43ad86fd0a82151c2a28895112e436416a88210f6607ac15e82bf08d6074470b801702de12d41a9400983ae06d422f80090b2e014c178855707b202cc497843908760c745fb894905060acc6008abf05d21bb45618903096a172c0fb81eb0dca240447288dd10762c246948e070d921f1c12a4053885610bc21882f900a60704174829901ea2604059839f1196072c523862d0086240a004c00903ae00ac38a8b0d085648cc43383a3125e232c59f8b3880132b54497886708560022015c0a103ae145c14182b310ce0a0425a83f3085610e421d80b32416002460082e9157e1bb4561889702be07dc0f587b3005647ac0e98d291c0e2f1c16d837f051e0682067c1d70b0a2d7c2fe932b019e2b540a385b5090624bc8108009085610bc0e680dd216a10141fe82730b3a2622067d37523a601f423e4015800a0f3c00a85f50696065406780c682f728dc50b90d1112620b43f38567148216d47e0817b051645b44f440cf8bce17d499581d7019e16d48d4922b1fce0de47e0874b00fa01ec03a817b090a11f48d8802f059a454c14592a50ade1a7c1f4428b88122eb2067c45f046e033c449882d0516273c50c8a0f16262832145c0cf11261f9c416889510420e2c1458a2b148645b44ed428b8e6628741b2856725b508de050932b08120da4892839d0e9a0e9c1d188750aaa10bc898866e832b075c5af81472692474c2048369224a01d41d090cb10ea32ea00ac5fd0b0a160c00a8a1114961b1417988951042117c020c38b144100566c68603144e117c30186010d8a0ddc2c99003112a208423584ef0a5a14bc050855d0322400c44a88212166275c05580a3112620f43f691650a8a151c37e86f90dee1d5c0eb82b7002a1d2c8188a29132e47ac1df840b218a010200ac403014a028c80188930fce0654205850523ba2ae44dd828b0b9600544198839008e1d8c81e823705260e0a0cac0ab0892) (ReplayFast.packedGroup 6 0x2ec491f8793077505ce082817902e6007c1558bba82e7130c5dd4161896605820b6c6290c460dfc1284163855601aa0b0c6270c46158c23740ef81e6088a02fc0f301e22ecc5c4829d075501761488b89074e2eea02bc057166a059457e816b15a6045c0b88b9d02e62ed402f816114ce189c312862324b603bc8ed85970aba15fc5d88829175d015e02f805d0c4e188c02b820115fa058c0b38ad3173a3e7426b855d0f92204426c405780ae017c3138b1b08862e740ba816d02ce2ed45698afd225e496c0eb82050b2e16ac5578bb10a3e0b3226cc16908de2ed42bf8bae89af18a431193c110aa0dd41288b5c89a7348c0fd8c9c899f37c40fd8cfc899b13340f281e9182e46b465944cd9b8a30e40fd91ad19a112a6051946c894f129c0fa81f11965129e66281fb1b6d127e41e882b011a51bc38d9204892b24cc24a89430e421b5c35d922f2005127630289388933404464044958a4e24ca243c1251fe1033690c80cc890b40b41c744838c2a0012117c4d5045d11c641f8fa9273214fc9ea4017802e4ae2235c1e91a01119e93585ad2025117620f845c839b0ee40e6445d800243cc5d48e0c88b7081412a431d8ba215248f894730bea08d418e81771f81115e2b4844983fe2fb220cd26b10d5030e05a80c2882b10542df841912862504224872523e224ec8018893111a20f441f893326f20b940c68727083e24b44934449882a250449886b921a22254424939b126510662e8931a882b174449b441182fa0eaa15ec41d224a0d3c44591ad0579049630986170c1e0952009c01302490c56009831487f3004c8c8425580260952113c013044d001600980048397004c0e540cd802603321a5c01306950f8e00984de84fb004c13e4185802606121c8c01307210f8600985f087b3004ca1c43c7802652121a6c01306990ef6009908e8327004c0c943b780261a821dac01315f50eae0098580874f004c5bc439f8026238a1cec0130bc50e3e00984f68717004c42843858026426a1c1c0130ab10d9e009836686fb004c2724379802641e21bbc01320c10dae009905486cb004c829435f802616ea1adc013209d0d4e00985088687004c7de4335802612520dbc013036d0b06009888e8503004c33b40c38026406a040c0131fed01ae0098f9080d3004c7e8406780263f0a032c0131f4501460098884809b004c7cd404b80263df2018c0130061007e040801380260cd4452806700ca01a4035806f2625004e028804d0b6a0cd406188ad003e0144025860f0025030e118804b009a085496a88a5050211c4028800100ce0194034806b083e488c2a885bd0e2210bc21583a2809f10ac433401f866a019c034806500d6007c9894021a45e4b7200fc01f0c3e4b5200fc04f114a0194010801f00d6030c20f81b9007a47c429c40c3866a019c034806500d64c4a027c43300ce0084027813f0685013e025804d042a0b0419a88ab114a030c20783fd085e184c02740c3868610ac01088a500ca007c05c82c1009601346bd8525042a0cd445288ab114e0fe419a8051009a16d406188ae85830cd4452806700ca008400f804b009a01a410a88b1083a22a41a1813f2682102405c88a706b60b021a1c42b114a219c8498501253d0cd6028804d068616d419a43438c1e0134025861d269d0cd6476860511f5013e027804d0de10cbe0f28cd08653524c00042818ba20a0218ed013221e16342d98735121904960928c5703610c6e91e8216862b02342e680ae85f31b2c95640738de601ca179c4e90cad0bc60fb81f11be10bb614c86e883cf44bc0f3422595aa44bc1124283850616b488a42eb86da0e8a077c11701de056a174c70112510b7e1ca829a85ab0cac11d90d4859f1ed47f742cda3d24662164c38d015d0b0e0008924857f00044a042bd85fe47ec88c8ee881df16b42d380ee856f131c8fe4201823e080488042b3a3ce412209bc13726850abe36c949b20450a3e3708f1c851348d439b4283818a3fca140c04d213109de2e88a3884e71df43b1426d89aa1b1c3b7888d076d09560028620846f422c42141a786d6069a00ac01512f508be36b8772845b1d2449c4227858e501a112c225192607d4694422583d2077c64841f989fa13c405f41d3878e24ac11789fa839b04ac14541cb8c1e00120e0c925082a24aa0ddc7f7082a106c4ac41a58afa06920d3c25d0741029636b86d90149068e04b86fe81871adc06141a19f52089a0c8cfd5065e064204ac095110500163098004814302840dd419f81421e1a0ccc0a125e50656050911283270284957419181420ca20bdc0a10cd105260508570828f02844014129814204a20a1c0a1073904c605082de81df02840a140d181424982067c0a122b9031605091ea817f028435940af81421c72055c153027a0f2c116400988be11aa002c005001202ac2fb893a815702ac00480050bf64c6a055c009000a17ec15789370a7e1cac1e7889f1146247c4a18941083e1ae480188951126223443088490fce20fc9f589390e861df449993790a56063449f8e0d1f6251e4167947d124e248c0aa8731077e2e141af893d070a189c83b81110106067a054c83d0e562f4c1d593ae814b26b44db80af1369002600285fb001202942fb80bf112a224c3ec88610fce02ac5178a4b144202a44b880010b3227ec20480c5083e))))) (q (q (q (ReplayFast.packedGroup 6 0x11402b806300ba2e2414c8291052a2e745ba8bbb16ba36041ca92d880bb001c57e804500ae204401c8063051a016c5da805915a6060c1d58bb300ba2abc6d984c91775017602d8bb500b22b4c0c1803b166a202c3c28807102600e402e8bb102ba040454487e9163602f69868bb680bb189c312810480b300e4408803b166a017402d8bb50f961edc40387a31026001c57e804500ae18a43138625021e1d8c041885b0b2e016403180fb01962abc5c480851512040405e8b9d07c606dc5d984bb1762041628d8490817b001c57e829705260ebc5ae8b7506422eaa02cc03b166a20443d0880f0f8e001c57e805901e203ac0798b8915122ecc15583e302662e741ba8bb702da140405e8b5c81f7001c57e805d10b6165c022805700c6032c5c480fb175604d458d81bd264903ee07d800715fa0ebc1d98b9d16ea36045dd40cb94ce0a641488295173a2dd45dd8b5d214608ec5b791590d820e1c02580ae80bb001c57e804500ae07640f081e316362abc5d58135171203c40318291052a2dd45dd82d516b9016e261803b8072032c01d855d00b62ed42b18ad302fe474c94b81791635016e065880b0f0a20444038039000e2bf402280570c52189c30d8bb300b6038408280f901fe018c5c48aaf1512017414c8295223a02145ba8b9d16ba0b4c3b182df021e2b4a02dc61b1766061c0658807102600e40038afd02ba016c5d8415d9022001c57e804500ae12ec22c828d00c603a407a8aaf17124f445dd40cb800e2bf425984b1176a2ecc5dd8187020e0adc0c28b7500ab0ec45ce403b90221e844038039000e2bf402286290c4e0574569810f00aa47643b18375000205f458d803b1512021409c8aae8077057440887a1000e2bf456980550c4e00e440380450c52043c3b191d906ea00043e5883502fa2c6ca0a84e726c62abc313862301962ed430d8bb301d200ea0becad30386022c54491ad155d057640387a30072001c57e804500ae18a4313817f02ba043408c87631636022c0438aaf151203e48d681d7041205345d585a1075e0ecc2ce8bb1173a2dd45da829f08b105760ae8bb523be2eda0bcc375100e203c3e3800715fa011431486270c46044c3b1808b010e2abc5448fb7235a0b4c104825317562d741d78395173905ce04381130ec505763e588350197001c57e80570b3a172a003c0570c4e188c0038baf01962b4c08b925b0b2e05e45d891db176a12cc93280cb15a6045c0b9815c82f305740658ad324b6165c08b8007175e1894311934b102a1f2c46d81738aba4742065c15d04022c6c0038baf007218a4313811101960814557804301161d8c4038161176a18445db40cb82ba001c5d780570c4a45f42cb8173102a20d49a58bb10b562ed425980ca82e705741008b1b0222001c5d780390c52189c31187cb02c22ed42d58bb1009212ac3b2846d0116021c2738aaf11fe2a220aec1cb176d01863078bb6800f001c01fc617176d001e01f8b1b000e44bc56981731712015c59a81bd00c21eec3f94061800e01845d98627102e0a7488a85970b560eec5d8403f800e080459e829c800f05cc5c48061176603d402b81d7000e0804105820d166a2abc5d5831320ea3e82003cb1b00c22ecc0038bb5096a075c0b98b8900ae299c01f8bb1096e11440ae8207040a2eac55783130a3a3e843d7878f09ce20dc486932b0e6a15742e58bbb0b2e1294330819e82bb0184003825481df165c86d403f80c22ecc0038bb5096a075c0b98b8901ea189c28c859b059a116c5574007807e2c6c003815c807f075c0308bb302e62e24313811f11e64d9c10591db1756165c5578bb106260eec3c9803e800f00d40bc8b35098205f40eb8173171201845d980f500ae06f407780070116021c5578a891aee0a3481f84ad08c62ec2077c11102f22cd40de803503ae01845d980570c52189c07787b50ec601240918bb082f3075c0308bb302e62e2431486270c4a0804103820516362eac55785330626010c0458bb11f42476c3c6810d022e1d9401a8ad280c305e45da80610c362cd2030c179176a018459e912f16362b4c0ef82ab123d01860bc8bb500c2057697d8ad280c3075c1db8bb1009205cc5c480f102f22ed40be8057006a0aac11187b510261dfc26b855d00c2056c990815d005a2c6c8cd8087151101860be86270c4a165c24984971776018428f82d7155e2dd4150801a89af015c0eb82230f6e1e643da881302fa189c3128ff52366043458d815b0416165c557851f092d0ede0bc8bb50c8e2eda1bfc6270c4a12bc271417982f2130a120c4511ff643e47f6866504823cac05f42d78c52189413c830f06222eac1088aae82f312fc0b98b8902f2119408382d7220244bc1bf8b9d076e2eea1bfcad3004a18943118bbb054e0adc5ae8b7506fe008c185831101ae2aba16bc20116360a340bc8173171218a43128207040a2eac55780e70626218c3c787cf04f22dd4a458bba82e705cc16b8b3502f2135a16bc17305ae05f426bc2811775130e2df829c874f16fc16bc21f05390aae0e481bd15122c6c3d68bb6853b00145db417382e60a7412a415d8c52189c0ad815d021a075c3b182d6853b05cc59a8bb300ae18a4313817d09822eec15593d100d62abc0808043151200cc042829d26ce056c92d810d15a6219c00b855d0bbd0a7631385970b56) (ReplayFast.packedGroup 6 0x10ac06580bd011e03ac019816701ce0a04a4580ef01fa03a402f8aa7018203945878055003a2d9a02fc0eb006618a431182db049e1efc3e0803f0f6e03dc02f80f314d2090207bc3af178a007458f40f382ce1f043db805500be2f02074c3af171d039e065808f017a10ec07380ef01d21344536824081df0a5c14c8b5681d303ac019816700aa0ebc5e040e783060ebc5e2405f82ce017a072ca6101c309045b2408f876202f421e8167165a032c5958297011e10ec598408f811e060c5a38a5f006603b4072408f81962cac52f80330c52188c140948b1662038416d824f0f7e00fc04780e580aa09045a140bd8762131c54082a1017a29ec083817f003d02f605e83b11502032c53f8297006e03945428429075e2a3a072ca5b02ce03c402a82411525032e1cd9452811f2c2400e8b4680af2a4402b843b1721015e02b80cb1742039458080e71646023c07440e781ca2c040658ba1098e039c0c184831799039e14c80ed14d618a43118fcf23a60dd4046839b071a2d8c16d8251075e1f045df87df07be0ec41a38b7b061647f446390d50cc6009c97b80ae81cb032c5d0829902ee039c59193071f9e44bc5df83750736075c1058b6301ca2ad2073c0cb174203a43da87b70efe41b407340e9837e05c43f940e7837e032c5d0829901da131c31486250fba4ac45b182d307360a9c14d801f16f603f413c83111569032e26392f5073a061459180fd16822ad406091b5160103060ed81bf02ca00fc167406380c62f3a05ec619152d02860028ba6811f00fc3da406d95da077c5744063800e005c01a8063087a2d32031c0630b7e087c0028bd880c701742408bd7030605041a1802d26f5018601f81d9044101762bf858517a9016e0b886290c4608ac3db8b8d0f8202bc1288a6080b30dd4128404396be49ac2c4838d01a2496a01fc045006618a43138172806b2b6c538804300b22b9456d805b15a24cac56e8049006612fc29186fb0c52189c34786850df2188c43a8185158a2b040758435159a00d414a824f0f8e1efc40d8789007e1f7407e8a9d010a02c43b18ae109d6207c08a816500aa183456f405b80b62b3493c8ae480b7016c56f861b15820174562887515c901760b8805b15be0a6407684bf08fa00bc9f384f914ba18a431182db049e1f043e187b70fbe1e141a387dd06162b9455e863b0c7e017455d83b115920a84142865f017e0c9c56c805f83c608a202ec30b00ba2194564405d861e23cc56c405b853203b49958add009200cc3148623095e05d43ba87c115ca21d401a824f1589016627d8ae080ab01142cf837e807f0ab41cf806d03122aec56f84af00a900ee1888278806b0b4c16d85651589005e0038017006a00ec01f804395c215dc241403f820613fc2bf85851846113c060892f235600a401282d305fa0bdc94192f91e0218a43118bd5172e2da45368ee5156e2e9c01b824f0142010c07381750f823fec3ba84af17a100ee01a81030c52188c5358adb007600fc5e6857b0a02054422680c104962f2c49791ab005200945c882d305fa2d8c55a80a125f200dc127804301ce2e843e081750eea12bc5e78ffb1791015e21e8b40807f040c146801f098e2f3a01dc18302fe00145e6403580ae00ec5358adb006a040c3128623098a06540c19185007e0b647968a3080af157401d80570c1a2f3202bc55d00762b6c01acbcd0a02016200bc007002e157401d8035020618a4313862300b9005e003805b020618a4311805f179a13fc02b91b116922c940b5801680bf18345e580570009016e01a8103000e18a431386230b7e05bc02d805d979a140422687ad0182092c0a8892f17222c8c1698b6301062ad40888295008651a202dc1030c52188c27f91b100ae00145928b49002f04440de91b30f3a1f1400b815905a60bd417b8b9716d20a541274017806a18a43138083011e005c0218ab680af040c27f91b1097e113c497917f0052020c16982fd05ee11f423f9413030a185401a86290c4e2e9c5928ab716d243f408880430ed500ee2bc919a800f018401d8006807304241ec400780722ebc533862500be2ed42608007006a241c56981830afe051c01fc74b0bbd001e5d9803f166a03cc01c8baf000e2bf402b862700b62a2403180bd15a6043c0e482230f6a204c3d1929300ba4a2a05ec0bd0195018e0038afd007e079459a405b8196016c01c8baf01ee4a245db405b819600fc59a8bb3000e2bf455781e1017a2b4c087805b010a2a245db805f176a2ecc01c8baf000e2bf42bb850726562ec42d08062817b017c05e8bb4819700fc59a8bb3000e2bf458d811303b2032c557808b00b5032e58d80cb0106021c54480f7007203a45d740cb807e2cd40038afd03b2044c01c8baf008a015c31486270eca1edc0658a8901ee023c074d339176d032e0df8fee80c7189c312839880bf0e9c01f8b3480b703a401c8baf000e2bf402280570c52189c3b2805b0f4a146c0a6805d81de2ec202dc6290c4e42ba02ac6270c4a167c24940398c4e188c01c8061176a12cc0b0846d08de2b4c273855d176e01545d984e915120166946800480ab018401dc483176d00e601c84b1176612cc5da860d176d00e601d8b35000e2bf402d8bb500b22b4c0c1803901e203cc02f8b8917662dd41f180548073016456980391022016c5da800715fa)) (q (ReplayFast.packedGroup 6 0x6c1c98e39225e36e41d88e26803700346168e1901d635ec01a8033003600a4012809b013242ec09f81451c7201f40c1855d1cb600ac016912f1b72059402280df006e396448183250b2e128472b4037808a2c9c1928e5726aa128c2cb94590cba1dec05f84b321f2394a016c035001a35ec00d8025217638e4015809b004e30b470c8b27225e36e40b283230db6037c185832b065a077417d8e1d05b6034a015c293052e0a647138e1d16ee38c200dc035003600ac09f401b806a0474086800d185a3864075912f276617b4016800d006a46142bf912f1b7238640b280450036394c61680330ba2186472c850f096213a4179895d0bfe256a00dcd7b006a00348c2857f1ca6060c616828d0036396428784e912c625441e28058805b4ecc6dc8e1902ca396c2ce934d07a9003600680db08660036016843d006a00b401f926b07260e341cd808d16be157401c8a9900ae011c99a8037003a003402d817524b6165c0688ecd087601242578c410ef500769358b5f003a496a02dc1bf007e00d454c912f03ae00b4935839b008e00dc1c993350072015c1c6808d001a10ec0b88c4104521ee42118c851dfa03447e5405780ae016621c9334807f00b421c802d087a00fc99a83af0489015e14b8299008e2ddc36d403b8e161c4c2db402d806a35ec01d84cb005900ee2218d7a807300e422180350072132c02b802d829e00ec01681c7075e3d8a02ac0551e29015e21e803880ab07cc6ff83b11ea900e601c80351af601541c99335075a091201cc03524d600e46bd843906e64cd201cc03524d6000407c817f007204fc21e84450886009406b93e3229e1d0413d4055879a3a0a023ce6f037e312a01fcc19037e373201dcc19038e37e201cc0f902fe24b409f802506e2458c06b4035917a00d421e82472666071c60440359a7230b409580a3039e091c21e88bc805b306463d83af18c9008e00990e8803b16b40674017802e001c01a806300ae008c00e91b50ee22e9a00ec4c70c52189c3118047008a0074016803925ea0e740c28b0901fa29ec043803f02262a9401987670f7e1e3c89d8b2d01962cac14a82d0807300b431486250c462a1c599810702fe0adc0358b71051a0a9c5ac82db049e1efc3bf803f04f22c64185831104062ab2016c02d170e2ccc0bf8280805b06040c282811661007602384c7003a00b45428039150d00b610f84c701d600b497a8181073a0a0407e8b1519ee06fc01f8220805b087c5c382810306028200ec165008a18a431180f1007600dc14a805905b600b412787bf00b62c6400e8ba500aa2e8c2688ba680b7131c314862725ea0e4c0c0839d01fa2a840428763021a04fa02cc045098e18a43138a8725ea0e7453b80fd022629bc04587650f1a1e7c2138a8e8077131c01d8a8714fe0e743218a94807703c40b2803300b600ec1698059037e018202ccb19161e0e4c91b403b82ca03c4019805b098e016458c8b0f00760e4c1ce8643104a1f3407e802f20da2a848af84e70161016e97a801d14ca2d645d2839b0c86209411e80cb005e2dc48af829103f201547fd8ba28077131c314862516322c3c1ce80cb01fa2c4455082910075016601f878120b9011e2638af914ea4bd41c98181073a0614574828101fa2bb40df8af7153e076c0168aef019648dc57982d3015900b63148623052a0b6c8e487dc8047015c0168059004610f45764023898e189431181770502011c598810708ca0adc935912f054e2db41ba8207040a2d5c0118b8f062e2aaa023c05b049a03b40198299098e1894311805d008e0e6c1538643104a08fc11e8faf08ca278c01785890aea297c8af80af0cb607e2023c177022e2cac530810723a20adc021857f16a62d945b38175008d017614c877102ee045c26386290c4609443df877f00ba2e0c15084651691017614c86290c4a09e41d6831102ae017410382111549017659d82051565016e0bb84c70c4a188c53d810708ca0adc935912f054e2a041ba8207040a29fc5ef802280b318a4311805b14ea045c0bb8281150a0a6402f805d1502032c53f806d0f6e1f0402c406d82ee045c1408a8502e203c40ab81d70451016602c926a80bf18a431187cd0f8249ac1ba839b04a229fa02ec2990c52189413c83ad0622055c547821114dd016e0b8803301d6016c02e806d02ee0a0402f8b6d14c60a4c02380431725017e0b882990ee203ac0198b8314da011c0218bd0808f011c247837e80bb016c065805d00be01b602d85bf043e0014582405f8c52188c0bb828100be01b43b88b9705b6093c3e1878520ba2c92036c1770b7e18a431191d31f9e16142ba837504a21f043ef8b9701d60b6c1a3830b24b6505c1a4922680bf05dca4580fd01962a9c02f8b0f23a616145b4405f94c203ac01986b50f72108c070405d852e03bc57781770501016e02d828d052e0a4c06080cb01de2bbc2088b6680b7017402d8fbb16be2c0a02dc05b16be2ba202dc17100b62c0c0bb8faf05020e6c5ca8b6705b602ea02dc4f902e2087c0c1860d050217bc02d8af700da16a48cf84e705b621d4577405b837e03ac08b8faf06ea02341cd838d00b6169c22a402d80ae0ec405e808f00be00b2060c29705322d4c5b6839b05de48da016c03301d62e0c0b384d1258a13ec2c28b7d005a21d42928b5317020a5c02a405f80ae) (ReplayFast.packedGroup 6 0x31a2088c08d0505043e053934e821b3674436806a815f02bc93690dd0ca1041e8dc894281eb250c3a1894101ea049420789430d7e1ca498d849f116903d64a1840f06ea0b4c35f87291146227c1e7912506d2249403887430db20e84902824910e2224c3918b7f0c6e1ba43bb817505da12d407a87ff080d04160b1948b03d904062fa85fb00de08c407440fb83f60cba07bc2cb21e903ce0da845302320a2a078c369090903be1b8803081b3155c0eb91ad034a44bc43380d9208e00940af800b05c903662ab81d7034a2c3422390c5004a036464180fd011a0a0c12a40ed898e062a074c5fd0ba20012073c49d1265004e9b8809700260464018802b014e42ac85b862123ce1d340a4404980920dea033c5dd0bb6019a004c5d104aa0014291800921ad021639a808481cb0ebc6fc40cba2ea10ac84a406581960192042c50322ae021206fc00b07c200f2031d29b02320244387889d10a6157c03a8063023501064be89710082259439086b90eb22254424926312cd01064be87210d721d64449883d112a216419d804112d64d7c06f891e8083152c2fc947712ee47cc020946e81bf1c8435c8759112620f43f3882d112a21848b68955011a0da4892894f204625e4397896f26fa073497840c1888a000a02cc4ff226d002e00591bf00220c7400588e0802315440088059082a16b4000838b01bd0166008821d0462002c8f885510eaa0014060825512823fc490483830d3a1a9404f947b00020174106831506ee16c402c40118462154407280c100220952072c00b043a174447040e183fa3492005c00b0d3a037e0928fb88017121c8f880e1282a037c2a881250c3a187ca26825b0b6a08d499583d31f3a002c6478f8d09d23e0a005c00b1419038624380df23e2165c0929209005603842df8fbb0c32105409285e101ca1eac0d440e598ee380c7698dab125e49dca32880081c31544a2685b50672095206fc0e1024a037a070d1f1016a04947f8820d1f721a9410582010d3a0e0c904815523e21544000838b0e962e342d8825528f601660708b5f17da490c28f909504b201641328243217e30bc0e289b881c3023486f9283220a0984463941281bf47c47f88201167a43c47e040db846e51ca010c6b90041034e26484c704a90346814912f023e3f041fb806a819f023416440cb997e387c18b8cc0818f0f2c1e4801e818300147dc40bf8552462a05ec5d11f7502ee1a180b585ce2502058c7e722da247a056c001124d02ae25381fd03fe07dc65340a183fe07f465c409b83f63412032ccbf1c5901267788eeb07023d3a001c2c50092006407f82c5261e019412b8019282a024407f82c50462000c80f801309c1000e00180ab1f8d019600c80ff058a4c3ca0a80910866494c87990fb0fa21c2438d837100ca4024018847509b64d1432e9212809310cc1f6401985fe0124056809b175a0b1400c871107d2107c912870f2232028409285ea81430284092912f0cf23812050c74b05c10206092934e80930b1400c871107d20bfc182841f0092049438883ef2782157c923937105d215b412a4049858a006438883e9083e43a420983ef0e1e446491282ff024a10cc2f580a100d64b043a5891f04de4c6403b90cb269d00560638014803302c402482c52232489417f855f00323f3c03d835128324b0200cc55f23aa0fbc040826f0e1201ec00c40b1809244648fd922505fe1d5c879934104ba050c0559125083e44bc1348679011a04c40d98097024a10cc7b78cbb123d02b6892855481573e9c19a85e72411012617f922523f6026c5d683a9068202842198231230643ec022812526e21c6c30e80490b6e0b82050d2250cf20bfc04d8bad07520b4c2238505024a104c20f806b123e249c05083bf128502867518f0918ce3c947a88d8902d602ec16e81e51c7633ec57f8dee81370b1491282ff204e10bc1f440998366025c9a7408f80d2111a045c1190612321a043d0451275021614d80848097023494786cf011a43b402582c7044e04ec1c8404b8d9e43b4180830504c602d405b804b06f1021633991f50cd901f60cb847080db0f44a3e406b8ad245d2016c02d1241018e206838e80c3075c0dd405f8baa02aa02ec20b20f9016e306848280b3187c2464057804a04a2022c201008901560f98054809343ec7d292490025011e09793cc808b0fac1b89100807f133c26981cf17ca07ec60b4039a25e0bac880403785e238f40fe8db4806b07f40ff8cb0805b0ff4202898a803717ec23d90330d96493c1a1400d801a46b40068fb70036103c000401b805a003400d800121123edc49786cf25ce424c7978033869e1224759402da35a003200ec42b1695006e00691ad04120844a2a400d805a35ec00d8001001a386401a83931c720e6c70e8297071a30b4075808d006600742158e4e803b05c459383af1b722d7c92d80d1003a15742cb8e571cb6012436e402d8462006a015c5d10469006e00d8433001a00d400d802b1c4e00b47188291185a03b48978db9006600dc0148025013247442ae917b0666397c7fd8e570c3a0c9472d4037a686006a016c445003500ae6168a83225e36e407c817f0c3e39640b48e5f23fa522c25e8e531cae13a4225859f087e157409b401b801a00d48978db91af6006c1c98e3900560ebc727832b22a100ae00680351af6))) (q (q (ReplayFast.packedGroup 6 0x225c887883d0f6604ac0ea81d101d62c1c11487b50f2a182a00dc133002f259c004c017001225ec4d29493057d002600b897b134a2814016913d00364134004402d807a2502004c01b112a20841188015146e049402885d1211a271c1a782bf011a103c0258009142d006e710916100cd005e00b801b12f608c400a8a371482271c2e88005046a054c0aa8a590e4200b45029125057d00b62108015146e1524028836302b209b40c68a5504321d2ca2b85b301aa01a4159401b8bfe014200bc0170936014200bc05109aa005400b896902ae006c4b982391209005e00b8015146d005e2e8854904620954002802b02a6055404282bf14b21c842e886df0d8e0b4c02884d5011a443c86b8941005a04ac22f80170ec22812042c30b05a601442f0841f01760afc4968369081209f442e81a30d2a11cc039c2891175019e00a8a37142e006c5284051949646fc0288133028a01460058a4a809b0d4c23a804c802b01cc03381d700a20f3c00a40738016292c90f8067928225ec000806f026e0144a498409083e38341b483e906ce06341588a4b14aa26943639007144d01462ae88e0804f102c15e401b804e006c2fd850304be0ed48a1401b804e006c85685031ffe0a9c23d85fb158e16342ee8f0706860d52026c6cb05f2231c263830c804f3ffc013804d099217ec039404d8a06009c12f8fff054e11ec39a85fb076a162c0c180b706f9009e2818fff054e006c85683070bf6140c7ff82a708f619fc01382e903064522013c5fb0a063ffc153826b004e11ec04283551ebe14dc05c401b8bf6140c1308fff054e11ec365801b228616342a784c9009a40cc28a81030bba007a00dc50304c21cd409d813d009a006a024c14d1d4a07fc66740118022015402480b51256248c15a808701ea42b44a0940f12664a8449e40498092019c222801100aa10c4066921900a203a42a692530882105412a813f08a211dc7f385b30b6a4c541d08466827f15341fa80ba80a300a492b843124a617ec02684730a2a1a7c20a805107d102ee174858d028604fa033c04927dd01560088067024a0d3c492835906ae015407a892b038225042a486b91b3e249c1bc80b480ab00440338125069e1104218925322a6524c972902f24d60152024c43106be0122008c441002101262189219088a0122008c125002101267d993c503560c7c165821324d2056a008c01101ea0f849f7401188621114008804916be085c10d8461252a046418f8feb0371012620a844504aa0f6c05d82a319960124493414d83d6502a0a5c28b0849052621581a4826b46b408bc12522e9045685b80d881f3106c4bf40e5a686009488040d7846203e4880802501ad037e105814c80fb2eb4216912880bf01f402f80e5024a250c52c80df00c6269c2058329128625f408a8117001a041a08bc0d1269e46b43de8c3280fb01f4526894300be449400082bb12f901f64a1805f01ca049409b897d0016290c0a5807d06961074814814880fb250c09b897d0016290c0a5805f01ca049408a834b14b240a4031934f1bfe04d46f3405f928604940728a5900be25f450383fd24160684446405f9286281c1fe803d026e0004526808d2416065c1b18895111a01f44108fa91472057413b800907ae3e4c02f90d71432500415882b509fa11e427f8343134e0d34131830281cb04944a180e5140e0ff4219843d04623d8c20b897c81cb250c0928433088a110c21e800314b2269c08b8405206a3d8c7a7820101c9057603782770c4105661fd81ee82af25ec0ac812502ad056638f873512ca25dc24c904282af1744887912f005505464b780b312ce411419840b3923e02cc4b386b90dae48bc0a7cbf3241643dc8c4895507fa25dc4a3846912b1026e04d8dfe829b025c81541499bfe051e0f58dcc828b211c4bd4137801601ba099c06f01eb03d449c4107998e38640fa8cd88187250c35c808d01ea24e449587210186248ca0782b521622254449888d10c220f47d4931b200a15249e58397127e1cbc49980b512763d2411785fb127a1d1c00340f582660224061c0f5127a4c6c7cf80b48113250449589270112224c41e810680631b3c87680c3006104ce4a0892b1246503c4a187212162224c41e889510921f542cb822d056a1b1c451889f110e0f0c3a889370b8a170c1e081330ed20d1417186828267250c39090b1111a3ea44498597045a0ad4451889f06c63e4c2a1818d28e624ec2a0819b033a09ca05bc0b7003d04a69be915b25e101ce39a847b0ca60ed42c54063823a01cc094897d067a102c03189eb0806049400180191d5e4adc2354063823a04a4039833d00c504be081947b0a6a031a031d34108160b1400c812f0f060a2c12e811900c64a6c098c12506c904be1b4807082532724039897d140e063c15c850b0ffa226489040739392000408e9493007a50040058a07149a0ae41fe83dd032e01cc5b5411d934e045e06f8942822b106c4e440df81be25f44e4833f083604542028125084a10ac21984311d123294068864a822b037c4be89c908360cfc08a80df12fa272420d8405024a3d8a06fc0df067e272206fc11701be272208bc001081250042158115824a1c6206fc2d3080a049406f84311e61037e06f94011ec5037e06f800106d24b0434a8f31123a48d493480bf1b65044e79384a90ff2) (ReplayFast.packedGroup 6 0x124025821480930124814801c809f034c33f404b826e06ac0544049826e087407a40398f7a006a00ac1b50029009e00389c9140e295c061806307fa0c62012c1d7003b002400a8433004a005400e804103ee07c401386171bfd009e003843d0071009600a84450466007402081f703ea009c7d28025016602ac8978071193a0b2c877808717ca0cfc0e18922804b009c00a8233087a253200ec041004e007401280ab00770494006402580760b9200ec015004e0074003843d0089007600a801d225e01440468049004e111430e804122fa44040128121018a015c3a58039086e01ec1d2933d1f7e07b403280611c9a38b47118e351c92331461381750522147c25788d68093009c00a8049000e012c01cc4430071012e21e80148093035c16580708077005421e8027070a001c00580150466010428880ab0c2e4f4a00ec01d004f10cc00a401d8eae1d540e9801500822c840fe81ff15d603945514015808200543ab8715161a001c215842f003a0e8c07a912f082a00ea00ec041002a049400e8b0c802b00540028027020e010200ac0270082183c2ab8ad5002a04ac88a842b21261052013c041004e44bc03e4027a35a019c01380070096044420a804f0091012e0038005117a030c0044027a35a009c02d88bd00ce016c7f882e4804f019c03f825500aa16ac01380f7009501fe03391ad00920954027841480cf0104033807d824a4eca033c067222a0952033c067000e03dc03e807f083a215a03fc05b2766010203ed16b0091019e09280670c4246b445e80f506d201f402481910d3e488203ec125235a22f407a912510ad019e092808d00820a0c9d940558e120a0a028c40900f9012e21583ee804f201407b83f0803701fc0288cb303d2371200cc07b0036009c20f84310032012c8d68041024a4d3c814800b22ed012e013841f00f610c400c91ad0082006c00a836b0256049484982e4804f006c02a80270082021c092841b1f4a454c02a837100f6494c38d83650082009c025835d219601446ff80d105c9015603d925322a63e9402582c50002006c02a80cd06ba111c00c930f054a019c8d8407184024e74880406786e21c6c388870900f6012c16287570d9e064c18087d109b611d4057865d2599012e1b48071081a019c9a081ad034e012c387813080cf524c162840d1fd610c41b4934100e22eb494d80668117106c4d5407b881e01ea044c421011d01ee205800680bb1b540104049834a085c0204007809210cc024843d000d00de050809a800f27140248037000e010409c805d006b00d4267405d806e0804024c007011200dc04f807b138a0104024941f00ba46b408c809480f7001c01b804100f6122c8d6808080f701ec04f8007006e028c044407b8862027c0448117013e001c01b9403008249ac7e7918d00f641fc9fd808a816b046408b40a3a83e046409a409f800e022401b80a3013e0104058c42b024a425405681fd00ba349204fc037000e04640d8809f252a50640da40ad88924252051c007006e46b424580a308560104266807f80a207ac0ff8ca8806f001c0208037016202b401b80070082271406e926b0162022403f91ad07c902c604480370162001c01b926b138a01040a480dc806f10f44e28007008200dc0fa81ff086638f201bc9c5016a330c00391ad011201042198037024a49ac12340b5938a0224003804103ee10cc01b8cfd24d64b9c6c540b399e607dc66040b1824a22f2056d1ad0856155a03fc089000e010406e948d24d646b44334007800203d40038231015a0fcc00489330dae105412a852326c9001e0588007000224ac05680f5002208c40058009266e1ae444680b7088e01fc0598923016a24ca059c92b01ea08c4005841500121ae405b933711261f9c12a8011125608c422383b90e72092417f8573016502de20984211b3e2492059c0f504621cb4008892b06c2111c1dc87390492003c0aa80b304320bfc7598f2e816b24ac15a822f127502ce495818d272a056417f8922801f085c18d87fb024e003a058c001117202b2054c00b01e90136020841f0842104c06193a5026e013408e82870e421ddc446883f1f52409429e404d886210ac0928f308083002405980410012054400480410bf6247c8568977029e225442c804d08be41c44be404d8ba2435c174858d011a1062020c009008225f44b58955080202c44494041809a17840208008809b25ac4b8853f12fa00242008893015225e4446883f107a20b4046935f06d21024094896f06b606349bc8966803f042400f402d8586107c49290f306d20234800840921d624b492980cd24321a7c35386b1013a1a5405a9065046200b422e804d0127024c2fe92d322ea3eeca16402d883e249405a82310812494c49690eb013a033404683690d4e486434a906521e617440808255251e222401640b580de2492043c087129e002c4e086031371021e4a789bf0c0a26e2042c36f01dd019e2048018804f1d5c013405183fa03ea025c40d01e100ce800827c8037102c0604017881e00ca00ac1d704490026004921f00a1002600480151436005c4a0800100de174400d875706d2040491c841f04623834a49840904aa21b4016c0ed1edd006e00d800913dd006e00b801b0b2e002402888e10ba208c40028a5922661c844a08001032e0ff48b4808d1126)) (q (ReplayFast.packedGroup 6 0x1934463810501da009c1f98020803302341ca83c907124a6200bc003001e2d7c85680bd0402095429b86d30d4e1a8c34b8523024a49ac04690d7097e117c897820d041605dc0c690eb018e00647f392390dc601a4044801703da0fcc13a805f27be15ac4d086e710e221bc42f87f50cb245e450140198006003c897820d24d61a9c8758125017a02345af90d70402095427f90ad0a6e15241bc86d30d46148c2d88043051e06643d3924b067a4f7c9d281130dd6500400ac86f0eda50ea007c00f000e000c05e8255024a0052007c007000602f412a85b50972002c08c8125000200640158141003650a402b800e8037075c20f87fb0061006600081d7000e049412a85b5231e51ec527821b085610bc02690b507420f9c7b74015821e0102001c003000f10cc1188041000e006a001c0290026005401a8023024a0064001811b019500d600e8029824a00a48498035117900a601c812500de00a4105820f0002004c01187fb006e349484a8265075e1a2201bc0971f6e01ec1de812f018e175c12a4029802600040118037007200a4048811b0ff64a8c279807b007900a601b8001024a00a48494037824a45d40228013024a22f495187fb031a2fb48ba800103ae10ec065842b087230bc071831309e61a24041809d053203243c887e5068e00dc0f6868d04fe310a01bd401135e1c841b181588047049403b80370a46187c30c80fd0212040c45e917500260fcc011800100de0234887803f0ff64a8c065842b09e602743cd9401014a008201fc125006e187c07e81030026008c0229174804701040118014806f08cc01b8125117a45d4009843b019610e4085868901be04b201bc12501fe00dc8498035003900de03c807700ea35dc07f8091006e000400980390ff64a8c279842b007b10bc1de4039824a011420f800304e100de03c807700ea35dc07f80411f820202018c04d086201ec0184035800200a603d81d7009a4da2012d4250dcd008e22b91748037007400981b4800f049401281d7000e008c00d912f167a095400c8003021a0042011c02503ae42dc0128007024a075c89291ad0006012c84a8010800f049401281d726e2001c04b8203010a10f48744007802208cc01282010026075c001843d08860064023803f01e64f02001c037000e00a400e8203002211140208013082610f422180030045001e0148041002600dc209801d000e09549bb801b023e00d401e4007882600a400e8041002600dc09280490072006c95b8007088e10240284007805201042098037003a00e4003843924a64bac0f581fd010e36f41878f04809300a459e801c807b00f40d94029805201162048054805300dc0168231000e004c2099253019a48640148011000201bc046892d21d643cc024869f000a01145d48b9b0126099c0278352808b0004046806f0ba2040482b85b4800b00a400880011ac202341188aff171a054c12a800510da45d40a083c700e5001e2098045000e0044000836700dd001e0208413008a001c01b844301b2014c863801a80a701042098114808b10e4003c007006b102401b8011000200740208013082610f40928035003645dc93580ac806b0044000801d256e0142003c013006e104c00c8007046608c443f801100820074011c0f300460fa48e0811f006a03e41ff808a804700642098371008a01b4011400788260064004812524a600dc2239269246a016c032871106d201841f6800700a600e2003c001000d01960048019006e48d493481250826494c1f583e900c21d2c990803900de001a01cc0390081018635392510cda0a049e886210246239c00d804080b7104c01b844724a64b92029d0c7234a3f02028c0110082037c028403d8122025c01e405181c2012e02d8fce806f049401b807b0026014c02b801d009600440208051012e037c0d9811901c1014601b807b0026014c02b801d00960044020841300a244bc0564053887a00de02b80410596104c874903506e2004c09281b30122025c01e8053006d016e03a90a880af449402ac0010021014e118807080a3449400080410826006a025d1250022000402084131f6e45dc00d403d83ae004400d912f00a50046004803d00aa001e01e80f5000e4494492949312460cfc36c8409083e004435c8231128608b422387210772471a01ec03d03ae1ae400380c30032250c0268231082a095489284090a4624941b382af127d012620f83f8807b0104003808d024a00f449592b30032449420489251286248c418833f127e0d9c1ad8433085e10c40a59307248a4daa01ec3cf007a0072003c927000e4cdc449883d112a212439686b9024a250c49986d70e86004c1728231279d001e003801900d900f605481b48047010401a9173002700f410e803d003a06bc0d68013024a008c9048084802710cc009403d8016004c00380f5007a0074a01861d00923e740098125088610f41d1871b06da0d92024c007011a17d406d40238026049421e82c107d1004e005800900a2012c00e8013009242dc04b8125003a48240114049a35a03d405a941e8027012c028801d235a010400980f5283e04640584013809601540258125003a0f7c02880a704aa46b402080490eaa004c03581fd028d004e00e80131f7501560738040809704dc0258495248224c2028c05100820494024934e80a3) (q (ReplayFast.packedGroup 4 0x10ac00581e70081002e000842b000e001410c4001800e04940028d7b00060074000806f011a002c10a8b5f0ba2435c02c8254801700ec002c003024a0464002806f2052010400380130131001600b8003017a003c10082550a462d7c2a4812524d6023486b912f041a082c0bb800b000a1d5c357870b0e2a4c8c3fd85b300364a0c00f8019264e0424900833718664e9400a401f8d5e04941f9843b066e2e6400ac6b900c60054012401b8e2a1abc12a8523024a023486b845f0a9214dc1bc90ad003210ec03d8337284a2e64031856b13420cfc4e14019817e1e9a002c017000602f4007820104aa0494935808d16be435c897800b0232001494784fd006605ea002c003017a003c1008255024a49ac0468b5f21ae12fc2a4912f041a002c08c80190036243494185b3005e1fec022805729260014016401b8006003c897926b16be080410680bd04aa049404690d7097e0064a3d80170a46082c0058119031a18cc23b8033037205ec04e90f91ede000c935837507e610ec19b802700ba280ca1d888d1f5245e45a240198a921d2c1c48737019e111a00bc003017a003c1008255024a49ac0468b5f21ae12fc897820d041605dc00586970d461a9c369801721d61fec9418019003e193400d8ffb1fce48e200fc39b04ce007c223401b8a46) (ReplayFast.packedGroup 0 0x2200240928005001a001c00080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32965 : (runProg 6 (evenMask 217) (s32965,get4 s32965 0) p32965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h52 h62 h63 h64 h78 h91 h96 h103 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s32965 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z732,(R (R Z5576 u63 63) u127 127),Z732,Z732⟩,⟨(R u62 Z1518 62),Z6739,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u47 Z2414 47),Z7267,(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨(R u68 Z174 68),Z3858,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z956,Z5977,Z956,Z956⟩,⟨Z1762,Z6863,Z1762,Z1762⟩,⟨(R (R Z2718 u120 120) u124 124),Z7418,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4647 u63 63) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1124,Z6201,Z1124,Z1124⟩,⟨Z1965,(R Z6997 u46 46),Z1965,Z1965⟩,⟨(R u121 Z2930 121),Z7578,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),Z5074,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1305,Z6429,Z1305,Z1305⟩,⟨Z2178,Z7119,Z2178,Z2178⟩,⟨Z3372,(R Z7810 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z779 u32 32),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1587 96),Z6767,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7321,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨Z225,(R (R (R Z4046 u63 63) u78 78) u127 127),Z225,Z225⟩,⟨(R u68 Z1006 68),Z6037,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1813 u103 103),Z6894,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7440 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4764 u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1160,Z6260,Z1160,Z1160⟩,⟨Z2000,Z7043,Z2000,Z2000⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7637,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z624,(R (R Z5182 u63 63) u127 127),Z624,Z624⟩,⟨Z1336,Z6501,Z1336,Z1336⟩,⟨(R u47 Z2207 47),Z7145,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z849 65),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6789 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2601,Z7357,Z2601,Z2601⟩⟩,⟨⟨(R Z280 u78 78),Z4166,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1053 117),Z6109,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),Z6920,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z7462,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R (R Z4900 u63 63) u78 78) u120 120) u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1189,Z6317,Z1189,Z1189⟩,⟨(R u57 Z2095 57),Z7070,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z7673,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z655,(R (R Z5291 u63 63) u127 127),Z655,Z655⟩,⟨(R u27 Z1403 27),Z6573,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2245,Z7191,Z2245,Z2245⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z899,Z5898,Z899,Z899⟩,⟨Z1720,Z6829,Z1720,Z1720⟩,⟨Z2647,Z7398,Z2647,Z2647⟩⟩,⟨⟨Z334,(R (R Z4509 u63 63) u127 127),Z334,Z334⟩,⟨Z1098,(R Z6153 u46 46),Z1098,Z1098⟩,⟨(R u117 Z1914 117),(R Z6957 u52 52),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2845 117),Z7503,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z546,(R Z4998 u120 120),Z546,Z546⟩,⟨(R u57 Z1242 57),Z6366,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R Z7091 u46 46),Z2140,Z2140⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7728 u46 46) u52 52),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z710,(R (R Z5396 u63 63) u127 127),Z710,Z710⟩,⟨Z1479,Z6719,Z1479,Z1479⟩,⟨Z2295,Z7228,Z2295,Z2295⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z739,(R (R Z5659 u103 103) u120 120),Z739,Z739⟩,⟨(R u96 Z1527 96),(R Z6744 u46 46),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R u47 Z2424 47) u48 48) u63 63),Z7294,(R (R (R u47 Z2424 47) u48 48) u63 63),(R (R (R u47 Z2424 47) u48 48) u63 63)⟩⟩,⟨⟨(R u1 Z182 1),Z3866,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z968 u91 91),Z5989,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1770,(R Z6870 u46 46),Z1770,Z1770⟩,⟨(R u53 Z2725 53),Z7424,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4706 u63 63) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1128,Z6233,Z1128,Z1128⟩,⟨Z1969,Z7010,Z1969,Z1969⟩,⟨(R u121 Z2934 121),(R Z7586 u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),Z5106,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1317,Z6453,Z1317,Z1317⟩,⟨Z2182,(R Z7126 u52 52),Z2182,Z2182⟩,⟨Z3378,(R (R Z7828 u46 46) u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R (R (R Z5751 u63 63) u103 103) u124 124) u127 127),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 Z1634 96),Z6773,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7330 u52 52),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z243,Z4056,Z243,Z243⟩,⟨(R u68 Z1013 68),Z6050,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,Z6902,Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z7446,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z436,(R (R Z4822 u78 78) u120 120),Z436,Z436⟩,⟨Z1169,(R Z6286 u52 52),Z1169,Z1169⟩,⟨Z2036,Z7053,Z2036,Z2036⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7644,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z640,(R Z5197 u103 103),Z640,Z640⟩,⟨Z1340,(R Z6526 u52 52),Z1340,Z1340⟩,⟨Z2223,(R Z7154 u46 46),Z2223,Z2223⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3750,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z864,(R (R Z5831 u63 63) u127 127),Z864,Z864⟩,⟨Z1659,Z6798,Z1659,Z1659⟩,⟨Z2606,Z7363,Z2606,Z2606⟩⟩,⟨⟨Z302,(R (R Z4250 u63 63) u127 127),Z302,Z302⟩,⟨(R u117 Z1062 117),Z6117,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),Z6933,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),Z7468,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,Z4923,Z493,Z493⟩,⟨(R Z1207 u32 32),(R Z6333 u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2112 121),Z7074,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7688,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z663,(R (R (R Z5311 u63 63) u124 124) u127 127),Z663,Z663⟩,⟨(R u96 Z1431 96),Z6601,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2258,Z7196,Z2258,Z2258⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3809,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z908,Z5918,Z908,Z908⟩,⟨Z1729,Z6839,Z1729,Z1729⟩,⟨Z2659,Z7402,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4550 u63 63) u103 103) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1107,Z6169,Z1107,Z1107⟩,⟨Z1937,Z6963,Z1937,Z1937⟩,⟨(R (R Z2881 u52 52) u64 64),Z7516,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5017 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1268 121),(R Z6385 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2159 u46 46),Z7097,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3323,Z7748,Z3323,Z3323⟩⟩,⟨⟨(R u47 Z714 47),(R (R (R Z5414 u63 63) u120 120) u127 127),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1495,Z6725,Z1495,Z1495⟩,⟨Z2330,Z7238,Z2330,Z2330⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z748,(R (R Z5686 u63 63) u127 127),Z748,Z748⟩,⟨(R (R Z1551 u78 78) u126 126),Z6751,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u112 Z2493 112),Z7298,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3875,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z976 4),Z5997,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1788,Z6885,Z1788,Z1788⟩,⟨(R u53 Z2732 53),Z7428,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1135,Z6241,Z1135,Z1135⟩,⟨Z1973,(R Z7018 u46 46),Z1973,Z1973⟩,⟨(R u121 Z2938 121),(R Z7593 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z603,(R Z5134 u120 120),Z603,Z603⟩,⟨Z1325,Z6461,Z1325,Z1325⟩,⟨Z2186,Z7132,Z2186,Z2186⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u112 (R u96 Z794 96) 112),Z5774,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6780,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7339 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z251,(R Z4108 u120 120),Z251,Z251⟩,⟨Z1023,Z6062,Z1023,Z1023⟩,⟨(R u4 Z1831 4),Z6907,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7451 u52 52),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z459,(R (R (R Z4848 u63 63) u78 78) u127 127),Z459,Z459⟩,⟨Z1176,Z6301,Z1176,Z1176⟩,⟨(R Z2052 u48 48),Z7058,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2955 57),(R Z7648 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z646 u78 78),Z5248,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u27 Z1349 27),Z6541,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2235,Z7175,Z2235,Z2235⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3757,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z888,(R (R (R Z5859 u63 63) u120 120) u127 127),Z888,Z888⟩,⟨(R u65 Z1689 65),Z6813,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z7372,Z2610,Z2610⟩⟩,⟨⟨Z310,(R (R Z4311 u63 63) u127 127),Z310,Z310⟩,⟨(R u117 Z1069 117),Z6125,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1877 53),Z6937,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2805 u120 120) u126 126),Z7474,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z523,Z4940,Z523,Z523⟩,⟨Z1211,(R Z6344 u52 52),Z1211,Z1211⟩,⟨(R u121 Z2121 121),(R Z7078 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7695 u52 52),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z5368 u103 103),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1450,(R Z6637 u46 46),Z1450,Z1450⟩,⟨(R u112 Z2269 112),Z7202,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3828,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z915,Z5957,Z915,Z915⟩,⟨Z1738,(R Z6844 u46 46),Z1738,Z1738⟩,⟨Z2663,(R Z7409 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4586 u63 63) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1114,Z6178,Z1114,Z1114⟩,⟨Z1951,Z6972,Z1951,Z1951⟩,⟨(R u57 Z2916 57),(R Z7527 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5035 u63 63) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1280 121),Z6405,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,Z7107,Z2166,Z2166⟩,⟨Z3339,Z7771,Z3339,Z3339⟩⟩,⟨⟨(R u47 Z718 47),(R (R (R Z5541 u63 63) u103 103) u127 127),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1499,Z6731,Z1499,Z1499⟩,⟨Z2346,Z7248,Z2346,Z2346⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z755 u111 111),(R (R (R Z5706 u63 63) u124 124) u127 127),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1567,(R Z6760 u46 46),Z1567,Z1567⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7303 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z987 4),(R Z6016 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1793,Z6890,Z1793,Z1793⟩,⟨(R u117 Z2738 117),Z7434,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4726 u63 63) u124 124) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1151,Z6249,Z1151,Z1151⟩,⟨(R u47 Z1982 47),(R (R Z7032 u46 46) u52 52),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2943 121),Z7618,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z615,(R (R Z5156 u63 63) u127 127),Z615,Z615⟩,⟨Z1330,(R Z6480 u46 46),Z1330,Z1330⟩,⟨Z2191,Z7139,Z2191,Z2191⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u1 Z819 1),(R (R (R Z5787 u63 63) u124 124) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6784,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2597,(R Z7349 u46 46),Z2597,Z2597⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4120 u63 63) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u53 Z1038 53),(R Z6094 u52 52),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),(R Z6913 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7456,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z466,(R (R (R Z4875 u63 63) u78 78) u127 127),Z466,Z466⟩,⟨Z1180,Z6312,Z1180,Z1180⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7064 u46 46),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2982 121),Z7661,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z5267 u63 63) u103 103) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1394,(R Z6556 u46 46),Z1394,Z1394⟩,⟨Z2239,(R Z7184 u46 46),Z2239,Z2239⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z892,(R (R (R (R Z5870 u63 63) u120 120) u124 124) u127 127),Z892,Z892⟩,⟨(R u65 Z1700 65),Z6820,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),(R Z7384 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4410 u124 124),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1087,Z6133,Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R Z6942 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2810 53),(R Z7481 u52 52),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z541,(R (R Z4978 u63 63) u127 127),Z541,Z541⟩,⟨(R u96 Z1222 96),Z6357,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2128 121),Z7085,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7707,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z706,(R (R Z5381 u63 63) u127 127),Z706,Z706⟩,⟨(R Z1471 u61 61),(R (R Z6693 u46 46) u52 52),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u112 Z2275 112),Z7219,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z940,Z5966,Z940,Z940⟩,⟨Z1749,Z6851,Z1749,Z1749⟩,⟨(R (R Z2713 u120 120) u124 124),Z7414,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4619 u63 63) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1120,Z6189,Z1120,Z1120⟩,⟨Z1959,(R Z6978 u46 46),Z1959,Z1959⟩,⟨(R u57 Z2926 57),Z7570,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5050 u63 63) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1296,Z6414,Z1296,Z1296⟩,⟨Z2174,Z7112,Z2174,Z2174⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩,⟨⟨Z722,(R (R Z5558 u63 63) u127 127),Z722,Z722⟩,⟨Z1508,Z6735,Z1508,Z1508⟩,⟨Z2379,(R Z7253 u46 46),Z2379,Z2379⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z733,(R (R Z5580 u63 63) u127 127),Z733,Z733⟩,⟨(R u62 Z1519 62),Z6740,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u47 Z2416 47),(R Z7279 u46 46),(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨Z175,Z3859,Z175,Z175⟩,⟨(R Z964 u91 91),Z5978,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1763,Z6864,Z1763,Z1763⟩,⟨(R u53 Z2721 53),(R Z7419 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4690 u63 63) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1125,Z6213,Z1125,Z1125⟩,⟨Z1966,(R Z6999 u52 52),Z1966,Z1966⟩,⟨(R u121 Z2931 121),Z7581,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5077 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1310,(R Z6433 u46 46),Z1310,Z1310⟩,⟨Z2179,Z7122,Z2179,Z2179⟩,⟨Z3373,(R (R Z7813 u46 46) u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z780 u48 48),(R (R (R Z5742 u63 63) u103 103) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1593,Z6768,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7323,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z228,(R (R (R Z4047 u63 63) u78 78) u127 127),Z228,Z228⟩,⟨(R u68 Z1008 68),Z6040,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1814 u103 103),Z6896,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2743 117),(R Z7442 u52 52),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4767 u63 63) u78 78) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1161,Z6261,Z1161,Z1161⟩,⟨Z2030,Z7044,Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R Z7639 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z637,(R (R Z5186 u63 63) u127 127),Z637,Z637⟩,⟨Z1337,Z6505,Z1337,Z1337⟩,⟨Z2213,Z7146,Z2213,Z2213⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z851 65),(R (R (R Z5815 u63 63) u124 124) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6791 u52 52),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2602,(R Z7358 u46 46),Z2602,Z2602⟩⟩,⟨⟨Z281,(R Z4178 u124 124),Z281,Z281⟩,⟨(R u117 Z1056 117),Z6110,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),Z6922,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z7463,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z490,(R (R (R (R Z4902 u63 63) u78 78) u124 124) u127 127),Z490,Z490⟩,⟨Z1192,Z6321,Z1192,Z1192⟩,⟨(R u57 Z2097 57),Z7071,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7674 u46 46),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z657,(R (R Z5302 u63 63) u127 127),Z657,Z657⟩,⟨(R u27 Z1404 27),Z6577,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2250,Z7192,Z2250,Z2250⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z901,Z5906,Z901,Z901⟩,⟨Z1723,Z6834,Z1723,Z1723⟩,⟨Z2648,Z7399,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4510 u63 63) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1100,(R Z6156 u46 46),Z1100,Z1100⟩,⟨(R u117 Z1917 117),Z6959,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z7506,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4999 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6369,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2151,(R Z7093 u52 52),Z2151,Z2151⟩,⟨Z3317,(R Z7737 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z711,Z5403,Z711,Z711⟩,⟨Z1481,Z6720,Z1481,Z1481⟩,⟨(R u47 Z2310 47),Z7232,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z742,(R (R (R Z5662 u63 63) u103 103) u127 127),Z742,Z742⟩,⟨(R u96 Z1528 96),(R Z6746 u52 52),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R (R u47 Z2426 47) u48 48) u63 63),Z7295,(R (R (R u47 Z2426 47) u48 48) u63 63),(R (R (R u47 Z2426 47) u48 48) u63 63)⟩⟩,⟨⟨(R u1 Z186 1),Z3868,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z969 u91 91),Z5990,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1771,(R Z6874 u46 46),Z1771,Z1771⟩,⟨(R u53 Z2728 53),Z7425,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z384,(R (R Z4707 u63 63) u127 127),Z384,Z384⟩,⟨Z1129,Z6234,Z1129,Z1129⟩,⟨Z1970,(R Z7014 u52 52),Z1970,Z1970⟩,⟨(R u121 Z2935 121),Z7588,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z595,(R Z5111 u120 120),Z595,Z595⟩,⟨Z1319,Z6454,Z1319,Z1319⟩,⟨Z2183,Z7128,Z2183,Z2183⟩,⟨Z3382,(R Z7835 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R Z5760 u63 63) u127 127),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6774,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7333,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z248,Z4068,Z248,Z248⟩,⟨(R u68 Z1015 68),Z6053,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),Z6904,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z7447,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z440,(R (R (R Z4825 u63 63) u78 78) u127 127),Z440,Z440⟩,⟨Z1172,Z6293,Z1172,Z1172⟩,⟨Z2040,Z7055,Z2040,Z2040⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7645,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z641,(R (R Z5207 u63 63) u127 127),Z641,Z641⟩,⟨(R u27 Z1343 27),Z6533,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2224,(R Z7159 u46 46),Z2224,Z2224⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3752,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z882,(R (R (R Z5834 u63 63) u120 120) u127 127),Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z6802 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z7364,Z2607,Z2607⟩⟩,⟨⟨Z303,(R (R Z4252 u63 63) u127 127),Z303,Z303⟩,⟨(R u117 Z1064 117),Z6118,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1865,Z6934,Z1865,Z1865⟩,⟨(R u117 Z2785 117),Z7469,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u27 Z512 27),Z4927,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1208 u32 32),(R Z6336 u46 46),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2115 121),Z7075,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3039 121),Z7691,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z664,(R Z5329 u103 103),Z664,Z664⟩,⟨(R u96 Z1432 96),Z6609,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2264 u48 48),Z7197,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z911,Z5922,Z911,Z911⟩,⟨Z1734,Z6840,Z1734,Z1734⟩,⟨Z2660,Z7405,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4551 u63 63) u103 103) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1108,Z6172,Z1108,Z1108⟩,⟨(R Z1945 u46 46),Z6964,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2883 u64 64),(R Z7518 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5020 u63 63) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1270 121),(R Z6394 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2161 u46 46),Z7098,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3325,Z7749,Z3325,Z3325⟩⟩,⟨⟨(R u47 Z715 47),(R (R (R Z5416 u63 63) u124 124) u127 127),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1496,Z6726,Z1496,Z1496⟩,⟨(R Z2342 u111 111),Z7242,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z752,(R (R Z5697 u63 63) u127 127),Z752,Z752⟩,⟨Z1553,Z6752,Z1553,Z1553⟩,⟨(R u128 (R u112 Z2494 112) 128),Z7299,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3876,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z978 4),Z6001,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,Z6886,Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z7429,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1137,Z6242,Z1137,Z1137⟩,⟨Z1974,(R Z7020 u52 52),Z1974,Z1974⟩,⟨(R u121 Z2940 121),Z7599,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z605,(R Z5135 u124 124),Z605,Z605⟩,⟨Z1326,Z6465,Z1326,Z1326⟩,⟨Z2187,(R Z7133 u46 46),Z2187,Z2187⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u112 (R u96 Z804 96) 112),(R (R Z5778 u63 63) u127 127),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6781,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2560,Z7343,Z2560,Z2560⟩⟩,⟨⟨Z254,(R (R Z4117 u63 63) u127 127),Z254,Z254⟩,⟨(R u53 Z1027 53),Z6065,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),Z6908,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),Z7453,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z461,(R (R (R (R Z4858 u63 63) u78 78) u103 103) u127 127),Z461,Z461⟩,⟨Z1177,Z6305,Z1177,Z1177⟩,⟨(R Z2056 u48 48),Z7059,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2956 57),(R Z7650 u52 52),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5257 u63 63) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u27 Z1358 27),Z6545,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2236 u111 111),Z7176,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3763,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z889,(R (R (R Z5861 u63 63) u124 124) u127 127),Z889,Z889⟩,⟨(R u65 Z1692 65),(R Z6814 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z7373 u46 46),Z2611,Z2611⟩⟩,⟨⟨Z315,(R (R Z4312 u63 63) u127 127),Z315,Z315⟩,⟨Z1076,Z6129,Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z6939,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,(R Z7475 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z526,(R Z4948 u120 120),Z526,Z526⟩,⟨(R u96 Z1213 96),Z6349,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2123 121),(R Z7080 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3075 u64 64),Z7699,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z5369 u103 103) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1461,(R Z6646 u52 52),Z1461,Z1461⟩,⟨Z2270,Z7215,Z2270,Z2270⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3829,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z916,Z5958,Z916,Z916⟩,⟨Z1743,(R Z6846 u52 52),Z1743,Z1743⟩,⟨Z2665,Z7411,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4587 u63 63) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1115,Z6181,Z1115,Z1115⟩,⟨Z1954,Z6973,Z1954,Z1954⟩,⟨(R u57 Z2917 57),(R Z7553 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5043 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1282 u91 91),Z6406,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2167,Z7108,Z2167,Z2167⟩,⟨Z3341,Z7782,Z3341,Z3341⟩⟩,⟨⟨Z719,Z5545,Z719,Z719⟩,⟨Z1500,Z6732,Z1500,Z1500⟩,⟨(R Z2347 u111 111),Z7250,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z756 u111 111),(R (R Z5713 u103 103) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u27 Z1570 27),(R Z6762 u52 52),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u112 Z2498 112),(R Z7305 u52 52),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z999 68),(R Z6022 u52 52),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1794,Z6891,Z1794,Z1794⟩,⟨(R u117 Z2739 117),Z7435,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4727 u63 63) u124 124) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1153,Z6253,Z1153,Z1153⟩,⟨Z1984,Z7038,Z1984,Z1984⟩,⟨(R u121 Z2944 121),(R (R Z7628 u46 46) u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,(R (R Z5164 u63 63) u127 127),Z618,Z618⟩,⟨Z1331,(R Z6486 u52 52),Z1331,Z1331⟩,⟨(R u47 Z2194 47),Z7140,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3730,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z840 65),(R (R Z5795 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6786,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2598,(R Z7351 u52 52),Z2598,Z2598⟩⟩,⟨⟨(R Z276 u78 78),Z4122,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u53 Z1039 53),Z6101,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1853 68),(R Z6915 u52 52),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),(R Z7457 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z476,(R (R (R Z4882 u63 63) u78 78) u127 127),Z476,Z476⟩,⟨Z1181,Z6313,Z1181,Z1181⟩,⟨Z2083,(R Z7066 u52 52),Z2083,Z2083⟩,⟨(R (R Z2998 u124 124) u126 126),Z7662,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z651,(R Z5273 u120 120),Z651,Z651⟩,⟨(R u27 Z1396 27),(R Z6561 u52 52),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2240 u111 111),(R Z7186 u52 52),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z894,Z5874,Z894,Z894⟩,⟨(R u65 Z1703 65),Z6823,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R Z7388 u46 46),Z2644,Z2644⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4418 u63 63) u127 127),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1088,Z6137,Z1088,Z1088⟩,⟨(R u117 Z1903 117),(R Z6944 u52 52),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),(R (R Z7484 u46 46) u52 52),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4993,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1231 u120 120),Z6358,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2131,Z7087,Z2131,Z2131⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7714 u46 46),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z707,(R (R Z5389 u63 63) u127 127),Z707,Z707⟩,⟨(R Z1472 u61 61),Z6713,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u112 Z2279 112),Z7221,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z944,Z5969,Z944,Z944⟩,⟨Z1755,(R Z6852 u46 46),Z1755,Z1755⟩,⟨(R (R Z2714 u120 120) u124 124),Z7415,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4620 u63 63) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1121,Z6190,Z1121,Z1121⟩,⟨Z1961,(R Z6990 u52 52),Z1961,Z1961⟩,⟨(R u57 Z2927 57),Z7572,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1299,Z6417,Z1299,Z1299⟩,⟨Z2175,(R Z7114 u46 46),Z2175,Z2175⟩,⟨Z3355,(R Z7799 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z5565 u63 63) u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u62 Z1509 62),Z6736,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u112 Z2385 112),(R Z7255 u52 52),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3625,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z736,(R (R (R Z5583 u63 63) u120 120) u127 127),Z736,Z736⟩,⟨(R u62 Z1520 62),Z6742,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u47 Z2419 47),(R (R Z7288 u46 46) u52 52),(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u1 Z176 1),Z3860,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z966,Z5981,Z966,Z966⟩,⟨Z1764,(R Z6865 u46 46),Z1764,Z1764⟩,⟨(R u53 Z2722 53),(R Z7421 u52 52),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4692 u63 63) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1126,(R Z6217 u46 46),Z1126,Z1126⟩,⟨Z1967,(R Z7005 u46 46),Z1967,Z1967⟩,⟨(R u121 Z2932 121),Z7582,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),Z5080,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1311,(R Z6442 u52 52),Z1311,Z1311⟩,⟨Z2180,Z7123,Z2180,Z2180⟩,⟨Z3375,(R Z7819 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R (R Z5746 u63 63) u103 103) u127 127),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6769,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7327,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z237,(R (R (R Z4048 u63 63) u78 78) u127 127),Z237,Z237⟩,⟨(R u68 Z1010 68),Z6041,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,(R Z6897 u46 46),Z1815,Z1815⟩,⟨(R u117 Z2744 117),Z7444,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4783 u63 63) u78 78) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1163,(R Z6277 u46 46),Z1163,Z1163⟩,⟨Z2031,(R Z7049 u46 46),Z2031,Z2031⟩,⟨(R u57 Z2949 57),(R Z7641 u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z638,(R (R (R Z5189 u63 63) u120 120) u127 127),Z638,Z638⟩,⟨Z1338,Z6513,Z1338,Z1338⟩,⟨Z2217,Z7147,Z2217,Z2217⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z854 65),(R Z5825 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6795,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2604,(R Z7360 u52 52),Z2604,Z2604⟩⟩,⟨⟨Z290,(R (R Z4186 u63 63) u127 127),Z290,Z290⟩,⟨(R u117 Z1058 117),Z6113,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),Z6923,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7464 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z491 u78 78),Z4905,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1198,Z6325,Z1198,Z1198⟩,⟨(R u57 Z2100 57),Z7072,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3013 57),(R Z7676 u52 52),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z658,(R (R Z5306 u63 63) u127 127),Z658,Z658⟩,⟨Z1409,Z6581,Z1409,Z1409⟩,⟨Z2252,Z7193,Z2252,Z2252⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z903,Z5910,Z903,Z903⟩,⟨Z1724,(R Z6835 u46 46),Z1724,Z1724⟩,⟨Z2649,Z7400,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4511 u63 63) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1101,(R Z6161 u52 52),Z1101,Z1101⟩,⟨(R Z1919 u103 103),Z6960,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2869,(R Z7508 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5001 u63 63) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z6373,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2152,Z7095,Z2152,Z2152⟩,⟨Z3319,Z7742,Z3319,Z3319⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z5407 u63 63) u127 127),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1485,Z6722,Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),Z7233,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z743,(R (R Z5671 u63 63) u127 127),Z743,Z743⟩,⟨Z1531,Z6748,Z1531,Z1531⟩,⟨(R u112 Z2491 112),Z7296,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u1 Z192 1),Z3873,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z970,Z5992,Z970,Z970⟩,⟨Z1782,(R Z6876 u52 52),Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z7426,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z387,(R (R Z4708 u63 63) u127 127),Z387,Z387⟩,⟨Z1131,Z6236,Z1131,Z1131⟩,⟨Z1971,Z7016,Z1971,Z1971⟩,⟨(R u121 Z2936 121),Z7591,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,(R Z5112 u124 124),Z599,Z599⟩,⟨Z1320,Z6456,Z1320,Z1320⟩,⟨Z2184,Z7129,Z2184,Z2184⟩,⟨Z3384,(R (R Z7838 u46 46) u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z790 96),(R Z5764 u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1638 96),(R Z6775 u46 46),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7334,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z249,(R Z4080 u103 103),Z249,Z249⟩,⟨(R u68 Z1016 68),Z6057,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),Z6905,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),Z7448,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z452,(R Z4840 u78 78),Z452,Z452⟩,⟨Z1174,Z6297,Z1174,Z1174⟩,⟨Z2042,Z7056,Z2042,Z2042⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7646,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z644,(R Z5224 u103 103),Z644,Z644⟩,⟨(R u27 Z1346 27),Z6534,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2225,(R (R Z7168 u46 46) u52 52),Z2225,Z2225⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3754,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z885,(R (R (R Z5836 u63 63) u124 124) u127 127),Z885,Z885⟩,⟨(R u1 Z1668 1),Z6808,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2608,Z7365,Z2608,Z2608⟩⟩,⟨⟨Z304,(R (R Z4309 u63 63) u127 127),Z304,Z304⟩,⟨(R u117 Z1065 117),Z6121,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z6935,Z1871,Z1871⟩,⟨(R u117 Z2786 117),(R Z7470 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z515,(R Z4934 u124 124),Z515,Z515⟩,⟨Z1209,(R Z6341 u52 52),Z1209,Z1209⟩,⟨(R u121 Z2117 121),Z7076,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7692,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z666,(R (R Z5339 u63 63) u127 127),Z666,Z666⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6613 u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2266,(R Z7198 u46 46),Z2266,Z2266⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3826,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z913,(R Z5938 u46 46),Z913,Z913⟩,⟨Z1735,Z6842,Z1735,Z1735⟩,⟨Z2661,Z7406,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4552 u63 63) u103 103) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1110,Z6173,Z1110,Z1110⟩,⟨(R Z1948 u46 46),Z6966,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7520 u52 52),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5025 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1271 121),Z6401,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2163,Z7101,Z2163,Z2163⟩,⟨Z3331,(R Z7750 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z716,(R (R Z5531 u63 63) u127 127),Z716,Z716⟩,⟨Z1497,(R Z6727 u46 46),Z1497,Z1497⟩,⟨(R Z2344 u111 111),(R Z7244 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z753 u111 111),(R (R Z5701 u63 63) u127 127),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u27 Z1564 27),Z6754,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u112 Z2495 112),Z7301,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3877,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z982 4),Z6005,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,Z6888,Z1790,Z1790⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7430 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z410,(R (R (R Z4720 u63 63) u120 120) u127 127),Z410,Z410⟩,⟨Z1138,Z6245,Z1138,Z1138⟩,⟨Z1975,(R Z7023 u46 46),Z1975,Z1975⟩,⟨(R u121 Z2941 121),(R Z7601 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z607,(R (R Z5137 u63 63) u127 127),Z607,Z607⟩,⟨Z1328,Z6473,Z1328,Z1328⟩,⟨Z2188,(R Z7135 u52 52),Z2188,Z2188⟩,Z3405⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z811,(R (R Z5782 u63 63) u127 127),Z811,Z811⟩,⟨(R u96 Z1643 96),Z6782,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2581 u52 52),Z7344,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z264,(R (R Z4118 u63 63) u127 127),Z264,Z264⟩,⟨(R u53 Z1032 53),Z6069,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),Z6910,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7454,Z2753,Z2753⟩⟩,⟨⟨Z462,(R (R Z4865 u78 78) u124 124),Z462,Z462⟩,⟨Z1178,Z6309,Z1178,Z1178⟩,⟨(R u112 Z2067 112),Z7062,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2980 121),Z7654,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z648 u78 78),(R Z5258 u103 103),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u27 Z1364 27),Z6549,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2237 u111 111),Z7178,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3776,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z890,(R (R (R Z5865 u63 63) u120 120) u127 127),Z890,Z890⟩,⟨(R u65 Z1694 65),Z6818,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7375 u52 52),Z2613,Z2613⟩⟩,⟨⟨Z321,Z4398,Z321,Z321⟩,⟨Z1077,Z6130,Z1077,Z1077⟩,⟨(R u53 Z1885 53),Z6940,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2807 53),(R Z7477 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z532,(R (R Z4951 u63 63) u127 127),Z532,Z532⟩,⟨(R u96 Z1216 96),Z6350,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2125 121),Z7082,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7701 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z5370 u103 103) u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1469 u61 61),(R Z6673 u46 46),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2272,Z7216,Z2272,Z2272⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z917,Z5961,Z917,Z917⟩,⟨Z1744,Z6848,Z1744,Z1744⟩,⟨Z2695,Z7412,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4617 u63 63) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1116,Z6182,Z1116,Z1116⟩,⟨Z1955,Z6975,Z1955,Z1955⟩,⟨(R u57 Z2918 57),(R (R Z7562 u46 46) u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5044 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1288,Z6409,Z1288,Z1288⟩,⟨Z2171,Z7109,Z2171,Z2171⟩,⟨Z3351,(R (R Z7792 u46 46) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u47 Z720 47),(R Z5548 u124 124),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1506,Z6733,Z1506,Z1506⟩,⟨(R u112 Z2375 112),Z7251,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z757 u111 111),(R (R (R Z5716 u63 63) u103 103) u127 127),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u96 Z1581 96),Z6764,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7316 u46 46),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3978 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1002 68),Z6029,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,Z6892,Z1799,Z1799⟩,⟨(R u117 Z2740 117),Z7438,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4728 u63 63) u124 124) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1155,Z6254,Z1155,Z1155⟩,⟨(R u47 Z1986 47),Z7041,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2945 121),Z7633,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z619,(R Z5169 u124 124),Z619,Z619⟩,⟨Z1334,Z6493,Z1334,Z1334⟩,⟨(R u47 Z2196 47),(R Z7141 u46 46),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3732,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z843 65),(R (R Z5806 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6787,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2599,Z7353,Z2599,Z2599⟩⟩,⟨⟨Z277,Z4134,Z277,Z277⟩,⟨(R u53 Z1041 53),Z6105,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1854 68),Z6917,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),(R Z7459 u52 52),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z482,(R (R (R Z4893 u63 63) u78 78) u127 127),Z482,Z482⟩,⟨Z1182,Z6314,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z7068,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2999,(R Z7665 u52 52),Z2999,Z2999⟩⟩,⟨⟨Z653,(R (R Z5276 u63 63) u127 127),Z653,Z653⟩,⟨(R u27 Z1397 27),(R Z6562 u52 52),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2241 u111 111),Z7189,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z895,Z5882,Z895,Z895⟩,⟨Z1706,(R Z6825 u46 46),Z1706,Z1706⟩,⟨Z2645,(R Z7390 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4419 u63 63) u127 127),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1090,Z6141,Z1090,Z1090⟩,⟨(R u117 Z1905 117),Z6946,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2819 53),Z7491,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z544 u91 91),Z4994,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1235,Z6361,Z1235,Z1235⟩,⟨Z2136,Z7088,Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7718,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z708,(R Z5393 u120 120),Z708,Z708⟩,⟨(R Z1473 u61 61),Z6716,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u112 Z2281 112),(R Z7223 u46 46),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z947,Z5970,Z947,Z947⟩,⟨Z1760,(R Z6854 u52 52),Z1760,Z1760⟩,⟨(R Z2716 u124 124),Z7416,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4645 u63 63) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1122,Z6193,Z1122,Z1122⟩,⟨Z1962,Z6992,Z1962,Z1962⟩,⟨(R u57 Z2928 57),(R Z7574 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5055 u63 63) u124 124) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1300,Z6421,Z1300,Z1300⟩,⟨Z2176,(R Z7116 u52 52),Z2176,Z2176⟩,⟨Z3357,(R Z7801 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u47 Z724 47),(R Z5573 u120 120),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u62 Z1510 62),Z6737,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2399 u78 78) u126 126),Z7259,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z737,(R (R (R Z5585 u63 63) u124 124) u127 127),Z737,Z737⟩,⟨(R Z1521 u32 32),Z6743,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R u47 Z2423 47) u48 48),Z7293,(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3861,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z967 u91 91),Z5985,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,Z6869,Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z7423,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4705 u63 63) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1127,(R Z6226 u52 52),Z1127,Z1127⟩,⟨Z1968,Z7009,Z1968,Z1968⟩,⟨(R u121 Z2933 121),(R Z7584 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5087 u63 63) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1316,Z6449,Z1316,Z1316⟩,⟨Z2181,(R Z7124 u46 46),Z2181,Z2181⟩,⟨Z3376,(R Z7821 u52 52),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z782 u32 32) u48 48),(R (R (R (R Z5749 u63 63) u103 103) u120 120) u127 127),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u96 Z1633 96),Z6770,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7328 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z242,Z4052,Z242,Z242⟩,⟨(R u68 Z1012 68),Z6045,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1817 u103 103),Z6901,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2745 117),Z7445,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4798 u63 63) u78 78) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1166,(R Z6280 u46 46),Z1166,Z1166⟩,⟨Z2033,(R Z7051 u52 52),Z2033,Z2033⟩,⟨(R u57 Z2950 57),Z7643,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z639,(R (R (R Z5191 u63 63) u124 124) u127 127),Z639,Z639⟩,⟨Z1339,(R Z6517 u46 46),Z1339,Z1339⟩,⟨Z2219,(R Z7150 u52 52),Z2219,Z2219⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z859,(R (R Z5827 u63 63) u127 127),Z859,Z859⟩,⟨(R u96 Z1653 96),Z6796,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2605,Z7362,Z2605,Z2605⟩⟩,⟨⟨Z301,Z4198,Z301,Z301⟩,⟨(R u117 Z1059 117),Z6114,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R Z6928 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7466 u52 52),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4920 u63 63) u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1203 u32 32),Z6329,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2102 57),Z7073,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7683 u46 46) u52 52),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z660,(R (R (R Z5309 u63 63) u120 120) u127 127),Z660,Z660⟩,⟨(R Z1420 u32 32),(R Z6594 u52 52),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2256,Z7194,Z2256,Z2256⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z905,Z5914,Z905,Z905⟩,⟨Z1726,(R Z6837 u52 52),Z1726,Z1726⟩,⟨Z2658,Z7401,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4512 u63 63) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1103,(R Z6162 u52 52),Z1103,Z1103⟩,⟨Z1924,Z6961,Z1924,Z1924⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7510 u52 52),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5011 u63 63) u103 103) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6381,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z2157 u46 46),Z7096,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3321,Z7743,Z3321,Z3321⟩⟩,⟨⟨Z713,(R (R Z5411 u63 63) u127 127),Z713,Z713⟩,⟨Z1487,Z6724,Z1487,Z1487⟩,⟨Z2328,(R Z7234 u46 46),Z2328,Z2328⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z745,(R (R Z5679 u63 63) u127 127),Z745,Z745⟩,⟨(R u96 Z1537 96),Z6749,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z7297,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3874,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z973 4),Z5993,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1787,(R (R Z6879 u46 46) u52 52),Z1787,Z1787⟩,⟨(R u53 Z2731 53),Z7427,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4717 u63 63) u120 120) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1134,Z6237,Z1134,Z1134⟩,⟨Z1972,Z7017,Z1972,Z1972⟩,⟨(R u121 Z2937 121),Z7592,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z602,(R (R Z5114 u63 63) u127 127),Z602,Z602⟩,⟨Z1322,Z6457,Z1322,Z1322⟩,⟨Z2185,Z7131,Z2185,Z2185⟩,⟨Z3385,(R (R Z7844 u46 46) u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z792 96),(R (R Z5767 u63 63) u127 127),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6777 u52 52),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7337,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z250,Z4088,Z250,Z250⟩,⟨Z1018,Z6061,Z1018,Z1018⟩,⟨(R u4 Z1827 4),Z6906,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),(R Z7449 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z453,(R Z4841 u78 78),Z453,Z453⟩,⟨Z1175,Z6298,Z1175,Z1175⟩,⟨Z2046,Z7057,Z2046,Z2046⟩,⟨(R u57 Z2954 57),Z7647,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z645,(R (R Z5234 u63 63) u127 127),Z645,Z645⟩,⟨(R u27 Z1347 27),Z6537,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2230,Z7173,Z2230,Z2230⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z887,(R (R Z5856 u63 63) u127 127),Z887,Z887⟩,⟨Z1680,Z6809,Z1680,Z1680⟩,⟨Z2609,(R Z7366 u46 46),Z2609,Z2609⟩⟩,⟨⟨Z306,(R (R Z4310 u63 63) u127 127),Z306,Z306⟩,⟨(R u117 Z1067 117),Z6124,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),Z6936,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),(R Z7472 u52 52),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z520,(R (R Z4936 u63 63) u127 127),Z520,Z520⟩,⟨(R u96 Z1210 96),(R Z6342 u52 52),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2119 121),Z7077,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7693 u46 46),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z669,(R (R Z5362 u63 63) u127 127),Z669,Z669⟩,⟨Z1447,(R Z6621 u52 52),Z1447,Z1447⟩,⟨(R Z2268 u48 48),(R Z7200 u52 52),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3827,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z914,Z5953,Z914,Z914⟩,⟨Z1736,Z6843,Z1736,Z1736⟩,⟨Z2662,(R Z7407 u46 46),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4585 u63 63) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1113,Z6177,Z1113,Z1113⟩,⟨(R Z1949 u46 46),(R Z6967 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7525,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5028 u63 63) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1279 121),Z6402,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,(R Z7103 u46 46),Z2164,Z2164⟩,⟨Z3337,(R (R Z7764 u46 46) u52 52),Z3337,Z3337⟩⟩,⟨⟨Z717,(R (R Z5538 u103 103) u120 120),Z717,Z717⟩,⟨Z1498,(R Z6729 u52 52),Z1498,Z1498⟩,⟨(R Z2345 u111 111),(R Z7246 u52 52),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z754 u111 111),(R (R (R Z5704 u63 63) u120 120) u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u27 Z1565 27),Z6755,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z7302,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3878,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z984 4),Z6009,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1791,Z6889,Z1791,Z1791⟩,⟨(R u117 Z2737 117),(R Z7432 u52 52),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4725 u63 63) u124 124) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1146,Z6248,Z1146,Z1146⟩,⟨Z1976,(R Z7025 u52 52),Z1976,Z1976⟩,⟨(R u121 Z2942 121),(R Z7616 u52 52),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z609,(R (R (R Z5147 u63 63) u103 103) u127 127),Z609,Z609⟩,⟨Z1329,(R Z6477 u46 46),Z1329,Z1329⟩,⟨Z2189,Z7137,Z2189,Z2189⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u1 Z814 1),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1644 96),Z6783,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2582 u52 52),Z7347,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z270,(R (R Z4119 u63 63) u127 127),Z270,Z270⟩,⟨(R u53 Z1036 53),(R Z6085 u46 46),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1848 68),Z6912,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z7455,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z464,(R (R (R Z4867 u63 63) u78 78) u127 127),Z464,Z464⟩,⟨Z1179,Z6310,Z1179,Z1179⟩,⟨(R u112 Z2071 112),Z7063,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2981 121),(R Z7656 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5265 u103 103) u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u27 Z1367 27),(R Z6553 u46 46),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2238 u111 111),Z7179,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z891,(R (R (R Z5867 u63 63) u124 124) u127 127),Z891,Z891⟩,⟨(R u65 Z1698 65),Z6819,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),(R Z7379 u46 46),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z328,(R Z4406 u120 120),Z328,Z328⟩,⟨Z1082,Z6132,Z1082,Z1082⟩,⟨(R u53 Z1887 53),Z6941,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2809 53),(R Z7479 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z540 u91 91),Z4973,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1219 96),Z6353,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2126 121),Z7084,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7706,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z705,(R (R (R Z5372 u63 63) u103 103) u127 127),Z705,Z705⟩,⟨(R Z1470 u61 61),(R Z6681 u52 52),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u112 Z2273 112),Z7217,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3832,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u27 Z935 27),Z5965,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1746,Z6850,Z1746,Z1746⟩,⟨Z2696,Z7413,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4618 u63 63) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1119,Z6185,Z1119,Z1119⟩,⟨Z1957,Z6976,Z1957,Z1957⟩,⟨(R u57 Z2921 57),Z7568,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5046 u63 63) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1290,Z6410,Z1290,Z1290⟩,⟨Z2173,Z7111,Z2173,Z2173⟩,⟨Z3352,Z7797,Z3352,Z3352⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z5550 u63 63) u127 127),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u62 Z1507 62),Z6734,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u112 Z2376 112),Z7252,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R (R (R Z5724 u63 63) u103 103) u127 127),Z758,Z758⟩,⟨(R u96 Z1582 96),Z6766,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7320,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4045 u63 63) u78 78) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1004 68),Z6033,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,Z6893,Z1805,Z1805⟩,⟨(R u117 Z2741 117),Z7439,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4750 u63 63) u78 78) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1158,Z6257,Z1158,Z1158⟩,⟨(R u47 Z1995 47),Z7042,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2946,Z7634,Z2946,Z2946⟩⟩,⟨⟨Z620,(R (R Z5171 u63 63) u127 127),Z620,Z620⟩,⟨Z1335,Z6494,Z1335,Z1335⟩,⟨Z2198,(R Z7143 u52 52),Z2198,Z2198⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z845 65),(R (R Z5810 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),Z6788,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2600,Z7356,Z2600,Z2600⟩⟩,⟨⟨(R Z279 u78 78),Z4142,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u53 Z1043 53),Z6106,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),Z6919,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7461,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4897 u63 63) u78 78) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1186,Z6316,Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z7069,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3001 57),(R Z7669 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z654,(R (R Z5284 u63 63) u127 127),Z654,Z654⟩,⟨(R u27 Z1398 27),Z6569,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2242,Z7190,Z2242,Z2242⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z897,Z5894,Z897,Z897⟩,⟨Z1712,(R Z6827 u52 52),Z1712,Z1712⟩,⟨Z2646,(R (R Z7393 u46 46) u52 52),Z2646,Z2646⟩⟩,⟨⟨(R Z333 u103 103),Z4475,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1095,Z6149,Z1095,Z1095⟩,⟨(R u117 Z1907 117),Z6952,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),Z7502,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z545 u91 91),Z4996,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6362,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2138,Z7089,Z2138,Z2138⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7719 u46 46),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u47 Z709 47),(R Z5394 u124 124),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1476,Z6718,Z1476,Z1476⟩,⟨(R Z2292 u124 124),(R Z7225 u52 52),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z950,Z5973,Z950,Z950⟩,⟨Z1761,(R Z6861 u52 52),Z1761,Z1761⟩,⟨(R (R Z2717 u120 120) u124 124),Z7417,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4646 u63 63) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1123,Z6194,Z1123,Z1123⟩,⟨Z1963,Z6994,Z1963,Z1963⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7576 u52 52),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5072 u63 63) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1302,Z6422,Z1302,Z1302⟩,⟨Z2177,Z7118,Z2177,Z2177⟩,⟨Z3359,(R Z7806 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u47 Z725 47),(R Z5574 u124 124),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1517,Z6738,Z1517,Z1517⟩,⟨(R u47 Z2412 47),(R Z7261 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32965 ok32965)
