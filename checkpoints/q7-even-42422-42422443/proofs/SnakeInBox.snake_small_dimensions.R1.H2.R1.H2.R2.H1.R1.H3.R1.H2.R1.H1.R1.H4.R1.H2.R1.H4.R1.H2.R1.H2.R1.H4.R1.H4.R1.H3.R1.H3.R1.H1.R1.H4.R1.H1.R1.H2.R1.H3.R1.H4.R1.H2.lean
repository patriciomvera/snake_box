import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s20713 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026933973664432206) (lf 155653) (lf 155653)) (node (lf 1400971) (lf 16845766704) (lf 1400971) (lf 1400971)) (node (lf 8855446076609906933904) (lf 127556637229126) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1126034062429536434)) (node (node (lf 1812062219) (lf 1144009971319816220) (lf 1812062219) (lf 1812062219)) (node (lf 12550824083) (lf 87970459942926) (lf 12550824083) (lf 12550824083)) (lf 139103322218715) (lf 3227927)) (node (node (lf 83572884127876) (lf 8412679163596036030510) (lf 83572884127876) (lf 83572884127876)) (node (lf 1630279) (lf 14765162516) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3391835)) (node (node (lf 122056529330318) (lf 9298122896727891165262) (lf 122056529330318) (lf 122056529330318)) (node (lf 114912724082829) (lf 14765293604) (lf 114912724082829) (lf 114912724082829)) (lf 8389501005) (lf 119852807454725))) (node (node (node (lf 1335435) (lf 1144031961552699397) (lf 1335435) (lf 1335435)) (node (lf 15906349197) (lf 7231790286609372577804) (lf 15906349197) (lf 15906349197)) (lf 186922882859028) (lf 1007675)) (node (node (lf 13758472331) (lf 1080976068271767580) (lf 13758472331) (lf 13758472331)) (node (lf 11946737814) (lf 108861181181966) (lf 11946737814) (lf 11946737814)) (lf 140202833862863) (lf 3309863)) (node (node (lf 2214797335) (lf 7600977394952135344186) (lf 2214797335) (lf 2214797335)) (node (lf 8486466157489704943750) (lf 108861718052886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129454227529) (lf 3359079)) (node (node (lf 11208532131) (lf 8412697199984778100822) (lf 11208532131) (lf 11208532131)) (node (lf 44535523106831) (lf 108863462883376) (lf 44535523106831) (lf 44535523106831)) (lf 8523735143) (lf 963865983540641799))) (node (node (node (lf 188423) (lf 1144037459110920197) (lf 188423) (lf 188423)) (node (lf 97318524477583) (lf 747674508118507532) (lf 97318524477583) (lf 97318524477583)) (lf 972895731106496662) (lf 2089087)) (node (node (lf 5435957263) (lf 1144031961552699420) (lf 5435957263) (lf 5435957263)) (node (lf 68723570860061) (lf 6493974571253223391252) (lf 68723570860061) (lf 68723570860061)) (lf 1585320401054597152) (lf 3309887)) (node (node (lf 50031738724379) (lf 8855401027962940342330) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399365) (lf 7231916398394055458848) (lf 14027399365) (lf 14027399365)) (lf 909421) (lf 3424627)) (node (node (lf 10847144907794660253702) (lf 8486511200076538052698) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8781650092566125297862) (lf 14899970104) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762097385646) (lf 963872583764852794))) (node (node (node (lf 1384583) (lf 1135039056419192944) (lf 1384583) (lf 1384583)) (node (lf 16174686383) (lf 122060555780108) (lf 16174686383) (lf 16174686383)) (lf 1008925627905540248) (lf 3178761)) (node (node (lf 14027202705) (lf 1144046255204073500) (lf 14027202705) (lf 14027202705)) (node (lf 13624713411) (lf 9932570644) (lf 13624713411) (lf 13624713411)) (lf 1876195) (lf 3490127)) (node (node (lf 10478020867438799962124) (lf 9298194943326812946490) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13893198019) (lf 14765260832) (lf 13893198019) (lf 13893198019)) (lf 1958115) (lf 3408255)) (node (node (lf 7046766629) (lf 9371981940512506298464) (lf 7046766629) (lf 7046766629)) (node (lf 114912858317001) (lf 1802302) (lf 114912858317001) (lf 114912858317001)) (lf 1085497268139327664) (lf 1144016568860000314)))) (node (node (node (node (lf 155659) (lf 1135020364117164037) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 1859804) (lf 12550758539) (lf 12550758539)) (node (lf 745555) (lf 14899871824) (lf 745555) (lf 745555)) (lf 8523800679)) (node (node (lf 11476770955) (lf 981886979388424220) (lf 11476770955) (lf 11476770955)) (node (lf 4094107685) (lf 990883187016384526) (lf 4094107685) (lf 4094107685)) (lf 123160135155916) (lf 3244315)) (node (node (lf 1237015) (lf 9371909855430677545006) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 720658407509721110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108203214782563297027211302) (lf 3539291)) (node (node (lf 53328528777233) (lf 9371927887421373104206) (lf 53328528777233) (lf 53328528777233)) (node (lf 130306960662733) (lf 96768163708966) (lf 130306960662733) (lf 130306960662733)) (lf 1974509) (lf 126450682527749))) (node (node (node (lf 1597603) (lf 1026940568519524357) (lf 1597603) (lf 1597603)) (node (lf 1062952877965000844) (lf 990874390789013516) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 12618104419557713788998) (lf 2056379)) (node (node (lf 9961448974183116652550) (lf 1008919572671741980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638576115739) (lf 118756785979406) (lf 34638576115739) (lf 34638576115739)) (lf 14967070935) (lf 3424565)) (node (node (lf 3825410069) (lf 8855355991966666555450) (lf 3825410069) (lf 3825410069)) (node (lf 5973286983) (lf 127553416003606) (lf 5973286983) (lf 5973286983)) (lf 132506789404873) (lf 3309929)) (node (node (lf 8338730055520019054755) (lf 9371927891819419615318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912858300615) (lf 14765391920) (lf 114912858300615) (lf 114912858300615)) (lf 8523735087) (lf 1008901982968873006))) (node (node (node (lf 1237127) (lf 1080989263820882020) (lf 1237127) (lf 1237127)) (node (lf 792729753094504590) (lf 990888684440387596) (lf 792729753094504590) (lf 792729753094504590)) (lf 6510288983) (lf 1720444884832075838)) (node (node (lf 3288604689) (lf 1135026961187029020) (lf 3288604689) (lf 3288604689)) (node (lf 16980091067) (lf 87970862596116) (lf 16980091067) (lf 16980091067)) (lf 123710025179345) (lf 3162439)) (node (node (lf 14698373275) (lf 8486484160886587736122) (lf 14698373275) (lf 14698373275)) (node (lf 15638077641) (lf 96767761055776) (lf 15638077641) (lf 15638077641)) (lf 892971) (lf 3449251)) (node (node (lf 11745419427) (lf 9298185953719744233562) (lf 11745419427) (lf 11745419427)) (node (lf 8781650092566125265038) (lf 107764756545596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129454063665) (lf 1008908577555300357))) (node (node (node (lf 1384581) (lf 1144046255204073479) (lf 1384581) (lf 1384581)) (node (lf 16174686383) (lf 6051198666989325418510) (lf 16174686383) (lf 16174686383)) (lf 1558312547386998810) (lf 3293449)) (node (node (lf 1812127763) (lf 8264979110216524578862) (lf 1812127763) (lf 1812127763)) (node (lf 8338874188302428700867) (lf 999902481301864468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1876069) (lf 3375445)) (node (node (lf 14966595739) (lf 9372080998813587701818) (lf 14966595739) (lf 14966595739)) (node (lf 14698504331) (lf 792723698129174564) (lf 14698504331) (lf 14698504331)) (lf 1859787) (lf 3539327)) (node (node (lf 11342766245) (lf 9298194966416557129828) (lf 11342766245) (lf 11342766245)) (node (lf 132505178595529) (lf 108864805060676) (lf 132505178595529) (lf 132505178595529)) (lf 811091) (lf 981896877879017548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026938369496236037) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12684976269) (lf 6124958620587021942796) (lf 12684976269) (lf 12684976269)) (node (lf 14430134419) (lf 127558248792168) (lf 14430134419) (lf 14430134419)) (lf 16376463576)) (node (node (lf 11476885643) (lf 1080966172666970140) (lf 11476885643) (lf 11476885643)) (node (lf 1387141674337452052) (lf 96766553096206) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 138553499295948) (lf 3178785)) (node (node (lf 118207768879251) (lf 8412724199592309817390) (lf 118207768879251) (lf 118207768879251)) (node (lf 118211393151171) (lf 96767089967126) (lf 118211393151171) (lf 118211393151171)) (lf 1071984270166999238) (lf 3473761)) (node (node (lf 10625756950164750401552) (lf 9298185947122674466894) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130306960629901) (lf 14765309990) (lf 130306960629901) (lf 130306960629901)) (lf 16980484301) (lf 138547391594524))) (node (node (node (lf 172037) (lf 1080983766396960858) (lf 172037) (lf 172037)) (node (lf 34637904994347) (lf 999883789067042828) (lf 34637904994347) (lf 34637904994347)) (lf 119311441748119) (lf 208915598884924)) (node (node (lf 11745222795) (lf 1135020364117164060) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124557991190806554) (lf 127552879132686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 17114587351) (lf 3227961)) (node (node (lf 10805780631) (lf 8486430117691059191866) (lf 10805780631) (lf 10805780631)) (node (lf 7047028805) (lf 87971265249306) (lf 7047028805) (lf 7047028805)) (lf 16175145189) (lf 3375473)) (node (node (lf 10773348921001831055364) (lf 9371954913417183887446) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967751) (lf 936852081955274808) (lf 131405666967751) (lf 131405666967751)) (lf 16175194319) (lf 1080959577006932014))) (node (node (node (lf 204805) (lf 1144039658604183652) (lf 204805) (lf 204805)) (node (lf 1071953480082833550) (lf 120955674804236) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6510288969) (lf 140204511707358)) (node (node (lf 10805715087) (lf 1135030259721961500) (lf 10805715087) (lf 10805715087)) (node (lf 12685025441) (lf 90169885884436) (lf 12685025441) (lf 12685025441)) (lf 123709890961569) (lf 3342667)) (node (node (lf 33537319477275) (lf 8412724206189379584058) (lf 33537319477275) (lf 33537319477275)) (node (lf 5167996995) (lf 120957016981536) (lf 5167996995) (lf 5167996995)) (lf 811051) (lf 3391869)) (node (node (lf 8486285992611741450374) (lf 9298239996915272777818) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434573) (lf 122060556173372) (lf 62127843434573) (lf 62127843434573)) (lf 132507191877809) (lf 1026922976333217797))) (node (node (node (lf 1646737) (lf 927837185984806940) (lf 1646737) (lf 1646737)) (node (lf 16174686377) (lf 990873291411587086) (lf 16174686377) (lf 16174686377)) (lf 121510733373595) (lf 3260685)) (node (node (lf 14161191059) (lf 7896125293534955274286) (lf 14161191059) (lf 14161191059)) (node (lf 6778593349) (lf 990899680093700116) (lf 6778593349) (lf 6778593349)) (lf 13134568226422340206628) (lf 3490133)) (node (node (lf 10403111055) (lf 9371909871923351961676) (lf 10403111055) (lf 10403111055)) (node (lf 44535388921869) (lf 936838887815708708) (lf 44535388921869) (lf 44535388921869)) (lf 1663147) (lf 139647037456389)) (node (node (lf 15637749925) (lf 9298240003512342544486) (lf 15637749925) (lf 15637749925)) (node (lf 132505178579145) (lf 122060556238916) (lf 132505178579145) (lf 132505178579145)) (lf 2007267) (lf 1080976068271767557)))) (node (node (node (node (lf 1597573) (lf 1080981567239487574) (lf 1597573) (lf 1597573)) (node (lf 12685025421) (lf 990869992742436876) (lf 12685025421) (lf 12685025421)) (lf 186922882973764) (lf 1900760)) (node (node (lf 42333143965709) (lf 963882476215304220) (lf 42333143965709) (lf 42333143965709)) (node (lf 1458342) (lf 120955809021966) (lf 1458342) (lf 1458342)) (lf 15101321435) (lf 3178789)) (node (node (lf 14429642899) (lf 9371954891426951331886) (lf 14429642899) (lf 14429642899)) (node (lf 7896134315035445444742) (lf 103364159832086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1908841) (lf 3424613)) (node (node (lf 15100813465) (lf 9298239990318203011150) (lf 15100813465) (lf 15100813465)) (node (lf 8707854109071898132620) (lf 103365904662576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584211047) (lf 837765197128482862))) (node (node (node (lf 1220741) (lf 1080987064931844192) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 990879888347234316) (lf 34637904994319) (lf 34637904994319)) (lf 118211661586583) (lf 1139548161054703836)) (node (node (lf 1187857) (lf 1026938369496236060) (lf 1187857) (lf 1187857)) (node (lf 1126002723126591642) (lf 82473304375316) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 53332287299617) (lf 3391803)) (node (node (lf 14563942553) (lf 8043744288718243676218) (lf 14563942553) (lf 14563942553)) (node (lf 13490512069) (lf 114359544709146) (lf 13490512069) (lf 13490512069)) (lf 15638241449) (lf 3482023)) (node (node (lf 1026913085091496068) (lf 9371981935014948159574) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967695) (lf 13153894456) (lf 131405666967695) (lf 131405666967695)) (lf 16040911023) (lf 918836583665713157))) (node (node (node (lf 598033) (lf 1135033558256893957) (lf 598033) (lf 598033)) (node (lf 62125695688721) (lf 108861046964236) (lf 62125695688721) (lf 62125695688721)) (lf 14564384969) (lf 3416479)) (node (node (lf 11879456909) (lf 1080990361923141660) (lf 11879456909) (lf 11879456909)) (node (lf 1441952) (lf 96766955749396) (lf 1441952) (lf 1441952)) (lf 1013431976714698912) (lf 3359055)) (node (node (lf 33537319477269) (lf 9371954898024021098554) (lf 33537319477269) (lf 33537319477269)) (node (lf 13893214411) (lf 108862389141536) (lf 13893214411) (lf 13893214411)) (lf 1941731) (lf 3506557)) (node (node (lf 3825541159) (lf 9298185957018279116896) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434513) (lf 14899707964) (lf 62127843434513) (lf 62127843434513)) (lf 1085498367919587504) (lf 1080966172666970117))) (node (node (node (lf 7379454317793767374980) (lf 1026916379263352860) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1532083) (lf 84671925010446) (lf 1532083) (lf 1532083)) (lf 9224371956933029609626) (lf 3260687)) (node (node (lf 14161240211) (lf 9298086850338686091310) (lf 14161240211) (lf 14161240211)) (node (lf 918844288368394372) (lf 108861583835156) (lf 918844288368394372) (lf 918844288368394372)) (lf 9003074085041039229124) (lf 3473751)) (node (node (lf 87971266216078) (lf 8855473095452583051340) (lf 87971266216078) (lf 87971266216078)) (node (lf 12249124497688531386380) (lf 103365099356196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8389533805) (lf 102258473926661)) (node (node (lf 3959775243) (lf 15234875406) (lf 3959775243) (lf 3959775243)) (node (lf 8855446076609906966728) (lf 114362497499206) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2056371) (lf 1144026463994478597))))) (node (node (node (node (node (lf 286725) (lf 1035941172919189582) (lf 286725) (lf 286725)) (node (lf 11745452195) (lf 16845865020) (lf 11745452195) (lf 11745452195)) (node (lf 8855446076609772716176) (lf 990910679236673616) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2072821)) (node (node (lf 5033385995) (lf 918836583665713180) (lf 5033385995) (lf 5033385995)) (node (lf 4094107699) (lf 7674584203072756809742) (lf 4094107699) (lf 4094107699)) (lf 139103053766861) (lf 3277079)) (node (node (lf 83572884127876) (lf 8486466139891008454702) (lf 83572884127876) (lf 83572884127876)) (node (lf 56630687948871) (lf 14899380244) (lf 56630687948871) (lf 56630687948871)) (lf 57731273252903) (lf 3440987)) (node (node (lf 122056126677134) (lf 9371909873022863589454) (lf 122056126677134) (lf 122056126677134)) (node (lf 121509793849485) (lf 14899511332) (lf 121509793849485) (lf 121509793849485)) (lf 16175177957) (lf 123151744991237))) (node (node (node (lf 1597579) (lf 1144031962022789206) (lf 1597579) (lf 1597579)) (node (lf 846773498378748044) (lf 990873291277369356) (lf 846773498378748044) (lf 846773498378748044)) (lf 1761367) (lf 2072827)) (node (node (lf 13758505101) (lf 1144026463994478620) (lf 13758505101) (lf 13758505101)) (node (lf 171527639466008) (lf 990906276760911886) (lf 171527639466008) (lf 171527639466008)) (lf 15101321423) (lf 3309873)) (node (node (lf 3825410071) (lf 7896125300132025040954) (lf 3825410071) (lf 3825410071)) (node (lf 1646665) (lf 990906277297782806) (lf 1646665) (lf 1646665)) (lf 13282160193960214593576) (lf 3408231)) (node (node (lf 11476967587) (lf 8486484176279750525014) (lf 11476967587) (lf 11476967587)) (node (lf 12322920481182758551622) (lf 114361021104176) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 7449927759) (lf 963865986829303854))) (node (node (node (lf 319495) (lf 1144037459580928096) (lf 319495) (lf 319495)) (node (lf 131403519221927) (lf 7231916387398939181068) (lf 131403519221927) (lf 131403519221927)) (lf 999917878962077846) (lf 1720444884832141422)) (node (node (lf 2214731789) (lf 1008926169741606940) (lf 2214731789) (lf 2214731789)) (node (lf 8389107741) (lf 720657307998093332) (lf 8389107741) (lf 8389107741)) (lf 123710025212121) (lf 3350935)) (node (node (lf 10404368996933625331722) (lf 9298122885732774887482) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14564270277) (lf 7305703374689027883040) (lf 14564270277) (lf 14564270277)) (lf 893027) (lf 3473779)) (node (node (lf 11342766243) (lf 8855446081551400173658) (lf 11342766243) (lf 11342766243)) (node (lf 8191291231262545068174) (lf 1802296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1974385) (lf 963872580610506759))) (node (node (node (lf 1646727) (lf 1135039056553410672) (lf 1646727) (lf 1646727)) (node (lf 11879702697) (lf 14765096972) (lf 11879702697) (lf 11879702697)) (lf 1794139) (lf 3211529)) (node (node (lf 7674638256168252850316) (lf 1144052852273938460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 14161584323) (lf 846758097967349780) (lf 14161584323) (lf 14161584323)) (lf 1892579) (lf 3244369)) (node (node (lf 10478020865789331144716) (lf 9371981919621785370682) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14698537163) (lf 14899478560) (lf 14698537163) (lf 14698537163)) (lf 2056431) (lf 3441023)) (node (node (lf 3825606697) (lf 9298240000213807661152) (lf 3825606697) (lf 3825606697)) (node (lf 123709085573325) (lf 1818686) (lf 123709085573325) (lf 123709085573325)) (lf 974947) (lf 927853678659469317)))) (node (node (node (node (lf 286731) (lf 1144027563506122757) (lf 286731) (lf 286731)) (node (lf 11879669925) (lf 2056412) (lf 11879669925) (lf 11879669925)) (node (lf 6107619411) (lf 127557308317776) (lf 6107619411) (lf 6107619411)) (lf 8523800663)) (node (node (lf 13624254603) (lf 1008908577555300380) (lf 13624254603) (lf 13624254603)) (node (lf 4094107669) (lf 91268994875406) (lf 4094107669) (lf 4094107669)) (lf 138553499295962) (lf 3326235)) (node (node (lf 1252013892092182534) (lf 8265123225404600696878) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 118211393167559) (lf 990879889018322966) (lf 118211393167559) (lf 118211393167559)) (lf 131407277777063) (lf 3318163)) (node (node (lf 1297054836503805968) (lf 8855446074954330406990) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 121510062301325) (lf 103365233573926) (lf 121510062301325) (lf 121510062301325)) (lf 16980484325) (lf 131948911755269))) (node (node (node (lf 7158066364012550996100) (lf 1035947769988956250) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877562298508) (lf 82472767504396) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 12618104419557713788950) (lf 2072701)) (node (node (lf 9961593089371192508422) (lf 1026933971449659420) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 94905178124558541550665770) (lf 122060555796494) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14967070927) (lf 3506485)) (node (node (lf 5972893717) (lf 9298077849736501100602) (lf 5972893717) (lf 5972893717)) (node (lf 7047028807) (lf 6493974574551758274586) (lf 7047028807) (lf 7047028807)) (lf 132506789404841) (lf 3359083)) (node (node (lf 1351717) (lf 8486511197877514797142) (lf 1351717) (lf 1351717)) (node (lf 122609573945547) (lf 14899609648) (lf 122609573945547) (lf 122609573945547)) (lf 7449731119) (lf 1008901983103090734))) (node (node (node (lf 1368199) (lf 1135032458745249797) (lf 1368199) (lf 1368199)) (node (lf 1071953480082866342) (lf 96766418878476) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 5973401673) (lf 14093884496544902529086)) (node (node (lf 5436088337) (lf 1144034160575987740) (lf 5436088337) (lf 5436088337)) (node (lf 2072765) (lf 6493992585651732906004) (lf 2072765) (lf 2072765)) (lf 123710025179297) (lf 3260743)) (node (node (lf 981886983751221386) (lf 8855419042361449857082) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15638143177) (lf 120957016932384) (lf 15638143177) (lf 15638143177)) (lf 909387) (lf 3187075)) (node (node (lf 127005338427555) (lf 8855473103149164445786) (lf 127005338427555) (lf 127005338427555)) (node (lf 8781650092016033906830) (lf 108864268189756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13577312605488510992464) (lf 1008908580038639674))) (node (node (node (lf 1646725) (lf 1144052852273938437) (lf 1646725) (lf 1646725)) (node (lf 1450153) (lf 6124985643284297842702) (lf 1450153) (lf 1450153)) (lf 12765696388194831515674) (lf 3326217)) (node (node (lf 10134659219) (lf 8486340039101441851438) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 103364025614356) (lf 1613893) (lf 1613893)) (lf 59930430971941) (lf 3391829)) (node (node (lf 10805764239) (lf 9371873843126332932172) (lf 10805764239) (lf 10805764239)) (node (lf 8043708269824413548682) (lf 6936768495413189017636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859755) (lf 113258757996549)) (node (node (lf 11879653543) (lf 9371981942711529554020) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353743) (lf 990906280384790596) (lf 132506252353743) (lf 132506252353743)) (lf 679987) (lf 1008918475643289676)))) (node (node (node (node (lf 1138821) (lf 1035945570965700694) (lf 1138821) (lf 1138821)) (node (lf 12685025445) (lf 6493893502061884063756) (lf 12685025445) (lf 12685025445)) (node (lf 14698569923) (lf 1818844) (lf 14698569923) (lf 14698569923)) (lf 1999080)) (node (node (lf 13624369291) (lf 1135009369000722460) (lf 13624369291) (lf 13624369291)) (node (lf 1387139474911428628) (lf 1044913185855307790) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 123710025195735) (lf 3211553)) (node (node (lf 1253527) (lf 8486511175887282241582) (lf 1253527) (lf 1253527)) (node (lf 127007486173379) (lf 120956345843734) (lf 127007486173379) (lf 127007486173379)) (lf 1071984270166999206) (lf 3490145)) (node (node (lf 1319065) (lf 9371972923417646891086) (lf 1319065) (lf 1319065)) (node (lf 8707854109071898132676) (lf 127554489745446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2072813) (lf 139646432673797))) (node (node (node (lf 303109) (lf 1135026961187028997) (lf 303109) (lf 303109)) (node (lf 26941189349391) (lf 84671790792716) (lf 26941189349391) (lf 26941189349391)) (lf 122610110881991) (lf 1711436586065690684)) (node (node (lf 13892706443) (lf 1144027563506122780) (lf 13892706443) (lf 13892706443)) (node (lf 1126003273486450858) (lf 5903633724897170210836) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 17114587343) (lf 3277113)) (node (node (lf 14563877015) (lf 8855364999165921312826) (lf 14563877015) (lf 14563877015)) (node (lf 5973352521) (lf 96767358402586) (lf 5973352521) (lf 5973352521)) (lf 132506789388489) (lf 3408241)) (node (node (lf 11342749859) (lf 9371972927815693402198) (lf 11342749859) (lf 11342749859)) (node (lf 114912858267791) (lf 120958896013368) (lf 114912858267791) (lf 114912858267791)) (lf 16175194287) (lf 1135002771930857477))) (node (node (node (lf 335877) (lf 1144039658738401380) (lf 335877) (lf 335877)) (node (lf 1071952929991475342) (lf 122055186432012) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6510288921) (lf 140204511707358)) (node (node (lf 11879456911) (lf 1144037459110920220) (lf 11879456911) (lf 11879456911)) (node (lf 12617908384) (lf 747678906165018644) (lf 12617908384) (lf 12617908384)) (lf 123709890896033) (lf 3375437)) (node (node (lf 15944730714125) (lf 8486511182484352008250) (lf 15944730714125) (lf 15944730714125)) (node (lf 6107537483) (lf 990899680899006496) (lf 6107537483) (lf 6107537483)) (lf 614443) (lf 3416479)) (node (node (lf 1384489) (lf 9372026973210245202010) (lf 1384489) (lf 1384489)) (node (lf 53331750412361) (lf 1044956072446328892) (lf 53331750412361) (lf 53331750412361)) (lf 132507057660081) (lf 1026922978548154426))) (node (node (node (lf 1384601) (lf 963865983540641820) (lf 1384601) (lf 1384601)) (node (lf 16174686353) (lf 8559955861018387841038) (lf 16174686353) (lf 16174686353)) (lf 122610245001371) (lf 3162383)) (node (node (lf 10403111059) (lf 7896134300734210031662) (lf 10403111059) (lf 10403111059)) (node (lf 6778626117) (lf 999906879348441108) (lf 6778626117) (lf 6778626117)) (lf 107598382910851810972958756) (lf 3359063)) (node (node (lf 14966546583) (lf 8855446073854818779212) (lf 14966546583) (lf 14966546583)) (node (lf 44535388872717) (lf 11006312484) (lf 44535388872717) (lf 44535388872717)) (lf 9224444023323630321834) (lf 139646903238663)) (node (node (lf 15637815465) (lf 9372026979807314968678) (lf 15637815465) (lf 15637815465)) (node (lf 132506252353741) (lf 14765555780) (lf 132506252353741) (lf 132506252353741)) (lf 2007251) (lf 1080976069681348684)))) (node (node (node (node (lf 1138823) (lf 1135024762163740677) (lf 1138823) (lf 1138823)) (node (lf 15906349233) (lf 999877191997177868) (lf 15906349233) (lf 15906349233)) (lf 186922882973716) (lf 1024123)) (node (node (lf 9887580933094851559428) (lf 1008918473160097820) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1458326) (lf 999906878945787918) (lf 1458326) (lf 1458326)) (lf 123710025162959) (lf 3162407)) (node (node (lf 1761431) (lf 8855473078959908634670) (lf 1761431) (lf 1761431)) (node (lf 8486430125394151096454) (lf 7305793441184017317910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129454243941) (lf 3457381)) (node (node (lf 15100813457) (lf 9372026966613175435342) (lf 15100813457) (lf 15100813457)) (node (lf 8707854107422429315212) (lf 120958090723376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523751535) (lf 918829990421299246))) (node (node (node (lf 1351813) (lf 1135030259721961477) (lf 1351813) (lf 1351813)) (node (lf 34637770743823) (lf 999887087601975308) (lf 34637770743823) (lf 34637770743823)) (lf 122609976533143) (lf 1139548161054703804)) (node (node (lf 1140973581) (lf 1035945568885194780) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 990876590349172756) (lf 1548349) (lf 1548349)) (lf 193520556769360) (lf 3440955)) (node (node (lf 1269787) (lf 8265105217603160948794) (lf 1269787) (lf 1269787)) (node (lf 14027399367) (lf 122060555894810) (lf 14027399367) (lf 14027399367)) (lf 16175145161) (lf 3506545)) (node (node (lf 1368103) (lf 9298239994716249522262) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 13288128568) (lf 113813078204559) (lf 113813078204559)) (lf 17114718415) (lf 918836587491065914))) (node (node (node (lf 79791760605869320014184452) (lf 1135033558861054054) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1369121227842846736) (lf 990906276626694156) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 14564384921) (lf 3482023)) (node (node (lf 14026940557) (lf 1135033558256893980) (lf 14026940557) (lf 14026940557)) (node (lf 12617908384) (lf 81368021663764) (lf 12617908384) (lf 12617908384)) (lf 1013431976446263456) (lf 3408207)) (node (node (lf 33537319477261) (lf 8486529196882861523002) (lf 33537319477261) (lf 33537319477261)) (node (lf 13758980291) (lf 990906277968871456) (lf 13758980291) (lf 13758980291)) (lf 2056429) (lf 3539325)) (node (node (lf 7046766631) (lf 9371972933313251541088) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192781) (lf 127555966140476) (lf 62128917192781) (lf 62128917192781)) (lf 8892402629997261095088) (lf 1080966174076698682))) (node (node (node (lf 1006739467) (lf 1035923578652311580) (lf 1006739467) (lf 1006739467)) (node (lf 1466531) (lf 6493974567954688507918) (lf 1466531) (lf 1466531)) (lf 9224362949183415074970) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 9371873826633658515502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412634141899923931268) (lf 990906277163565076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003074085041039229092) (lf 3178841)) (node (node (lf 999887088542466190) (lf 8043744299713359953998) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12249124496039062568972) (lf 936838887815757860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584194637) (lf 102263507337244)) (node (node (lf 1433771) (lf 16845488142) (lf 1433771) (lf 1433771)) (node (lf 8265082710607389065360) (lf 122060556255302) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1859795) (lf 1144026464464650316))))) (node (node (node (node (node (lf 548869) (lf 1080977167783411717) (lf 548869) (lf 548869)) (node (lf 11745452171) (lf 15235317828) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 122060556337232) (lf 1728595) (lf 1728595)) (lf 2007269)) (node (node (lf 9597722763) (lf 927843783054671900) (lf 9597722763) (lf 9597722763)) (node (lf 4094058517) (lf 8560027918612425900046) (lf 4094058517) (lf 4094058517)) (lf 139103322218701) (lf 3293463)) (node (node (lf 10000416900) (lf 8855401021365870575662) (lf 10000416900) (lf 10000416900)) (node (lf 98530627489893313900199942) (lf 127553281785876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 108203214782563847118798918) (lf 3473755)) (node (node (lf 1318945) (lf 8855419053356566134862) (lf 1318945) (lf 1318945)) (node (lf 121510062301381) (lf 127554355527716) (lf 121510062301381) (lf 121510062301381)) (lf 16980517101) (lf 123154362794012))) (node (node (node (lf 1335443) (lf 1144031961552699399) (lf 1335443) (lf 1335443)) (node (lf 1062952877965000868) (lf 999880490532110348) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 65426915254343) (lf 2089211)) (node (node (lf 918813498284261508) (lf 963883575726948380) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 114358739402766) (lf 1531963) (lf 1531963)) (lf 17114603743) (lf 3375413)) (node (node (lf 5972893719) (lf 8265060181606887161914) (lf 5972893719) (lf 5972893719)) (node (lf 4899528773) (lf 114359276273686) (lf 4899528773) (lf 4899528773)) (lf 15638257893) (lf 3424615)) (node (node (lf 12013838499) (lf 8855419057754612645974) (lf 12013838499) (lf 12013838499)) (node (lf 12322920481182758551566) (lf 118759067680816) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7449927727) (lf 981880385204600878))) (node (node (node (lf 581639) (lf 1144037459110920199) (lf 581639) (lf 581639)) (node (lf 131403519221903) (lf 7305703363693911605260) (lf 131403519221903) (lf 131403519221903)) (lf 999917328870719638) (lf 14093884496544902529086)) (node (node (lf 3288473613) (lf 1026940568519524380) (lf 3288473613) (lf 3288473613)) (node (lf 1548475) (lf 990879888884105236) (lf 1548475) (lf 1548475)) (lf 123710025212113) (lf 3547567)) (node (node (lf 14698111123) (lf 9371909862027747311674) (lf 14698111123) (lf 14698111123)) (node (lf 15638012101) (lf 7674638256163890004000) (lf 15638012101) (lf 15638012101)) (lf 1007725) (lf 3506547)) (node (node (lf 11745435815) (lf 9298167939321234718810) (lf 11745435815) (lf 11745435815)) (node (lf 8781587041621250719886) (lf 1818680) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 62129722695761) (lf 963872583899070522))) (node (node (node (lf 1187973) (lf 1144046255204073477) (lf 1187973) (lf 1187973)) (node (lf 132503030849705) (lf 14899314700) (lf 132503030849705) (lf 132503030849705)) (lf 1558312547387064394) (lf 3227913)) (node (node (lf 1543675923) (lf 7600896323561772761134) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 7674692292762348781588) (lf 13624729795) (lf 13624729795)) (lf 1859779) (lf 3260753)) (node (node (lf 10805797015) (lf 9298239979323086733370) (lf 10805797015) (lf 10805797015)) (node (lf 13893197963) (lf 127554087092256) (lf 13893197963) (lf 13893197963)) (lf 1958091) (lf 3473791)) (node (node (lf 7046832169) (lf 9372026976508780085344) (lf 7046832169) (lf 7046832169)) (node (lf 132505178595533) (lf 15570108478) (lf 132505178595533) (lf 132505178595533)) (lf 974931) (lf 927853682350473292)))) (node (node (node (node (lf 548875) (lf 1144027563976278094) (lf 548875) (lf 548875)) (node (lf 12685025451) (lf 2056414) (lf 12685025451) (lf 12685025451)) (node (lf 14698602707) (lf 14765719640) (lf 14698602707) (lf 14698602707)) (lf 7986798679)) (node (node (lf 10403045515) (lf 1026922976333217820) (lf 10403045515) (lf 10403045515)) (node (lf 3825508373) (lf 7674638246268285353998) (lf 3825508373) (lf 3825508373)) (lf 1135030266232520908) (lf 3440925)) (node (node (lf 10256777027746147745798) (lf 8855419035764380090414) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 127007486189767) (lf 87970996813846) (lf 127007486189767) (lf 127007486189767)) (lf 128108608413863) (lf 3375457)) (node (node (lf 10625756950164750401552) (lf 9298167932724164952142) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130306155323533) (lf 120957419634726) (lf 130306155323533) (lf 130306155323533)) (lf 15906676941) (lf 131950321729564))) (node (node (node (lf 1089541) (lf 1080983764853276677) (lf 1089541) (lf 1089541)) (node (lf 1062952877964951692) (lf 6493947545257412608012) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 12618104419557713690646) (lf 208915598884972)) (node (node (lf 11745239183) (lf 1035941170838618140) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550600218) (lf 14765113358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 17114587355) (lf 3522869)) (node (node (lf 3825475609) (lf 7896134307331279798330) (lf 3825475609) (lf 3825475609)) (node (lf 5436416069) (lf 990879889286758426) (lf 5436416069) (lf 5436416069)) (lf 15638257865) (lf 3457387)) (node (node (lf 6778298403) (lf 8855446079352376918102) (lf 6778298403) (lf 6778298403)) (node (lf 114912858300559) (lf 127555160834096) (lf 114912858300559) (lf 114912858300559)) (lf 16175194343) (lf 1026916381478387758))) (node (node (node (lf 1630343) (lf 1135032459349426276) (lf 1630343) (lf 1630343)) (node (lf 8781442908838841073806) (lf 990895281510252556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 5973401625) (lf 17114808558)) (node (node (lf 5436219409) (lf 1035951066443415580) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705583) (lf 738671706910261268) (lf 69823216705583) (lf 69823216705583)) (lf 123710025113761) (lf 3293511)) (node (node (lf 18143888236565) (lf 9298140900131284402234) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 990895282852429856) (lf 1663051) (lf 1663051)) (lf 909355) (lf 3219847)) (node (node (lf 15503515811) (lf 9298194960918998990938) (lf 15503515811) (lf 15503515811)) (node (lf 1712209) (lf 114361826410556) (lf 1712209) (lf 1712209)) (lf 13577312605488510992432) (lf 1008908577555300359))) (node (node (node (lf 1253521) (lf 1144052852743716988) (lf 1253521) (lf 1253521)) (node (lf 1450129) (lf 666610814337318926) (lf 1450129) (lf 1450129)) (lf 122610379350171) (lf 3195149)) (node (node (lf 10403094675) (lf 8855274920576303972398) (lf 10403094675) (lf 10403094675)) (node (lf 6778560579) (lf 120956211675156) (lf 6778560579) (lf 6778560579)) (lf 57731139018789) (lf 3424597)) (node (node (lf 14966595735) (lf 8855401037858544992332) (lf 14966595735) (lf 14966595735)) (node (lf 1679437) (lf 96768029491236) (lf 1679437) (lf 1679437)) (lf 2056395) (lf 125353386082309)) (node (node (lf 15637749927) (lf 9372026978707803340900) (lf 15637749927) (lf 15637749927)) (node (lf 123709085573265) (lf 999913479639531588) (lf 123709085573265) (lf 123709085573265)) (lf 13651140118577370775602) (lf 1026932874152804428)))) (node (node (node (node (lf 1204357) (lf 1035945568885194759) (lf 1204357) (lf 1204357)) (node (lf 11879620749) (lf 639588117061419020) (lf 11879620749) (lf 11879620749)) (node (lf 14698569875) (lf 15571058792) (lf 14698569875) (lf 14698569875)) (lf 1999064)) (node (node (lf 7453250302387237781643) (lf 1144016568389681180) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1387141673934684180) (lf 9529917454) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 123710025195727) (lf 3244321)) (node (node (lf 1237139) (lf 8855446057362144362542) (lf 1237139) (lf 1237139)) (node (lf 127008023044291) (lf 990895282181341206) (lf 127008023044291) (lf 127008023044291)) (lf 1044962122311188646) (lf 3514795)) (node (node (lf 1319057) (lf 8855473096552094679118) (lf 1319057) (lf 1319057)) (node (lf 8117504253868195217548) (lf 846773490995888176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941709) (lf 139646903238684))) (node (node (node (lf 565253) (lf 1144034161046044762) (lf 565253) (lf 565253)) (node (lf 34637904994343) (lf 6493974566855176880140) (lf 34637904994343) (lf 34637904994343)) (lf 122610110881943) (lf 208915598770236)) (node (node (lf 13892968591) (lf 981902372551442460) (lf 13892968591) (lf 13892968591)) (node (lf 1126003273486450842) (lf 675621311724306452) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 9371954918371161194702) (lf 3309881)) (node (node (lf 10805780629) (lf 9298086856935755857978) (lf 10805780629) (lf 10805780629)) (node (lf 7047094345) (lf 990895282449776666) (lf 7047094345) (lf 7047094345)) (lf 132506789388457) (lf 3441009)) (node (node (lf 15369281699) (lf 8855473100950141190230) (lf 15369281699) (lf 15369281699)) (node (lf 131406606508239) (lf 122058407641144) (lf 131406606508239) (lf 131406606508239)) (lf 17114718439) (lf 1135002772535476270))) (node (node (node (lf 598021) (lf 1080990363332509798) (lf 598021) (lf 598021)) (node (lf 1450033) (lf 990899679556829196) (lf 1450033) (lf 1450033)) (lf 12691792317210438467608) (lf 3195139)) (node (node (lf 14026940559) (lf 1135032458745249820) (lf 14026940559) (lf 14026940559)) (node (lf 1540272) (lf 792714902036152340) (lf 1540272) (lf 1540272)) (lf 123709622460577) (lf 3457357)) (node (node (lf 33537051025429) (lf 8855446063959214129210) (lf 33537051025429) (lf 33537051025429)) (node (lf 6107553867) (lf 107762877497376) (lf 6107553867) (lf 6107553867)) (lf 109412288176133264657432618) (lf 3441021)) (node (node (lf 2751782949) (lf 9372081016405773746266) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434569) (lf 14765490236) (lf 62127843434569) (lf 62127843434569)) (lf 132506789224625) (lf 1035930177802911802))) (node (node (node (lf 1646745) (lf 981880382318559260) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 81373390077966) (lf 1466419) (lf 1466419)) (lf 9224371956933029675210) (lf 3211535)) (node (node (lf 14161207443) (lf 8265069182209072152622) (lf 14161207443) (lf 14161207443)) (node (lf 97926681079912863791333380) (lf 8560172037099036901396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13134568224772871192612) (lf 3408215)) (node (node (lf 14966546575) (lf 9298167931624653324364) (lf 14966546575) (lf 14966546575)) (node (lf 12249124497688531386436) (lf 846766894060372004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1941613) (lf 95666437472284)) (node (node (lf 1400875) (lf 9372081023002843512934) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 14899773508) (lf 132506252353737) (lf 132506252353737)) (lf 2007219) (lf 1135019264605519877)))) (node (node (node (node (lf 1204359) (lf 1135024762163740679) (lf 1204359) (lf 1204359)) (node (lf 15906250893) (lf 78074720927756) (lf 15906250893) (lf 15906250893)) (lf 1531272257321074708) (lf 1040507)) (node (node (lf 81000833945388945089052676) (lf 1026932871938015260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11946737814) (lf 107761669537806) (lf 11946737814) (lf 11946737814)) (lf 140202833862871) (lf 3227943)) (node (node (lf 1253401) (lf 9298194936729743179822) (lf 1253401) (lf 1253401)) (node (lf 8486466154191170060422) (lf 107762206408726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129454243913) (lf 3506533)) (node (node (lf 1335331) (lf 9372081009808703979598) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898083468) (lf 11811668016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584211023) (lf 927837189810274350))) (node (node (node (lf 1613957) (lf 1135030259721961479) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 87970325725196) (lf 34637770711055) (lf 34637770711055)) (lf 999917878962176198) (lf 1139548161054572732)) (node (node (lf 2214731791) (lf 1080981565829988380) (lf 2214731791) (lf 2214731791)) (node (lf 4094124061) (lf 999883789603913748) (lf 4094124061) (lf 4094124061)) (lf 193520556769312) (lf 3506491)) (node (node (lf 32437539397651) (lf 8412679170193105797178) (lf 32437539397651) (lf 32437539397651)) (node (lf 14564270279) (lf 14765211674) (lf 14564270279) (lf 14564270279)) (lf 16175145129) (lf 3359091)) (node (node (lf 10846892702916925472774) (lf 9372026971011221946454) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 122609439662223) (lf 120960238354488) (lf 122609439662223) (lf 122609439662223)) (lf 17114718383) (lf 927843786745823290))) (node (node (node (lf 1106053) (lf 1144040758115811430) (lf 1106053) (lf 1106053)) (node (lf 1369155862660448272) (lf 114358605185036) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 15101272265) (lf 3514795)) (node (node (lf 11879587985) (lf 1144040757645852700) (lf 11879587985) (lf 11879587985)) (node (lf 4765294659) (lf 936830091722686484) (lf 4765294659) (lf 4765294659)) (lf 827491) (lf 3440975)) (node (node (lf 33537050976269) (lf 9371972912422530613306) (lf 33537050976269) (lf 33537050976269)) (node (lf 14698520779) (lf 114359947362336) (lf 14698520779) (lf 14698520779)) (lf 1941707) (lf 3359103)) (node (node (lf 3288670245) (lf 8855473106447699329120) (lf 3288670245) (lf 3288670245)) (node (lf 101553310987325458780586000) (lf 122058944577598) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1085498367919390896) (lf 1135009369000722437))) (node (node (node (lf 1812045835) (lf 1080959575597105180) (lf 1812045835) (lf 1812045835)) (node (lf 1466515) (lf 7674566188674247294990) (lf 1466515) (lf 1466515)) (lf 9224371956382669815962) (lf 3162391)) (node (node (lf 1946361877) (lf 8043744282121173909550) (lf 1946361877) (lf 1946361877)) (node (lf 1026930679425286276) (lf 114359142055956) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8707908163813707907236) (lf 3277145)) (node (node (lf 122056529363094) (lf 8486466157483194499150) (lf 122056529363094) (lf 122056529363094)) (node (lf 12249124497688531337228) (lf 990906278237306916) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8389501029) (lf 102263641554972)) (node (node (lf 1400995) (lf 936838889090973732) (lf 1400995) (lf 1400995)) (node (lf 8855378520966094717072) (lf 14765572166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1859763) (lf 981897977390645326))))) (node (node (node (node (node (lf 90119) (lf 1080977169192976462) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 13959454800) (lf 12550758563) (lf 12550758563)) (node (lf 712787) (lf 14765654096) (lf 712787) (lf 712787)) (lf 16980549861)) (node (node (lf 10403029131) (lf 963872580610506780) (lf 10403029131) (lf 10403029131)) (node (lf 3422855189) (lf 90169483231246) (lf 3422855189) (lf 3422855189)) (lf 1135030266232520908) (lf 3195163)) (node (node (lf 10201768068) (lf 9298122879135705120814) (lf 10201768068) (lf 10201768068)) (node (lf 98531217785703672605851654) (lf 84672461881366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 108203214782563847118798886) (lf 3490139)) (node (node (lf 53328528777241) (lf 9298140911126400680014) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724033677) (lf 990888686185218086) (lf 114912724033677) (lf 114912724033677)) (lf 16175177933) (lf 125351036682245))) (node (node (node (lf 1597587) (lf 1008926172224684122) (lf 1597587) (lf 1597587)) (node (lf 1062946280492531852) (lf 81373255860236) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 48934106488855) (lf 2056411)) (node (node (lf 1171471) (lf 981897974504865820) (lf 1171471) (lf 1171471)) (node (lf 34638710399003) (lf 990910674807488526) (lf 34638710399003) (lf 34638710399003)) (lf 122610245099727) (lf 3391797)) (node (node (lf 2214797333) (lf 8486421110491804434490) (lf 2214797333) (lf 2214797333)) (node (lf 5436416071) (lf 14765178902) (lf 5436416071) (lf 5436416071)) (lf 16175145191) (lf 3457383)) (node (node (lf 11476983971) (lf 9298140915524447191126) (lf 11476983971) (lf 11476983971)) (node (lf 12322920480632667160590) (lf 122060556075056) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8523735119) (lf 981880385338818606))) (node (node (node (lf 1171591) (lf 1035953267547095140) (lf 1171591) (lf 1171591)) (node (lf 131403384938639) (lf 7674638245168773726220) (lf 131403384938639) (lf 131403384938639)) (lf 1777753) (lf 1720444884832141374)) (node (node (lf 5435957261) (lf 1080983764853276700) (lf 5435957261) (lf 5435957261)) (node (lf 16980091067) (lf 999887088138846228) (lf 16980091067) (lf 16980091067)) (lf 123710025212065) (lf 3195205)) (node (node (lf 14698111115) (lf 8265123232001670463546) (lf 14698111115) (lf 14698111115)) (node (lf 14564335817) (lf 990888685782564896) (lf 14564335817) (lf 14564335817)) (lf 893003) (lf 3252619)) (node (node (lf 15503532199) (lf 9371954915616207143002) (lf 15503532199) (lf 15503532199)) (node (lf 8781650092566125297806) (lf 936852081955291196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722499121) (lf 981886982274367546))) (node (node (node (lf 1253509) (lf 1144046255673950320) (lf 1253509) (lf 1253509)) (node (lf 11879702673) (lf 127552744914956) (lf 11879702673) (lf 11879702673)) (lf 1558312547387064346) (lf 3260681)) (node (node (lf 1812111379) (lf 7896044228741662457902) (lf 1812111379) (lf 1812111379)) (node (lf 14161600707) (lf 990895282047123476) (lf 14161600707) (lf 14161600707)) (lf 1859747) (lf 3342673)) (node (node (lf 10805797007) (lf 9372026955618059157562) (lf 10805797007) (lf 10805797007)) (node (lf 14698504387) (lf 7674593222366639472676) (lf 14698504387) (lf 14698504387)) (lf 1958059) (lf 3506559)) (node (node (lf 7046897705) (lf 9372081019704308629600) (lf 7046897705) (lf 7046897705)) (node (lf 114912858316945) (lf 999907982081310788) (lf 114912858316945) (lf 114912858316945)) (lf 974899) (lf 963882479369502796)))) (node (node (node (node (lf 286739) (lf 981902375437156438) (lf 286739) (lf 286739)) (node (lf 11879669901) (lf 5903597691702104670220) (lf 11879669901) (lf 11879669901)) (node (lf 14430134467) (lf 14899937368) (lf 14430134467) (lf 14430134467)) (lf 16443580633)) (node (node (lf 11476787339) (lf 1035930175722176540) (lf 11476787339) (lf 11476787339)) (node (lf 4093943829) (lf 990888684574605326) (lf 4093943829) (lf 4093943829)) (lf 138553297944780) (lf 3490077)) (node (node (lf 1252047977019793414) (lf 9298140893534214635566) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 127008023060679) (lf 990888685111476246) (lf 127008023060679) (lf 127008023060679)) (lf 131407143297191) (lf 3408225)) (node (node (lf 1297089471455625232) (lf 9371954909019137376334) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 121509793800333) (lf 999907980068044838) (lf 121509793800333) (lf 121509793800333)) (lf 1941733) (lf 138546786828293))) (node (node (node (lf 106501) (lf 1080983766262743130) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 990876589812301836) (lf 1433647) (lf 1433647)) (lf 12618104419007622332438) (lf 1711436586065690684)) (node (node (lf 13892722831) (lf 1080977167783411740) (lf 13892722831) (lf 13892722831)) (node (lf 94905178115550791936065562) (lf 14899331086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14967038159) (lf 3178809)) (node (node (lf 5973155865) (lf 8265069188806141919290) (lf 5973155865) (lf 5973155865)) (node (lf 5973286981) (lf 999887088541499418) (lf 5973286981) (lf 5973286981)) (lf 15638257833) (lf 3285391)) (node (node (lf 6778331173) (lf 9298167937122211463254) (lf 6778331173) (lf 6778331173)) (node (lf 122609573945543) (lf 103358254252088) (lf 122609573945543) (lf 122609573945543)) (lf 17114734831) (lf 1035923580733145134))) (node (node (node (lf 139269) (lf 1144039658134208517) (lf 139269) (lf 139269)) (node (lf 1071953480082866318) (lf 103363488743436) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 53332287348761) (lf 17114808542)) (node (node (lf 9731956877) (lf 1080987063388209180) (lf 9731956877) (lf 9731956877)) (node (lf 174826577149998) (lf 7674584206371291693076) (lf 174826577149998) (lf 174826577149998)) (lf 123709890961617) (lf 3342663)) (node (node (lf 18143888236557) (lf 9371927876426256826426) (lf 18143888236557) (lf 18143888236557)) (node (lf 5302231115) (lf 103364830920736) (lf 5302231115) (lf 5302231115)) (lf 811083) (lf 3375485)) (node (node (lf 15503581351) (lf 9371981937213971415130) (lf 15503581351) (lf 15503581351)) (node (lf 53331750412365) (lf 118759872987196) (lf 53331750412365) (lf 53331750412365)) (lf 13577312605488510795824) (lf 1008908580172857402))) (node (node (node (lf 1384593) (lf 837765192095219740) (lf 1384593) (lf 1384593)) (node (lf 1974449) (lf 7231790287708884205582) (lf 1974449) (lf 1974449)) (lf 121510733439131) (lf 3244301)) (node (node (lf 12013707411) (lf 9297996778346138517550) (lf 12013707411) (lf 12013707411)) (node (lf 5167980613) (lf 9932619796) (lf 5167980613) (lf 5167980613)) (lf 13134568226422340206660) (lf 3473749)) (node (node (lf 14966595727) (lf 9298122895628379537484) (lf 14966595727) (lf 14966595727)) (node (lf 44535388921925) (lf 90164114685988) (lf 44535388921925) (lf 44535388921925)) (lf 2056363) (lf 138547525812229)) (node (node (lf 11879653541) (lf 9372081021903331885156) (lf 11879653541) (lf 11879653541)) (node (lf 132505178595473) (lf 114362363281476) (lf 132505178595473) (lf 132505178595473)) (lf 2056437) (lf 1035940073407561804)))) (node (node (node (node (lf 1335429) (lf 1080981565829988357) (lf 1335429) (lf 1335429)) (node (lf 15906250917) (lf 7674485122781442850828) (lf 15906250917) (lf 15906250917)) (node (lf 5973254165) (lf 15571075176) (lf 5973254165) (lf 5973254165)) (lf 16376463576)) (node (node (lf 1155085) (lf 927853678659469340) (lf 1155085) (lf 1155085)) (node (lf 12013854871) (lf 103363622961166) (lf 12013854871) (lf 12013854871)) (lf 140202833862875) (lf 3277089)) (node (node (lf 14429642899) (lf 9298167915131978907694) (lf 14429642899) (lf 14429642899)) (node (lf 127008023109831) (lf 999902481436082198) (lf 127008023109831) (lf 127008023109831)) (lf 1071983720075411622) (lf 3375461)) (node (node (lf 1843361) (lf 9371981930616901648462) (lf 1843361) (lf 1843361)) (node (lf 8707800064226900869260) (lf 11811618864) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999) (lf 139646432673799))) (node (node (node (lf 1155205) (lf 1080987064797626464) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 7674566187574735667212) (lf 26941189316623) (lf 26941189316623)) (lf 119311441649815) (lf 139104664395965)) (node (node (lf 7600842263877932630150) (lf 1008923970718318620) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126003273486385306) (lf 990874391325884436) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1843297) (lf 3359035)) (node (node (lf 14563877013) (lf 9371873833230728282170) (lf 14563877013) (lf 14563877013)) (node (lf 7047159881) (lf 103364428267546) (lf 7047159881) (lf 7047159881)) (lf 15638241481) (lf 3457393)) (node (node (lf 15369314469) (lf 9298194958719975735382) (lf 15369314469) (lf 15369314469)) (node (lf 122609573945487) (lf 12616958008) (lf 122609573945487) (lf 122609573945487)) (lf 16040911055) (lf 1144009971790233646))) (node (node (node (lf 204817) (lf 1080990363466727526) (lf 204817) (lf 204817)) (node (lf 62125695688745) (lf 107761535320076) (lf 62125695688745) (lf 62125695688745)) (lf 15101272279) (lf 3260675)) (node (node (lf 10805715085) (lf 1144039658134208540) (lf 10805715085) (lf 10805715085)) (node (lf 1540256) (lf 6936768486617095995412) (lf 1540256) (lf 1540256)) (lf 1013431976714764448) (lf 3490125)) (node (node (lf 18143888187405) (lf 9298167921729048674362) (lf 18143888187405) (lf 18143888187405)) (node (lf 99739700883462732043010058) (lf 990900780410650656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1958125) (lf 3473789)) (node (node (lf 3288670247) (lf 8855464099248444571744) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 1044957171957956668) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919587536) (lf 1035930177937129530))) (node (node (node (lf 1646761) (lf 1008901980485435420) (lf 1646761) (lf 1646761)) (node (lf 483379) (lf 82472901722126) (lf 483379) (lf 483379)) (lf 9224371956933029675162) (lf 3244303)) (node (node (lf 12013756563) (lf 8855364992568851546158) (lf 12013756563) (lf 12013756563)) (node (lf 125907840344261) (lf 107762072190996) (lf 125907840344261) (lf 125907840344261)) (lf 128108474179749) (lf 3424599)) (node (node (lf 14966513807) (lf 9371954907919625748556) (lf 14966513807) (lf 14966513807)) (node (lf 12248998395249496195084) (lf 7674692301558441803812) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7584194661) (lf 95666571690012)) (node (node (lf 3959808043) (lf 9372081028500401651824) (lf 3959808043) (lf 3959808043)) (node (lf 132506252353681) (lf 127556503011396) (lf 132506252353681) (lf 132506252353681)) (lf 2056403) (lf 1135019265209892940)))) (node (node (node (node (lf 1204363) (lf 1135024762902249558) (lf 1204363) (lf 1204363)) (node (lf 12684927117) (lf 5903624713299868942348) (lf 12684927117) (lf 12684927117)) (lf 186922480205844) (lf 1007707)) (node (node (lf 9887797105876965343236) (lf 1035940071326973980) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1360022) (lf 990900779202691086) (lf 1360022) (lf 1360022)) (lf 15101321431) (lf 3260711)) (node (node (lf 1677910037) (lf 9298239972726016966702) (lf 1677910037) (lf 1677910037)) (node (lf 8486466157489772093574) (lf 990900779739562006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 62129454243881) (lf 3539301)) (node (node (lf 2617548835) (lf 8265123247394833252438) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 107763951239216) (lf 1695823) (lf 1695823)) (lf 7584210991) (lf 963865986695086126))) (node (node (node (lf 122887) (lf 1135030260460388448) (lf 122887) (lf 122887)) (node (lf 97318524510351) (lf 990882087370522636) (lf 97318524510351) (lf 97318524510351)) (lf 999917878962176150) (lf 9335178535360133824700)) (node (node (lf 3288473615) (lf 1135024762163740700) (lf 3288473615) (lf 3288473615)) (node (lf 8389107771) (lf 84672327663636) (lf 8389107771) (lf 8389107771)) (lf 193520556703776) (lf 3522875)) (node (node (lf 32437539397643) (lf 8486466146488078221370) (lf 32437539397643) (lf 32437539397643)) (node (lf 15638012103) (lf 127553684439066) (lf 15638012103) (lf 15638012103)) (lf 8855486620552901755048) (lf 3391859)) (node (node (lf 88859811084653856798556166) (lf 9372081014206750490710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532684431) (lf 13959299128) (lf 131405532684431) (lf 131405532684431)) (lf 16040714415) (lf 963872580610506757))) (node (node (node (lf 1253511) (lf 1135039055815114757) (lf 1253511) (lf 1253511)) (node (lf 1450159) (lf 990910674673270796) (lf 1450159) (lf 1450159)) (lf 15101272217) (lf 3383707)) (node (node (lf 14027071633) (lf 1135039055815114780) (lf 14027071633) (lf 14027071633)) (node (lf 13356277955) (lf 120956211626004) (lf 13356277955) (lf 13356277955)) (lf 843875) (lf 3457359)) (node (node (lf 10478020867438799962132) (lf 8855473085556978401338) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13758980235) (lf 122060555943968) (lf 13758980235) (lf 13758980235)) (lf 1941675) (lf 3383707)) (node (node (lf 3825541157) (lf 9298194964217533874272) (lf 3825541157) (lf 3825541157)) (node (lf 101553901350691461298454544) (lf 14899970110) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1085498367650955440) (lf 1135009369605242938))) (node (node (node (lf 2885787659) (lf 1135002771930857500) (lf 2885787659) (lf 2885787659)) (node (lf 12550824099) (lf 990879888481452046) (lf 12550824099) (lf 12550824099)) (lf 123709890977997) (lf 3211543)) (node (node (lf 237589) (lf 8265105211006091182126) (lf 237589) (lf 237589)) (node (lf 1026932878649892996) (lf 122060555845652) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9003074083391570215076) (lf 3359067)) (node (node (lf 122056529363086) (lf 8855401038958056620110) (lf 122056529363086) (lf 122056529363086)) (node (lf 114912724082885) (lf 122060555976740) (lf 114912724082885) (lf 114912724082885)) (lf 7315693645) (lf 112155286536197)) (node (node (lf 1532075) (lf 936838890701586468) (lf 1532075) (lf 1532075)) (node (lf 8855446076609906966672) (lf 14899789894) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1728691) (lf 1026933971449659397))))))
set_option maxRecDepth 524288 in
private def p20713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0c28247018e0232a2675c51b0b9933a61ac839299cf1a5c333c66700b5339634a86b18e8e1ac235ac70b0d69338e08980789967197c321472d8b36190a2aac5b30bb90a06396855484ff18a42ff827f050232cc23e46598cb21d42644c3d10b9d197e3ae865f0e9e3222670c35b0ae5337e05a83c698fb187c3808c7d1951333e66786f698fb31f437f4cdd8ebe1bfa654c61f08d2119c2a58ca88c9318743244cdb862e306a389c5a70c9119462d786508e03186c3ae87610cbe19643a7870119b5197632e871299b711a4316c5470c590ae631482b899b3046c0be46538c52194a66bc6290292329266ac11b0541334e2c08cca99a3046c2214ccf8e921d8a666c36506c200aa665c61d0c5a3254664c61d0c121684322450989be1422663c4e30b6e0c5c28b4cc583da07a427d4cc389c6139c0e8472b8cbe1cac2aa4cc1893e136a65fc5550e9e1d7c3954cbd8cba1c1a65dc581197318743168cb78e9e197c37f875d188932d63a9870099670d9c015435b86be0d6c01546d98db21c02658c13b18a130ce1628c32995f0d546114cad8a36141a655c7250ec532a62f28642994f1394273802a987718a461d4ca5881a12a423e4ca38c16190a650c7570dab1ce436a4c9f8b9a32763a887530e6531f632f8c7c993718743224c998e9e197c3ae8642992f065c16c4c9598ee1d72649c5ff08891c963a4872499230c0c28446f98e4e1ce437c4c8f8aaa1c1439c872c8567159c2b182b2991b187c0fb82cd0282315662a864a9917050462c4c898c3e18c2643c5490aa6173c11983a4990b101c2144c838af2320630d862c98ff1034254811b0889190e30e864298fb1d3c3164c7b88ca0de437f875f0da531e637f8c778ebe1d3a359c2a300b61acc333c72f0ccd03d613e860101ea0a6a285c2df0635090e025850b0486074263ac03b03d206840dc4c738e9a1a4a638c40d08ed31be061818a81e303c40778600820f00e40834c6d89c6143c2b94c6b809a0b941ac831887570eac26483fa98d3012c0fd81fd03a1319e2c685870a7d318e2db8c6186b215ca080c0ed0201316e0fd859506ba15ca621c33b075e100261fc04d067e01e261bcb650b922d72364c74b0d91272e31289ca8c67197c3a786329853186c35b86bd0cbe19743a7870708d2151c31949cb8b7a1932303c2af0bd611aa2c5c6230b16181c31d4995869201e235dc5430a9217b415587410e921aea4bcc14918a103ae07581049237189c24a8c3690af01b4230463f880e112421446378b7e0f2a1ffc145028e00aa1a6c75f0d6d038e61489cb13e623641a68145028e05244af83ff01c618fc23784ab0c4e12dc42b885512f218dc48d4979859a2f8a31bc0b50b7e0f1c1e5833b0cb625e403c819504ce0f9c0c0824f04a212442b5829705a618dc3004979838a098c128465b8326044c0c0463f8956189c42b885508ea104c0158bdf059a246c05a85bf0406072412940e391b20d341ff86270c3a26542d3865b0c7e038c1e6897908ea10344da860b089230fa4bcc14912be1874237848313e2316c3a787510cbe19643ae870f0c8612ec3058447189a26d2071c34d0c7e26542d383ff0292257c09d86270c3a215c42a897908de120c4f882c118b631643a7891b0cbe1adc3ae86430bce182c15789b503ea046c14f843f0536165412f81c508b2116c2fe857300f2091c051819501c525e64ca83ff0292257c0a381450c4e215c42a84750bfe1034209802b06422fec5ef8c05059a0e8448d8aab039205c4150463f8292257c313861d08da310c3ae865f0e9e316c4f885910596318431f465b932a169c25b897907f20f3c1a78c6302e611b462184a916461d743b289b50cbe196c38686df0976109c1d14c6392f20f3c6044c3f8c8630fc25d4c5f8ebe1c3236cc6590ec10ffe25b835d06c611c42398979132a0f3c60283f987f201c41ff434d8c4e187462f865f0db21bcc3ae8c4318c611f41a6835d06c625e44ca85a7079e190c1d2860b014e26d4632c11b0305318e621861d080a10344da860b0892190c21585a70b5204244ca891b016a060a62fc61d18a2257c3a78c5b13e2317c630c61d0e9e316c30189f098bf164c16586270c75316e1608630983b307423e4c518c5207fc61dc2c5056d30a64f988d91852257c62882bb058227c431186031875314646c8c510cbe1d3c62d89f118bb188c3018593059618ea62dc61d0c61316630e82cd0b5207dc3248c55985e0ab2614c9f311b2314432f874f18aa30a44f84c558c06315262bc0ff0835315613c8629058e18ec2af82b298a70b2c16a4c518eba1bfc30e840908ca119c2a581410c86257c3058279136a313e08d829a989b046c21f4c4b889212ea624c4e109f1311e34087470ced11ee313835d08f5311630e85a706aa190c2f284649887187425484ab136a265430585a70c8531061a18610987f307c3864c3d8c0618f6311863c9877164c31d4c398c4e10342538c3786c611d261ac627081a129c1b1847c985318746148630986718a413c82b29863187432485410c5d30be3b086b98ea61ae2616c277055530ae1e784ba98530b0c46c4c278c3a1bfc380865f0cb21d3c3b0862d0a82190a612c6250ca1308e30f840908c9308616f83390c0a0bf260fc75f0eb9307620984150055306e27185b9039e145a60cc2e50641) (ReplayFast.packedGroup 6 0x43a085c041021502a601f80a8815700fc05541bf808606fa0dec0430379070602181c0860f01141834309808a0c22182c0450609191e30e86468a0f137c28346eb8ea61baa334c75f0cd11bce3af87208dcb1d7c37940118e5e004234fc72f0d3d19c639786708cf31cbc33c46cb8e5e1b92362c72f0d951a763a3869c8d031d1c34046ad8d8a1ab2378c7150de11b5e38a86d68d1f1c5434742818e720a02385c7390e6d1aa63a486a88ddb1d2437646c38e921c621abc6c306ad1b9e36186e68d9f1b0c36746d18e161ca2360c70b0d811a8e38586a28d431c2c35046558e9a1952363c74d0d8d1a1e3a686868d371d2c34d45ed8e8a17b2335c7430bd919a639e85ec86af1b441ab405b8cd6016a331c66900b51986331805a8caf198402d40118cae004232ac655002132b6179857f06f6025c11581ab09e9315616685a90c3a05040fb8c5498ef166426f8cac8e27187438942ab8c420aaa158c62105610abe31082ae88d3187c23444658c3e1192233c61f08cd11ae30f846a89e3137427844f389ba13ca27ac4dd09e90ea602683a88c4b139463b45af8c4a16ba698c4e31a6121761f2885c8f53161c3d44d0583f63412328c6250ca1090e0f58242998b1384662450b809a142a652c5a7194531c63138ca49833189c6384101807204020e8c04b03a10c76026831c86430134190431b809a0c6a18cc04d06310c7e026831e8c9f013460c464d8c4a193a314c6250c9911e6313847888ef189c23b447d8c4e11f223ac62708e9029601b80a48353139c0d442e989ca0ba2082c039020902de02380b68a2f138c28b40eb807203aa081c039020513ee27084fa8a2b138c28a451389c6144a288c4e30a2106e601d81b885f700f417d42f9807a0be217ec03d05f90bfe01e82fe856b18a415a42b78c520ada27ec4e109f913fe27084fe8c77188c31d46398c4618e267bc61b19ed13e62c184f89a6b162469e4cc38096330a610c03d18410b9e18e84e505ce1802696c40f082200aa68fc5a10a0d0ea61d482e50635347627181cf1a9133de30f8621129933be2d884e30a4e33da325c5a50c12192a4f4c4dd09be27a2626c6090c1626da608c49f18992dfe6088b7f09da2fc2665cb33029e292a5a8c43f15db17cc30a4a5194a22bb40ab8b5098ef0cf41a182e898d3117468f4a2f829a055c5174a0d8266185242ec5b106b20f1a423caff02ae29823d4c5b107ca17723a8c11305351afe2d8853b07d2175a319c6bf0d8a3502317c61b0c65017669e805c898307dc1668d5280bb28346968d570b5e353430d803d09f201743d687d310a209bc16685a91a8a30b442386bf0c121b143b4864a80bb15f430d8037007601a402e826f044e35142b38c6905b2177414c8185079a17d430a844709aa1ea431784c10d6f33bc3a8405d89ba16bc6a6803700ba006401d806900d61adc63b82cd04de34d411382d91a8a14642b3857118d2217414f82990b4a046c0b6816502d617d42ff831d104611f430a83cb106a111c406840b1a3931de2d78037007601a43f0826f044e16a46a2857118d20a6416c87d5053e17fc0b2860902da11f465987c68d6f15f42d78d4d006e00ec35b85a904de089c0fa8c7704de35146a68ccb0fa9355e01b803b05763556137822c9aa716a463bc61b18ed1ade01e84f90d6e21426a6c05d00d2005c035801900ce35326a8c57d1a9f186c3174d4d84f20a6414d8cc303a2149c2d685d70c32144421b846107d60c626a5cb7915d60a345db46318c3618c2616c1f7185935262938d309a8f08342b94d458a4e350e2d685d89a6f102c2334c778c5e1d7663b875c8dbf1ce436f46b78afa186c3f087b703ee09dc15586338c661ada696cd3d0f6a34dc293885b141a169401b803b04de089c2b3864d10da18246964d418ed2332269fc26905b134f601b803b04c207ec1134d3b84de0b6268ccd1900b534e62d883eb0bad34de1378d348b5f16bc3264d35806e00ec2ec8567044d34ce13782269a6316b428946ff8dfe1d7c38684ba9a5f16cc13485d889f3138427c4d2d806e00ec11682bb044e18740fa81ff0fbe0b3432582770ec21ae41554d2b84f20a6227cc6050a6213e238dc7390e3534a62d085048ccb1d1c332805a9a4f077c3594d258e321d243aa4d238866348621b81808df71bec33ec74b0cf9347e22f80788e7f1d4c39f85ec9a3b0c0c37c4d1b831a344668886809a33343c33141918d2a064268bc12d0d653456072810c98e7062c336cc730cd90fde22f83f700f11d063a487410bd91a9e3a986a69a271a44339c74b0ce534463a386948df3183421486f90a09343e3a6866c9a1704e406e80789a13037c03c4a0d8bde184c29d86151a16283422b8d08941b118450584c314193436336874d0cfd342e2f7861508be342650586270915214e428885300f1341e06a80788e0f182c20584670e0e1c5435e8767055a15343254c8d8b52182c646427384e609c403c4d0584c2340e2d9824e8c5b18b46114d018d7e1b143844cff8c4a16d43264c5f98be1bfa67ec55b0aae193237bc7490ded1b8638a86e099f7038403c46078c4205043034cf98d8a1afa393c7390e4d33de18b85108ebb1d7435b86458c3a19142f382aa99eb0d343a74cf38b9a09541254cf188161192677c7530e1d324626f8c9099db18242d086429953)) (q (ReplayFast.packedGroup 6 0x26a3bac7750eee01e2653c5fd05352aa61a080db070e100a319c2cd0c661cda550c0db1c192a766b2825a952b036c1fd4a8b828e05146534a8786aa11a24fdc0e10801010e020804314ed10e62ab855f049d0a5e2c78c488087010c5458a95052e03ac53a860518ea10e24fcc2df05f910e61468a86852f010c5458045154227ec21c8437067a012414b86130a1a0b9a21cc0431516011455089fb13f22a7421c8df0953b2aa40218a8b008a2a8472f8747153a105c0758a749cbf14343084e5d84f20a6a72dc595045509fe09b8100840f0124023818283370524103819a84130d7423f8478833705240cd82b8840f17fc13f419b8ae2081c10486ba8333136c0cc819b1cb214ec30c4e5980f214f430c4e578b5a149c2eb45918b223202163c5df03560b1a72ac60b1b1136766ce8d149ca735e43214e5188163932727ce4f0c32117422f85e184e6177e2f085570bbd393e26486188e7b137c39e4e4d990231e463d46ff8dfe31ea725c7410e06308a724c7570e16172a13fc47d06d209fa723c40d0879391618b843c832319940c84d8d8a32172a66bccd7029215c415c4d6f8b36190c631c5791b19303e2718c6297eb2fd46b78c0e9c8712a42454e418a4e184a71fcc1f19d938f61ae8c70986707fc6194e3b8926306271cc49319e138de62e887e9a4334841e14d7d86a610242bf82f31af919ae140866a8e9b115c30a44a189421d326becd7d08c938d638d87049c6713bc1ba8e318dae1c72717c5250c2d38b61818ca50eca1b7c1d145bb8b7618a21fbc30307ed38ae676887a9c53166c2bd83db0b9533a61f18ce89c4f042414d4e25857e353a711c0e313b938862008527063d0446012801f0222374a70fc0bd0315387613d81cd053119ee367867a9c3716e4125439d8aae15941cb4395873a15741ca439187220e0c2b94e19848e36a20dfc503037d385e2c784fa98c30bf417c858d18c1385633e810a9c2700bc063865698cf157c2b8839887930cfc2868c6718c20c6a1e1c3c30791384625c8c0e9c1f03842014e0d8716100a705c0db0801003e085800f037938262ab8565073136a62ca8da8982f172460b4e0780ee01bc2004e058a360bd264fc579193d380e19586649927046c6498cd49c0316e40e785129bff077c01980410246199a6fec12b01ca37ee213810c9bf30ecc05b4df78e4e19aa6fac0f70c0106960d281b89be7108c2304df1852e18026f7c4f705f937b604380a48d331a6c34c4deb85be1d1c29282fc9bd301ec055809d1bcf343c33a4de584fa00aa331c6630ced1a260748143021a1a043444645983e0d343224de3993630bc1554de186c612ac23e4c9f993e32026efc68102193776206843e9bb734942774dd98bce0aaa6ebc0bf017a2d126eac08101551b4606580c114f5198e340810a8a47198c36885229ba734b421f474786721d1a6e8c137020d373e2248dcd81fe372e203841a9b9316a464d4dc781fe0a420f0c1e10ccd36f613c8dbd0c510ade15b85670c5136962bf8da49b8b0d4c1bd4dc381fe107a6e0c5a912290a860e782a09b7f152c232492992660f3c4944dbd8ace0ae26ddc4471af536e62c982cb0c7536de2db83170a2136d615f87369b670c5c60d891e9b631c4c49942c78a3213c2159c2c7056633f431d4daf8c0618526d6c27b03a136ae0fd824e9b5307ec2b94da78812119a6d2c2f309e9368e1aa85ab074d368666685729b3f1bac3b04d8587c60d642db8d848a9f153c23246f58dd61bd24b9c58112e51c1e0a087069b3b16046af4d9b858618c26ccc6690e9d339e673818a9b2f0b0c15e8964856717d415986289b2b0c4c0154d938b1e13fa6c8cd5318f21d126c7c277055d36363b086591901362e2be8c809b1310246134cf186ba33c26c3c3e308fe13626c2c3170781360e30584490e1a12f26bfc5b51849309e3168c2708ca1d846bf47498eaa0c043a4470d8e1e1c3432c8c1f1b0332042a086429aff152c3214d7d8e0a1c6c2774d7b8a3218426bccc951a9d35de07f82c3083e35d66a78d738de21d626b8c2df063134a66a983cf0b2334a43ac4485890a16425aecb5d16b20e845404d6f882e2c0a6b6ccb508c935ae1618d4e85ef163417b8c489ad3180c654834b0c29359e21486f70e05359635186629ac7357c2344d6181e2040a3a9c57f0ea5357e63c8d4e9abb079c0ec87388c5b32d432c862c9ab7195433a4d59821a355e33e86568b23164431c4d5584ce098c03c4c5f98be12f26a9c5811901353663c86309a93160468a8d4198f2320269ec6df0e0934de2c8863a9a53197425d4d1f899e11d268ac40b06a61192678c47f08e932a63018612990f07cc29f4c7b86aa1192616c26d04d601e260ec6ed0e05097633186a304b91d7e20684748ea70bcc27742b183ee0ac23a6c5bb18491d2e36e87498dee10a21e1c56507851d1e16f831c8e8b0d4c61147438b56321a37cc61f18f50fde26f86f887eb0fd41fb460786a6181a383c6210e0d18b630d862c8d77189c60e45458a8a1aea39ec60d19511ce626f8d1e8c97187432547378c4230b2397c0411a291ca626f8d288e4316246aa47198c3a34da38ac61f19e10eae1a383aa855b188415644ef89ba13ba282c4df0a0906c601981b085eb00d417a409f805e027a04dc02f01350276017809c821b0104086410f8082) (q (ReplayFast.packedGroup 6 0x61416c4f3f86aa3cfa7c2c0b50301043e688810e9f070f341d24f818b12089a7bfc5ff1bca0d9c23e4f7d8b4e190a7bdc7550dda106a7bcc5951deb097c1134cd79de23bd423a427984f2335a7bbc7550dda315a284c5a10a1135066a08cae9eeb07dc1574f73858218c2299c2bf0a653dc613b8d991c49386e0fd825f1c353dbe2bb82809edb3d2c3aa4f6b92ea26341e889e29ed3103408d84a9087d379613d8de488f30d8c25584789ecf12a460c4c0d9602303420b8bf29ecb2cf40a68b009ec7189c2d98c5a98f71b6463d4f61830205f404680b68a6714cc39b4f29979e2f2420b8aea9ddf16cc7774411887e110c2fb85fb0822103c0268f289ebf2d84580815714c53d76258864c9eb71cdc48b4f59928e32bc4974f299e5215ca1f2c3e506b20e5a17fc34105fd3c4e0488f1298bf317c6d34f578b6a14427aac34305fd16f62de8c249ea71c2c3884c258962309227fc03d007613fa1ccc35d07313d4626f85a306aa0a027a7c6310eb71ab43ad4f4d8b6e14427a5c61b1e93101c7864ddd88ae377217ac4ed05e93d1e2f986169e8b0bcc7654f438bea185a7a0c34f05013cfe2d582809e7b05045434f3b8096013428b4f398ae2089a79bcf310f591a7e0de869f0d053cd61a983788573052415c4f3383420742798c58f09f93cbe01a802f06f9399603e80c3029e3992796c031006a107a15cc27905713cae2ce85cc9e1b137c78640f181e20412794c205040600aa793c3d11d953c961b18cde82f7046c0bd4ce382fe05f40568ce29e471bb420f4f218de217b278fc40d0c013c762498e469e37127c66c4f0f8b3a3c3a78cc08702953c5e0e782989e2b0dcc57d4f1381f2052a788c3cd07251b0636086849e1f0f442e54ee19dc23c1a786c60d0e8108ae2ae857104553c2e01d803704452d361ac839895cf0d3c1bd4a4d95ce29340ab8b4c86d705745a642e185c20daa644c35508d5194e2ce8c8885730ae42b386529e0f10247834f098e361b546564f0786a611aa782c08901493c0e2ab856507251b9e02d86e707b93c06026831500553bfe28d89f49c37073c70d4efd80923bee0238180998b33140e84cdf8b7e337a6b6cca3081635b43b04ef984de16242ee4ef7815e0f0a278c57d09e1105623b8479082a3bd61b4802a9de707340d44ef188260d9c23a4cf38b7238040e7851919e5304622b840d18213bbe0fd85890ae538e62068e389ddb0d4c6b14eeb9af2326a774ce2519ea36d2745c4df1d15377e08f8dde879307b41e4499589922652002c04500090b9e02682e68df30d4c37c4d1b81d2346a755c0e91d553a660908e988223019c0884e1f825a387a716c5a71c5904c602481309d0303047404dfb824a37ea6f4c0bb1bd106fe0ed81be9bd70d146f54d87892a361a76ac1f11da902561af80949d0b0d1474243bb86c60eea39ec5a30e79375e0608dd68da303343684d5d8c12357239cc6090e711cbe08f872e8e531824394486f986621ba73cc135020127e60698e78808700fc0214339867227e2735c0cf1cd53b9e1a18df09ae30ce46b843a986760ea2285c3390a153b962df80b504a514ce67c875b0c610bde29982f69dc705042344ee19a020aba76fc5311dbb18143094edb8082049433241b183b613b40cf81b09db3181427d4ed7895e110a1e2c5bf07893b5627b81b89da7159c2b883ca9c43036c1c58dec932b0ebc2198e20844b155c2b3822485f30b8417c409383e62652048c093012215ca768c36d1d3d3b3e06f84029d9b0edc684c0d507f504c60988d089d970d3c1ba4ec9993a173a331c33b063509466ea80e90cc50926128856704913b1e2928e009d8b1da43244ec38a4e1862760c59507253afe3ab871b09e93af62fa829a814315e471240958142080404a475f89521d7a75dc4ad0c9937d618c808b063903e607c8df49d7301ec75c40ef81de313a75cc0bb01393a5616e8e949d6f0cc43334eb5833e06f2759c035065a199a732ce6501393ac619e80789d0302047404eab805e032c09080411d553abe19d83b306313ab623684889cdb036c7364e99829a063268cc15300fa031c68c8e989c07380c33b8dd49d57199c116c6830215088e111855f045937be0138dee9d53198c73a4ea7827239fa752c46d09153a8e0a98e9685fb0d1417e4ea181ae029274fc2df06720be274ec38707f53a6e1a184609d33031c1b9809c9d2f01f404e4e95864e0c1268dc1211a360432749c12303ce1ad608582a30d6a1a12748c07b017602aa747c5310b061762672c18b19ca0a8a746c085019e0292701c0451c050bee17082fa9d171cfc39185089d13002404e4e8787da31a2045c5b70a250226044808b0ae5377e0728dde9d0b13dc17d4def868a37ba741c23d01513a061d080aa9cff00dc06b8078875b0eb41dc85729a73160c69c43bb895611d2122c3bb077e15ca11fc23f048a15ca73ec033024a010419b81e09cf7008c05b485780e2215a002c6c50cce00141824e79811e08fc05b4e7786720ef46b8499581c2265273ac08101511bfe20486fe9ce7047c072810a9c2b38540c54e71807600dc1154e6f80fa026a736c38b014939ae04280b69cd304d408340ed81da0412733c0bb0ccd3996336818c9c2b38543484e638242043212ec0c904b9398605783c69c1b102c2334df189c2139417e4d659a1e) (ReplayFast.packedGroup 6 0x5046c74cbf89ba3dba317c4dd0afa32fc6a8437d8c5e0aba1bbc37d0a8e0dda791cd531a4a369278fccff03a13c5e2bc8d4e9daf15fc6a74c918b463242730c59b1ca538d61b382e89bb3182c7294dcb83da0a7a6d7c0ff052936562c08d6a9abf189c78f4d3382fa02340c043e787ce3982156c13b055933c62be8d4099ab15f47e384ee99430d7423f83928ea732843a942b585760ad2650cd251aa5324e1ae83ff18e11b6665786d91ef9323e7d48cec91cb169c2d488e48e0305043804c79992a1922632c5f505310b1e2248dca844b09bc163822498bf1924323854d1bb1315e0fb8f3e988b357c657470f8dd61c3a612c407184930ae20482f3083d08962c482250bb93096224841897eb0c0428d8728877712441dd49638c163ea4321493f8aee0bcc49f8d5292c33ea4652495f991e32ba4adc59b0c91254e28d873c92930f5c64086b7189524fe6508f2692631d4c6928d4e924f11245d243c78b6e07341e383c10166365247dc36308f923ae1ae847c911f3c1c63c8d528faf17d478b475d8b5207dc16682c10eba3dca3eac031006a10823a2c311088911ee23f847a8e2b125467847118b3a167c47d469d8e8a38d46d24639867a0c720e1cc5d038518de1b186368ba733743a24485895a1942126c3cf1895070e4b0824d12a6070c49f844912c212144b181c3127e182c2e98d6f12bd174e4b0824d12a612144b181c3127e182c38684bb079a174c3a78d8b12b60f34298862d84de177a2e9c48512c6070c49f860b19ba307c65286431262152c2d4871511d63c944a44485890a25822c8c3d70af21642242c1c3127e19342d78ebb0966257c4a489310af23942126c24d12c60c2e252864c849b070c49f860b049a36244a4424d911e09344938d530eaa1bb42c081c3127e101c185895b09070bcc6bb430b838624fc20380ff0836111c132c6050c29093624c847f1825070e126895b0c0a0c2c4a4888f0386120c4a98caf0e061bb420480ff0836111c20f82eb049a256c270849f09f2099431180f117e90c2e2418c1112a50936185848312a625842be826509ba3d744b1861d0386093465c8d8b12921d5c71c871b0daa249c6d2834f1e820bcc0d581f506f6162404b8d32890303fc1798af68617180c2418953090215d42c2830a8903121431c892709020bcc447894901fe1d142048f230e05120e2e989610386093431684470d3a25242418927069e0f3c61587110dbe0e8c1808c7e8d3b18b422381c3195e102438186ed083603fc447462d8ba636bc4b045d3838609347ae89630ba61d543a786ed19ba307c3218c450bca25247b4888f088e315a2e9cd9b111d070e0e18930887f1924316876084cb09944af43a9992a354a0e1c11b095e1f543eb81c31926335418885ff04fa09ec015843f0166060c0c0813b07fe06144a483a9032e254a1d4c44718bd070e08d84af0faa1f5c1d481c3189e17fc13e843f088a111c188802b0166060c0c0813b07fe06144a4819718be254a1d4c7d70faa03740e8827b189d037608d84af016a060406e83a9038a2d44208c13900f20cf41f7c34707850ea62578c9319aa3b9418882051bc9037605a85bf01be03747c6426592c215e4132430b84ca180c3a6426592be258424f824d032e115c26d83cd19021d5c38585cf04aa0b62126c24d12be166c2cf89630b7a23aa126c597049a23ac2d48c2512c509362de89630b4e24c4126894904ca3c92126cc6508c60934012c021004a052a126c24d0b7a258c2d38931016a12bc2cb87d50fae046c0c0869d061609941e3857106ca093c6858dd284cb16f44b185a712621f5c3ea80b5049a046c25781810d3a0c2c2cb83ef075201e40fd8139049e174c208424d8b7a258c2d3893104ca07ec0e2824c98cb16f44b185a7126202d42578c648d3b12bc76b83c3068e04e41f78078801f1a0434e800e9f9301ec0544f9b974a2b6420b8b9e8d573e6c35544f189e23f1e6928d8a9c3f0d4c14042f586620bd21b5c15706d5044602f811082a3054470f45098c1214226eec4931bb90f962c383e49e4b12ac7924ef384f63bca48ec907123a0c0c47c4847908e2d7a725c4090a9e353c2a185471c95154638187090e8233e42a882ae9f8b04cc7b040758a863892036c07500d918de05a863680db01b41fe4fc38b3a0f5c2e54fc183ee0aaa329c57b0ca53efe2c48d2e88f3124423c4fbd87ae173a7ddc3db0af6173a7dcc59b0b95316e31384e30b72316a6d0c5b11b410f661ec83a29e8316047a04fb786c6125423e4e45895e391263dc0c919cd155663d8554849b16fc1264fb5816a097c7d9c5bf1b553ec60fd85b304c2092a10bc3f3042d093605a824c9f5f0f5c25d4fad832e13622aac5a71935085e2c385548417082c10b85729f570fcc2ef4d85893636127d4cc951b150a4607f82bd05213e9600e8fa49f4f16242ec4fa580be040a7d1c4dd1b32362a57fc0ff15fd3e8618882e89f3f166c2d3898a8a9f1d543a7874119ba153a7cecc9519493066206847d18320d74248475f8b621772241c35d09061d7a7cdc6f108351c6638c8f998db2328a7cbc59b19451ea613787a89f2b10d414d4f9384ee0a522aac2690aa93e461668dc89bc70b342d481f71bc5119620d8c1d08c93e3e05a85bf1f1b337c7c5c571049d3e2610282528b5716ac1a7872a9f0f)))) (q (q (ReplayFast.packedGroup 6 0xfec2ba8c068efb132424d84750ffa36443f245758792126c23a83cf0fd233c43fb44c98792126c23a836d0fee15f4264882f1a82201a264c49b0c561df21e4c49b096e11d43158065006e00f403585c307921004264806500d6170c25b83c9080211d424d8c830eb219742bc862b007a121c2ba896107b62fac20b84ba8aeb11d424d87e91a821f921e4c5db0936320c3a78c1f1f2e1d5c38585790b360f242ba85190b960f6c3f38ced19b61fba38ac49b08ea1c522bac49b0c5612dc23a83c9090e176c641874f183e3e5c67685750e2b203c6c887e68aeb019403584b70b86100c2578db7180a0f6c3f743c98bb6126c64187570e1615e42cd84b708ea18ac01b803d06b202d41e483cd0b9e095421c848b07350f2605a83590b7e176c24d8c830e9e307c7cb8037003200f41cb8cdf078a15642ad855f095e3b94676881307923802264c48b0729120e22b87d70c2911d624d8037007607ec69a8ef50aea165423a84c910321c543c687f3080e120a264c49b09920aec42a8f1688eb00ec24d862b006e07ec77a85950aba097c20684a908ea11f42488ddd02e210e238acbed0c0a1c523fbc7f7109213fc3f947f7893618ac01e84f900ba161c3f6477d8b0e017224dc039006e00ec01e806900d6126c3c880ff03f634d42f78e1b1dea2184426853f0b2a1df43fb82f315e932b608d829e991f166c2e645ef807600f42f7477d8a32146c3be48558bb61d3c60f8ced1c362152643c1fb19e521562ed88131a6a3e5c42a4bf58bb6166c2d0882f1a3a20aa5f6c03b007a364c38a4af183f63de24b0c039006e00f45118f1515e125260208d5890b700dc01e8a6717ee0dcc605477d9c02216a3a4c5a71ca517662ec839a8e2b34d442446cf8b023bb22edc9cb0bb517c62bc89488bb7176c3ca45ef8c0a364a2edc1fb01fe00e401b803b007a097c57b82270b1e16542b888508bb30d64200457185e61fea287c07b0176379c7e444ff8b1a181427f44c984be3c2a24dc2cb03f6164c738447b8096011c2b8856504a5016e16e805b0d9e37cc182443d81aa11ea1afc1ed067e143429f408f876610f405b850f06be023c2b9447b86760ecc1fe443d81aa0cec1d98e7b06350fce017803f1ccd0a160f5829e8507048470a42259a22062a0ccc199110e0a0c4428285038636dc3078199110e0a0c44285f3050a39140e141998332222c2248225112a0fcc4488f970ec2196430186051126362c44643f3844a22543058283110a16c43018605050a224c44681c3080e362c3a48fca850f1d543b18d8085070a0c4438225112a180c302889312c22232141c199111617c42f78283050a070c3018605112622346948cf10b22362c441888911221d641ae85ad0a4e3f2c2c3865d0ae6308425d83cd0bb6083c1cb4285844a225430186051126323c4464283888e180c3028893111a33c47b48888844b3aec44485bb110a180c302889319e222320ccc199061622520ccc5f30c3a180c3028893111a15f426e81991122166c1128885127e33c444188891c7211ec44380ed0c16101c6528e530ec61d04141828515c10896301889303322244302888d0be6089438a88891caa362c443875708ae361424d872703862fd421e42258c3a220c1798f230ea6354c28c851b0eaa070c3768db7110e182c2038ee7050e3e8a0ccc605111a137430188930afa187464388850b4e06644448caf06aa311438282bb0e361b5414081f50b12089465683f31105066664388850c0a223430188930be6162413781990bbe17645f685650992347a0ccc603112618144468c87110a1df43bd860f17da12640cc4c878b620fac77c4bed8afa0f341f988830c320bcc6434be79efa2212475c49111d6122a331cbed07422f9a07dc03701f5016609c8e3280af015c02c8fe889cb138c27286629fd33fa40864fef85ba0c1234fc69f02153fa634186c506093a5e19586668bfb198468785fb829e3a5a07dc4e709ca011c042802b0bf617f40b5816701f53b9e203841e940b28147738fee9bcf379c04d4e33868e1182643c34f0a3238ca2b5c2690ad60b62270c4e109c617c464386129fcf15e42be89ec9d7f3afc16182bd12d13afe47182bf1129330e2be8ebf1b1515867f385610bfa330c16c82990ad63fa22b0c5610ab2330c2ec49318afa24c27f8c1ed03a13fbe2f88614998717f4138826919860a6277fceff13dd3f9e7f385f10c253fb609681890d653fae2cc859d132d3fa60f68cc28ad715842b58fe9194d321e30a834b190d3f9e2fe8fe705313fa60b5824e9fcf138427185f103da18541a5853e9fcb0d1c20040a78b66029a7f1c0ff0f293f86061812702ae062a7efc5791ca53f7622083011fb1341e1a38d069fb715e465c4fd999da32ac2844fd79a9a119a57fc48b15fd355e1988d569fab163c2928ed89fa714ec29e80789f8f17cc7e34fd187c60f0a02fc06300be1182716c34f1c5935b61aa8d6c9f9f0cf41a383c09f9b16c41b184ab0781105677883ff08293f2e29385109f070b0c78b45dd8586366c3ad8294814f16241308d050bba029c7c14fc780920134222460184f61802044c0a50b120222344c1250d113ea6257817c9d630134758425d83c609727c6c5ff0ea13dbe23684869a7b0d546578d3d074d32262058c8899231834648436586ca02cc1e54f41857a) (q (ReplayFast.packedGroup 6 0x3d5c0e887af0a062d9a097c03d17dd019e071803b007a14642768f368033005402e8c5d00ce218409783cf106e08ec1778019093a125c40c8d49105d0066032806b00ba00b41b683fd002a004c07180b7006e006401e8d7f063611d41b98a1a85df005401680e3002e0064034806b074208f42528d7f03a20c6c5c7423b80ce017409783cf106e005401b803d094a294c1b98bdc825f0174032806b005a0db41fe801301c602dc552806700ba317443085810c360194035802d06da0ff4097823b140e16ac3a78c80825f017462e88610b020194035802d06da0ff477487db0f1a0b0c1628bc680cf0194035805d005a0db41fe801301c602dc01d83d100ce27f44ff8a8316f615ec11c823b0ca616ac398406780722bf41468bbe802b00b402e8c5d002a038c033806500d201ac3db886d10ce20342cf861b0af204bc421840107ae0bbc3fd834f1aa61d5c38585cf09921f842f781f7197e214a177cc5d002a21b42bc80e30f6e167c01b803b007a320c3ab870b0b9e09542ca85da825f005402e8867005a203409787570e9e0d343858c5d10da15e40338065007200ec034806b05de0dbc1b887fb09fe11fc42988350f2a3f8c2048d7709da2b421b8cc5d002a21b449f85ef10a10dbe00a805d10ce00b4406806500d60dbc3fd83fd07a2301a1b7c01500ba219c016880d025e1d5c385874f069a0bbc0338065007600f4034806b09fe214c5f984ed17010bbe62e801510da15e407187b70b3e00dc01e85cb05de0f341e883950ff50bbe62e801510da15e407187b70b3e327c2e584c907a21f843fd8277057e07dc157847f0f2a050441a412f802a01744338c5d10da3e0c3ca402d802a038c2dd87b718661f840fb8c5d10da0afc13b805d10ce15e43ca802d108638943aa874f0dda0d34157813b028220d461a88231fc60b1a016c5bb002a0dbc3ca80e30f6e0174433825704b230cc3f081f718ba21b415f82770af21dcc01684810ff60dc43aa874f0dda1aa466e834d0c0e0abc41a813b1f6e10147f182911aee106c09782ef0d650dbe00a80e30b761edc61987e103ee317443682bf04ee0174433806700ca01a40358567108612043fd83710eaa1d3c376834d055e04ec0cb836f1e36163c411885307923f8c773436f802a159c42184810ff60dbc1b8cc5d002a21b46ca879486df00542b3884309021fec07187b703ee1d5c3858c5d002a21b42bc861b01c61edc2cf806700ca00dc01d803d00d201ac2e785cd0a3213f44298cbf06e20dbc52b4481806e00f41f184808acf317400a886d0af2038c3db859f006e00f471287570e16173c1e683db0ff612061ac84808993095401b803b0991144e28c8f3088eb198c54d43c9802a15c2047c35512bd005662e8475007200ec00a83c915a10056047805d0a2600544308c330fbe1cdc67c876912b5144e00a856687930a2c1e44475802a023c01c851304aa3c2c16287910fbe0b3423a4513802a023c2b781f70a2515be00a805d10c217bc4268577007200f42b78731191e13b457b828d177115be04785a9002a30cc3ef82cd0c8a0a241e44567859a144e61987de890316541cb43c9807200ec5b9828f15c1017601b803b00ba1c82115c5850c0618ea02ec2cb00b9088e13b8de2811f038c00a8c5d0f6900562408575002a12041e485790b36126c11182bb011e0d741ac87c7188a1ef2047c3c90902166c11182bb1e2e1d5c38587150af2005424d87d30b2a038c0328037007600f41cb83cd0b96173c28c851b04aa070c11384e30ade159c3bd85130a2203fc047822b04723bac2f285e71aee13b42ee422b807200ec01e8a6909da29ba111c5950af200dc01d803d044608ac12a8397079a3b24641471589fe120200ac0e3002a17bc3d640158902038c2ca8799079215e42cd8037007600f405087570e1600547dc85cd079a09542edcf39072d005607183c90a361ebc28c879901421d3c1a687550dda1d5c38584810b2a15e42cd862b006e0054009803b007a01ac2ed82550b9e0f341ce8395072e1444115835d18d60b440a58f1b0915176e13b82bf0b2a038c0338065006e00ec034806b044e07d43ba82af01fe050409d85dd0f4a13b471e8ee70f3d15d601b803b03fe0b1472d44819866038c2ba879b01c6019c0328039007a01a403585ef0eea12043d64575879215e424d85db0aea0f242bc859b007200dc3e58d530eae1c2c0cb87150f82101c16c877b04aa03fc6bb85cf06e6289a38ac1971e3604ec4478c110f8d176e1e485790bb515d61e4857901c630cc2ba879b0bb7126c3dd45758792019403585c3096e100c31580e300ce01a42ba84910bb61dd22bac3c91866019403585c3096e100c315857509221dec2edc0ff12c115d61e4857909351326162822289370afc26044838b5a3f2a1e4c62b079201762c4805c88eb03fc57743e5859a36d21e4c0e30f6230cc3ed875d0f19038e071803700762bc2071c3c901c6126c2ed8d891caa18246c887eb0fce120c3f743c988ea1fa423a8bf501c6209c24d85db1aa61d3c60f8ced0c8620ac30587d70e9a203a071c3c90bb6126c23a8641006e00f4264857507ca20bc72a8d891032182466d80e28aeb13241e485db093615d472a8d891b221c5430487f319de1fba2bac3c908ea34d441744c9893612dc23a862b00ca01ac26484870efa) (ReplayFast.packedGroup 6 0x13e0278e31005e00d43d840939a4a354202ac34107f9014e01980310f49013e2bb84f2800b1cf46558ca48007317400287c70f12317400180051096013c40d80531dba146429c8447080e024c02a8808812716841fb40558ede1aec223876900aa1ca418084a31ded015601a80310e461bac210405398ba00140018265109500160018789000a014c185884f0ee201544108457093e014202ac30b0c0a184c02a85790a320c2c0cb80931016128c14984db0dde0f341f186d51e5e1fe2049c03500621cf439186eb1dcd015628c85990c36137c01a8031088e115c4108407083a183437786e90e4e19a4283827503760a62029c30b109e1dc41fa8864800b1e24001800500a60154304876b01261f8c1048d6f1009082630285311f560bdc139845f0c31024e0498edf1009024e1d4872c80ab1e24001800500a618143048055012635bc01a8a0500621fc43cf882d0c4e125410486ed0526108440b84471e3a03c474f8af284131d546ca878a812701543c485a10c12186c26f858d0412024c41684090f5e1ba43768cdd183e19a43aa8c231b4e326c13a854702760aa46a782b50fb1024e1f18e3901263282104c58d0f1218242bc872d0ec61d8437686590f7633a41048e3901271d1c04942098af21e02049c4951b0e08240b38fd080ab14c469c40538c12137c3ff861b006a00c4029844708ae2044203841d0dd21b94334842b04ea389a029c76d1b1220a424a80518c2a17d430c819705b21d4404984da800b000c3c4805100a60c04181881108ae3c74002882880a7168430480530c32146428287230d4e1ed461987d080a700d4018844708ae20442038c850dea1072028c7890b4218243028051060632943b2872700a61412028c04f1dbe014440b40538a32184a028cc6319d9013e22b8264800b1ebc60e8cae80071e24001857f09ea1c7437882930afe13d438e86f10dae1c5c37984b7005e00d41bd83770f5a152c027805100aa014c01a80310faa107c22a85e50dfa1b2c00283df0a361412149c03500623b9a001c78918ba1edc3fa864b045e272c10b886b10be18242bb84f30e2e1c7c37986ad18ee06ec001805100a600cc01881bd05321a6c13a86af05460a4a325c7b30f7a129443586090e42217c2bb84f30e2e307c379864b18ee0b340dd8d2b0fb91c863d987bd094a21ac3b7849f0946206c40487c10e421cf23e0c7250ec61f023dec7bd0f8f0c2c43547bd8f66065c3de802f006a294c5ee838f070e13623e0c64b0f7b0b3461987dc8e43146439047818f5e1e023ddc7af08fe1e066a782c30f011ede019803519851ed60198031057e3e4a279c033006a146c27947898f12317442c47b187b60dda3d7c4091e591e9637686a90f4a3cb23c4c7891866070c01980310bbb09dc2ee47ad805e00d457343f584de005c29881b70bbe0fd430c47a58bd60a523cfc4091e5a1bbc36a802f006a16046e244f5806600d427a474b8c1a0c0c2d1835508161d2c1d140138026341a3cdc0131fa51e660098eb0882b004c20a47958026324a1e3c013078d178600985e08823004c2084791802636820cdc01303351e360098de487ff004c1ff477d8026335a3bdc0131efd1dd60098f008ee7004c6714131802604c23b4c0131d0d024e00980928e9b004c72c473780262a2a390c0131c9d1c560098dd28e23004c69646e180263552360c01318591aee0098c688cc7004c68543f580260fd2139c01304e518de0098ccc86b7004c1ad462f80261aea303c013187d00ae009802a80f3004c03c4601864a016a06ec01301b917f6209840d064117ee63c8f168bdf272c78f45db80260d1c67d45ab8246042a2c2c61b1c9500f6096803c850703a414145758c3618ba2b8c57f1e8915be30f8c5680d70f4403544e789ce18021f3c35907cd159e1928fee83ab075475a454f895618da207c40f1f4114fe2cd87108a5302ec7e444ff8c3e153a27ecdf118c10f662ce83d8852309dc14844c98c3e3cfa240c349132911d62bd8f2685fb004c1a581f31a150b8e17182fc8557196435c82771c4a152415543f1809a012420684448793320c1cdcc951f2d0dc6370873a81eb004c07a8ce086df14ac6a14085810a3a82055c02f0bf9003633c86c50156003418242ef865a00d4065812d0cc10b3e08586c1059d08ee08d844083c30a7c6d6829a825f030c2fd40e3806200bc50f406b869e16741d14069847208dc5c64067951e2a2411a8a9880cb0504157405d8046009c0a5403d829e31ba01dc0d51bf100e601981e0806f0494086402d87b60f444974019802601e40f98612802f160c2988ed8802b161c2d683f10a52175a009c019002a038c02e8017006e004c016879a802f00ec01e8cfd09f9004e02e801700d2038c00a8cff03a200e4009405d802a33fc02e806900d617bc29f403997ca08f45c94037802a33fc0338019007200b600a802d00ba00da01cc7ef0a361fb2009c0e30026019401680b7007200ec5428a73051a2a4a033c05d002a00643f9802d006f019401b803d00d6193431485570aca0e741cd84c50801006600a8cff0bde00b400c880300ba201c032806b06da0ff4034853f1002146c42d401981c6017400c87b107a2167462e87b50b020d3c032806b005a0db41fe8015002e00ec034812f1aa61d5c36f870b0746172c180851900ce))) (q (ReplayFast.packedGroup 6 0x272c0f0481995b22c142e48afc8fd337443f44817980e2ea42e48c1490273d945b047fb868e100a3f4c5c30b7612b425283f91026205c10c82130596121c3f48b5b165a2b1451c81530d191fa62e183f90ff61a343f4481785b2204e25287138c5216d42ee87128fd32df43f48afa9023034c00c480f95b21724582475f96962d1c0f1875e900f1fec5b040698c9220340a68afc80cf01a403388071735203661b8b489017090414f44fd872a319c1ac834309fa0b7c1e0400b8246002a0d3c27b034e0a62404c041163d1fc63f88a70900f08f45c3480583fa18ba401c7eb051e0a2c5b4480182ae1a322ecc5d907291ffe10d8d468ffb296c2878aa28ebf2b1451c8b4b16b62cb45a98b57025201143af47fb945e2aec0a78a228ff315e462247f79452055c55b47f591a20afc445406980d2019a3e8c7d3053d06960f781a518ea0a621b5cec10149056e0ad836b1589056e526815b02b2288a1b5c36b14711a7e3dc87d08d1b170c346869f07ae225a3f9c33d063d1fc60ab8a188fdf137426f89ea8fdb166c7f547eb96d62e541468ad68fcf049c67342338466143a3f0c7e70fc22b941468b768fd30a345de47e78fc20a2c1448ace8fcb15e47248f168fc704b467247e196e22b741478bb08fbb00c401a802f14411ef63de87dc8fbf0c9c1968b1a8fa31f44559812315851ef606487bc8fbb1ef406680c5146d17661a385d88fb712cc73546d181921b423d6c7ad0da11ee609387b8821f0484087818a8f5b03343d647d980f631bc6b286928faf02e420187bc8fab03a474947d3809607ac03c47d18252049c08f8b088f97032c5d147c7809601e23e0ca911bd2292a3dec7bd0186032c52347bd946a031c5a247b38f6629ec05d8a348f771eec3de80c70182283a3deca37017629f23ddc0c3019602f450b47b9825a048455a47b7808e033c03c46d19bae1b4454647b3818602f450945d98bb2100a3d8cddb1aa11ebe2dc8f3a8f5b02fc53e47a5870e3a123cfc12703151e3e05f80c5141d1e2e11c850e8f13011474b4787846a08e4535472b84721caa3c1c0db08051e062c7877f8c0a312221ccd2f04d210e23bcc0410062195c33e846108461cba3b8c5f905351dbe09c8e9a8edb19f4739476b808203346ac475f865a34622acc5590ad20e5a33dc3a11d0219ec2b343cf818e195c33286730cde3a441e7809c8eb70a2c1478b6e8e57062c68980a880af0b7402b400b846e002a391c14f029a289a390ca9107422e8238fca1d0742296238eca7507422be2389c9cb0c9a05b40f0450583ee141237ec34108051bee0b886e1049117560a58e35005513de2058d67195d0ff622b8cc08027011c009434581d20ccc22a4245841a086c122430787423a0433d830685f7036c1a08e9c848703842ea834907f9082e0d0824300960d1427b820b06b60bea377c13908c11bae30d8f708dcb373c6b98d9a8d5709dc07f86ab1b5d1b2e7cb8d9f058d1b0e2f686f11b9d034606880d305b11af6024804b053d1ade103818302fa034403c46af8a3238a20f6c04b03da01e2356cbc905fe2f32353ce1118111a7e1ed83cf115d1a36467889b07a222a2334c0e51d25192e016892912a900b6016892507ae2482324cb331672172459f464782821c6225ec1850979177603b807308c1166615e82228aff064c0ca879a8a972dd45d7828d15c5151e32185418ec614ae3768dce85570d4c2bd83db055611a228bc4bf0d6e18d2282c59f0e5513d617b82d88407073c1014455824a115437d8036855712fc0a78f3485430afc15542938b3a0f5c149425381d2050a0ebc5e51fad003e2c78ed88017075c007867701520024005869e840716dc28b8313016a094c10282030f1a00ac08a82a0887f149476e43f787ee2f8220ec33b076634221fbc4b708c6122c20e83f7045510763b38759083a317421f44f3895e0ad221fc4b71992256c3208e230e26191c32489990c1616a46d989ba883b10fc2a08c8087ef13d415d876712b6332435e8c5f0c8e192430583f709e6070c68e841c87ef16a41cf895b199212dc3208e2309e60fdc47644f585761d9c4ad86bd09ea13cc62f8db089eb0aec3b38cc90d7a317c32484f30386347447244f3896e118c164848a883b16a447288e719de23b21fbc93319b625021fac0af032a06021d4c1e91e650dee3a8865b01661e321bbcd330f190d966238e90862f071c2958d3085ef1d4413942b58b6e3cec6638317023607341b2871108890a5608d8c1b039e16e415083150f1a02c47c4429389763d4c2e54163832a064c03c404f8c3e387a001c003058a013a029c13b1875013e3c48c5d0576013c0b182930ef20a546b580530ea90a562be85790fa23b7c3ec42938f123174027816305763d3c3da4163857600bc019803110761e3c3ee82770526058c34686a905290a4e09d82930282206c71e8832852709dc310809389be1834132404f98ba0a4c0498491009d024e41d87c9056a1e0a027c78918ba0a4c1bb82bb07520bdc027837b0126217a1d4c0331dba0ea410f8b80875300bc0198035147e13dc52a4377857609bc2c483771dbe0bda1bbc02f006a15fc1bd871d0d861b5c3aa83770f5a35441e6875f10110bde3c382f70fa10dee2bf84f485ef212c15acd950eb61ed2149c03300621fd43bf85dd0f7109966e784071e41) (q (ReplayFast.packedGroup 6 0x2404f42e38242010439781570d063adc52b409d8ff60fe424480d5094e0602034c0c90242170c550836d070a01a41518a2680d3079406481210e5e1de433e83310d2231bc52b40079ba21ee45158b11018637442e18b290f660794003869718dd001e01786790f122c8400383f9083a0e7c7488a76800f19c4017836d070a027458e80071d6d015e6e888190996048402084230e5e1a0c034805717462eb40658335007204be10f8b6c80af01a426584231ba22064397867d0d22048402b87bd0e4606345d183d707b6214c0ba87c080d3132c21180031ba22064397867d0d221a0c018812100ae032403484cb008204bc60582e31d1a1224236818085c70e3c5fb8eb303ba087c5c2412f83ca17243c4866717f20cc4407838f1d3d01a609088270e4631ba02bc0031ba2116c22c842300ae2c342e1880d154201a451a8b2b15821cbc33f86831a1e19e4362812f01721e3c3eb8fe5070a0e7c1d98b410ace2d0a097cea306da1fec1fc80d5073e375453d4069966228f406280e3147a2b245b2872f023e079433f86830ef21e24687833116b23a8c7688b5480af170c22c80031ba201a45508423025e02e406180c90f1e3f942018a2b145a0e7c1d9838501d2291402b8a42825f000c6e885c308b201a4550812e8547062c112c6910d2619f46878e89021901a60348819044a03243e542258996108c436412f8da2000c2e1842305c60d841b6812f044a04842e187d918ba29e424582a3183104be58387b9025d0d862448c3507f10b8e5158225146504be639812e844b0484074822502190ae61eb88b0856f140c63742a793ce255c31989de85470edc44b424f8f1a0a6a110c59b0bf5084630f8f50830715f43d8417b8af23f0a007c539001d04a625682b881f70d8420740f58d7a03d2055c0c30155035e4c783d112ed019e0c08efd01e600aa001cdd1000500f60228ce680070b2c01e88e51ece170c22c845b02f6035c001816f02d603ec3db8e8d05c6088410880670c92215478181ed049639aa033c84907660eb42fb8444800705ec01e82cb11ca3d9c06b845b08b2000c32481ed00ce301c5808bc317522cf455682270252078c73a86770d620a8a001c17b007a239422d84590b862aa43c18849071a0e7c2578207030639fc21b81d31da6093c60780030abe2c045e18ba9155a2ff41538bf282f700f40bd82b708b2116c3db881716022f0c0f88802856f23940bd8813056e2d8444786910ce6010c6038b0117862ea441a85630062078c1ea8ce682f7116401e85c30f060e04705817b0772282c50487da82f7170c22c803d1c1612bc0bd4563967a3754556455f808a00fc54f42a7825202fc300417b91ca05ea149c0451011093e2b1856d079500f66e8803c83533dec31a403d92be06a4472855f08b6116401e81a911ca0e5416c816f02d60b8c35b403d835223942af81a9102e3824472836d007a1164633845b088e065412781ed00ce205c28c8c0717521fac15385c7052621da2afcc070fd61a320d4c8e50b860d1c33684af040e0b6409c80df00f21fec490816b01660ecc17184450bb217cc2ff87110abe184c0f681f103512486472866d0b860b6406f87fb06da0e7c3f582a685c72484309853905c624a2336c5c313fe225c1fc836d007b1e3c59e8b6116022f0c5318ea30cda00f24ffc34701be10024fec179086a05fa4cac1ed0495216e581885b1789258610f885892bf12bc609492986721112492ca6316022ab459383650e5d24862f98c210889239616c81691825225e06a8fe4911f1e7c0c5812d15bd00060008e6290db1cbc33e86910f3d219e08d81808e572f045308bdf155604b403d872a901f2fdc4078b9e84a7020412944fd969a38242ad84fc8fc7078c3f14861846e290242fca811bd228f242dc28d170521665808803178521561ac8ec090a7302460b8baa8b7f0a7c0f68612854f0a9c55643c58b7e3e2c1e24373980a29841b98bf0909f23442bc884e885b182c3218ccf085906de0db8b5a90a3182c11141b795f6055c52d400f836e003a427c8d310ee234424d888a909b2d84531814f16790a763e985f50539212e15e895690930d1c26a8e0a844f03040668a90836706cc113402d805a1932417c0c5018e2e8a391c82f10191b4639186d1157d1ece515815715711e3e3c787b29087215c7f24837899e0fe2195c33106562fa241ac127025a2b823f5cb3d1602054c53147e98fd21faa419c9cb03a120be4138157103100b6252802c905720ac16b482399fe372c411482d82ae292a415c21905b100b62ee8cff005a05cc411482994ba055c57e480196c2298c60388011601203e2e48bee805b129401685c310ae16ec7f24803851a2e023edc595042215ca281c66d025d00b601684ad1396140c3ed8c5d0c52122c401876f1e05121e2438bac8c93122c40b4069901a1924034814d101d200e3148179026611841a18d6909163c0a281c02d0bba33fc314839d0686140c23047e990062b541448aca8f1f03243c747ad82a6055452742298b2a08a2368c1571465140e099882289972ca458885c91649121e5c485031741089e2ca81fd044d0ade36887ac801702fc00542a79bd2298a016c02d0fd20b5a016c7e90b86132c42b8c5d0ff616ec2568487056e2f845ea8b3d180e0a9c01648279496299c2e48a5c9047) (ReplayFast.packedGroup 6 0xb542b9816702ca0a14208457380be00e462e85c9008e06542ee88eb082205ac2a4857280bf17ec02f862382ca397202fcc5d0bf6059402f85c9027204042a48bd7176a2c5c3348ae88c1f279446789ad13c6262c4aa8ca50c0332547b945fb8b92317401c88eb1825017e62e860102ca39742e482d10c02059c377805f0ede0cf4307848b10a62aac60285fb17f5183e0b28039028a051c2b185d48c03317462885c905a200e44758477102e270c467895502822cea2fdc3a1131515ce5e98b3517661f5458a44b3888e00b425984ad0b5e33fc2b945c982da1bbc1a585c88bef15e46bc45d9938e05044ac45c99d7a184a2dfc60f069616fa2e3c6270aba15941ae8f048ae726b44e1898b13ba183418184f6849f1af4127456d84de3e9a2acca0505d615622b4c6a716c50be61cb852705cd069e1a082f8812302442b981a70055158e13d829a8abf15e44b9455b9f3e190a2a4c7f5109614e616187f480d30b040344503909e233a27ec27706f913865538aa3097229fa006c42700190ac616682b082b32d840ac8b008997365c46f82bf1121129e0e7829e88cb11244df44378eda1a42174c34106760ba221ac87f057a23ba218c70f0975103e2be8e52873b234444d888b11a621dc2c0849a81ab03541ce8f1287ef1fdc58543f18fe229fa0a9c3f1158e28ec0a98b2e84730fdc11a823914210fde4308a14846f1e1c569823714d90fc61f88abd029e28921f8c157029a28c21e5c37316fe22721dcc1fb1f7e16cc4ca418392ae060c4a843b393ce060c4ed437786ee2d7a1cbc5b107950e261c48b47018a28e21c4c0c9018629221bbc78f0e562e9a14ec34b068e177a0c5c11b038a0a7a08ec9650446247a01ec5690e6e31c200ec01d053a062a00ecc3318ba047401e818b08b611642458273003600743c2814b0432040c168880686c333e47624047808e01341e1432b839a00aa08ec003007a20e408e818a81a31024232403d986600f406883078316116c22c82a78d7a09ca068cc5d0316034414ec4a907e20472068c18b08b6116400180d110621b02068c18b08b6116400182bb05a20c1c21a84af01a2218c370832a81a3116c22c82a7027627f4069829d01a10cae4fb801313320fdc65e8cae860f062c168845b08b23bf436042e386ee0a6a153c4091fad0a8e2d980ad1b55091665b8630807b00f4309864d0bea3e5201ec03d104508962768dae83670a9c48b418b88b6116416c81950236313c2fa85be81af15246b5401392ca0b3448f40038006004c2e184e080270b2c00940d1808e2042003c00701ae0f5c4b540698af21302009c069002612444af401380d2000c1688013095e034410c84fd0916189c1228c7e823b116422d86c081a312bc690406980060b4400980690432034408e818b026e03ac080817c8317124440040d1800601a410c82d10026108c69189fd031610d47b7827f01a1062e00182d110cd03465568bfd180e0e8449240698006004c168806901a2047621a817500122c9c5b08c07167a032c6e888130505034600182d100d2034408e817110163d8208ec009182501a600980690686000c10c839d072a0354245835d0ffd01a608e843500060b440bc827f00060b4400982190f7610cc21a836d08461a7c0c580691d4a3d7a034c06910bd062e3dd8b5d00d220a438e81570e3d047600182d10302000c02481330d8100662bc8ec91e2d004e2e18003068e27ec70782d10032004c257862306b20892009c0190006062c10c85c3068e0b44707836d084606cc08e813705463d7c5938b0114c62d8406180128547170c70789fb06b23a942458627044b06041dc87fe8367000c1a3801901c21f4200cc003068e038409987d30092319400c418b8316170c001834713f60b447d4418b81d6000c09980490bb607bc42c82cb0b86000c1a389fb186a122a003c3db01ad000e16c80070272000c307834b02ca06542df412798ba0022001cc5d0005038e19383068007000c004c009092103562ad856d072d027e06a87fa80d301a40c5409d905a2b62034c6910d2619f468780691d72089453b4069944e1cbc515405788fa0da43bd403d886a1932009c2251fc1001e00185c308b2116c00380131542037c4ff8ecf095e0e1462e861301f6122c7e38795036601e2009c003000e004c218843518ba059447540138026000c01e8c5d1c850036397800d0d0500f622280398be6184a009c43310a5002671e848a800f001c21a8b630006002465484908013170c22c800300122a840038435175637441c287dd086e116c01c8a67160a30045fb812702ae01141928c7b03a6095c009850f156100e606483851ba21f741b6843708460cac0f28835007200f402286570cc21b24363805714ae055c57b405785ba3814184403d95f2055c52c403983ca032401e843701921f8c5dd4009800e10d442940078006374422c85c30846001c4068b0d154202741c280e3008228f45648b6516922d5408f872f03ca03146ab400780ae000c2e1809d07120e143bf84591542374422d8423000e0024090804115b2292c5d68b9f0e5e030c198868300721de45b681db18ea2e22004c4591ba2116c21180c902420db42e18aa10012299c58281570545002606481210082170c55083850fba0db40f2806905c6289c57b83310cc2195c687867d021a))))) (q (q (q (ReplayFast.packedGroup 6 0x103a070c0590b36152407089af107e182c1118643122e1d9460d82030dbe0c0425a898d00d6316c4ba40e18b3615e42608e1b1bb223fa043c9e71e961d540ac40698c36101c6cc8f7280b31524043805900d226b44f189551c4602be13b8f4b0eaa366a034c00700d226bc4f3895713be187409b827709be02bc30b8f430c0a0a644ec81bb080e146c6fb8738815f277c4f38519000a3ed44c6406980d226c44ac89e104ee3db478b40698b3601a2043c059087206cc2bc80871362256448c89e103ee137c30680af0dd604ec2ec840500cd021e21c813300d304dc7ef406791d611da02cc6bd00ce01642538e011836044c296852f0c0e06543b9405980b226b44d789b1127601a447f40598a92001c079823700b2146402f895912ae04cc0ad405f8442167c0d2813f027a2144420884513ce276c1d9857909e2101c64f82ed05e203fc0ee81ad04b219540d4844d0cc1016603380070d7a3d0c7a3829905361d4447581cd038e03ac08a847700b23d3431b830d06260f1c03c86c101b63abc09882e280b3016402f895880b301642ec8141031e271202cc12100b231644e3406780ce3804296808680cf019c4d782391361019e2a48007027603cc35e80e1073e08dc0c1851901163d340f981cd038e0c341898067138e251c428890a846f27944aa88511229060e0c188e90443245c4888919080e15e426e860b0dd5060e2cf81a50f9a1f244ab8951030615e4498840705e21f9407f84f1193e06a40ee8259089a1b9a0d2c1a510a2279a0f9c08b1e9a073418983fe81c30484307813b01c103ce3028e2e81c314fc07980e1034b07dc05740f392b2056c4ab40e198b2279a057c57909f9021e35e84a7039e044c37d406788c61af42db837b00f206541fa80af07ce03cc033848d0206021c42340598242118c11b805918b2017e0c7895680b3279c3fc898e808f05e41db817c800f017c62e8007008e111c4688059116e234c72a80e10956230a02cc8d111a622dc1e488ce800f317402c89b1000e111c4f381a50442101c7bb81f2844331444ac41f3858235444ed801703561aaa0d2c9e513ce31444ac84071eee056209bc60b0c1226aa02cc1a5026e001c02c8c5d091637444094137826e001c6284137808e12ac09b8c5d0442183c223854903e508862ad82210c16316c4d7823992761d7447f42218ab633b430589aa83e71d8432c87630dda3c5c6e689ae826f001c02c8136836f332c5a4413790ae31742488813026e040c00f80a51099063e11b818f0c16088449d82cd11fd063e11b8fdf0267166c6e0412182662452003c04702e6001c0908e5d11150486090800711a622dc305813b00b209dc0a98d3f10ed048600388d3116e233c0908149118639540bfcc5d11a1048600388b71116234c62e88d11f2e15e43b086591c49001e02c8d3b000e04ec09089e5138e369c65e87591f0631744f3415985823c5a090c121008e05cc72e4121808e001c25a813b18ba3ed42a4823702b205fa003c04702e605d402c846d095605240a384731a7609fc42b8447108604844d889e512b2101c00382eb18ba279c2bc82c11aea1062003c36b1d82001c0db412198ba210c13f885702421654415839882b715e46ec4133922e04cc47f4121827637b40ad8a5107e20fdc3dd81b705763dac325855f04ee0b346b5874f069a0abc0fc80a90cee19cc34086911ce62b14090818e834b016469d417f933e26bc2bc8c7c82b3182c2cd87190c8617dc4e241539f2230bc1584133923223d47ce8c82808f193402340e1916e234c30588a9194a1d8c37b8c850602038205bc5dd016d038624183031199034e0ac8bd4816f215c230879907dd011e023828518ba02dc02c813302fa0b5c0f98efd01a63e14162821b041a07841bd8f8d0ee2303c1dd805c81a701640be808d030102de023809186961182023c091050a016477e8153016e09c42ed8046816f016404881531c66034c628809100b2034c0bf80b5050a05f408a815302060b5c62e8219007202dc28140d3812201640a980d301c239720a9cefd00e608e2069c09100b2034c02e825b01c3215c2ee81710f320f0a069c0911e4a215c2ee856481230a1402c80911dfa0d1c07089fb04d23f1413940b791d6201a048c28504de0244142805902fe27e461d817d0266317416b81070432097c0a9850281230a141378285011a196c62e8059012220ac3098605020e118424581a506860e5442383ca811b023405b4091850a016477e8c5d0c4e066c0a281470e6e02dc32d8dd105ae20ac01c86c1067a0d0c10d825f0baa140c0148e1d0b8202442388f5e816f034c0b8880b016d0b8e4238376850b016416c425b9dfa0b8a11cc1331f0a12ca11bc8cf135a0a144f2415784b608dc0ab82388acb1e641e18f4d02e20782259c13306f607841898f4c887326b44f28e2312aa24543068222882327843ae891280bf12cc326405980b2017a156c1c70115011e2d88047055a3f3c2f042ad8aba15942eb405f80be065409c82ad02ce05942df81390bbe10e4138879909060782156c05f032a172409c82070f3618b2142c9551386323448a405f8e26017c1a586ee80bf017c3118c5100bf017c2e4828505760b4401c8f8f10a6279446789ad12aa24543058c55059a07dc7c889c30ec223ec35c82ac850b172402f8047032a) (ReplayFast.packedGroup 6 0x5c406880b707c215a20e5c0910b6e3cec0d980b38956016425b849118250246255836300b212dc23e85f30c263e340488614812b02cc04a41ad93ea101c30681ac838f12ac25b849117a106ce2ca8147028a12ac1b186270b6e303c0fe841507fe11bc18985d5070a0f020d6c9690c4209dc36140d7985232f4157875901ad06a622381a882c300a418e415f822a1e8c0cd40fd8c6e1ffa04ccf830eb21a3c3ab87270b3605840af809901fa06b411a82570e72147432b41ad993e006428e851f1c25066e7a6808b06260caa0c7c7591ad6150c2f6415d84aa14647954059986601620adc49901c1016662e805882b3298c5ea815d160104fe0b2829a826f0c342968f4c826714bc156405980b2001c251813e822b1ebc10140a9847a368a02cc00700b201a61378c9680b3001c185800700d201644de89bf128a260c2bc82c102b226a40a083551ac501660348059000e02a44c089b702b2250c6768137134d02a60348059000e05640548941125a3f6c49c40a982b20b0405489a5136a182462a818f120902a616085790982063c099406980b204540ad89f5133a21ac4b489f700d2066c4ea40698606168c30684df08160d5403487050e061b7c39386f7074e0e8c1ec873d085210bc2e283d50a3e3b6c2b782110cee07e405441a59a9a32ba0adc00700b204540ad89670582266c4f983030b461834432886902b2274c2058355195e34f427b87050e0632f436f87270dee1d641d1873d192210bc6a883350182076c092852282b7056c49b817302b2253a0b9c5791a81056e0ac82c10af2056c62289cf0c1a137c2bc84070dd5056e2bc89971312137c306840b0dd5045602c811502b626642d38965000e05cc4e88f9900d105ce4cc89f1060605ca0adc11500b2001c3f6815b126a05646b6894c82b71fb40ac82bd0c16190c3b08cb50eca1c9c0ad8069139a00144a985191dba27220adc60b130e31540c788f8822b01640ad81c30336168408a894b1ada24ca08ac5a1022a328a0cdc159000d05ce24c819702e62ffa0adc059000e05640ad82c10c16063c111890d04ee16120adc2c10fda056a0c7c1970307097c16c41738fe60c84327831f0bfa0ba426d4159893204fe0cb82d91dfa014422f845d0d8104de3b08cb51e7904ce2bc88f3197223f2098c59d0af20f4449f84750b9626cc17585128253386c483405980b2001a090c599121d03ce15d8f1681a31b0416c4059832e0b6435e826d04d61aec30a86190bea14b414c87510fa5001e00385bb00b2034400385af0566233c4688579115204a46a088c281a3001c2d78c5d00b2001c46788d10af222a475d8549188a230a02ccc5d00b216bc003405980b2001c057c64d1cba05cc6de40a79a9e1d3c66e814108d2119c2a985eb06f9016600385491d7601644ab89e301fe27140a08277135e102c41e883b0b76263409083550e0a1c0c05780d10dbe1aa4212844b089a0f641488d271b5d01662a480071d7618c43a78cdd0b763d6400385491d7618c43a78cdd0b7601644e5890b195e23d202cc2770e9e0d343aa8f750282267c3148f4b0b6a2702003cc5d01e6314402c88d3116e234444582770a72182c30e8007026204cc4618223081621dc7da88a90b4e0d5445b8ec3014e233478686dc826704c402c88d1111614e4313813702660d7443b813d8ad63bba09bc05911a622dc468853901e6182c44d84790b021d2445440f380b222dc07981491186234472a88d281e7016446988b711a2222c13b853901e604ec3058785026204cc43b8fb5115204dc461840b06aa02bc23541378e6e3d8a099c8d310a222da098c05911a2233c2bc813081e7016446888b7113603cc0a48d49118503ce02c88d1113622dc3c285391b3a230c0a2873700b2234445b889b0a72367446185810262189c1ce8eef1f620724079413180b2234c45b88d10a72182c73088ce824326bc4e28c89131903ce1b4836708f600aa070c149040e066a02ccc3318ba0162057c6210aa101a60a08c8880bf185430c86bd0bea14ec2bf84f480b3016402f895912761f3c4ab80691caa152431889470e9e189c60f8ca5125e02d41b184ab0a9e3c9442e83e9077612442f985ff0826105417c82e7039637d2034c05f12b224ec305895711d216a42a48c990c61017e02c800700be26bc4f380690c16245c1668dc90ec21ae42a48f5a80cb16cc1348e8e80bf017c4d88065015e2782043c3031fb1017e02f8059000e01a669f86bd0afe186202fc0650822137c02f406580b2001c761405f8eba23fc305806880b301944d8895900b227844f28277010d016603289b100b2001c4f2895913ce0b0413b8f170e9e0d3407080f300bd03864ac854d0b3a0abc4c784ab0bb1017e4f2895913ce0b0478b87570e1615e407085e5190e276c4ac89e705823c5c3aa86a90dda09dc02f82251b8503864ed84dd13ce01a613b806880cb0484070813700b201944f18e230582168465989c30956183a032c0e100b204c44ef89af026e166c32187650e161c9c0038549036609dc09989d90c0a35ec32187610d721d9439380050a0e26340dd84ab1dca27140fa80648267146c4a985770b9a263412a80b51f6504c609b859b0c02190a070c0e10243255449d89571f2e04563b086591f05038607089ad13c60b043058839046e3b1c10189d71f3e)) (q (ReplayFast.packedGroup 6 0x24d413b82bd028238343848cf91eea272c47c40158b0e149c6a280150c2617d417b401780b212dc0a4801700ca00644a1809901da31342cc80ff120d026600989811036207402c89bb07ae026462689b70e5a1d943b187670e4e1aa432e8291097612fc6ae84511fd902662d38277057a04a4048c2cd06c23f0200cc065002e052402c8d9b0e9e1d6460f834d0cba33b404c83e5003203b4481805f1a7e111c25e40198026016400b8d9b0eaa1aa40a4806501321ed43a7834d07ca307c04882c30eb219743ab870b016633b42d389b5102a0062059c01300b2005c6cd87550d52052403280990f6a1d3c1a683e50122386c6cd874f0b4e1d6432e834d0eae1c2c16181450f4200662bc83d702f63ebc28b8019066e06240c381e51539026600980591b361d3c60f809119da1f140e1809912823b0c2418e41062e0cf42fa81630ea2034204cc7bf0f86366c3a78c1f0b4e190c2f387590cba1d5435487570e160b0c2bc83d702f63ebc28b8019066e06240f28d171b8d02466cd874f069a24b41f288f31c36366c3a78e3f12f9019600980590292005c372860b0c3a026409082770b3202cc06b809104ca247403289e881ff09a407f40d7823a0162059c059016604fc02c860b0242166448f80d71835048602c860b0166259408e81210385047624180d786020242059c1db00b1026600980590292005c372860b0c3a24d413b859911f2076c4cc82690b663a3c4c884dd04c9005e0a480131d7e005c4df8945130609dc04c89a90282035c79e40998026016400b89bf130605244a28ebf096e02644dc80b3137a09bc07fc05f05b20a7437740b38b4609dc1eb87e50a32146c4d986051f061d5435487570e161b546d781ab09f604c42c689708133047400989831f061d5435486ed0eae1c2c36a859d07ae1f9400c827701fe0a446d781ab026225c40d581e51042209462d8fd5121226cc12c852109da1acc2298420802f052402c8017013203b44fa84df035902660098099002f052475f80590166054c07682770c3611242038dcf0d561bb437881ab0eaa063c00b8d510c1a27aa0a9cdcf0dda1d546a88edf12b902ce05980590292055c30d815304ee17c425b80931c45055e02c80b302923afc0a984490be2101c6e786ab0dda06ac3aa8fd51aa227b20a9c5f112cd02ce0a48013126e09dc30d80590166266c0768093132d02ce0a48013126e016405980a08293004c02c84b712f212d472e80eb15fd04fe30580ff01221b2c18189f082430c0c048411d937a03b62d685270ad9028e09f8cae8133267402c89f707ae11942188dce812b1b9402c40919b9e1bd431f4047881613fa009c5bb00261ea40098091012a02647da8c5d008e26ec48289a50586366c2d4874f19660d340eb8cb10289011e62e8c331f6a028c0a48c5d18663ed405182c30af2197c63e8ced014e04ec0e187c509c616dc09b813302c6016425b848b008e0b5a051c9a711fa15e424d8c331271026604880591f6a31746198098812b3174051801301223ed44bc809505863ed44bc84ab1b361d3c1a681450af203fc08e8de101da2c0a08ec40503522bb204ac5950956189c1ac8907103e250c2cc8c4d0366303c04a88048147317402c809112f23ed404cc09901460b0c21a40a38c161b940ed811c8133182c2d485468027004c2d885891f6a028a009cc5d0132024402c8c330026054c7da812082a7132c4d289bb12da25040a086ce824304844d38149920e250c15e8c8a8243320c3ab874f0eb21b5466e834d0cba048438082ab1245048647e83e51271004e619809901223ed409084cb02922744009870712c905263058d9b0e9e395460f890d1f22252a090c3c91f2e1d8465a859b0c1604843238d1512550486090894c827f14ac381409998ba024402c84b708f205247da813f0132250c4b789bb120e207c15e859b059a16640fb8c4d0c8a07cc39886ae8133024402c84b708f2052409f8fb50586366c3a7834d028a02640e34145920a0f944a040999b361d3c1a687570e161b541618fb5028e051409d8579013209dc1f2837d11e2154c1ed8e2906ea1464175815f0f02240c28d8900813315e42cd8d9b0eae1c2c39382c31f6a051c0a28149027618741cf892311ce1efc3e187c51c523eec28c81e504b2066c0e184df19a6146c28e8231046a24f414085090c0a163c0078e1706a20c1430b81e1036a087c36686c91ba205c466286a302ae026209fcfb500b212dc23c81490276182c09f815303b715047cb415392ca247c13b81528397111c30b413f8c160b0c6cd83c90e9e307c1a686430a9a16a46c788ec81fb09cc16a409198ba3ed404885b10b12028e137856d0d7e351429e81ca812330cc75f80911f6a028c4a289bf135224244de81f70af209dc0a0837c8147016461980911f6a158407e813f0146072e35e81e102c6044c06840fd8d7a16dc09b813302c60b6416b80d1042608343a88ef30bf209f407e40a3801e028a09fc0a3016f181429b8c410f01028e75f87ef014606b478b80b38a561d52051cebf12ce27dc4e98fe7014d011e0b18047020e01e40518806808f16541ac8751022617e402387db16990246255836318663ed402c84b70122051c0e586bd016602dc2fa878d04f6184c30a8ff110ae177414f8a0d0bfe189403c40b78d7a12dc3a8829b027e) (q (ReplayFast.packedGroup 6 0x2e8c1c28b9f064a02ac599810115b202743f3407d9742011419380ab1c262ccc339814d1d2201f4548414d80fa1c8202dc36d174201145cb81d307160e3c5d18b9f065a00d40da8b49025a032c0a6805b0cae2db41cf87210d3607c40f48e6b1712121c11781c0836b2e845cb80db1622048c0d6805b0322089a0d6c721032305bc5d5414d97420b7401a832d008a2e5c0e9807300de01dc09680cb05de195c363869b05ea2eb40f68b89033e016c1cf87211cd608bc0a6405b808a0cb401a81d30cae1b240398077001a3a54373805b124d05360e981bc804b003417d8aa90b62009203ec175175500ee06d8b11007603a40728b331cf22b6201dc0db162201cc03b80df03da2e240f88b6d033e00bc091804102161a1433f86a103aa0a341178ad91cf2040c599801f00fa2e7432a823d05ba2a4401d8ba0824f049c2ee40db82da2eaa006c00d175101260f38788801b00340a68ba4801b00345888049088e036c028400d821206445d4800d174613142678efb00a100360d6800d03222ea47d28050836710dc0c6400d801a2e940d6cba9029b130c5d5400d95b206445a480cb079a2ea425b84470666136c0a68b3302ea0144548804d17421c84006414d888e2b640658e99029a1a4468d86730846109c7cd8ba1035739dc6b88a91044e0e7c6ea41a99d3e2e7a0c8c0db175103e607c8f1881b7131c5d540a786622eb203dc333064e0cb45d28ba1173e0ef42198d70804b280406d83870111006e7368aa1004a162400d403f80f600fc061802f014e06420d3c457093a135a0cdc4570059065602884d680cb0874032418f8962001a033c60d00cd03f624f84b10012234a059c009113102a66768e2280cf0c0c26f862108160d5439f8e8b0cd61b6c0548544802b38dc43782bf002a21d40c488811caa21cc122863110e21d3c2578c1f056a38aa00ace37002a0afc437401580ce21f40c78c1f03122204059877718ba21fc02f8edf10f215f407e88731bb232942d0887110f6390400a85f3077503f622c801d08b603f2033c18f0de6307c0c4888101663e5c439840d18fe12a408d830118ba158c0338c4f195a03dc0a381bb0eea142443d418f8e9e18c471b41899d7616bc059887710ea21f47ae8873089216ec43883d70dfd02ce0c488730166304443a40b3831202cc439418983120c2c44041899c6e21bc305806910fa15e42cd82bf1ca502ce0cb84631866115c059418789860142068c05108be117406840b3893e02ca028cc5d00a1023628c861880a3023426280508037158400d40658ac201920c0c5610fb505ce2b0820a81eb158407a40898ac202220b8c5611abd05962b08f6282bf15841d641578ac208fa07cc56101f105562b08e1882a715846d4408f8af23ee2046c08d08fe002404788c902a611fc46584db093e22d41e4805f118d023e0a980091866023c471840907fa136c45f88930c16128c4588555059a060c43f408f9866002404684db011e01a424f840902aa224445e860b094622bc2aa82cd030621f20aac5791caa32e425188a4811f22540aa88e10b0e082410b8e5711ae1fbc44088dd0afa07dc2d2861f0946023c45941558af2128c6a088b282a7129426d40b381663c6a0a7c2dd0611052e3218ced0c1622ea0a4c5790b0222820a2c02300520d9c317413f857e221a09acc9d1e1d045e2fa86148223045c0884131857e13f2048c5a9012103b60a78de881b3098415140d786fe069a02dc03500b502be3ee875e814f00fc1e7408d89b61264247401d88ae0072010c3850921006e010801b003e08043c8405987160fe2012c38b1529004e08d8c331ed2009406b4009801202340ca8059002609ac35e80af014d0236009811b0026002402c8cd91dfa34cc0c08c4f04f609f4076808c80b3016416580d881e3076409040d980b2004c24f8c4f05ae17d40b480d880b3004c24f84a90012046c6538c4f0ee217d402c82d10432122c0788f5e80b3004c08d8c4f0bea1dc4653849f09520b5c0b48059091604a2004cc530011036669b863b0c7a12242ae8c708013036416c81970026002416a801d0222334430a81651842049c606412996022cf40aa8bd480130b6416a8169002603640cb800912c21faa090c123129103be0778ba281b3004c16c819301b104765768440822f115c5a84111803a2d42077cba115222e7c33d8b3281b303bc081400b964e2e445e18ba900162ab2032c0d900ca3c12082c50d1fe100f6638803d0b8d03fe02682df07fd03b601587110e89035e221804d0e29000602086910d2a19f4000866481ab0cd43b540b39dfa046c69980250e2a045c0a540af88b6116403c40a782362d42051c75b159a0a2456d409980ba0c6c19d850b01aa13942ac4095820e04146e8811081270cec2004065841e0e4202cc1351ac1006633380178d0616aa009cc5d0026005c00c806500b219344e584ad120e269c057894304ee0af40a08f3d1a023dd202cc2c30026016400b801900ca19342d78629095a33fc2cb809302e616bc32682c3095a33fc31485970126366c3a78cdd150e3cf409d8c511281024e4d289a3005a0f5c3f285190a36184430289a080cb260416185af1d7625fc4bd8579014e02bc4964019802e006404a8c3300b219342568cff014633dc4a689cd04ee024a00cc0170026025475d8987015e) (ReplayFast.packedGroup 6 0x8f4004801480030034000803b1749000600680010022108c06d8b11175605a459980e902de04942138ba1039e042c18f86830cf20092006c001045e004406d8b11175605a459980e902de2a440068ba5024a109c5d0833b1746089c754400d975605bc00089cb0022108c0b48b331522020406d8b1101d200341a3833d17462e841e28e81096a19d423186870012050a000cbab02de2a440b48b330002005c5d2803503a2140401d834706860cf400c403b8022108c00686ee806b005c5d280110846036c5888bab02d22ccc074816f152201040068029033a06845b68033039a18e45d086ef01020d1c1a18ba3173e3a0416e8d5a80332e845d18b9f05ba038a00bcbab02d22ccc06d8b1101d2049411680110846036c58884271742005c5d68125175605a459980e902de2a44000800d0cf2009400c833b1746089c73e8b6d034200d200cc0e9003200d62f7810b0cfe1a1c25a84630012094a012ca91073e0ebc6ea82271745006601481cd0639005e19f81050a1a0582008c001175605a459980db162203a400c8ba5006e1a0c33c816f152200445d18e81174201341138b9d01023a0c5c48e75045e005c0128162805f00244704025867e0c3c5d683a91cfa2db200bcbab02d22ccc06d8b1101d200645d2803700222e8c0b78a910d0619e47408ba10356005a011c0091179005e7348f9a80232eac5ce816f1522008c008804b002d0046008800102c5004601180db16222eac0b48b3301d200645d280370d061b140b78a9101020104000800d06460d241a0833b173e2e8401a82dd0ace053c008839f0a02121c0ce8833096a118c00486888047036c5888bab02d22ccc0748019174a00dc34186c50cf205bc54880810082000400684af0046018c191834906820cec5cf8ba1006a0b740a780110a02121c0ce81d1047608bc3888529040a292c68180591751008e5d584a901be036c5888169166603a400c8ba5024a2e740b78a910002064c0b187c71712092411e87a70eee05041674019975605a45ce816f1522000400684470272008c00c83cd01be01e43e38b89049208f43d587a3095212bc3d386ff0f3900665d5816902de008c0008019009a058a00ccbab02de2e8c06d8b1102d22ccc0748a91174206b400c86830b562e5a011c34706860cf407740198cf21b147488e810ace292c5d18025173d005e5c48249047a1e8a000c001166602740a6400180022d2406d8b1101d22e5c0e98b1102461ad2000c017000200641c58ba8803300f400c8ba3001a12e45d58ba50866177200cc019152200f400680070012108c05e8d1b005d00660c28017000200f45008023003239ac1df818105b5008e1c18ba8803302d401e80771402054c0aa85b9195a0c7a00bc00106da04ec5cb8a4b002e2d240db812d056d005e0c88a4b000200f45cb81d3152200645a480db1622048c074802307e6005a011c0db1622048c05d802317460cb41998b9f174a09441cf8d7108662eaa011c023173e0e145d440238076029a00cca910086292c000836d007a2e5c0e9806f001a04b40768e6501560e7c1e98ba30126161c1b7850b173e0cc41978bad174a12045d54001807a2e5c0378077001a01140218a91003200041fd83af175500065a480bd025a04ec0e9807300de01dc5d1805b00460294000801f073e375433b86650062040c56c40239692292c0db803e80032d2405280230632108c000802f962210ec5d54001817a04b40748e6300021a0c0a88dff025e2e6200cc0451522010c01e8b9703a601bc03b800d1402036c588812301d2006452580a5004600bc5d1822700c20c64211810d0d063acc0d440619746089c5cb80db1622048c548839f04a100be3c18a950762022200ccb9701b62c44091806f001a00f40e98077005e02ec00c8ba307f60e7c74f8e91173e19dc01d80a70cc9006605d802f172e036c5888123007a074c00c805b865a06a2022cb9703a601145a480db1622048c07486b4808b00f4006841d17463a3452581d3175605dc588807b1d5500f603b8ba100b60404599803d16922e5c06d8b1101d201843418679008a292c5d4800d1402021400d8a911d022e8a022c101166600bc5cb8ba1007a2d2406d8b1101d20184341812300b601bc03b800d008a20bc05d83fb15220edc5d54045808a074c0378077001a1e243338bad06520c941938ba5173e2e8c7aa85350805018606d85ab162100f60808ba1008a2e5c0e9812d007a292c665802f018601845d1832719cd018603b806100de01cc0e98b971742016c0808b33007a292c665807d152200347668baa80fb030c017812d001a06d45d183fb00fa0e7c7018bac836b0c9c01f407d801a1e6c201403d975206d4080806f00c201dc0068a01003600f45d18007097201f20dac05b001a1222080c1b500b62e840378ded020202745a4410194962c4400680c302022c44004810e836b036c0a6cf871691016e02d8ba88203108c213807d8bba2e9202dcba1008a2e5c0e9805b149600bc03e8b4901b62c440918101174620bc1938667013a1a0c59980e90b5504065cb807d1692036c588812300b6292c0178ba1070a2e7c04e8b3301d2040405d819115210406192804503a6003433386831bf604345d284230bb902760b48baa80fb016c525802f06da2e840228b9703a601cc09680c300fa)))) (q (q (ReplayFast.packedGroup 6 0x5bc54b40bd9cd20b5a02ac0cb00aa2f32045cd710e8e30846f58e5f0115026e061809b149d015606480c3017a035c5cc8a4f152e0f8c02a40d79406032406180bd1732293c54b8e8d1cd60e041c681568037006c3d640d59e52035c1a083850dfa0fec74f8396819f13445ea40c797b205b416b4097976e077c04b8b7880a32f54028803c818b162c2484055819e280c10a820f043a2de40af8e6b048608bc130824117b6015421e8b8b17922f2c0cf81b10d3206fa04dca030196032405e8bcd17322a5c74685950702083c0af81571cd5025e5db8a0303b2078c0f38b8b17322f6c6f78172811b074c02581f103d200045db8bdb17160cc407880d5018a2f341c58a4e81130e84040c167152d01fe194832f17960b7c5e4406d803a01b2025c1ef009501b61a384d50ddd00a61a180851daa07c401481a3011208a4742404f801200f6619888b02fe00f4467857918ba15240368015009e1304469406d939605fc6198c5d0a9200f446788d31e2e1d3c70d8c1f19da2332027cf5d000d00f6003830700bd00960368c5d004a031c01e88e30af6354c49f808d0eae235c28c86d50c0a3b2c1758296807b317401280c7007a01fc04088c90e0a0d3c2ce86df074a1c2c20486d90bc6013a03fc03d004a031c2bd8cbb127e02346a985190eae1b5476582eb013500f603f8c5d004a031c2bd85c301ba354c6528757012e00f40264097982212a41a786d506f2025c76582eb06da0fe4248837281bb01fc62e8025018e0db42e18ca5117e12a460883f90922301203fcc5d004a031c3b287610ece1b543938cb50cb219746a9808100fe12a42bd85711d96235417580dd1c8e1e0418085190a4a1ca446d40dd888e115c7d7817e810332bc464407f8ece19743b086590eca1c2c36f8c5d004a0d3c2ce80c70af60db42e185cb1aa6146445f8e2d049a0e8c46d817f060201fc24c8515039a0202036cc5d00da0db424880170c9902362bd81351aa501b6063836d0b86023401280c7033616742bd836d0b86301c0368107181a0bac17f8ecb0c0a1b5c308873b1b19026e3c088c4811f16f40c4407f80fe005c604408d87f2301a03fc3f9106e01fa012c0b3018e037445980250136115c6a987570e160234047409b914a037404d40258c560db4248802506da170c1fc80c71809037632680258c56031c1b685c301ba03a421180ed092e00b41fc88a909220092076c0dd01d2026e04d88b281d312a445240dd9b22229a063c36d0d1a0f4406388b3094a0f44063864d1165031e1e880c7013622941b6868d08ae186428c86150ea6181445540c787a202ce62e88b081370e6c6a9403d84f2056c01e800680b301941da805880a7235c01988ca809b014c45e804d0b5e2302029cc5d117e15e402688c1110e014c00a81f701421d5c2dd8ebb19fe229445a82111175014e4e588c0809b317402688bd117e014c2c3826f0f52351445288bb0b4e182432187610cb204fc6a88edf1171014e45f804d117a02cc063801501363ec468281c503923a340dc8052818f013445e8887059a16241378d4519a622ea04dc581009a22f444385310b06126c6978014809b013462e88be809b013400a88870af204fc260404d813622dc4438c5d117e15e405087570e16325c12a826704c6323c026808c813700f43b0865918ba320c45f403d92b600f400a82cd1866221a01ec59b0296317408a8e01183622fc4528519060215e465c803d116a316c059407f89a60142029c26103f63e02019c0091866014c0198c5d11c63afc2be8c450f5222ca029c053186601fa029c009054a00cc26e88e10aee31744718ebf1a9e1d5c3a7871b19ba014c2ca809b09de0bac0cb80c7002a15bc45980a719d1031e7da8caf1165026e28c819705b21864136826b0099014e152803311c2317475f846311c6122c2ca80330aee353c3a78cdd195e22cc1ac87590cba10240298cd505d60e4c1e68dbf0fc9014e1ac88d309d2146428d88dd1b6e16dc28888c106723c4462540338066014c03fc0091129014e06e82f306a610240ff80530e0a1c0c65e871b0dda1d646d2807f083e0a3c76b809b11c5014e0ff80dd00a63c1a04dc2c90b263c22019c0ed01de13b408086e90066228c03fc4091b8500ce08086e90da603b407784ed035e13ac019827706a610246e28dc3185603a420c8375018e0a3c19b87970cc2343c737809b00fe3b82080c5d3069a33744518f410aa63b8a077c0ef0aa6040466e869d1dc6228a077c0ef02031c5c6d286a504ee228c15e8dae81df0d347a0869d114503b66be80dc81d310241798c2b02561062071c49f0155037600488a2809f15ec37c86530466013a06dc56d06923be2068c1991b72224a022c04502a502d60fb8130802f1af400b40ab8d7a0652054c6bd0529029e35e80d080a31af402840578d7a015a052c6bd0289027635e816281271af42bf40898d7a3a9a042c6bd05f9020635e841480fb1af406e407b8d7a0ffa03cc6bd0ef901ae35e876880cf1af43a640638d7a1c42030c6bd0dc1016e35e86c0809b1af435d404b8d7a198a022c6bd06b500ae35e802a80871af403c403f8c823e5c054403d82f60dc4035403b8b3a3ef201ac58d0efd00962248c02803307dc0334017898e061a008c0910029003621b879e80030b645d5816f15222e740008b890492) (q (ReplayFast.packedGroup 6 0x1242cb8047115e236400c88c6808f09dc05085f1114e22b43068046808316ec059830b007a33fc045805101120f5c75d8057011900b60288027804e22540338199112200b430a4027804e00f4020888500ce013430585a701a2023c0cc8069112215e47cb87650e16394c15d861302ba0b6a033c0d1004e00f404780a7008222140cc806900ce069c44888891fb62252047c027032e00f2020c027007a023c04e804100b102760cc8614811f009c01e84a1112a0fac448859b01a20f8c4418149079a354c3ab870b0b9e095464b407988ae038a013c079004e16ec44a4079910a009c44a80d100f222442f8808f013a0132047c5791ca201cc047804c80f32214013889501a23b7c3288485111a12c4444857d1ca20132013c0a3004e01e402680a301a20a1c37b863f06021c3462583cd079222446c48889049a3f34442407981a2028c6c48889096e02dc3a78c1f013e01e461c8be6813f028c04f40b7814603446a98027813e009a051c0d10332182c304804d0386028c448857919061d5c3ac870b0cba02dc2798884816f3ebc6dd8fc2814718240e181991c81027e0688d891112027c02683c9080e112402a889108320594175801509f216a44b1888c813f03446c4809d806a2222041c2a10ec20afc62f8cf5186101960fb82cd0b52191200cc2bf04ee0062025c463069a0db4042857d09ba1e5c3c98895012609dc0258f75010600d44608065184a0bb4163835701ce1a2c0a140278012220a00fc027003e0464127402998ba00a204dcc5d08f1025e62e8efe812b3174265409398ba3afa046cc5d1191022e62e88da8113317446f408598ba238a040cc5d137d01fe62e89f480f731744ce407998ba124203bcc5d091901d613b861b0ec61d843a0865900e901ce64187570e161b7c2bc83d71c9a1d0c2f484c8808716dc099813707ce010a037c0b7037101b6036850f09c101b651c8a5f09721ff2033ce3b092601840b840658af232043ac865d0eae1c2c1eb803b1f86164425f81e5066e113c63d40618bfe09ec07b8078802f3174245400b806e00040cb801700c212a40b78c5d003a006c30c811d0c0a122c049835f00150186088800181d6002401b806102d605b400b8001155e216c10f878b14c901860b68be280bf182461340558dd21bb460f87551b01010626880a6806b304401e84a918ba046c6278051053e3da463f80950ac6017c020801d00f60c5418881d10752381c3f080350572237a01ac05f002a103408d829f0ac631fc2548c4f008201ec18a81d103d602547b4801d07521fa40108231020a304462e827d00f2124407f803502763d7402880e100aa22547f3813080ab31742548c19028e038420680090c4e01840cc811b00a231fc12784e7112203fc07d8ef1110a0154248406180120afc318874f069a0f9400a805f9ed2062c22d801d08b2027403082d280b3128c7d6405788921d2a02ace391ed200f4223859080a300dc13780511a76017c14e809c80a309bc03b806f00e614f403385df00da0b62025c6210a090126252818e808317fc02b403785aa005c16b4031854e0ee2014c9ef0066275200bc01700520a6a00bc0eb02da0b4400b8b0305162f12014c1170bea021430940218146152a00dc01d0c29005e00d8a0301922a5c06080bb017e2f345278b99002e13345ea80650ba2016200bc01b01922a5c0608bcd0172005c05e8bd509a6035200dcbb7017a005c794801b179e11240108bcd0666031c58c8aeb01ca00c404b81208043006c25b83cd002e2f3c05e8aeb1e52105c5ea8385018a1ab200dc01b004200a400b8bcf018e2c6405e8aeb01ca1152014c017179e02f4199832f066e01fc5e68bc917b6352c74287a5070a0562010c017179e031c58c80bd15d600845e580290d0237f2014c0bd15d6031c58c811f0d2a1b8c014818d169d00a65ea8029179a134c01e4029806e00a459b4037802e2f3c00d80c7068a2c62014c3cd002e2f3c0108bcb06522f54044803d07ba0f7c263802502ce0f0a010c017179e02f4575801b17aa3ca40638b191d3e0db41c78a4f004200a459b80370cde3ae40404037818e2c6405e8ddf15d500a60728ea31a1a00da010c01700a1006e00b8bcf018e2c642138bcb084602f40458f28802f031c58c80bd15d6047c00d84b700422d3c02a81b30036008405e80d3002e2f62010c0cf0037006c0638b19017a2bac010833d06962f2c7398bdb179a031c58c80bd15d6047c018868317b200a40248bb68053032c06080c3169d008600d8bcd018e2c6405e8aeb01ca047c01086ef0846043434180c7163202f4575811f006201045db8d4b0096000406681e30cce3acc19a8bc900522f6a010c00900362f345a780cb01b9006e5ea83470042006c5a7813901be049c021401b80422cdc1a3801b018e2c6404d828280372cdc05e8aeb1406006c0944021813e02345e4802117a9023604f808d09222f52046c0d7084603a41a380df0272010c0638b19017a2bac072811f00622f540468d4a81d3035c21180c7163202f457580e5023e043433e8691169e03a47f08a4e81d338845ea409f81ae108c0638b19017a2bac072811f0c0630f41158d371c4220dc04f8a4f073e2a5c1b2810c81af035c301822b1a6e215c3fd40dd818e2c6405e800d15d5035e5ec8ea517a903260b78bd88187) (ReplayFast.packedGroup 5 0x3c08d801d03f6005c0148023003605d40e480b100c6007c015800b0bea17e401080f505ca0b8403b8e8d04760a4c1c48dd107561f74057810f16462c3c58987df0019002e01480170ea2002c013401d84ee005404880851166069446540138012001401b8011023605f4699801d0025002e06d800a8053036400540278062002a011cfb10015008609e800a8037341400540198b86310a00bc5b30015003e2c4800a801b04b412e400b802e006400d802f0016101c2248d830c16011c02a870d050e312c37b80cb0856373c006400b986602540058023001200d2005c009117a00bc00c801b0c621d3c60f8cdd096e0084032800b048a33b448680a91c45002e005890d00fa2612005c11b001600bc00d84b7003210246d3805f0276388c7d4800e8043046c619800b003218c43a78cdd129609146d3893302763ea200dc04f0012065c6198079000900660048088802f006401b401180160012003c26f000d003e05488f6800f001c15d8c330012009c13b825f0021001e00b800f01fa001a007c019002e006c21f8009001e12a4029401b803200bc00c801b0af20024042401b8032005c12a80210076006c01489930fda33ac4cb4029895e003a010c019002e1cd439987250042006c03f8097005212a425580810e7a01ea00dc6050036003a010c65901e500667ae800f858a003a00bc2c5001e006400b8c128033046c206801908fa02941b4824e8033046c2068627053e3af40f58171088a0184238825f0436083463681e0801f0024002c04d000300640008085005a188402888e104ee02843aa800f0042000400c805111c2001401e8085005a02843aa86ed0e9e15e40498e1b087e005446b853303ee167c05a804b0aea010c451834f11650086000801900a22384042802d01421d5413b86211196102c78688dd087e00cc46b400f9e922372002c19700a2000400c88e1000a02142bc8093001e008424c80aa8043117422f8040801f22cc0428c451195001600c8001014e00140298605001e18540358058800b029c24a891b015613642ff803908ba117c1f681ed05310006305802d00a200140008275057e378c00a825f1c36325c305803f080e01d2000c02d00420b3414d80150002060a010c02d01060016016860b00920a6414f8c6504f6042408980eb0002001400a82cd04460aec169802104d601bc02d400580a202242cd8fb51c3602cc0458005060614640e5842c809309dc30581bb006e0aec6f180151f6a02cc70d80870115010e255813b0552026c6f08f8d1e96010c46e404780aa106a020c19700b60b6200cc02d008216ec2d789cb002a193475d862919fe))) (q (ReplayFast.packedGroup 2 0x46c24f8003095e00940088007095217d42fc85ff04f609f411d800b001a01c4056831b00ba05e2006c557000a02a4117811b093e000c0088019001a091c656400d800a127c01e84a9095e05e407c80991d5a01b2005c1fb049601140dd88a31fba227a000c005093e001c25484af005a00447ae82bb0002) (q (ReplayFast.packedGroup 1 0x24002802d006e0aec7ae8013095e12a424f803d0002001c0018014800f09dc0488085116601cc4654003806e0024002801300023d7462780050152) (ReplayFast.packedGroup 0 0x1866))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20713 : (runProg 6 (evenMask 217) (s20713,get4 s20713 0) p20713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h64 h78 h79 h86 h91 h96 h106 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20713 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4530,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z6492 u64 64) u128 128),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2081,(R (R Z7832 u64 64) u128 128),Z2081,Z2081⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u1 Z186 1),(R Z4783 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),(R (R Z6945 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2377,Z3425⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5279,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1765,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1765,Z1765⟩,Z2613,Z3735⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z5723,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1954,(R (R (R Z7563 u46 46) u64 64) u128 128),Z1954,Z1954⟩,(R u53 Z2761 53),(R Z4017 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1122 86),Z6740,(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R (R (R u42 Z2162 42) u46 46) u58 58),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u86 Z264 86),(R Z4845 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z7021 u64 64) u128 128),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,Z2435,Z3505⟩,⟨⟨(R u4 Z551 4),Z5521,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1817,(R (R Z7277 u64 64) u128 128),Z1817,Z1817⟩,Z2678,Z3784⟩,⟨⟨(R u65 Z840 65),Z5790,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1984,(R (R Z7672 u64 64) u128 128),Z1984,Z1984⟩,(R u53 Z2817 53),Z4219⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4669,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1161,(R Z6809 u95 95),Z1161,Z1161⟩,(R Z2239 u123 123),Z3211⟩,⟨⟨(R u4 Z341 4),(R Z4875 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1510,Z7070,Z1510,Z1510⟩,(R (R Z2480 u46 46) u64 64),Z3611⟩,⟨⟨Z609,Z5555,Z609,Z609⟩,⟨(R u68 Z1857 68),Z7426,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2721 53),Z3837⟩,⟨⟨(R Z942 u27 27),Z5818,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2024,(R (R (R Z7727 u46 46) u47 47) u92 92),Z2024,Z2024⟩,Z2857,Z4386⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4714,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1212 86),(R (R Z6878 u46 46) u47 47),(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R Z2290 u106 106),Z3351⟩,⟨⟨(R u68 Z379 68),(R Z4900 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1692 65),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2538 117) 121),Z3686⟩,⟨⟨(R Z676 u46 46),Z5579,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u117 Z1909 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2742 117),Z3882⟩,⟨⟨(R u4 Z986 4),Z5846,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2057,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z2057,Z2057⟩,(R Z2911 u128 128),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4545,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z207 65),(R Z4818 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u26 Z1299 26),(R Z6967 u46 46),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R (R Z2396 u78 78) u106 106),Z3445⟩,⟨⟨Z493,Z5284,Z493,Z493⟩,⟨Z1789,(R Z7191 u92 92),Z1789,Z1789⟩,Z2639,Z3741⟩,⟨⟨Z773,Z5731,Z773,Z773⟩,⟨Z1964,(R (R Z7577 u64 64) u128 128),Z1964,Z1964⟩,(R u117 (R u86 Z2783 86) 117),(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4625,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1126 86),(R Z6760 u46 46),(R u86 Z1126 86),(R u86 Z1126 86)⟩,(R Z2210 u47 47),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z302 u15 15),(R Z4852 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1459,(R (R Z7030 u64 64) u128 128),Z1459,Z1459⟩,(R u79 Z2440 79),Z3566⟩,⟨⟨(R u4 Z560 4),Z5528,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1827 4),(R (R Z7292 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2698,Z3799⟩,⟨⟨Z859,Z5795,Z859,Z859⟩,⟨Z2004,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2004,Z2004⟩,(R u53 Z2821 53),Z4226⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4678,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1176 u95 95),(R Z6825 u46 46),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u42 Z2243 42),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z351 4),(R Z4881 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u86 Z1535 86),(R (R Z7081 u64 64) u128 128),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2485,Z3642⟩,⟨⟨(R u79 Z641 79),Z5561,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u68 Z1863 68),(R (R Z7433 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2725 53),Z3861⟩,⟨⟨(R u91 Z954 91),Z5826,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2028,(R (R Z7747 u64 64) u128 128),Z2028,Z2028⟩,Z2878,Z4393⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4719,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1217 96),Z6887,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R (R Z2319 u46 46) u47 47),Z3357⟩,⟨⟨(R u1 Z398 1),Z5228,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1706,(R Z7134 u47 47),Z1706,Z1706⟩,Z2560,Z3707⟩,⟨⟨(R u79 Z735 79),Z5586,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u117 Z1917 117),(R Z7501 u92 92),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2747 117),Z3886⟩,⟨⟨(R u68 Z999 68),Z5855,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2062,(R (R Z7802 u64 64) u128 128),Z2062,Z2062⟩,(R u57 Z2926 57),Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4597,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1110 86),Z6718,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u121 Z2125 121),(R (R Z7849 u46 46) u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z218 65),(R Z4822 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R u26 Z1311 26) u58 58),(R (R Z6981 u64 64) u128 128),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,(R (R Z2400 u78 78) u106 106),Z3469⟩,⟨⟨Z523,Z5292,Z523,Z523⟩,⟨Z1802,(R (R Z7237 u64 64) u128 128),Z1802,Z1802⟩,(R Z2660 u123 123),Z3761⟩,⟨⟨(R Z784 u32 32),Z5741,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1970,(R (R (R Z7629 u46 46) u64 64) u128 128),Z1970,Z1970⟩,(R u117 Z2787 117),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4636,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1131,(R Z6776 u47 47),Z1131,Z1131⟩,Z2219,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z321 79),(R Z4857 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1473,(R (R Z7036 u64 64) u128 128),Z1473,Z1473⟩,(R u79 Z2446 79),Z3583⟩,⟨⟨(R u68 Z577 68),Z5537,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1834 4),(R (R Z7306 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u124 Z2703 124),Z3826⟩,⟨⟨(R Z887 u22 22),Z5801,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2009,(R Z7691 u92 92),Z2009,Z2009⟩,(R u117 Z2835 117),Z4238⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4690,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1180 u95 95),(R (R Z6852 u46 46) u95 95),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u42 Z2253 42),(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u68 Z365 68),(R Z4887 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1646 96),(R (R Z7094 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2493,Z3670⟩,⟨⟨Z655,Z5566,Z655,Z655⟩,⟨(R u53 Z1877 53),(R (R Z7457 u46 46) u95 95),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2732 53),Z3874⟩,⟨⟨Z966,Z5833,Z966,Z966⟩,⟨Z2033,(R (R Z7763 u46 46) u47 47),Z2033,Z2033⟩,Z2895,Z4397⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4773 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1226 96),(R Z6897 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2330,Z3376⟩,⟨⟨(R u65 Z422 65),Z5249,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u42 Z1726 42),(R Z7148 u46 46),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R Z2582 u58 58),Z3713⟩,⟨⟨(R u79 Z742 79),Z5679,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1928,(R Z7516 u92 92),Z1928,Z1928⟩,(R u117 Z2751 117),Z3970⟩,⟨⟨(R u68 Z1012 68),Z5864,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2068,(R (R Z7812 u46 46) u47 47),Z2068,Z2068⟩,(R u121 Z2932 121),Z4497⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4606,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1116 86),(R Z6727 u46 46),(R u86 Z1116 86),(R u86 Z1116 86)⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z243,(R Z4840 u78 78),Z243,Z243⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R Z7005 u46 46) u95 95),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,(R u79 Z2431 79),Z3488⟩,⟨⟨(R u91 Z535 91),Z5297,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1813,(R (R Z7256 u64 64) u128 128),Z1813,Z1813⟩,Z2666,Z3778⟩,⟨⟨(R u96 Z803 96),Z5748,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1974,(R (R Z7651 u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2807 53),Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4660,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R Z6789 u46 46),Z1137,Z1137⟩,Z2230,(R Z3205 u128 128)⟩,⟨⟨Z334,(R Z4870 u78 78),Z334,Z334⟩,⟨(R Z1499 u95 95),(R (R Z7052 u64 64) u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2472,Z3591⟩,⟨⟨(R u68 Z590 68),Z5551,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1848 68),(R (R Z7387 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u124 Z2707 124),Z3830⟩,⟨⟨(R Z914 u90 90),Z5810,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2013,(R (R (R Z7711 u64 64) u92 92) u128 128),Z2013,Z2013⟩,(R u117 Z2845 117),Z4373⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4701,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1192,(R (R Z6868 u64 64) u128 128),Z1192,Z1192⟩,(R u124 Z2276 124),Z3331⟩,⟨⟨(R u68 Z372 68),(R Z4894 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R Z7117 u64 64) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,(R Z2504 u128 128),Z3680⟩,⟨⟨Z664,Z5571,Z664,Z664⟩,⟨(R u117 Z1900 117),(R (R Z7473 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2738 117),Z3878⟩,⟨⟨(R u4 Z978 4),Z5841,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2040,(R (R (R Z7767 u47 47) u64 64) u128 128),Z2040,Z2040⟩,(R Z2907 u128 128),Z4405⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4778 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2345,Z3386⟩,⟨⟨(R u65 Z431 65),Z5266,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1760 u106 106),(R (R Z7157 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2607,Z3721⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5698,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R Z1948 u46 46),(R (R Z7530 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2755 53),(R Z3993 u78 78)⟩,⟨⟨(R u53 Z1043 53),(R (R Z6098 u64 64) u128 128),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2077,(R (R Z7822 u64 64) u128 128),Z2077,Z2077⟩,(R u121 Z2941 121),Z4509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1062 117),(R (R Z6568 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2082,(R Z7833 u46 46),Z2082,Z2082⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u1 Z193 1),(R Z4814 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u26 Z1289 26),Z6953,(R u26 Z1289 26),(R u26 Z1289 26)⟩,Z2382,Z3427⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5280,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1782,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1782,Z1782⟩,Z2623,Z3737⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5724,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1959,(R (R (R Z7565 u47 47) u64 64) u128 128),Z1959,Z1959⟩,(R u117 Z2780 117),(R Z4021 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1123 86),(R Z6744 u46 46),(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z2189,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u86 Z270 86),(R Z4848 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z7023 u46 46),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,(R u79 Z2436 79),Z3550⟩,⟨⟨(R u4 Z554 4),Z5523,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1818,(R Z7279 u46 46),Z1818,Z1818⟩,(R Z2692 u60 60),Z3786⟩,⟨⟨(R u65 Z843 65),Z5791,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1998 u47 47),(R (R Z7677 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2818 53),Z4220⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4670,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1162,Z6821,Z1162,Z1162⟩,(R Z2240 u123 123),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z345 4),(R Z4876 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1519 26),(R Z7071 u92 92),(R u26 Z1519 26),(R u26 Z1519 26)⟩,Z2481,Z3613⟩,⟨⟨(R Z621 u15 15),Z5557,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u68 Z1859 68),Z7427,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2722 53),Z3839⟩,⟨⟨(R u91 Z945 91),Z5819,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z2025,(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),Z2025,Z2025⟩,Z2859,Z4387⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4716,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2295,Z3352⟩,⟨⟨Z384,(R Z4903 u78 78),Z384,Z384⟩,⟨(R u65 Z1694 65),(R Z7128 u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3691⟩,⟨⟨(R Z677 u46 46),Z5580,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u117 Z1911 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2743 117),Z3883⟩,⟨⟨(R u4 Z987 4),Z5848,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2058,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z2058,Z2058⟩,(R u57 Z2920 57),Z4469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4549,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1103 86),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2095 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z208 65),(R Z4819 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u26 Z1300 26),(R (R Z6970 u64 64) u128 128),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R (R Z2397 u78 78) u106 106),Z3449⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5285,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1796,(R Z7198 u46 46),Z1796,Z1796⟩,Z2646,Z3756⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5734,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1965,(R (R Z7596 u64 64) u128 128),Z1965,Z1965⟩,(R u117 Z2784 117),(R Z4033 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4630,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1127 86),(R (R Z6763 u64 64) u128 128),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R Z2212 u47 47),Z3158⟩,⟨⟨(R Z303 u15 15),(R Z4853 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1469,(R (R Z7031 u46 46) u47 47),Z1469,Z1469⟩,(R u79 Z2442 79),Z3569⟩,⟨⟨(R u4 Z561 4),Z5530,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1828 4),Z7295,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2699,Z3801⟩,⟨⟨Z864,Z5797,Z864,Z864⟩,⟨Z2005,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2005,Z2005⟩,(R u53 Z2822 53),Z4228⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4685,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1177 u95 95),(R (R Z6828 u64 64) u128 128),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u42 Z2244 42),(R Z3237 u47 47)⟩,⟨⟨(R u4 Z352 4),(R Z4882 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z7083,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,Z2487,Z3647⟩,⟨⟨(R Z650 u78 78),Z5562,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1864 68),(R (R Z7440 u46 46) u92 92),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2728 53),Z3866⟩,⟨⟨Z956,Z5828,Z956,Z956⟩,⟨Z2029,(R (R Z7753 u64 64) u128 128),Z2029,Z2029⟩,(R Z2880 u64 64),Z4394⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4729,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z6888,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,(R Z2320 u46 46),Z3359⟩,⟨⟨(R u65 Z415 65),Z5230,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,(R (R Z7136 u64 64) u128 128),Z1712,Z1712⟩,Z2573,Z3708⟩,⟨⟨(R u79 Z736 79),Z5662,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1919,Z7502,Z1919,Z1919⟩,(R u117 Z2748 117),Z3930⟩,⟨⟨(R u68 Z1002 68),Z5856,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2064,(R Z7804 u46 46),Z2064,Z2064⟩,(R u57 Z2928 57),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1113 86),Z6719,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 Z2126 121),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z219 65),(R Z4824 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R u26 Z1312 26) u58 58),(R Z6990 u92 92),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,Z2428,Z3470⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z5293,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1803,(R (R Z7244 u46 46) u92 92),Z1803,Z1803⟩,(R Z2661 u123 123),Z3762⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5742,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1971,(R (R Z7632 u64 64) u128 128),Z1971,Z1971⟩,(R u117 (R u86 Z2788 86) 117),(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4641,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,(R (R Z6778 u64 64) u128 128),Z1132,Z1132⟩,Z2220,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u79 Z322 79),(R Z4858 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1495 u95 95),Z7038,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u79 Z2447 79),Z3585⟩,⟨⟨(R u68 Z581 68),Z5538,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1836 4),(R (R Z7342 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2704,Z3827⟩,⟨⟨(R u86 Z891 86),Z5806,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z2010,(R (R Z7693 u46 46) u92 92),Z2010,Z2010⟩,(R u117 Z2836 117),Z4245⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4692,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1181 u95 95),(R (R Z6853 u47 47) u95 95),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u42 Z2255 42),(R (R Z3263 u95 95) u123 123)⟩,⟨⟨(R u68 Z366 68),(R Z4888 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z7098 u95 95),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,Z2495,Z3671⟩,⟨⟨Z657,Z5567,Z657,Z657⟩,⟨(R u53 Z1879 53),(R Z7464 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2735 53),Z3875⟩,⟨⟨Z970,Z5834,Z970,Z970⟩,⟨Z2035,(R Z7764 u46 46),Z2035,Z2035⟩,Z2901,Z4398⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4775 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1228 96),Z6899,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2336,Z3382⟩,⟨⟨(R u65 Z424 65),Z5259,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u42 Z1729 42),(R Z7149 u47 47),(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2583,Z3716⟩,⟨⟨(R u79 Z744 79),Z5689,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1937,(R (R (R Z7521 u64 64) u92 92) u128 128),Z1937,Z1937⟩,(R u117 Z2752 117),Z3971⟩,⟨⟨(R u68 Z1015 68),Z5865,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2070,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2070,Z2070⟩,(R u121 Z2933 121),Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1117 86),(R Z6728 u47 47),(R u86 Z1117 86),(R u86 Z1117 86)⟩,(R (R (R u42 Z2159 42) u46 46) u58 58),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z249 u22 22),(R Z4842 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z7013 u47 47),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,Z2432,Z3498⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z5303,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1814,Z7265,Z1814,Z1814⟩,Z2667,Z3780⟩,⟨⟨(R u96 Z804 96),Z5749,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1975,(R (R Z7656 u46 46) u95 95),Z1975,Z1975⟩,(R u53 Z2808 53),Z4206⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4665,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1143,(R Z6790 u47 47),Z1143,Z1143⟩,Z2233,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z335 4),(R Z4871 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1500,(R Z7064 u46 46),Z1500,Z1500⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3593⟩,⟨⟨Z599,Z5552,Z599,Z599⟩,⟨(R u68 Z1851 68),(R (R Z7392 u46 46) u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u124 Z2709 124),Z3831⟩,⟨⟨Z917,Z5812,Z917,Z917⟩,⟨Z2016,(R (R (R Z7717 u64 64) u92 92) u128 128),Z2016,Z2016⟩,(R u117 Z2846 117),Z4374⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4702,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z6870 u46 46),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,(R u124 Z2278 124),Z3335⟩,⟨⟨(R u68 Z373 68),(R Z4896 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R Z7119 u92 92) u95 95),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,(R Z2505 u128 128),Z3682⟩,⟨⟨Z666,Z5572,Z666,Z666⟩,⟨(R u117 Z1903 117),(R Z7475 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2739 117),Z3879⟩,⟨⟨(R u4 Z980 4),Z5842,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2044,(R (R Z7768 u64 64) u128 128),Z2044,Z2044⟩,Z2908,Z4406⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4779 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6934,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2346,Z3390⟩,⟨⟨Z436,Z5267,Z436,Z436⟩,⟨Z1761,(R Z7159 u46 46),Z1761,Z1761⟩,Z2608,Z3725⟩,⟨⟨(R u79 Z753 79),Z5717,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1949 u46 46),(R Z7533 u95 95),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2756 53),(R Z3994 u78 78)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z6100 u64 64) u128 128),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2078,(R (R Z7827 u46 46) u47 47),Z2078,Z2078⟩,(R u121 Z2942 121),Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4537,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1065 117),(R (R Z6626 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2083,(R (R Z7837 u46 46) u47 47),Z2083,Z2083⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u65 Z202 65),(R Z4815 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u26 Z1294 26),Z6957,(R u26 Z1294 26),(R u26 Z1294 26)⟩,Z2388,Z3428⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z5281,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1787,(R (R Z7172 u64 64) u128 128),Z1787,Z1787⟩,Z2634,Z3738⟩,⟨⟨Z758,Z5728,Z758,Z758⟩,⟨Z1961,(R (R Z7566 u64 64) u128 128),Z1961,Z1961⟩,(R u117 Z2781 117),(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1124 86),(R Z6745 u47 47),(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z2197,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z276 u78 78),(R Z4850 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1447,(R (R Z7026 u64 64) u128 128),Z1447,Z1447⟩,(R u79 Z2437 79),Z3563⟩,⟨⟨(R u4 Z555 4),Z5525,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1822 4),(R (R Z7282 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u124 Z2694 124),Z3787⟩,⟨⟨(R u65 Z845 65),Z5792,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2001 u47 47),(R (R Z7681 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u53 Z2819 53),Z4222⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4671,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1165,Z6822,Z1165,Z1165⟩,(R Z2241 u123 123),(R Z3233 u64 64)⟩,⟨⟨(R u4 Z346 4),(R Z4877 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z7078 u46 46),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,Z2482,Z3620⟩,⟨⟨(R u79 Z638 79),Z5558,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u68 Z1860 68),Z7428,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2723 53),Z3840⟩,⟨⟨(R u91 Z948 91),Z5821,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2026,(R (R (R (R Z7731 u47 47) u64 64) u92 92) u128 128),Z2026,Z2026⟩,Z2871,Z4388⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4717,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1215,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1215,Z1215⟩,(R (R Z2316 u46 46) u47 47),Z3353⟩,⟨⟨(R u1 Z389 1),Z5224,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),Z7131,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2550 117) 121),Z3692⟩,⟨⟨(R u79 Z732 79),Z5582,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u117 Z1913 117),(R (R Z7488 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2744 117),Z3884⟩,⟨⟨(R u4 Z989 4),Z5849,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2059,(R (R (R Z7796 u64 64) u95 95) u128 128),Z2059,Z2059⟩,(R u57 Z2921 57),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4550,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1104 86),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u121 Z2121 121),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z212 65),(R Z4820 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u26 Z1302 26),Z6976,(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R Z2398 u78 78),Z3454⟩,⟨⟨(R Z515 u15 15),Z5288,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1797,(R (R Z7201 u64 64) u128 128),Z1797,Z1797⟩,Z2649,Z3758⟩,⟨⟨(R Z780 u15 15),Z5736,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1966,(R (R Z7601 u46 46) u95 95),Z1966,Z1966⟩,(R u117 Z2785 117),(R Z4034 u78 78)⟩⟩,⟨⟨⟨Z35,Z4633,Z35,Z35⟩,⟨(R u86 Z1128 86),Z6767,(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R Z2214 u47 47),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z315 79),(R Z4854 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1471,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1471,Z1471⟩,(R u79 Z2443 79),Z3570⟩,⟨⟨(R u4 Z563 4),Z5533,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1831 4),(R Z7303 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u124 Z2700 124),Z3806⟩,⟨⟨(R u26 Z873 26),Z5798,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2007,(R (R Z7687 u64 64) u128 128),Z2007,Z2007⟩,(R u117 Z2833 117),Z4230⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4686,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1178,(R Z6844 u46 46),Z1178,Z1178⟩,(R u42 Z2246 42),(R (R (R Z3259 u95 95) u123 123) u128 128)⟩,⟨⟨(R u4 Z353 4),(R Z4884 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1568,(R Z7086 u95 95),Z1568,Z1568⟩,Z2489,Z3649⟩,⟨⟨Z653,Z5564,Z653,Z653⟩,⟨Z1871,(R Z7449 u46 46),Z1871,Z1871⟩,(R u53 Z2729 53),Z3868⟩,⟨⟨(R u91 Z958 91),Z5830,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2030,(R (R Z7758 u64 64) u128 128),Z2030,Z2030⟩,(R Z2881 u64 64),Z4395⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4730,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z6892 u95 95),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,Z2325,Z3373⟩,⟨⟨(R u65 Z418 65),Z5231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u42 Z1720 42),(R (R Z7141 u46 46) u95 95),(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2576,Z3710⟩,⟨⟨(R u79 Z738 79),Z5676,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1924,(R (R Z7511 u64 64) u128 128),Z1924,Z1924⟩,(R u117 Z2749 117),Z3950⟩,⟨⟨(R u68 Z1006 68),Z5859,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2065,(R Z7805 u47 47),Z2065,Z2065⟩,(R (R u57 Z2929 57) u58 58),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1114 86),(R Z6722 u95 95),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2128 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z225,(R Z4825 u78 78),Z225,Z225⟩,⟨(R (R u26 Z1313 26) u58 58),(R (R (R Z6991 u64 64) u92 92) u128 128),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,Z2429,Z3471⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z5294,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1805,(R Z7253 u46 46),Z1805,Z1805⟩,(R Z2663 u123 123),Z3763⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5743,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1972,(R Z7633 u92 92),Z1972,Z1972⟩,(R u117 (R u86 Z2789 86) 117),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4646,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,Z6781,Z1134,Z1134⟩,Z2222,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z327 79),(R Z4868 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1496 u95 95),(R Z7042 u92 92),(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2448,Z3586⟩,⟨⟨(R u68 Z583 68),Z5540,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1837 4),(R Z7358 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2705,Z3828⟩,⟨⟨(R u86 Z897 86),Z5807,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2011,(R (R Z7694 u47 47) u92 92),Z2011,Z2011⟩,(R u117 Z2843 117),Z4246⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4694,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1182,(R Z6859 u46 46),Z1182,Z1182⟩,(R Z2267 u60 60),Z3319⟩,⟨⟨(R u68 Z367 68),(R Z4892 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z7107 u92 92),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,Z2498,Z3675⟩,⟨⟨Z658,Z5568,Z658,Z658⟩,⟨(R u53 Z1885 53),(R (R Z7467 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2736 53),Z3876⟩,⟨⟨(R u4 Z973 4),Z5837,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2036,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2036,Z2036⟩,Z2904,Z4402⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4776 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,(R (R Z6900 u64 64) u128 128),Z1235,Z1235⟩,Z2342,Z3384⟩,⟨⟨(R u65 Z428 65),Z5261,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1735,Z7150,Z1735,Z1735⟩,(R Z2585 u58 58),Z3718⟩,⟨⟨(R u79 Z746 79),Z5691,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1945 u46 46),(R Z7522 u95 95),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2753,(R Z3982 u78 78)⟩,⟨⟨Z1023,Z5868,Z1023,Z1023⟩,⟨Z2073,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2073,Z2073⟩,(R u121 Z2934 121),Z4505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1118 86),(R (R Z6730 u64 64) u128 128),(R u86 Z1118 86),(R u86 Z1118 86)⟩,(R (R u42 Z2160 42) u58 58),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z250,(R Z4843 u78 78),Z250,Z250⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R Z7015 u64 64) u128 128),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,Z2433,Z3501⟩,⟨⟨Z546,Z5305,Z546,Z546⟩,⟨Z1815,(R (R Z7271 u64 64) u128 128),Z1815,Z1815⟩,Z2672,Z3782⟩,⟨⟨Z811,Z5752,Z811,Z811⟩,⟨Z1976,(R (R (R Z7659 u64 64) u95 95) u128 128),Z1976,Z1976⟩,(R u53 Z2809 53),Z4212⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4667,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R (R Z6792 u64 64) u128 128),Z1146,Z1146⟩,(R Z2236 u123 123),(R Z3207 u128 128)⟩,⟨⟨(R u4 Z339 4),(R Z4872 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1506 26),(R Z7065 u47 47),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3595⟩,⟨⟨Z605,Z5553,Z605,Z605⟩,⟨(R u68 Z1853 68),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u124 Z2710 124),Z3833⟩,⟨⟨(R Z938 u27 27),Z5813,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2021,(R (R Z7719 u46 46) u92 92),Z2021,Z2021⟩,(R u117 Z2847 117),Z4378⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4706,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z6873 u64 64) u128 128),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,(R u124 Z2285 124),Z3337⟩,⟨⟨(R u68 Z377 68),(R Z4897 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u1 Z1663 1),(R Z7122 u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 (R u53 Z2512 53) 57),Z3683⟩,⟨⟨Z669,Z5576,Z669,Z669⟩,⟨(R u117 Z1905 117),(R (R Z7478 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2740 117),Z3880⟩,⟨⟨(R u4 Z982 4),Z5843,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2052,(R (R Z7773 u47 47) u95 95),Z2052,Z2052⟩,(R Z2909 u128 128),Z4413⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4780 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6940,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2347,Z3422⟩,⟨⟨(R u26 Z452 26),Z5277,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1762 u106 106),(R (R Z7162 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2609,Z3729⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z5720,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R Z1950 u46 46),(R Z7553 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2758 53),(R Z3996 u78 78)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z6377,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2079,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2079,Z2079⟩,(R u121 Z2943 121),Z4522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4538,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),(R (R Z6669 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z206 65),(R Z4817 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u26 Z1296 26),(R (R Z6958 u64 64) u128 128),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R Z2395 u106 106),Z3443⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z5283,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1788,(R (R Z7187 u64 64) u128 128),Z1788,Z1788⟩,Z2635,Z3739⟩,⟨⟨Z771,Z5730,Z771,Z771⟩,⟨Z1963,(R Z7574 u46 46),Z1963,Z1963⟩,(R u117 Z2782 117),(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4622,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1125 86),(R (R Z6747 u64 64) u128 128),(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2198,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z281,(R Z4851 u78 78),Z281,Z281⟩,⟨Z1450,(R Z7027 u46 46),Z1450,Z1450⟩,Z2438,Z3564⟩,⟨⟨(R u4 Z557 4),Z5527,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1825 4),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u124 Z2697 124),Z3789⟩,⟨⟨(R u65 Z849 65),Z5794,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2003 u47 47),(R (R Z7682 u46 46) u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u53 Z2820 53),Z4224⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4674,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1174,Z6823,Z1174,Z1174⟩,Z2242,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z4879 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1530 96),(R Z7079 u47 47),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2484,Z3633⟩,⟨⟨(R u79 Z640 79),Z5559,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u68 Z1862 68),(R Z7430 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2724 53),Z3854⟩,⟨⟨(R u91 Z952 91),Z5822,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2027,(R Z7735 u95 95),Z2027,Z2027⟩,Z2875,Z4390⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4718,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1216 96),(R (R Z6883 u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R (R Z2318 u46 46) u47 47),Z3355⟩,⟨⟨(R u1 Z392 1),Z5226,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1700 65),(R Z7133 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3696⟩,⟨⟨(R u79 Z733 79),Z5583,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u117 Z1914 117),Z7495,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2745 117),Z3885⟩,⟨⟨(R u4 Z990 4),Z5852,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2060,(R Z7800 u47 47),Z2060,Z2060⟩,(R u57 Z2922 57),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4590,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1105 86),Z6716,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2123 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z213 65),(R Z4821 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u26 Z1305 26),(R Z6978 u46 46),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R (R Z2399 u78 78) u106 106),Z3456⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z5290,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1799,(R Z7234 u46 46),Z1799,Z1799⟩,Z2658,Z3759⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5737,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1968,(R Z7615 u47 47),Z1968,Z1968⟩,(R u117 (R u86 Z2786 86) 117),(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4634,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,(R Z6775 u46 46),Z1129,Z1129⟩,(R Z2215 u47 47),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z316 79),(R Z4855 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1472,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1472,Z1472⟩,(R u79 Z2445 79),Z3581⟩,⟨⟨(R u4 Z566 4),Z5535,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1833 4),(R Z7304 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u124 Z2701 124),Z3823⟩,⟨⟨(R u26 Z879 26),Z5800,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2008,(R (R Z7688 u92 92) u95 95),Z2008,Z2008⟩,(R u117 Z2834 117),Z4234⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4689,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1179 u95 95),(R (R Z6847 u64 64) u128 128),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2249,(R (R (R Z3260 u95 95) u123 123) u128 128)⟩,⟨⟨(R u68 Z361 68),(R Z4885 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z7089,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,Z2491,Z3651⟩,⟨⟨Z654,Z5565,Z654,Z654⟩,⟨(R u53 Z1874 53),(R (R Z7452 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2731 53),Z3873⟩,⟨⟨(R u91 Z961 91),Z5831,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2032,(R (R Z7762 u64 64) u128 128),Z2032,Z2032⟩,(R Z2883 u64 64),Z4396⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4770 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z6893,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,Z2328,Z3375⟩,⟨⟨(R u65 Z421 65),Z5233,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u42 Z1723 42),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R Z2581 u58 58),Z3712⟩,⟨⟨(R u79 Z740 79),Z5678,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1925,(R (R Z7513 u92 92) u95 95),Z1925,Z1925⟩,(R u117 Z2750 117),Z3966⟩,⟨⟨(R u68 Z1008 68),Z5862,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2066,(R (R Z7807 u64 64) u128 128),Z2066,Z2066⟩,(R u121 Z2931 121),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4605,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1115 86),Z6725,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u42 Z2151 42),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨Z228,(R Z4838 u78 78),Z228,Z228⟩,⟨(R u91 Z1381 91),(R (R Z7000 u64 64) u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2430,Z3472⟩,⟨⟨(R u79 Z532 79),Z5296,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1808,(R Z7254 u47 47),Z1808,Z1808⟩,(R Z2665 u123 123),Z3775⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5746,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1973,(R (R (R Z7642 u64 64) u92 92) u128 128),Z1973,Z1973⟩,Z2806,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4658,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,Z6787,Z1135,Z1135⟩,Z2224,Z3203⟩,⟨⟨Z330,(R Z4869 u78 78),Z330,Z330⟩,⟨(R Z1497 u95 95),(R Z7049 u46 46),(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2454,Z3589⟩,⟨⟨(R u68 Z587 68),Z5541,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1838 4),(R (R Z7361 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u124 Z2706 124),Z3829⟩,⟨⟨(R u86 Z903 86),Z5809,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2012,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2012,Z2012⟩,(R u117 Z2844 117),Z4250⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4696,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1189,(R (R Z6862 u64 64) u128 128),Z1189,Z1189⟩,(R u124 Z2274 124),Z3323⟩,⟨⟨(R u68 Z371 68),(R Z4893 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z7108,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,(R Z2503 u128 128),Z3677⟩,⟨⟨Z663,Z5570,Z663,Z663⟩,⟨Z1893,(R Z7470 u46 46),Z1893,Z1893⟩,(R u117 Z2737 117),Z3877⟩,⟨⟨(R u4 Z976 4),Z5839,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2038,(R Z7766 u47 47),Z2038,Z2038⟩,(R Z2906 u128 128),Z4404⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4777 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z6916 u64 64) u128 128),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2344,Z3385⟩,⟨⟨(R u65 Z430 65),Z5264,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1750,(R (R Z7151 u64 64) u128 128),Z1750,Z1750⟩,Z2602,Z3719⟩,⟨⟨(R u79 Z749 79),Z5692,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1946 u46 46),Z7525,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2754 53),(R Z3984 u78 78)⟩,⟨⟨(R u53 Z1038 53),Z5871,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2076,(R (R Z7817 u64 64) u128 128),Z2076,Z2076⟩,(R u121 Z2940 121),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1119 86),Z6733,(R u86 Z1119 86),(R u86 Z1119 86)⟩,(R (R (R u42 Z2161 42) u46 46) u58 58),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z251 u22 22),(R Z4844 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R Z7018 u46 46),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,(R u79 Z2434 79),Z3503⟩,⟨⟨(R u4 Z548 4),Z5308,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1816,(R Z7274 u46 46),Z1816,Z1816⟩,Z2673,Z3783⟩,⟨⟨(R u1 Z814 1),Z5789,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,(R (R Z7666 u64 64) u128 128),Z1977,Z1977⟩,(R u53 Z2810 53),Z4218⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4668,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1158,(R Z6802 u46 46),Z1158,Z1158⟩,(R Z2238 u123 123),Z3209⟩,⟨⟨(R u4 Z340 4),(R Z4874 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1507 26),(R (R Z7067 u64 64) u128 128),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3596⟩,⟨⟨Z607,Z5554,Z607,Z607⟩,⟨(R u68 Z1854 68),(R (R Z7397 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2715,Z3835⟩,⟨⟨Z940,Z5816,Z940,Z940⟩,⟨Z2022,(R (R (R Z7722 u64 64) u92 92) u128 128),Z2022,Z2022⟩,(R u117 Z2848 117),Z4385⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4713,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z6874 u46 46),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,(R u124 Z2287 124),Z3341⟩,⟨⟨(R u68 Z378 68),(R Z4899 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u65 Z1689 65),(R (R Z7124 u46 46) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 (R u53 Z2518 53) 57),Z3684⟩,⟨⟨(R Z675 u46 46),Z5577,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u117 Z1907 117),(R (R Z7483 u46 46) u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2741 117),Z3881⟩,⟨⟨(R u4 Z984 4),Z5845,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2055,(R (R (R Z7791 u46 46) u47 47) u95 95),Z2055,Z2055⟩,(R Z2910 u128 128),Z4414⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4782 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1279 121),(R Z6942 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2376,Z3424⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z5278,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨(R Z1764 u106 106),(R (R Z7167 u46 46) u47 47),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2611,Z3733⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z5721,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1951,(R (R Z7561 u46 46) u47 47),Z1951,Z1951⟩,(R u53 Z2759 53),(R Z4001 u78 78)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z6379,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2080,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2080,Z2080⟩,(R u121 Z2944 121),Z4529⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20713 ok20713)
