import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 8191210143922015158310) (lf 90117)) (node (lf 122608365592719) (lf 112160790265932) (lf 122608365592719) (lf 122608365592719)) (node (lf 105015844126878) (lf 1022398488803180558) (lf 105015844126878) (lf 105015844126878)) (node (lf 811043) (lf 999920072951316492) (lf 811043) (lf 811043))) (node (node (lf 1646737) (lf 3359091) (lf 990900782423916606) (lf 1646737)) (node (lf 1035920284480454790) (lf 94565516967980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 1022424877887946778) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 6493992585651732906004) (lf 1941707) (lf 1941707))) (node (node (lf 11879587985) (lf 11678031918) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 1035926877187604532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730767) (lf 1022431476434206768) (lf 16040730767) (lf 16040730767)) (node (lf 9224480056518695862450) (lf 990896381692985366) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 117656804900950) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740181) (lf 102262098362426) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 1022439175163199568) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 7010609512704666730528) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3244369) (lf 8560136023695180660784) (lf 1335431)) (node (lf 10805829785) (lf 125354929799268) (lf 10805829785) (lf 10805829785)) (node (lf 855787295642878112) (lf 1130491477332590612) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9003074085041039229124) (lf 990876589946519566) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476787339) (lf 3408255) (lf 999920076709412932) (lf 11476787339)) (node (lf 12416524455) (lf 11677859886) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 1022420480244023328) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 7674692292762348781588) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 12483338298) (lf 14161207443) (lf 14161207443)) (node (lf 97318524510351) (lf 12483280954) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 138003474743352) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007273) (lf 6493974574551758274586) (lf 2007273) (lf 2007273))) (node (node (lf 14698373275) (lf 8926511216) (lf 14698373275) (lf 14698373275)) (node (lf 171527639564312) (lf 126452293746772) (lf 171527639564312) (lf 171527639564312)) (node (lf 12691792317210438467608) (lf 6493893502061884063756) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195163) (lf 990906277968871456) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1613957) (lf 3440987) (lf 8560262124484747264048) (lf 1613957)) (node (lf 55528894275619) (lf 102266124582956) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1022439171136667668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 6936768483318561112078) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 117658348462166) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234467) (lf 95665968250926) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 1022408385884373028) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 7674539171474529533974) (lf 8523735087) (lf 8523735087))) (node (node (lf 1252013892092182534) (lf 1106046) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 62125695688749) (lf 125358687682646) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 1130525564877914172) (lf 14430134467) (lf 14430134467)) (node (lf 25502253116) (lf 990900780007997466) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832607387) (lf 918829992099020846) (lf 14832607387) (lf 14832607387)) (node (lf 11584825526706189451290) (lf 1026940569324912730) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245001371) (lf 7969732107153134878732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7674674287159932289060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3424615) (lf 7231979464182001549372) (lf 335889)) (node (lf 6641602578041397330052) (lf 918828887621337132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504451858438) (lf 1130517865746268182) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241481) (lf 1044956069359321102) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731791) (lf 810742499852582956) (lf 2214731791) (lf 2214731791)) (node (lf 90673421238057828838834188) (lf 8412634130898297126964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 1022420480646676518) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 7674638250666331865110) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214797333) (lf 117656804573268) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 15435956326) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907527) (lf 124809335308356) (lf 65427317907527) (lf 65427317907527)) (node (lf 3383707) (lf 7674593220167616217120) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853150860) (lf 14362591318) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12685107373) (lf 1022408384273760268) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 8191183108030599725068) (lf 14967070879) (lf 14967070879)) (node (lf 3473717) (lf 8191327236412815376420) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 990910676418101286) (lf 548871)) (node (lf 8191210140627843104910) (lf 10604232788) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564857) (lf 1022408384407977998) (lf 1564857) (lf 1564857)) (node (lf 1859747) (lf 7674512145478718750734) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3449251) (lf 8191291221909447508030) (lf 7379454317793767374980)) (node (lf 2751782949) (lf 94566456623148) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 1022435873004388378) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 990882087907393556) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 95665967710215) (lf 1204243) (lf 1204243)) (node (lf 26941189349415) (lf 1026919679543509044) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040845511) (lf 1022439173015715888) (lf 16040845511) (lf 16040845511)) (node (lf 2023543) (lf 8191237156723686408214) (lf 2023543) (lf 2023543))) (node (node (lf 1270046982567772170) (lf 119855828156506) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 103916265447589) (lf 102263038017594) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 124809335472216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195157) (lf 8191201133424225517600) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3424597) (lf 990899681972748336) (lf 1335443)) (node (lf 1335331) (lf 7527055302971760164908) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1130500273425743892) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 7674566188674247294990) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3539327) (lf 999920076843630662) (lf 1155085)) (node (lf 15637749925) (lf 918829989951537198) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 1022425977802244128) (lf 6107521035) (lf 6107521035)) (node (lf 893005) (lf 7674701299961603538964) (lf 893005) (lf 893005))) (node (node (lf 1220629) (lf 14362386518) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 13690994764) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078722576) (lf 882808887701962812) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443580601) (lf 6936714446720102334490) (lf 16443580601) (lf 16443580601))) (node (node (lf 120409073868947) (lf 11544018988) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 981902374027870294) (lf 12416622745) (lf 12416622745)) (node (lf 119311374549144) (lf 7231790286609372577804) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244321) (lf 999920074293493792) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3162463) (lf 990895284463042616) (lf 319495)) (node (lf 88253503491431971867082756) (lf 119858310889516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571876035) (lf 1022401787874983958) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 7674674275065304383502) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1215997189231337478) (lf 119857371734106) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12550791339) (lf 12080382004) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 1022420480512458788) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913457) (lf 6789122477532624715798) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171548823) (lf 102263507894330) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 14630518874) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 981902380672499858) (lf 1130512370872401982) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1720444884563640414) (lf 999920073890840602) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12684894349) (lf 1026916383156109358) (lf 12684894349) (lf 12684894349)) (node (lf 105015911211163) (lf 125352782102624) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 7010510422517748121612) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326247) (lf 7674692301558441803812) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598057) (lf 3228009) (lf 990899682778054716) (lf 598057)) (node (lf 8412526040113757855876) (lf 918828890439909420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15503794375) (lf 1022439171270885398) (lf 15503794375) (lf 15503794375)) (node (lf 893003) (lf 7969669061156398088212) (lf 893003) (lf 893003))) (node (node (lf 3288473613) (lf 837764097616855084) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 1026919677798547508) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1022435873809694758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 7305739397988488773654) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 9060614228) (lf 5972959257) (lf 5972959257)) (node (lf 837768498751226002) (lf 918836586081779770) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748167) (lf 1044959921273897028) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 6789194540624220913696) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282391) (lf 15436333158) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685058221) (lf 1022420478901846028) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 8191201122429109239820) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227961) (lf 6936768496512700645414) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 7231952435987167510576) (lf 286739)) (node (lf 158331889188880) (lf 119857371414618) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548473) (lf 1022424877082640398) (lf 1548473) (lf 1548473)) (node (lf 13134568226422340206660) (lf 6936651389728249266190) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1812062219) (lf 3391869) (lf 8560289153779092930622) (lf 1812062219)) (node (lf 3288670245) (lf 102266258800686) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1044959918455324698) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 6789194534027151147028) (lf 2056395) (lf 2056395))) (node (node (lf 5570207763) (lf 837768490630152199) (lf 5570207763) (lf 5570207763)) (node (lf 34637904994319) (lf 112162668904506) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159878) (lf 1022421581366280248) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023655) (lf 8560181045397803286550) (lf 2023655) (lf 2023655))) (node (node (lf 10671579283) (lf 7516979207) (lf 10671579283) (lf 10671579283)) (node (lf 6936804533563976614036) (lf 112158642667596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1044959922616074328) (lf 1777753) (lf 1777753)) (node (lf 3326229) (lf 8191210140623480274976) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3490135) (lf 990900781484392496) (lf 1089541)) (node (lf 11476967587) (lf 783720901618548780) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1022421578950361108) (lf 14161633475) (lf 14161633475)) (node (lf 65427989127239) (lf 6493992582353198022670) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81000834017446539126980612) (lf 95668115906606) (lf 1044956073788506192) (lf 81000834017446539126980612)) (node (lf 8560118009301034123428) (lf 963865986225324078) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 1022435873407041568) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 990900779605344276) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981044251920580612) (lf 1106016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015105872015) (lf 13691240524) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912656949392) (lf 936852083230507068) (lf 114912656949392) (lf 114912656949392)) (node (lf 15638143161) (lf 6936768489915630878746) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805797005) (lf 981879287370694700) (lf 10805797005) (lf 10805797005)) (node (lf 1515689) (lf 8486529212276024311894) (lf 1515689) (lf 1515689)) (node (lf 1558297154224275530) (lf 990874390789013516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359011) (lf 6789194542823244169252) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1368199) (lf 3440993) (lf 8191210153817619808312) (lf 1368199)) (node (lf 125905424130211) (lf 11543642156) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412634141899923931268) (lf 1022413882503069718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 7969840194643703595022) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11745239183) (lf 126454441484390) (lf 11745239183) (lf 11745239183)) (node (lf 6862972516324592599178) (lf 12080627764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 1022431475628900388) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510795824) (lf 8191075027137100775446) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963853893275631750) (lf 112156629106695) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879702697) (lf 14630764634) (lf 11879702697) (lf 11879702697)) (node (lf 1531270608053633044) (lf 124809335259198) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884494345342271550) (lf 6789140497428692369440) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14832279693) (lf 12080889908) (lf 14832279693) (lf 14832279693)) (node (lf 9224218816401005428890) (lf 138001326563388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 7010555458514021908492) (lf 1826911) (lf 1826911)) (node (lf 3457327) (lf 8560136017098110894116) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384583) (lf 3359083) (lf 7969930291925018607676) (lf 1384583)) (node (lf 10847144904496058220550) (lf 963864884700430380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 1022405086678351898) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 6051252713483388846100) (lf 909355) (lf 909355))) (node (node (lf 5436219409) (lf 94564442800135) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511117) (lf 8043744285419708792884) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415751) (lf 1130525563401519142) (lf 14027415751) (lf 14027415751)) (node (lf 2023635) (lf 8560117995003019984918) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 981902375437156438) (lf 12416393367) (lf 12416393367)) (node (lf 33538930286613) (lf 102263037788218) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 138003474858054) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 990888685782564896) (lf 3195149) (lf 3195149))) (node (node (lf 105014032031895) (lf 981886983952089146) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564735) (lf 1022431474018287628) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 7674728317161321299980) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391803) (lf 8191147093527231856678) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 7674692308155511570480) (lf 1204357)) (node (lf 1297089471455625232) (lf 119857371660378) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12416589985) (lf 124809334865934) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132901) (lf 8191029986742780477454) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403029131) (lf 3506557) (lf 7969930296323065118788) (lf 10403029131)) (node (lf 7046832169) (lf 119858445107246) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1130500274231050272) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 990888684977258516) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 98965106982964) (lf 12013707411) (lf 12013707411)) (node (lf 91277957880799342247591950) (lf 12483035194) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978771065127054) (lf 1022431476971077688) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023641) (lf 990910675344359446) (lf 2023641) (lf 2023641))) (node (node (lf 12550627475) (lf 1035953267547095140) (lf 12550627475) (lf 12550627475)) (node (lf 9002857884217955877012) (lf 117656200593492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 138004280344680) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 7674737335355692335136) (lf 3277079) (lf 3277079)))) (node (node (node (lf 565253) (lf 3277145) (lf 8191291214212866113584) (lf 565253)) (node (lf 12013887651) (lf 810742497369554988) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 1130517865612050452) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 7674593210272011567118) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758472331) (lf 1294471) (lf 1044957174105440350) (lf 13758472331)) (node (lf 3959808043) (lf 1035923578652721198) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1022439171941974048) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 990910675210141716) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147925139) (lf 917511) (lf 12147925139) (lf 12147925139)) (node (lf 8781505959783715651726) (lf 917588) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 1022435875286089788) (lf 6107619411) (lf 6107619411)) (node (lf 3113068) (lf 990893083426488346) (lf 3113068) (lf 3113068))) (node (node (lf 12684845205) (lf 94568604221484) (lf 12684845205) (lf 12684845205)) (node (lf 34638576115739) (lf 1026940568519573594) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350227) (lf 990879888347234316) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227941) (lf 990888686051000356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204807) (lf 3375461) (lf 990906279579484216) (lf 204807)) (node (lf 99517413531813) (lf 8043618180232095678508) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1022420479572934678) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 990900779202691086) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11745353871) (lf 10604290174) (lf 11745353871) (lf 11745353871)) (node (lf 33538393350157) (lf 8043618184630142189620) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960662733) (lf 1044959919126413348) (lf 130306960662733) (lf 130306960662733)) (node (lf 974931) (lf 8191093041535610290198) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 112157702848519) (lf 1677910037) (lf 1677910037)) (node (lf 797232803100295312) (lf 1032288) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65427317923927) (lf 1130531062570352702) (lf 65427317923927) (lf 65427317923927)) (node (lf 3260675) (lf 8191093047033168429088) (lf 3260675) (lf 3260675))) (node (node (lf 990879889287708812) (lf 98966650732596) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094124085) (lf 1022401787203895308) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451415) (lf 990888684440387596) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 8191246171619522560036) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384581) (lf 3408241) (lf 8191327249606954909756) (lf 1384581)) (node (lf 127005338443943) (lf 981879283209945132) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 1022413882771505178) (lf 4899528773) (lf 4899528773)) (node (lf 13355938164704931299370) (lf 7674566191972782178324) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14026940559) (lf 94567060602924) (lf 14026940559) (lf 14026940559)) (node (lf 130303739076749) (lf 981883681256456244) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730823) (lf 1022420481317765168) (lf 16040730823) (lf 16040730823)) (node (lf 2056371) (lf 7969840199041750106134) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 1035945570965700694) (lf 14563877013) (lf 14563877013)) (node (lf 11363464596172608782356) (lf 963872583295090746) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122609976631447) (lf 1022435876628267088) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326221) (lf 7674674284960909033504) (lf 3326221) (lf 3326221))) (node (node (lf 122608365592731) (lf 102265185501242) (lf 122608365592731) (lf 122608365592731)) (node (lf 174830805049390) (lf 138003474382860) (lf 174830805049390) (lf 174830805049390)) (node (lf 1859683) (lf 990906276626694156) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 7010609516003201613862) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 8191246172719034187814) (lf 90119)) (node (lf 7010483411371519295630) (lf 10603987028) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819341489) (lf 1022399588314824718) (lf 12819341489) (lf 12819341489)) (node (lf 1876195) (lf 1044956069225103372) (lf 1876195) (lf 1876195))) (node (node (lf 1384601) (lf 3424627) (lf 8191246185913173721150) (lf 1384601)) (node (lf 1035923583082487942) (lf 94566456492076) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 1022425977399590938) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 6936714443421567451156) (lf 1941675) (lf 1941675))) (node (node (lf 14027071633) (lf 11677319175) (lf 14027071633) (lf 14027071633)) (node (lf 8707709974640019669132) (lf 98963563479092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966939847) (lf 1022435874480783408) (lf 14966939847) (lf 14966939847)) (node (lf 2007269) (lf 8191210135125922136086) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 119855693693018) (lf 1269787) (lf 1269787)) (node (lf 103915996995749) (lf 102263037886522) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 1130525566220091472) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 7674692299359418548256) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3260753) (lf 990896383437815856) (lf 1204363)) (node (lf 10805829777) (lf 126454441427046) (lf 10805829777) (lf 10805829777)) (node (lf 1597507) (lf 1022407285298987028) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 6125039686479826386958) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624270987) (lf 3441023) (lf 8560289157077627813956) (lf 13624270987)) (node (lf 15637749927) (lf 11677974574) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1130506871300915232) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 7969840197942238478356) (lf 893029) (lf 893029))) (node (node (lf 12013756563) (lf 12482723847) (lf 12013756563) (lf 12013756563)) (node (lf 97318524477583) (lf 13690896460) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192721) (lf 1130525564609478712) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007257) (lf 7674566195271317061658) (lf 2007257) (lf 2007257))) (node (node (lf 102815008776339) (lf 8456634375) (lf 102815008776339) (lf 102815008776339)) (node (lf 171527639466008) (lf 8456634452) (lf 171527639466008) (lf 171527639466008)) (node (lf 12691792317210304249880) (lf 7674485122781442850828) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244315) (lf 8560226086891635212320) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3473755) (lf 999920075367235632) (lf 1105927)) (node (lf 29140078370853) (lf 112161729380396) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 1130525562193559572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 7674638246268285353998) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1171471) (lf 117658348478550) (lf 1171471) (lf 1171471)) (node (lf 12550774955) (lf 112162266251316) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 990876590483390486) (lf 1958119) (lf 1958119))) (node (node (lf 10256777027746147745798) (lf 102260219002885) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 62125695688745) (lf 126458199326806) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 1044938474623098940) (lf 14430134419) (lf 14430134419)) (node (lf 69826975227967) (lf 990906277566218266) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10805747853) (lf 95668115505198) (lf 10805747853) (lf 10805747853)) (node (lf 11584834533905444192282) (lf 1026940570264436826) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029675210) (lf 990882087370522636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 990893084097576996) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598033) (lf 3457383) (lf 990896384243122236) (lf 598033)) (node (lf 8412490009117514285188) (lf 7896125292435443646508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 1022435872735952918) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241449) (lf 5903633724897170210836) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473615) (lf 810742494416699399) (lf 3288473615) (lf 3288473615)) (node (lf 97318390292645) (lf 8486421107193269551156) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 1022424878693253158) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023669) (lf 990888685111476246) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 119855827861588) (lf 3825410069) (lf 3825410069)) (node (lf 12148170899) (lf 15436071014) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 138003474841668) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 990883188224344096) (lf 3178761) (lf 3178761))) (node (node (lf 88521357615255) (lf 14631026778) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548475) (lf 1022413881831981068) (lf 1548475) (lf 1548475)) (node (lf 14967038111) (lf 7010609501709550452748) (lf 14967038111) (lf 14967038111)) (node (lf 3522869) (lf 999920074561929252) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 8191327237512327004198) (lf 155659)) (node (lf 8191210140627843072142) (lf 981902377114878038) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564849) (lf 1022413881966198798) (lf 1564849) (lf 1564849)) (node (lf 1876069) (lf 990873291411587086) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3187075) (lf 990910678028714046) (lf 1138699)) (node (lf 3288670247) (lf 98967723868206) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 124809334964250) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 990883187419037716) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 12080685108) (lf 1543675923) (lf 1543675923)) (node (lf 34637904994343) (lf 1035926877858742324) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966907023) (lf 1044959919931719728) (lf 14966907023) (lf 14966907023)) (node (lf 8523800679) (lf 7674737329858134196246) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270064574753816586) (lf 125351037239303) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 103916265447573) (lf 963882476886474828) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 138003475005528) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227925) (lf 7674701306558673305632) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3473749) (lf 8191237171017337569328) (lf 1597587)) (node (lf 2617548835) (lf 8043564137036567134252) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1022418280415428628) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 990879888481452046) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 1089543) (lf 990910679236673616) (lf 42334217707533)) (node (lf 12416589993) (lf 95665968021550) (lf 12416589993) (lf 12416589993)) (node (lf 1679563) (lf 1130512368859136032) (lf 1679563) (lf 1679563)) (node (lf 892973) (lf 990896381558767636) (lf 892973) (lf 892973))) (node (node (lf 46732801122323) (lf 14630838362) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015105904807) (lf 125358016593996) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553901350691461164236816) (lf 1022424880169648188) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1908953) (lf 6494001596149522546714) (lf 1908953) (lf 1908953))) (node (node (lf 120409073868939) (lf 837764099294576684) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515701) (lf 981902374967394390) (lf 1515701) (lf 1515701)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 1044956070567280672) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3318163) (lf 8560136028093227171896) (lf 581639)) (node (lf 88255274378863047984037892) (lf 11543511084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 1022405086409916438) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 990893082621181966) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96216999387275) (lf 10603986951) (lf 96216999387275) (lf 96216999387275)) (node (lf 11745452171) (lf 125356405981236) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 1022421580024102948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454063665) (lf 7674566193072293806102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118208171532435) (lf 102263037575175) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914795094032) (lf 125358956118106) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 1022431477373730878) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640382) (lf 1044956070164627482) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14832377997) (lf 1035923582410866734) (lf 14832377997) (lf 14832377997)) (node (lf 9224227824150620029098) (lf 8456634464) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 7305658327697637818380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440941) (lf 7969840206738331500580) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760605869320014184452) (lf 3260777) (lf 7969885255928744820796) (lf 79791760605869320014184452)) (node (lf 1368103) (lf 963864884029325356) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1130525562327777302) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 990874391325884436) (lf 892971) (lf 892971))) (node (node (lf 5435957261) (lf 918828887084204039) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511141) (lf 1035926877187506228) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 124809335062566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 7674674279463350894614) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 8456404997) (lf 5973155865) (lf 5973155865)) (node (lf 1482805) (lf 918836587021303866) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1022431477910601798) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 6936768493214165762080) (lf 3293449) (lf 3293449))) (node (node (lf 122606352326807) (lf 1294448) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548469) (lf 1022421578413490188) (lf 1548469) (lf 1548469)) (node (lf 53332689952801) (lf 7674701295563557027852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277113) (lf 7674638259462424887334) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 990893084902883376) (lf 548883)) (node (lf 1297089471455625232) (lf 1026940572411920474) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685025441) (lf 1022425976594284558) (lf 12685025441) (lf 12685025441)) (node (lf 13134568226422340206628) (lf 7305586271203111387150) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 2885902347) (lf 3416479) (lf 7674737355146901635140) (lf 2885902347)) (node (lf 3825541157) (lf 112161863598126) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1022407286104293408) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 6936768486617095995412) (lf 2056363) (lf 2056363))) (node (node (lf 1812127763) (lf 98961684070407) (lf 1812127763) (lf 1812127763)) (node (lf 34637770711055) (lf 12482936890) (lf 34637770711055) (lf 34637770711055)) (node (lf 999913480043151502) (lf 1130507972423172152) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023639) (lf 990906277297782806) (lf 2023639) (lf 2023639))) (node (node (lf 10671579275) (lf 9060614240) (lf 10671579275) (lf 10671579275)) (node (lf 9002857885867424759972) (lf 981902372551442516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 124809469722718) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 7305793446681575456800) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106501) (lf 3178841) (lf 8560181059691454447664) (lf 106501)) (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1022424877485293588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127207) (lf 7674584203072756809742) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9887797121270128132100) (lf 98966650789940) (lf 999920078051590232) (lf 9887797121270128132100)) (node (lf 1400875) (lf 981880382721572910) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1130522264463933472) (lf 1663171) (lf 1663171)) (node (lf 130307430383788) (lf 8191246162823429537812) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 83418980840614172431630340) (lf 15301910628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010555477762724118670) (lf 14630469716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 1022431477239513148) (lf 1728595) (lf 1728595)) (node (lf 1108019664322756792) (lf 7010555466210603302938) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12684894363) (lf 94568603975724) (lf 12684894363) (lf 12684894363)) (node (lf 1515673) (lf 1026938371241181270) (lf 1515673) (lf 1515673)) (node (lf 1558297154224275482) (lf 8191029985643268849676) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457315) (lf 6936768495413189017636) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1630343) (lf 3473761) (lf 990899682509619256) (lf 1630343)) (node (lf 99517413499043) (lf 11543756844) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026930679425286276) (lf 1130500273559961622) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 990895281644470286) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96217938911371) (lf 126454441500774) (lf 96217938911371) (lf 96217938911371)) (node (lf 1417261) (lf 7527109350565335220276) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 1022435873675477028) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488242360368) (lf 8560009908611962896406) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 963857191877664902) (lf 112159246516300) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11879702673) (lf 15301640288) (lf 11879702673) (lf 11879702673)) (node (lf 1531272257522401300) (lf 138003474792510) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162371) (lf 6936714450018637217824) (lf 3162371) (lf 3162371))) (node (node (lf 14832607381) (lf 837768497341087796) (lf 14832607381) (lf 14832607381)) (node (lf 9224227823600260169882) (lf 1022395190134030348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034775) (lf 7231916387398939181068) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 7674701308757696561188) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1646727) (lf 3457387) (lf 990906279847919676) (lf 1646727)) (node (lf 10847144907794660253702) (lf 8412679162496524402732) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15503909063) (lf 1130491477735243802) (lf 15503909063) (lf 15503909063)) (node (lf 811083) (lf 6493974571253223391252) (lf 811083) (lf 811083))) (node (node (lf 9731956877) (lf 1026915279751708679) (lf 9731956877) (lf 9731956877)) (node (lf 130304812916909) (lf 963869282746941492) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966989003) (lf 1044959919260631078) (lf 14966989003) (lf 14966989003)) (node (lf 2023603) (lf 7231970436092025864214) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 981902375571374166) (lf 14563877015) (lf 14563877015)) (node (lf 31339638464533) (lf 8043744288718243676218) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 1022439174492110918) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 8191147090228696973344) (lf 3244301) (lf 3244301))) (node (node (lf 122606218076311) (lf 102265185370170) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216705583) (lf 1130517865075179532) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457250336) (lf 8560172032700990390284) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506491) (lf 8560081975002093977638) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 7969840213335401267248) (lf 1335429)) (node (lf 1297089471455625232) (lf 125354929586272) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1515697) (lf 138003474399246) (lf 1515697) (lf 1515697)) (node (lf 134705812644005) (lf 6125012664882062114830) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476770955) (lf 3539325) (lf 990906280384790596) (lf 11476770955)) (node (lf 7046897705) (lf 11677728814) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1022418281220735008) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 7674674278363839266836) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161191059) (lf 1026919677798285319) (lf 14161191059) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 125356808634426) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770662473870) (lf 1130517868027969592) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023609) (lf 999920073622405142) (lf 2023609) (lf 2023609))) (node (node (lf 14698111123) (lf 125351842578439) (lf 14698111123) (lf 14698111123)) (node (lf 9002857885867424645268) (lf 119853210615892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691792317210438565960) (lf 1044959923018727518) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293463) (lf 990900780410650656) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155205) (lf 3293529) (lf 8560226095687728234544) (lf 1155205)) (node (lf 8338730055520019054755) (lf 8486313016404165951532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 1022435872601735188) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 7969741115451901263886) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11611021453) (lf 102265185058823) (lf 11611021453) (lf 11611021453)) (node (lf 3959775267) (lf 8486529190285791756334) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 1130525562998865952) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 8191327227616722354196) (lf 7584210991) (lf 7584210991))) (node (node (lf 12147957909) (lf 1032197) (lf 12147957909) (lf 12147957909)) (node (lf 8781505959783715618958) (lf 1032276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586627) (lf 120958896332860) (lf 6107586627) (lf 6107586627)) (node (lf 25502253116) (lf 990895282449776666) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832328853) (lf 810743601041932334) (lf 14832328853) (lf 14832328853)) (node (lf 11584834534455804051498) (lf 119854284406874) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610379350171) (lf 6936714439023520940044) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260709) (lf 8191147092427720228900) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335879) (lf 3424613) (lf 990910677626060856) (lf 335879)) (node (lf 125905692598437) (lf 837764095133827116) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664485213765386246) (lf 1022424877619511318) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257893) (lf 990906276760911886) (lf 15638257893) (lf 15638257893))) (node (node (lf 6420178585566483398790) (lf 10604232711) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538124849165) (lf 837768493180338228) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301325) (lf 1022413883576811558) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 7305658333195195957270) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 112158642372613) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1022425980218163268) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 8560027928508030550048) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853200020) (lf 12483543098) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4094124077) (lf 1022405085738827788) (lf 4094124077) (lf 4094124077)) (node (lf 1576329145255452758) (lf 8191147079233580695564) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3309873) (lf 990906278237306916) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3441009) (lf 8560262131081817030716) (lf 1646725)) (node (lf 127005338427555) (lf 981879284283686956) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 846761398985261082) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 7969714097152671875092) (lf 1958125) (lf 1958125))) (node (node (lf 10805715085) (lf 94566456066053) (lf 10805715085) (lf 10805715085)) (node (lf 6936768500368374268044) (lf 981883682330198068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027382927) (lf 1130507971886301232) (lf 14027382927) (lf 14027382927)) (node (lf 1859795) (lf 990895282181341206) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 1035945571099918422) (lf 12416458905) (lf 12416458905)) (node (lf 11363464594523139899412) (lf 981886979791339578) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 118211661586583) (lf 1130522267685158992) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 990893083829141536) (lf 3162383) (lf 3162383))) (node (node (lf 105014031999119) (lf 102265185615930) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325103) (lf 1022439170599796748) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 8560226075896518934540) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 8191201136722760400934) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 990906278371524646) (lf 155655)) (node (lf 8191075032088930599054) (lf 125354929586260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564861) (lf 1022405085873045518) (lf 1564861) (lf 1564861)) (node (lf 1892579) (lf 5903624714399380570126) (lf 1892579) (lf 1892579))) (node (node (lf 1646745) (lf 3473779) (lf 7969930293024530235454) (lf 1646745)) (node (lf 1035923583015338118) (lf 1026915280557473836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 1022431474957811738) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 7231862348601457147924) (lf 1958115) (lf 1958115))) (node (node (lf 14027202705) (lf 11678048302) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488437388) (lf 98964503003188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624729743) (lf 124809335144496) (lf 13624729743) (lf 13624729743)) (node (lf 2007221) (lf 7305793441184017317910) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707987) (lf 1035947770123173978) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995733) (lf 8486529196882861523002) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 1044959922079203408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326223) (lf 7969840204539308245024) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3342673) (lf 8191210149419573297200) (lf 1335435)) (node (lf 1319065) (lf 10604232816) (lf 1319065) (lf 1319065)) (node (lf 4765294659) (lf 1022408384810631188) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 6493974567954688507918) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476885643) (lf 3473791) (lf 7969930297422576746566) (lf 11476885643)) (node (lf 11879653541) (lf 837765194645454894) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1022421579755667488) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 990895282047123476) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 13691297868) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221927) (lf 117661435084876) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396644407632368042000) (lf 1044959920468590648) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007225) (lf 990879889286758426) (lf 2007225) (lf 2007225))) (node (node (lf 102815008776331) (lf 9060728944) (lf 102815008776331) (lf 102815008776331)) (node (lf 1405154423310975000) (lf 981902372954128470) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384969) (lf 990869992742436876) (lf 14564384969) (lf 14564384969)) (node (lf 3178785) (lf 990910676015448096) (lf 3178785) (lf 3178785)))) (node (node (node (lf 122887) (lf 3490139) (lf 7674692312553558081592) (lf 122887)) (node (lf 55528894308389) (lf 11543412780) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 1044959918052671508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 990888684574605326) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1215980696489771014) (lf 119857371717722) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 1022418281489170468) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 8191048005539336503318) (lf 16040911023) (lf 16040911023))) (node (node (lf 1252047977019793414) (lf 963872580610506757) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 62125695688721) (lf 14362214486) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569923) (lf 1044959920737026108) (lf 14698569923) (lf 14698569923)) (node (lf 69826975096895) (lf 8560226083593100328986) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12684894357) (lf 963865988372807726) (lf 12684894357) (lf 12684894357)) (node (lf 103916399648923) (lf 1035947769519194202) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 8191093036038052151308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 8560118002699601379364) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335897) (lf 3178857) (lf 8191210156016643063868) (lf 335897)) (node (lf 8412526037914533249156) (lf 8486421102795223040044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512067) (lf 124809334931478) (lf 13490512067) (lf 13490512067)) (node (lf 1049465172316979368) (lf 6789077440436839301140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957263) (lf 11543814188) (lf 5435957263) (lf 5435957263)) (node (lf 103915728511147) (lf 918833288486420532) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 1022425978204897318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056437) (lf 8191147084731138834454) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 6443139079) (lf 5972893717) (lf 5972893717)) (node (lf 12550824099) (lf 1032304) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1022439174357893188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 8191102054232423186464) (lf 3211529) (lf 3211529))) (node (node (lf 88521357615247) (lf 1294432) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107381) (lf 1022418279878557708) (lf 12685107381) (lf 12685107381)) (node (lf 122610177982622) (lf 7969840193544191967244) (lf 122610177982622) (lf 122610177982622)) (node (lf 3178809) (lf 1044956070835716132) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 999920074696146982) (lf 286731)) (node (lf 8191210140077751713934) (lf 117658348159062) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564833) (lf 1130500273023090702) (lf 1564833) (lf 1564833)) (node (lf 59930430971941) (lf 5903633721598635327502) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1006739467) (lf 3219847) (lf 8191327250706466537534) (lf 1006739467)) (node (lf 3825541159) (lf 7896017207143898185774) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1022439171539320858) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 8191102047635353419796) (lf 1859787) (lf 1859787))) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (node (lf 26941189316623) (lf 1035926878798266420) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040648847) (lf 846777891659677752) (lf 16040648847) (lf 16040648847)) (node (lf 8523800663) (lf 990900779739562006) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064576834265106) (lf 125353386082400) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 101716973625493) (lf 981896875395989580) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1022439175700070488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277077) (lf 7969849211738563002400) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3490133) (lf 8560172052492199690288) (lf 1597603)) (node (lf 87650737709102135901454371) (lf 783720899605282860) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161584323) (lf 846758100450377748) (lf 14161584323) (lf 14161584323)) (node (lf 65428391796839) (lf 8191075022739054264334) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 9887652990688889487364) (lf 94568604278828) (lf 8560262142076933308496) (lf 9887652990688889487364)) (node (lf 15637815465) (lf 963865984212058158) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1022431475360464928) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 8191210134026410508308) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801155093) (lf 1089632) (lf 46732801155093) (lf 46732801155093)) (node (lf 96218744414351) (lf 126457528238156) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 891816086956720188) (lf 14027432137) (lf 14027432137)) (node (lf 1908921) (lf 7010510430214329516058) (lf 1908921) (lf 1908921))) (node (node (lf 8043618172539877081226) (lf 94568603877420) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 1026938369496318038) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 6051207673089068548108) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293473) (lf 8191102056431446442020) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1171591) (lf 3375457) (lf 7674701319752812838968) (lf 1171591)) (node (lf 88255274414891845003001860) (lf 125355869110316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 1130491477466808342) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 7010609502809062080526) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 10604306528) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550758563) (lf 126455917625396) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 1022424878559035428) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510992464) (lf 7969714098252183502870) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 711652314142883974) (lf 963882479369502796) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11216124826914660876304) (lf 126458467762266) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1531272257522516036) (lf 1130517868430622782) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884563509310) (lf 6125057710773940551712) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14832607393) (lf 95668115734574) (lf 14832607393) (lf 14832607393)) (node (lf 9224227824150620029082) (lf 1035953267077333092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 990883186882166796) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 990895283120865316) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187975) (lf 3309929) (lf 990900782289698876) (lf 1187975)) (node (lf 10846892702916925472774) (lf 94566456393772) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14430036163) (lf 1044959918186889238) (lf 14430036163) (lf 14430036163)) (node (lf 909411) (lf 8191029990041315360788) (lf 909411) (lf 909411))) (node (node (lf 3288604689) (lf 963864884028997637) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 98963563380788) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 138003474595878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 990893083158052886) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 8456404999) (lf 10268893333) (lf 10268893333)) (node (lf 33538661834773) (lf 102261024522298) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110881991) (lf 1022435875957178438) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 7674638256163890004000) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282383) (lf 1294462) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548461) (lf 1022424876948422668) (lf 1548461) (lf 1548461)) (node (lf 53332287299617) (lf 990896381021896716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309881) (lf 7969786164642314584102) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 158336117121048) (lf 1035947771666677850) (lf 158336117121048) (lf 158336117121048)) (node (lf 1548465) (lf 1022431474152505358) (lf 1548465) (lf 1548465)) (node (lf 13134568224772871192612) (lf 7674521152677973508110) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5033385995) (lf 3441021) (lf 990900782826569796) (lf 5033385995)) (node (lf 7046766629) (lf 11677630510) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1022408385615937568) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 7674638249566820237332) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 963869282075574277) (lf 10134659219) (lf 10134659219)) (node (lf 61027123585063) (lf 117660227125306) (lf 61027123585063) (lf 61027123585063)) (node (lf 1071971074081079438) (lf 1022424879901212728) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577781975) (lf 8191291199919214952470) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550660251) (lf 8926511200) (lf 12550660251) (lf 12550660251)) (node (lf 9002857885867424759956) (lf 117654187327572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 138003609256030) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211543) (lf 990899680899006496) (lf 3211543) (lf 3211543)))) (node (node (node (lf 172037) (lf 3211609) (lf 7969930285327948841008) (lf 172037)) (node (lf 11476983971) (lf 7527082324569524437036) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022425976996937748) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 990882087504740366) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270329483268) (lf 1294469) (lf 1044956074325377112) (lf 9887797121270329483268)) (node (lf 3154485291) (lf 981880383795314734) (lf 3154485291) (lf 3154485291)) (node (lf 1794251) (lf 124809335013408) (lf 1794251) (lf 1794251)) (node (lf 1957999) (lf 990906277163565076) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720644) (lf 15435874309) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8781505959783715651750) (lf 786516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 1130517868296405052) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 7674638252865355120666) (lf 2056411) (lf 2056411))) (node (node (lf 14832378011) (lf 1026915283644481580) (lf 14832378011) (lf 14832378011)) (node (lf 1531963) (lf 1035945570495938646) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 6493974566855176880140) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 7674638258362913259556) (lf 3178789) (lf 3178789)))) (node (node (node (lf 57349) (lf 3490145) (lf 8560172056890246201400) (lf 57349)) (node (lf 125905692565667) (lf 7527109346167288709164) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 1022418280549646358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807456308923179341512744) (lf 990896381156114446) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480971) (lf 10604306544) (lf 10671480971) (lf 10671480971)) (node (lf 33538393350181) (lf 837768492375031860) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 124809335046180) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312604388730732592) (lf 6789140491931134230550) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963857191810515078) (lf 1026932871938015239) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11879686313) (lf 15435874400) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 1130525565012131902) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 7674584212968361459744) (lf 3195139) (lf 3195139))) (node (node (lf 14832607373) (lf 981883685417205812) (lf 14832607373) (lf 14832607373)) (node (lf 1548349) (lf 1022398488668962828) (lf 1548349) (lf 1548349)) (node (lf 69825498701915) (lf 7674638245168773726220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 990896382632509476) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187973) (lf 3285391) (lf 8191291220809935880252) (lf 1187973)) (node (lf 96218610196643) (lf 963864885774172204) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466154191170060422) (lf 1022407285701640218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 6789122476433113088020) (lf 811051) (lf 811051))) (node (node (lf 10805715087) (lf 1035922479140667399) (lf 10805715087) (lf 10805715087)) (node (lf 130304007577741) (lf 8412679166894570913844) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415695) (lf 1022418282294476848) (lf 14027415695) (lf 14027415695)) (node (lf 2056419) (lf 7305757412386998288406) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 117656670437462) (lf 10805780629) (lf 10805780629)) (node (lf 33538661720085) (lf 963872581281824826) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1044959921408114758) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260685) (lf 8560081971703559094304) (lf 3260685) (lf 3260685))) (node (node (lf 105014032031887) (lf 1026922980225876026) (lf 105014032031887) (lf 105014032031887)) (node (lf 174826577149998) (lf 1022435872064864268) (lf 174826577149998) (lf 174826577149998)) (node (lf 12986944728738332016672) (lf 990900779068473356) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522875) (lf 8191183122324250886182) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 990895283926171696) (lf 1138823)) (node (lf 10805829777) (lf 10604232800) (lf 10805829777) (lf 10805829777)) (node (lf 1515681) (lf 1044959917650018318) (lf 1515681) (lf 1515681)) (node (lf 128108474179749) (lf 6493947546356924235790) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624254603) (lf 3359103) (lf 8560226106682844512324) (lf 13624254603)) (node (lf 11342766245) (lf 125356003328046) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1130504672277626912) (lf 15638077641) (lf 15638077641)) (node (lf 925805) (lf 990893083023835156) (lf 925805) (lf 925805))) (node (node (lf 10403111059) (lf 1035926877187244039) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122137102) (lf 126456320278586) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1022435875017654328) (lf 1712209) (lf 1712209)) (node (lf 16577798361) (lf 1044956069896192022) (lf 16577798361) (lf 16577798361))) (node (node (lf 12550627467) (lf 125353252077668) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 8456503380) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565912) (lf 1130531064717836382) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326231) (lf 8191246169420499304480) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1220741) (lf 3359067) (lf 990910677089189936) (lf 1220741)) (node (lf 1351717) (lf 810742498443296812) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 124809334915092) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 990883187016384526) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758505101) (lf 112160790339660) (lf 13758505101) (lf 13758505101)) (node (lf 3959775243) (lf 1035923579323858990) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 1044959918857977888) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 999920073488187412) (lf 8523735143) (lf 8523735143))) (node (node (lf 810731505810817156) (lf 1089662) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959233624260750) (lf 119861129461846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586579) (lf 124809335242812) (lf 6107586579) (lf 6107586579)) (node (lf 3113020) (lf 990896381961420826) (lf 3113020) (lf 3113020))) (node (node (lf 12684845197) (lf 11678236718) (lf 12684845197) (lf 12684845197)) (node (lf 11584834534455804051482) (lf 119855223930970) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510733439131) (lf 7231862344203410636812) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309861) (lf 8560081973902582349860) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598023) (lf 3457381) (lf 999920075904106552) (lf 598023)) (node (lf 125906229469349) (lf 837764096207568940) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 1022425977131155478) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 990910674807488526) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 10604306558) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651620) (lf 837768494254080052) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 1022418281623388198) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 8191102048734865047574) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 112159112544332) (lf 3825410071) (lf 3825410071)) (node (lf 3959857203) (lf 15301738596) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1022431477776384068) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 6494001599448057430048) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853200012) (lf 13691502668) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4094074925) (lf 1130491476795719692) (lf 4094074925) (lf 4094074925)) (node (lf 14967070935) (lf 6936804511016068513804) (lf 14967070935) (lf 14967070935)) (node (lf 3375413) (lf 8560226089090658467876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253521) (lf 3457393) (lf 999920076172542012) (lf 1253521)) (node (lf 783718705347707014) (lf 981879285223211052) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 1022420479841370138) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 990879888884105236) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 94566926499884) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486564) (lf 981883683269722164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845521) (lf 1022424879364341808) (lf 16040845521) (lf 16040845521)) (node (lf 1859763) (lf 8191201127926667378710) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 117656804786262) (lf 14563942553) (lf 14563942553)) (node (lf 11363464596172608667668) (lf 981886980865081402) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 135804653068487) (lf 124809335406672) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 8191183119025716002848) (lf 3211535) (lf 3211535))) (node (node (lf 122606218043535) (lf 112160790020172) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 1130525561656688652) (lf 12819325087) (lf 12819325087)) (node (lf 843875) (lf 990910674673270796) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 8560136018197622521894) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286727) (lf 3260741) (lf 8191291208715307974694) (lf 286727)) (node (lf 8191210140627843104918) (lf 10604118100) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819308721) (lf 1022407284896333838) (lf 12819308721) (lf 12819308721)) (node (lf 1859779) (lf 6493920524759159963662) (lf 1859779) (lf 1859779))) (node (node (lf 1646761) (lf 3252619) (lf 990906279982137406) (lf 1646761)) (node (lf 1384489) (lf 1035922480751755308) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 1130517866014703642) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 7674584206371291693076) (lf 2056431) (lf 2056431))) (node (node (lf 7674638256168252850316) (lf 95666438127662) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1433647) (lf 8486529193584326639668) (lf 1433647) (lf 1433647)) (node (lf 14966939791) (lf 138003474677808) (lf 14966939791) (lf 14966939791)) (node (lf 16443547829) (lf 990899680227917846) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738707979) (lf 119855828041818) (lf 50031738707979) (lf 50031738707979)) (node (lf 99517816152213) (lf 1026922978078392378) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1130531063778312272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178773) (lf 990895282852429856) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3375445) (lf 7305793455477668479024) (lf 1597579)) (node (lf 1319057) (lf 95669054717996) (lf 1319057) (lf 1319057)) (node (lf 97322144410151951708749891) (lf 1022413882368851988) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003056068993060733092) (lf 6789122473134578204686) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 8191327255104513048646) (lf 7453250302387237781643)) (node (lf 12416524453) (lf 837765196658720814) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 1022424878290599968) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 8560136008302017871892) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 1089620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155279) (lf 119860458373196) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226405969936) (lf 855787289937690684) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443580633) (lf 8560009910810986151962) (lf 16443580633) (lf 16443580633))) (node (node (lf 120409073901723) (lf 810742501530304556) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 8412697199984778100822) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 6051198665889813790732) (lf 14564384921) (lf 14564384921)) (node (lf 3211553) (lf 8191327234213792120864) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3539291) (lf 7969840217733447778360) (lf 188423)) (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 1130531059751780372) (lf 112713432342723) (lf 112713432342723)) (node (lf 8781695141208057757862) (lf 8191147080333092323342) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961448974183116652550) (lf 119857371365383) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11745452195) (lf 119858847760436) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 846766896543399972) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958063) (lf 6493974572352735019030) (lf 1958063) (lf 1958063))) (node (node (lf 87421443301523) (lf 1026922976333217799) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 14362329174) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 1022424880303865918) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 990910675612794906) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14832378005) (lf 95668115603502) (lf 14832378005) (lf 14832378005)) (node (lf 105015911276699) (lf 125351842578528) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029609626) (lf 6494001588452941152268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 7010609514903689986084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3211625) (lf 8560145037491505184828) (lf 598041)) (node (lf 8412526040113556504708) (lf 918828889500385324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 138003474464790) (lf 14430052551) (lf 14430052551)) (node (lf 909421) (lf 7674521155976508391444) (lf 909421) (lf 909421))) (node (node (lf 2214731789) (lf 837764092583575557) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 98962489638964) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1022431475763118118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 8560081966206000955414) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 9060483156) (lf 3825475609) (lf 3825475609)) (node (lf 12550824083) (lf 918836585008037946) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 1130525565414785092) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227913) (lf 8560036935707285307424) (lf 3227913) (lf 3227913))) (node (node (lf 88521357582479) (lf 15302115428) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107373) (lf 846753702403866636) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 990895281510252556) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211577) (lf 6789194543922755797030) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 6936804530807277813808) (lf 548875)) (node (lf 1318945) (lf 117658348404822) (lf 1318945) (lf 1318945)) (node (lf 12685090993) (lf 846754801915494414) (lf 12685090993) (lf 12685090993)) (node (lf 57731139018789) (lf 6124994650483552600078) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812045835) (lf 3375485) (lf 999920076306759742) (lf 1812045835)) (node (lf 7046766631) (lf 810743598894448686) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1130525562596212762) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 8560036929110215540756) (lf 1859755) (lf 1859755))) (node (node (lf 3422724115) (lf 837768490630152197) (lf 3422724115) (lf 3422724115)) (node (lf 61026184060967) (lf 98964503134260) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040845455) (lf 1022420481854636088) (lf 16040845455) (lf 16040845455)) (node (lf 7986798679) (lf 8191246163922941165590) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064576834265098) (lf 126450683084807) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 134702591025301) (lf 112158642536524) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 1130525566756962392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293461) (lf 990896382364074016) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7674737344151785357360) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 8486285994806401679404) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1022420479438716948) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 8560009904213916385294) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887797105876965343236) (lf 94568603549703) (lf 999920077514719312) (lf 9887797105876965343236)) (node (lf 15637881001) (lf 963865985285799982) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 1130517866417356832) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 8560145015501272629268) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 786439) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015105904783) (lf 13691125836) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 1022425979681292348) (lf 14027432081) (lf 14027432081)) (node (lf 1777849) (lf 8191102050933888303130) (lf 1777849) (lf 1777849))) (node (node (lf 10805797013) (lf 963864888861179948) (lf 10805797013) (lf 10805797013)) (node (lf 12416622745) (lf 117655261151318) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 7674521151578461880332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 8560036937906308562980) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3408225) (lf 990896383974686776) (lf 1237127)) (node (lf 99517145063587) (lf 126455380754476) (lf 99517145063587) (lf 99517145063587)) (node (lf 918844288368394372) (lf 1022408384944848918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243941) (lf 7674692289463813898254) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10671497359) (lf 125354929856612) (lf 10671497359) (lf 10671497359)) (node (lf 12550758539) (lf 12080513076) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 1022425978070679588) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 990879889018322966) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7895918115861830975622) (lf 963882479503720524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702701) (lf 14630649946) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522515988) (lf 1022435875420307518) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884026638398) (lf 6493992592248802672672) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12684796045) (lf 95668115849262) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150619963546) (lf 125352782200932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832845004) (lf 8191102043237306908684) (lf 14832845004) (lf 14832845004)) (node (lf 3522861) (lf 8191201135623248773156) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253511) (lf 3342697) (lf 8191246184813662093372) (lf 1253511)) (node (lf 88859811084653856798556166) (lf 8043744281021662281772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 1130531059885998102) (lf 15503777987) (lf 15503777987)) (node (lf 909387) (lf 8559964871516177481748) (lf 909387) (lf 909387))) (node (node (lf 5436088337) (lf 981879285827190828) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577765) (lf 98964502904884) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1022439172344627238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 8191183113528157863958) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 9060728916) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286629) (lf 102262098264122) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 124809335324742) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178765) (lf 7969786161343779700768) (lf 3178765) (lf 3178765))) (node (node (lf 87421577519247) (lf 963872585442574394) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685058221) (lf 1022425976460066828) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 8191210129628363997196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359035) (lf 990888686185218086) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 7010609521500759752752) (lf 1138821)) (node (lf 158336117121040) (lf 119857371545690) (lf 158336117121040) (lf 158336117121040)) (node (lf 1548449) (lf 1022435872199081998) (lf 1548449) (lf 1548449)) (node (lf 130307766132933) (lf 990874390923231246) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9597722763) (lf 3473789) (lf 8560181070686570725444) (lf 9597722763)) (node (lf 3825606697) (lf 117659421818926) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1022413883174158368) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 7969786154746709934100) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403094675) (lf 98962489376775) (lf 10403094675) (lf 10403094675)) (node (lf 91276186993368266130636814) (lf 119859250413626) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978771065159822) (lf 1022425979412856888) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023657) (lf 8560226081394077073430) (lf 2023657) (lf 2023657))) (node (node (lf 14698143899) (lf 9060728928) (lf 14698143899) (lf 14698143899)) (node (lf 9002839869819446395028) (lf 1026938369496236116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348761) (lf 127558584336488) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 8560172043696106668064) (lf 3227927) (lf 3227927)))) (node (node (node (lf 303109) (lf 3227993) (lf 990906279042613296) (lf 303109)) (node (lf 12013854883) (lf 8043591158634331406380) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 1022431474555158548) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798918) (lf 6936723447322287325198) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11610988683) (lf 1294343) (lf 8560289168072744091736) (lf 11610988683)) (node (lf 3959791659) (lf 1026916379263762478) (lf 3959791659) (lf 3959791659)) (node (lf 1663115) (lf 138003474546720) (lf 1663115) (lf 1663115)) (node (lf 7584211047) (lf 8560226080294565445652) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268876947) (lf 1089648) (lf 10268876947) (lf 10268876947)) (node (lf 8781442908838841073806) (lf 15301640276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107603027) (lf 972880880249536572) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 990888685379911706) (lf 2056379) (lf 2056379))) (node (node (lf 10403094669) (lf 1035922482899238956) (lf 10403094669) (lf 10403094669)) (node (lf 34638710399003) (lf 117656200806486) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558295504352788506) (lf 7674566187574735667212) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 7969786163542802956324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 139271) (lf 3514795) (lf 8191246182614638837816) (lf 139271)) (node (lf 125906229436579) (lf 7896044227642150830124) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649892996) (lf 846759199962005526) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282128667113555558440) (lf 990899679691046926) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745222795) (lf 10604232709) (lf 11745222795) (lf 11745222795)) (node (lf 26941055082509) (lf 7896044232040197341236) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1022439172210409508) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 7674584207470803320854) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1035940073407561804) (lf 1253401) (lf 1253401)) (node (lf 11879686289) (lf 917600) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1044959920871243838) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 990882088712699936) (lf 3227907) (lf 3227907))) (node (node (lf 846764701211852940) (lf 98966650486836) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064504365) (lf 1022399588180606988) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 7969786150348663422988) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 8191210142822503530532) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253509) (lf 3375473) (lf 990910677894496316) (lf 1253509)) (node (lf 127004935774371) (lf 963864886713696300) (lf 127004935774371) (lf 127004935774371)) (node (lf 1646665) (lf 1022408385213284378) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 6936696429023057936404) (lf 614443) (lf 614443))) (node (node (lf 11879456911) (lf 94565516541959) (lf 11879456911) (lf 11879456911)) (node (lf 103915460010125) (lf 963869284760207412) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966988999) (lf 846773493613166640) (lf 14966988999) (lf 14966988999)) (node (lf 2056403) (lf 7674692293861860409366) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 1026938371845161046) (lf 12416393365) (lf 12416393365)) (node (lf 11363464596172608782372) (lf 963872582355566650) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609976631495) (lf 1130531063107223622) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 6936804522011184791584) (lf 3293453) (lf 3293453))) (node (node (lf 122606218076303) (lf 1035930179480633402) (lf 122606218076303) (lf 122606218076303)) (node (lf 174830805049402) (lf 124809334849548) (lf 174830805049402) (lf 174830805049402)) (node (lf 1585320401054597152) (lf 8191246158425383026700) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162431) (lf 8560118003799113007142) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 8191201142220318539824) (lf 1204359)) (node (lf 1319071) (lf 1035953269224816740) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 1022405086275698708) (lf 1450145) (lf 1450145)) (node (lf 134705543946405) (lf 7010456380421731205134) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10403045515) (lf 3383707) (lf 8560262135479863541828) (lf 10403045515)) (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 846764697520144416) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 8560117993903508357140) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 98964502642695) (lf 12013723795) (lf 12013723795)) (node (lf 97318524510375) (lf 12483166266) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 124809335210040) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577798329) (lf 8560289131788860375062) (lf 16577798329) (lf 16577798329))) (node (node (lf 14698111115) (lf 126452897923174) (lf 14698111115) (lf 14698111115)) (node (lf 1405154423310975000) (lf 125352782102612) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691760790363645214744) (lf 5903597691702104670220) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162395) (lf 8560181050895361425440) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1351813) (lf 3391835) (lf 8191327243009885143088) (lf 1351813)) (node (lf 29140078338083) (lf 810742499382820908) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042086981) (lf 138003474448404) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 6789194530728616263694) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13758734477) (lf 10604306516) (lf 13758734477) (lf 13758734477)) (node (lf 11745468587) (lf 1035923580263383086) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1130531060557086752) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 1044956069761974292) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 1032199) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 14362083414) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 999902478013808700) (lf 14698602707) (lf 14698602707)) (node (lf 25502253116) (lf 8191210137324945391642) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832328845) (lf 837765198806204462) (lf 14832328845) (lf 14832328845)) (node (lf 11584834534455803985946) (lf 8486529214475047567450) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610245066907) (lf 7305649320498383061004) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 6936804524210208047140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3506533) (lf 1044956072177893432) (lf 204817)) (node (lf 125906229502117) (lf 837764097147093036) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1022431474689376278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 999920073085534222) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973581) (lf 810742494416699397) (lf 1140973581) (lf 1140973581)) (node (lf 90673421238059478307651596) (lf 837768495193604148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 846767996055027750) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 6789194535126662774806) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 112158642372615) (lf 5972893719) (lf 5972893719)) (node (lf 12550840499) (lf 15301853284) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470535) (lf 1022435875822960708) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 7305658338692754096160) (lf 3514795) (lf 3514795))) (node (node (lf 990895282450497676) (lf 1294420) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107381) (lf 1022407284762116108) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099679) (lf 990893082486964236) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424565) (lf 990910676283883556) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3482023) (lf 990899682912272446) (lf 1384593)) (node (lf 8486285992611741450374) (lf 1035922479141093420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1022421579353014298) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 8560009907512451268628) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 94566456066055) (lf 14026940557) (lf 14026940557)) (node (lf 8707655931444491223180) (lf 1026919677798645812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966988943) (lf 1022425978875985968) (lf 14966988943) (lf 14966988943)) (node (lf 1728691) (lf 8560136009401529499670) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 117656200593413) (lf 14564139161) (lf 14564139161)) (node (lf 101716973740197) (lf 981886981804605498) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 138003474939984) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 8560118000500578123808) (lf 3244303) (lf 3244303))) (node (node (lf 122608365592727) (lf 1035940075085283404) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819226783) (lf 1044959917515800588) (lf 12819226783) (lf 12819226783)) (node (lf 811075) (lf 8191327223218675843084) (lf 811075) (lf 811075)) (node (lf 3359043) (lf 990896382766727206) (lf 3359043) (lf 3359043)))))))
set_option maxRecDepth 524288 in
private def p32423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e3a9801481470f8c58f40a181b602840518696a43b01ac09787890ec910be23a8607085e1c0290dc701024e485290cc68f059e0b3438092178a82150c01752158d1e48528eec1650072477290ac68d014e456a909c1e103b6026406046398d7a18e2908c6a7048e0b72907c6090d1e099417f520d9f2a183c7ab520b896e035405352098b4e161a903c07100420992902c3f31279480e15c889387e6480a448c8931121480e360889ca403058c89b518d8d4646328ffc6a30e7544fe3f087cd90fe1f32867c79f0311419e15c90ce913b1cec89f889ca0c3419c30790608fdf17643a447618ec21fba8eec54b23b947f61b48700a3f300f401f91f8a3f700f401f835f07ca0e628fcc3ab07d60e428fbc247199147d61448cf2a3a7474c03551f380d6474c05a485d90fe21728f8c5d522f51dee022888b0ef603128f7c6bd0c6d47b63d785288ecf221c3b3806a8f5f209410987fb0f5d47ae2948821904201aa8dbc06b236e09228f4c73b23cf216c4448894a3cb05c404451e38ada15cc10551e190661e4e44587928ed31da403551df8426470e8e18796a3bb475c09888350f1322343c451db87b2296a8ecca3f07b2297a8ebc4830b45475603580ad23a747043b251d18f52086a8e7c7db10961e0a8e6c10b0285472e0b9814c8ee308440c7c18f0ee1220e44488830dc120de4438836a3931e948e3c88b0ef5471610988372387221c3d451c1911a1dc28dfc17d02020222470c3db07b223828dec103011146ee3b8888d0f292e9e2ea8ba6a37310d42a651b78f6e1d923b4c769026221d43c648218ece221c41047b9910e1ee28dac0f9011146ce0bf8088877f0adc1ed83bea307460c86351b1a32e172434b85470a8a0b148d7c2c1005d43ce0ca90f2a35b0d9c1b2915e905f222441751ab820a02223fac7fd0fe9218e43f8862913b22743f791a98e96469e36d83baa34b213c2f851a3a1fa223a8d0c5390ba616c2449c893109d467e1f181a1231546760d090f4a3370f8c8c551998e161af43a451978d1a1bec2e45163896a1a5a42ac83f10a942fe24c8088a17b1cdc85e83d1217e0d941b391628f3f222c3cf51958f5618f631e806aa17b1cdc34a82cd059e42f28c9c7a90fd3221c3f447ed90961fb28c8c5390ac921ce35c87488cf321cc33c51618e6e1bfc1b2836722c2172a3aec75d1121463e354914a8ec31d848c6c88f0e75462e39b82c907f60f3a8c4c0d90a2d461e41f883d10a945263589148a30b0b0c1f39149817e0c0241ed1491079457644f883c90ab16d42d9866f22b920fe44e88a10ec21d74447883f23091d7e3af8854a26b01ac89a83a4a30b16d48c1c6690e71460608e8154a2ff164c2b2517d867e10828bdc6ab22f345ac3a451778d561cfa8bac737034e45622c6c6a922e1161e2c686f10b0d45ce25b84b3005d45c639c914d22df1c2c35e874a8c7717f431d516d8c0a1b0c23987150c9545ae8a6873ea2d30a8c14e862284ff1814304827e90e31d844388678a2cf19e4447889f10e121163af8844a2cb224c41f51638976458625c802ea2bf12c4256802ea1f31d2487c883e90c32184451515d8db21d228adc6070c1200ba8acc53f0bbe172a8abc897103721fc40d51558d9e454e448889310f121de8618876a23b1ac488e51518d721d2a8a7c2370509453689f889ca29722748a4c761111e1ce2430c88910c1451e33c884310fe21ca8a2c0bf0605450e28e86cca28320f489fc89f111d1f4643f87d0a27b09f43628280a277045409e513980a209f4362910ca26f0e8c03591358fd618f643a8768864b014431e832504fd0e6e01f829d045e09921c8c3910dd60e6a899c161021a04bc10a91318f12063e44687a6831b063c005818ca25f039c108411982360464380512d800600140c4512b86be0f2a2b7c5670ade1c02894d1291ed20a6c7ba5129852e0a647bf5127807a05dc04451258c82124c2be5123845e098a7cbc29f053a0bf27c9c6ad0cc90f261e48f9f08f23e5a1e4c47f090a3e4a195c32b0792448611a82d0a23f123424784e4a23b1cdc1618696a23712ac34b4f4d9e9a3d9c1448f5a9e9b0a3c14a8f4c8afb01442be511980a20a840445117836e06f473b5115810201fc036857d850200b423a45778afa15dc380511380a6124c0445111838607241cc47b7911a1eda00dc0510035443614e910ca21f003400082490d4e0932886c051045e0a0200dc28100360222885c051053e0a0a884c00f00060004035845b0ec62036445880ca20f0ec41d98088a20b1274044510387fa43d2880c07d0b5143fe363851aa1fb227c3f750fba1ba17ba87cc75d114142ee85d85caa1ef11b401750f58e6e43ce16183e1079d43c606c8338a19b17ec35390cca1db1cd42e690eca1df164c2f750ed832e178425a85c68c43180c31050eb8f2e221c3bf50e98e6a12bc2e450e781b20822872c74921c719bc2d850e1876e41f286fc3ab07294376861884ca1b7112c01750d98e6a14fc2ee84b50b85435e39a853f0bba12d42e550d58d560f7439d50d38e9e199c39d50d191421fc644987f0a19f0d741dd50cd848e1852865c83d107e1d843ae888f1142432639c86670e91207e3bd888b103d431e29b85b0a18b10a4246870308a5430e44f889ca1831aac39c50bf8b921bfc1e850bd8b9242ee2a28547005d) (ReplayFast.packedGroup 6 0x123444452e1845609225d6c2ed04c52e9e5d98ba7175929ce35186ab14e54b7e29a854ea5bb05bc0a952db825e4b663c4879494f72bec1238a7aa5af1b0c34b43798fbe0de296ac2950c794ad635292b4a5a71dd43c652d1894a132a967cb03178e091c54052cd823a053a871c6d921c54b2e3a786670e714b26361871508e6190a963c2470c254b162fd8882a5870f6483352c18d821d3a95fc7210c8549de1f09276a57b0afc19c52bb81ce02d295cc24706ed299e3548a66950b1a8c3558a84a56f14dc2d952b5887e1852959c25f07314ac61f2929ea55f1f5c956c7e9074948d63839234a5571ce48a6874ca4d31b0c93452a98d5a495638386208ce71c0c92a45b18ce616c2953c097005d4a96388864a957b1b0455e529987f64a62951c16d02994a8612f862294cf1aac533529f86be0f3294ec83f0e994a6e16783cea5330b248915297817e1ac415f834f06014a563b6888ea52703bc8cad19504214a463b3877ea2ff14d48bf50df8e0a437a947c69506014a360b98152a5170a84141466d8cda1d22944c07d0a614a1e1af8394a4830f9c920528582de0532941c7890ec54a0612f927f8d5e18a293ed21f2282220293dc4af24c949e615b835d078149de16183caa4eb12bc2e685c8a4e70d7c38048218b261cf444885f08a4f208429352718eba1ce2937c6a30e7149b61619122a4d7094c17e525f8a6e497a92ac71124a949a62398510a4cf1c342c9884d0be1448e1ef9122a4cb1ac405f84eaa197432c2d886690cde498e39c914d0e91497e8c190cb0b62228492f52618662192a426c84f109a1d7486190c8a1cb430c872525f8cde1d2292ac65b0c93190c324867b0d8a45a492a827ca4bb1b14321525b8466098292cc1a107c642f292bc82d113149561178622a41f483c44c43bd8e76468c1de40cb8596032c19c5253854609f2928c8990e71493e11b827ca49b45942d8524b88821fec035444d8d5a11343105249813e036a923c11d248b05c40a65243855e1992920c2c307a148fe2c991a5a306469291ec3e507a148ee19c833b058e0a0291cc7db0ec948de16483ca8b6b48cc2da434b8eca1f6c1a5488b8d4a222a8a2d145110148d612f8392a46745043a05183a2ca1d748c15231887e48be2c985350a9948b63aa877ca457050c3c9875aa4530d4c1a88088a44f12948d052258c22488e2a69221905a217a90fc6a90e71483e3af85eea3e712942d851ef852e44da8e6c2a504d1472e1568664a3630d5c1aa8088a28b15344148840a22f04740a650bb8eca1f6c1a6489f8b0e16142a1814c911b14fc2e1488b887e1842289c6890a2522262148474910f059c89b48858ea61d6a440c4a5218d21fe01991f290fb1cd48d840a1809a028243ac603241d21be39a90ba90db1a748a546398bfa18e2435c047239921a62fe91ee90b71ac48a248578362445a308c5fb0c2104be01a812e8c6f17f431b424b806e092a126c0370499092601b8248888700e4221444180721102222c039088902c601980b0816700cc05940ad806602b2057c033015d02d601980b48287011c0a14145808e05120a0c047028104ce01a8132818f011406340c5808a0312064c045019109be024826e84e30124138426d809209b209ac035026909ce0248272826300d4098445d8096117222fc04b08bd116e025845a88c7012c2314461809611823b6c89f0ed9109e44f84268ed7227c3b5475990ea1d62403c875100d1f1643a87c48f7721d43dd477590ea1dd2425c87510d51f6643a87d88f0321d43c0482390ea208a409c87510251d5e44387569023221c4344805910e20123e1c8870f851e5e44387968f17221c3c547fd910e20423f1c7fd0fc51f3e3fe87ce9063215c418482d90ae20b240ec857103919e643f8678845b21fc116484990fe21f23efc8890fbd20a644488289017222442d47fb8ff6202a412c7fb10dd205e3fd882490071fec40b47ff909621b23fcc84b0ff11f6e42587da8f8f212c3e347bd90961ef23aac88d0ea91fde44688028f4322343d0475391161d4a3dfc88b10911ece44587f68f63222c3df46e1910a1b823b6c8810dc1109e3ff8426845b1ecc116476b8f6208b2035c76d00d51d963b5806a8ec71d94035475b8ec601aa00ac75b00291d663ac80148eaf1d5c00a47558eaa0052309c5fb0c2518562fd8614a30b013c8e551818d624612879c73721e5453e028914e864b0a7c1925139853a44e289ec051227945a63019168a27700f489d5159809e4602895c73522b1448e39b912a86570a7489140a5814a0caa892c2a3224909f6028827c85030144140428580a20a1223ac05308e90a0e028828284c700fc13145c78e6a171a2e2c7350b890f4e39b83d28b971cd42e545c38e6a170a2e4c7350b9108ee304823a8867181c219464b8c0a192a0a7c04f029d0546027815082ab013c0aa4153809e054a06dc04d01b5030601d80c0827b00f409e414d809e0532311c6030c45189e30186268c93181432446478c0a191a322c6050c89190e302864284c300fc1304269807e09a2132c03f04c9099e01f826688a30104228444f8082113a22ac04108a9114e020845288af010422b43cb8e6e0f2a1e6c73707990f3e39b83ce87a31cdc1e846258c061892314c6030c51481e01f9206a32f1cd48cb427f80a209fa862c0412189)) (q (ReplayFast.packedGroup 6 0x519e6a785ed1a95519604f915aa60303849805463991217b4642545b8d1e516a688cd5717d6344414d803301ce221aa30c04f023a456c0c9814ca8bf34642f68d1ca87350e46628d0f06ea30aaa2ec0e11829516e181943f060151663658caca8af307c0b28cb0a8ab203422e5453898603ac05a545186e2058c097543582b2042c0a05433a86635a42408d84a3eb50d48fa8cd8a89f0044124544d86ea4b82a25c16902c230ea7cbcf97050151263c68130a88f03cca22c09701b5510e0739441811e02b2a1fc6030c124c12a1ec0f101c63052a1dc37515d150e6a1c8c2f06de308aa1cc37106e63322a1bcd330bda34e2a1ac295051e3302a19c489090a35728dbc22b236d50c6261887ea85f039c0778bf0a6531e24994542d89be1152a15c38d27cd50a66c285ed1b21509e024804518114fd636593f499b7336c685828b19e5336e14c828f19b5263e024898f19e54fde24893f6a84b36046588cb90bce32b26c0d4251af217a46c054258bda17ac6c65423987617b461b5421821a4772a0fd3f30f4d50766be941b8d963412a0cc0e7011e02b4a0bc18f042550569af87a4a7cf180c30493e6a82743f43ee54119a3234542618be4a81f183c653540d82b6050a62ec04b008e3172a05c0ed2175162637786fb0b1613dc2c45409819e145aa03ccb5280b35f42f68d88a807180c30482a904c94896352843f24495006653854b19614ffe2e993fd8a7216ca9fdc6030c0e114a43ac07500fe03fc0828874a7f31ffc3b253f78c0a181c2b68474a7eb0c341a453f3a38202b29f8c4d3092a11429f1c03d27c54fbe66c8c4506e634929f6c49508a54fae24a80ff09ae14c24c8c6030c0a01cc0388664931f180c302898b131e193c4c8535181fe4d4291cd239068d4fa61cd8334a7cf0a9c13253e59936324c1b98c1ea7c7045c04c915aa7c3180c30293df810a020c33253dd833e066c017524f8e0e493a9edc5d90baa2dd25b9cb730bae2dea9ecc67b0d060ce29ebc23706d14f561cd93c127a71abc31053d182e615cc0a853cf8852114a9e6c4b50a2d4f2e2bd85830e014f2610c87a70f1204ba9e3c7e923a14f161508280a78704540b68150a27705b489d53c1845e09827f4c3131fd14efe1b282cd0795494e32592530c854ef631482a90c414eee356844b0c514ee63588302835706ac94d52bf8e224afc3804fcf9bd23f3c16b901ea76f1c6c3928700a17b06842e690bc841b013c026820ca76b069c8b081a727660f4a8b0c6ff22c14ece34a82cd059e21ba9cac43f27294ec625785c2a75f0a9c13453ad805209929d5c70d0a72432a9d4c02904f94e9e0b88152a74b225c42486cca74701f40a651618b9612ec8b053a18a7e16129cfc4730e2a16123f7c70d0fdd4e763b391d0a2eb45d40d3869507a54e6e257912a8fab03a41a380ad23821f529ccc7150c854e5e42e8842a72b18442629393903a217a9c8c2a904d14e3e24c8456a71b196c399485190a217ba9c5c6b90d3e147c3665389856e0eea9c3c64d067e1b3a9c2c6f307254e0e12f86af05f94e0635c85d510da1d229bfc36302720e529bec6ad09ca13b431080ff0cc61984044537b860a0c0412982c5005d4de63788732a6ef0f6439d537590ee1d22950c53f24e9493e35792a08e4f197c927864a8e3b14c407c851a8243047c09087270e3a1c029b9c15126e3048408f8700a6df116c3c2c8030f094db69af875aa6d719ec34484e889df4a9433244e389de1a0427344d189c6134434b47af81de1ebc292536986ca0b341e85367825e0e7c9b2c7ed0f1d4d8e23c842502624d2422053618c6a09ba3e4c63504de118440187c8a237114c22786ad22354d7e3c98140a6bb00cc075875aa6b7185c26a8450a6b31a0c34a84eaa6af0e3409e4f938e0e18a2787c4930c823e4c88d451990061e72289c5130a311f6e02580471e1d0d263b287db06914cde99b87b4a6ab11043fd8778a6a70414298535189b614c29a7c141002209b29a6d349026149ee2e6927aa69719ec34484eaa6931fec3c853478d3a45529a2c47f0ecd4d0e340869505f94d0626784dd0d2d4cfe1498037008e057431e533d82ca042c99dc55d02854ce625584eaa66f1ec413752ff81e64bfa99ac61d08a54cce0918700a663042c098532f8e0208cc132461b8c360992996c29d04f94cae033806300d209243de878f0eee4ca6097800b01594c9e2aa85a8a64b1ef43bb53238f724c863b980aca63f134c227531d821a04c298dc429089d4c664358795262f1e2409853158f621ed2989c7bd0f1d4c461158270a61f10a4444865b08a54c1e0469306a61b47043be52d9825e4b640a1530b811a031a983c0c5260e1df2984c1130316050c3cb87a2a60f470405751a9a18643f48d450d18e9643441dd52e3896a17842e550f7a42e4b8c2c2814b21ed4c161528264a2ab455439c52d7a2e64b5a981c2a704c54a762ea929ca603056c97981130efe1e5c0a150bf808242fa8f5c4870bda03bc8f552ff812e030297ec53f0b1141c683c90710bd63e125dcc5d70bb22ee297dd1e70c214be66a085e71a694bde0898140a5eb038c0708f6ca5e7024406252f181de039471252ef806a00e401b8e84a5db1b0415c889ca5d7121c6c252e9a5220322973cf7125cb40f42f69036a5c7485c2c448698e1645bc43088689113) (ReplayFast.packedGroup 6 0x13c026820a886310c42a45577832a0f329dec6a105bd4e169d9916107a5436e12b90daa49b18a49de8260a05340f474c854b2051462636391888fdf1fbc29c85d9249a2282371c6e3270949ae160926aa70f1b1419a93870c8955d60678512aae704540a746138d46184a2e2d57127ba17142e38547097600baab8c5450972170aab7c4af017e1ac4276556d84a608eaab5c35f2481559eab386ff0b8555a61c8934305f606dc2e455678b8e170c37485450726094c9ee55658fe20f0aab1c2b52421553e44786712a9d4c1635893b9260a0c022dac4a50b692e8e35d86c1174555861ee82b50682435490887cf8f9e226aaafd16b0e9555769bb91a325854e261ae83d727114df6381937c9e1f0a8c78752d78c0a4b5a87bc5e321ed10ee0b0843aa237123488d459f82ca167a992c289264952061479480871f05dc1c752bf8c0a4afaa37c16128dd54e624785a8a6cf058c9b347c988fe1f22393c6f30e4d47ae0b491eaa4331cdc90c442f80a610ba9ddc3ef277551ee2459538a3bf044c8ef53db82b651ea5b9d3db16e548fe2e9923ea28b14dc8a25133806a44caaa1c47d2a8546f602791bca913058ca44555b81ca4bcaa43c0e9290d556607280c4a9331214a4c533b82be4ceaa49c0e529255136144944caaaf05840985361851e4d82987c499261d109e2ff8426845b1804116476b8c021daaa7ec17329f954ee154953aa6b712749ad461b8552186a1bfc2a706fd52e60b694b8a9431264a5054e185465382970c28925c121d633e8874a8b719f4a2d535782ee4d5aaaac0df26152eb61528baca5eb039497a52f181e24bc2533c69d14cd2a1634e8a84a52f0fb494b46398e1618e2435c15910d551160799444a79f12349e7551f892e4fea940c707250144e61179138865700fc19551af8d8e036419e436386c6547a8d6d15f235a06641e8487d817e180c257887d09da1a5c0cd819f089646baaa9c7f52aa3226c39e554fa1fa0eea9ddc70704be216c9dd82c5058200bc1b181390731553625785cd0b8d552e333866b21a155260ca918aa3670aac8d955478d8a191aaa2c2a504c153f62ba81508b3b113ca7e84528b37166c033859caa87155c22d5541808e057c3b3525584c24954131553f8e06188aa9ec6c70a2954ee30e8264aa730a6ca9bc16b0ecd54d601c88050ece0024220553381ee492240fc81f0a4954c634586950a3554860c7912e9def4704a7f4ef39dee3bcc2418ef9090a5482a97c67b0d160bf23d6c7bd0f5954b63ec87aaaa5708e41684eff8e26163a77bcef71dea11fc77f847d0e563be2a82c0ff2a0954a626b94d8a20b0ab48824ef79dee4c7c77d5527820a54961568358aa4745a41404ef79dee121c77c84892a431cac77f551f86c200ba3bdc77b04254cb6117932ca63f10a498f551d8d52129426251bd82de46f2939c73724e5546e1b0836322e554660ce819922b5545e8a986d0aa2b03848e8433ba38e1e4c062800b02810cce19d868b066522a6454874eaa270d7c1ef90de89cf139c27586ad279d544644b885d0c29437643990dd0be9543e34e9376aa1b177c446418b83161e7c3c3533182b24cc2a85c63d2a1320e42d0511b8852446aa83d1c129a5541626b80c0aa07135c227550181b60c1c3e453f9a7f2195a999d4a508e904960929332a9ff023406f80aea9fb1ab431142e985d21a5aa7dc039090218f2a36d46d0f3153e6a0b80aea9ef124404454f5806603bca57c15b295d53ce25e94d2a9e3200c03554ef897a02ba948d29125e553b608e81d6a9d71c8c38c9370a9d3023ca6a430586e60e9217dc2fb0d060c1221dc08d00c647043c480af087604c2a73c14329cb146422f54e38f324c5e409845a8b3f167c98b8834a79317b49e454e18c820a02a6fc42508b5537624c8452a9b709849e98264a82b505410854c3a98604baa6cc429091a113aa6bc4970b51535607584c3015d534e04780aea97b0584a5e54d188f6116a8efc15b23be050aa67c2af011153360ae829b299705041d194c98fda1e6a983c0df260d531e340851aa98b023406f80c4a32708448c983a2a9871e24a60c7a7042152fe3d3821aa97b042ca3754bb8ac6116aa5cc11503f6053aa5bc2a922251dee3bd87a491b3237446c8088a68b012c9a240198032007c04454b584660da200bc017003a0222a59c47b0a494ca68e09328a9634d9409a54af808e4652a56c42b08a152ae389871108e952a624e853086ff0dfc132438f827a0e041c78700a94f2224a52c6c30c8902760b0931c8137026c04e8696a947126c0b985710b51528630e8450a66b126499a549f8626031a9e0c29d278152763d48210a93701fc04380c1004e113a3b4c0350ed15266212863508b9525e0fa9248a92b1364a475493811a130c058549189ea140434b548f893614c2a46c513095614449a594458d8e5112194c5050a1a1a5a190c32106521a5a966c1f32599522e07f84cf013a0302992c0b3264a4b82a44c10d06e604baa43c2d701615216146839ea9071fb41cf5481809211fc31a876528ff1f1c138547d823a4612a3dc293073d44060409100a8f312d42e45477804a036aa3ac28904560932a39c2af054e188aa38c0ed273951be1099131026144160829104a8db00e4241863ca63f125498f546b8122031aa34cbf10bda2fd21d0c1670741))) (q (q (ReplayFast.packedGroup 6 0x1e5c3e1934ead8712f4a6c56c182a605343899370ad7f125c020804d01ee46ca099c165021a04cab5ec88b087e4e4ab32d0d507ba091cb328894ab7f56fc36656bb8c26479c9374135a26204d2b5cc10b0ed14cde1449336ac2f1bf4b0b53ab8baa4eaa9c1c3e9270558863859620aaef0ff4abb55b38bc256ca963c6a7258d0dfe119837ea6db01249b65501851e5402b59c3a72d655ade10f8420ad6b05843b456b385520e42b58c23505095abe2379252a8ab51543d256ad8a6e14d45d55623ab4e1cd42e69622ad57036487f56a98d6e1b323dfc0bf05f5176e3df85daad4f065c10252d982164b62b52c2b9077511462148450ad47033c08356a187fe5a7e06c8202a1cf087c1ff85e321cd5a7628f869f0da15a6e10f81972d330ffcb1a56978d721b32b4ac4ab09d959e610f9678aa5b54b4108569383065a4625a85caa2c71cd48b1568f8e6a12d48b185c90336456ab46c21f032e076ab45c68909d95a2636082b90cf15a1e15b86a10cf15a160769194a50703641ff834f0d8e4af2099d28302655a0e2ea91f2a66f08ac99b824cad03036419b564b87fe592ab3fc0770276562ab3ec7150d8a1912b3dc2e305de1a5ab3cc14902760ea40c0567788360bf24fbd2c913ed59d60c980d3041159ce0c8814b040d59c605c819303b913ae05c84b109d559be34983388e0f1ab48af8707005d59b621e939c8e0f112c27246298e0e18a2b35d54b2abd59a615c8760a7331b149cc560f8d864da4b075667826e0602b07c7152c1d598e00f96628ec31d841dd55f1827a020c1325569abe255a2b11d62310f957be0aa91592bdd59963ef8376ac031734b00566380de04f2b30c64d268d597e1559126acbb01f41ac5141a43e4504acc565b88da10ca0d4c36703520f32b2cc04f009a080ab2bc041007613b21bcc37911294e0e1a79382acab1884a6c8648a0ff536483f564b8bc60364b2545b187d60e5210bc895111e220c8ae85b0842b085402f8216aca7065c97156518d3a1ce2b27c19721ad59369b88154ac971b1c964847321fe54c428984ab0672592624e9352a70f0b1c9c35647843e58dab22c53f0bba435c0cb9644a7070afc9c156458e2a11cc9cf9643a8fa163a8bac2a3050545860d385df22c245d2b20c35d06f558fe89d8206a8270d7415b82470782504c1bd50d187e61b0415c90d0ac7b036436391890d2a0ce2b1dc5e3040d58e687e8858877f0f6c1df9176ac6f065cb1ac5e121cd58ce8e18144ac6343640da90d6ac5f173486c562d84361d643d5562b8d160c029d8c5cd276158a60cb85c6ac4f112c2195625833e12ec2e556238d164522abbc3e32aed588635e863a91270f6c15b86ab1125587e2ec8a0cac3b0d7415c83c0ac3744ec0eb556f8b9a55ba833c3d920cd4a561ae929526ed4ade8a092b6ac330a7c1ac4a85950a1ce2b0bc6e70c060cac1c94f9387360cda2e3c4b50bc2171a1dfd1a3077d18a63148f92ac2b0e0c38056138b8607042e5557382da55cab08c4730e2a1b0c929560f88e6494a87cd0f91101583606c8332ac17174487356098bb2497ab03d1c701915816360874aab6b465cada85c8ac071ae434e955eaaa703641055067aaa6419a058c08d01be02c2b00c0bf03b957fe25785cd24ea465cadac5450a8e56d434b55fd895613a2afdc0a905f54b6e085815925b557e62389252abef37f49838e5cabeb0cfc11e82faab13125c22b48539092214a314c041007e18a27c9d5891f2557ce10781d6abe30bec0e88390abdf151c93a55ed895e13aaaf5c8952bd320a42a655e782ee04f2af2c2092276578e97f81d691371cf43f1c7e31135578602992172796049aaefc195256148f63468700a4331c4c382835f243248f2aeec3630e01576e25a85c6a1231b2c84855d98e264bf29c3c27b270d575e35684e8a6f31ba49bc523d86be48f2aeac4890ecd574e3638516aba3122429255cf88de57363888642ab971bac3798732ab931ab4a9f55c78f8a1eaaae2c05100a6192aae1c26d0f8a1e623d6c7ad0499132635484a509915706163823aab7f19bc26451c9a392084aa7cc08f01ce53e2adec6ad0c414b6e96d8140ab77043409755b9806a00e42a855b78d5a18928fec02b005a47f2adac2cb058e00baad9c4b5231148869108614ab6303340835393a7264b42a39c53f0e014ace1f787072502493c12f92b3246a51cc24c82fb0176449aad7c6770781458e3639162aadb1fe43cd5147a5fe076236ec3612ad919d629b86bb05721a7cacc91470dae1b7433a4847822e04f233ac841108e220c3fa8675078556b624b844eaa170594a855147894a451aab6c2c12ad956ae163827b047556a628884e789c6123427355a7807e00ec17d55a3897e1b427c9cf932b46188aad2d281249e568e24c844eab4300ac0d652b38e0e4acaacfc0fd0181451e8a39598ab3b0b241e753b3a76645841e850db8e0e436aacac43f2b2a566629b9598ab37183c3675599894a16daacbc76d10b156569cb8614ab27125c22955918d761b3aac7c65b2b1b1c44322558b83c203f490950db8d5a188486d8622ab13095c017442b8856113aac3c7030cb619ccac2c6230c4e123421486ad089d560e24493f8ab0305e409e447180a611c4017557f8d8e0cd29c8c6c504f608ec9c88644aafb416c74e854b20a555ee29b85b6aaf3) (ReplayFast.packedGroup 6 0x1bf4373834f14a65e6c20a97af07265e7c3018b5f2f5a1bf4373839323ed0c5e5b283170c0a2d8c49d893f0c062d7cbd686ef0dce193c6928d0b052e1844886977f082e32f439980ed110e547c59d843d1ad1184618b8d0b22860fc4342868f066a5eac6794317ae62180c5af86a30d0a450c1f8868f2f7a0cd4551864d07aa105c8ff889710ba1f4442486130c2218145b186bf2f7a193449d893f22865eb45b286cf0d9a0a44185848119ba0c5c64a53e18d6e4d1a8a1c60516c6180c5af8b650c9e5c943028b6316ca1adc3018b5f0c9e2d6449e89410e564f848a197310816107c8829467a8ce3292b98d7312efd450e35183d5080a105c8ff8ca528ce450c44b577f8c062d7cbd6868f0dfa19f4373977ea3ef47dc568573192825eb4b989402ae4b355c20297252f115dfe17e839314a65dfc56857c18c0a182414f8280af7f00f43048607013e045c01747d5811e1f52bdec6050c125eee1518280af730384bdbc0c72f6b471cbd9c7a504215e26bd68d5708165e22b40c6850d1e5a02bd8c3db13715ebe34786fd081610541e557adaf5a180c3028b5f16c6193c5b257ad8d1e1024342841b2f4a0cd43968cf31a16355cbd5c30b15452eee5dd8b86af535ea465452eba5d6122c2448d78a5d74bac6c853f18c06181c9f857a9992a18d465e55118d46544493757a7890a122c6af57a58c0a18249e257a39ab6183c6674c238c1e334c2a58c22af432fb45fa854b17a95006a008c1eaedb503c65e5465aeda340a5e7cbcf28ca2c3abbdc68f0dfa5deabcfcad107b22c82921c6030c0a1274921579d87b62c82b1cd2c72c724e22bcdc6030c125d92bccccd117be130c6665797992e0b5465051d9a3b20f741ed8adeaf2b2fa469584c31a6547a635191e8af272f6c64b82d719255e4644a90d4af1f324c64d836f19415e2633e868f05fa5e24685578d99ea331416b8be4af170a4c14b8cc2af131b9c37e83931a4a33646a2836f05aa28fabc3c29701da0d32bc2c6050c0e15cc23a57839982183c67157818d521cfabbfc3dd23ed5df686a937714bd5deea8c83d0a81f503c6495779a86e3282b98c6fd2e621a3c301867d0c121b9c1f5839326fe5cf48ad80b706015dde1b99366a28721248a145b18dfa1b9c2d85775806e0a4c9ce57458d1a19f4ba251978c12181c8cb57738c9e2c32bb8cd6b1ab6130c5f7576f86ba0f641bb576d984e152c67e541ba836365abb5c1cb09c95da6040807f0cc9465e9ee9196aecf174c5e142eb8c0618241759765854a098aa0ed41d1b2d516665e9459192d5d8e1808262a8cb091c54443f799aa183c6b04319823a519218bc167226e0e8c07080ed0fca0c5c18c87b305720fdabb0c37106e63f32bafc0e72c43058410851b5893646d2430d19910c25882baec6af0cb654fabadc3790e81088e11195b0a98f19eca6354b780e601bc2d44bbb8c9e2c723f1c7e306f52ebe01f94b697532ea42eb85d917752ea65d785d517515d6602780530b1d48b691680c4aeaf065c89557558bce3e2a3bdc08d0ef54a8e08a92a2a9ef014ca7b56578d2a1a0cb2b575387c642f2ba8c1f128f95d3e8348ea50a9641da338c18321cd0c768a6873c862f0c743388316aa930f8caa455d38956574aba6c48f08e91d861ae8760abbb1c1439a868d0976577291ec735247a172aba5c70b0ea15d2629b8882ae8f12dc06a851aaa1703aca855745817213b28b3c5fb0d46459c8ff44cd81fe52a2263c4cd0cd2131aba1c0bb05f5419e1f99066ae83487c8f392b4ae7f2174963473b8d3a1ceab9ec2a904c55cee9b483cd079e1bac37983670d061a2c167924d24a610a401742cd86ca0b341e95739897a173ab9bc5390bb21c34865573587fa43cab35c099005d553e3519170a8e71cd4a39554baa9659acaa7873aae675cb43a057318e0a00fc01e8396a81314bca04572fa5922782b96d1a3078142162f59084a5671abc959572b8f161d5c02c812e8faf0a441a387d70f721d9cb94c007049146de02491b68f7f0fbc3df572789ee10cab92c23d2d755c8e44b926eae431474afe571f96e20f6c536571d87b6294ab8dc23105a15c66b8c84e4a8170b5ca05571983aa13a2b88d71111155c5e44a921eae2b1a54272571386824d1ab88d1e7243d5c3e17080e905b95c36b8685f301da039c16f570d81e203ac16f5483a9061e6a872d15d21c947b60b480ef23d95c2e2368510ae1304fc10356b787fe5adab83d14d0e9d4b7e2c992deae0b06fc272570387e61d3a8d3c74f0e9a19c48d35701a4de22544148897103614dc21f927d2a3a179c2a65275832e49d2b7fc537087e1542830d0611f8d4e4e21f939325695bf63279346ac131c34b0456fb8d721d3ab7cc3e905f54ade95b8738a3d347a444556f7821a5bd60b094c2ade7087c0eb56f18dd2594ab77c8910e795bb6236858ea19f433c3c3474b90ee1d2ab75c881272e4ad2b74c49108e949463898732907b1aa436c883d23e520fe41f88550e9e21143339250adcf0474b72c09f0359533e24e94ceadc7175c3868872adc31a74b6fd14b10e55b7614d8886adb71bc4b2956d98c9a4b1ab6bc53f0bbe4ec2b6ac4950e395b4e1639162ada3175492f56cf8baa5b363a7918311415b2e2338512ad93144428a80d90bc95b1e14f8235063e09f2b62d2c9162946de14491b6a69f)) (q (ReplayFast.packedGroup 6 0x34540b1803506e652240978c81000a004418c876300761edc5f682d704915e26027887b1a2a058c09497ab199a0dcca44812f1902042418c81ef00ee0532bbfc0f101de33f420f8ca6a92f0e7c6ae87bb292e5dae07880e52f9633f46088ce32e4b0a7c13fc32304fd525e1cf8d5d260621ec68a8163006a1bbc373863d0096356ca4b849109261ccaa4bc035073e3574981887b1a2a058c31e80451822012c6ad97850a16357c6b285e70092338c43d8d150c06525c1cd8ccd06e6245aa4bc1290dfa1814373910d072d4c0e23b848708f65eb46af439fa6063204086887b1a2a058c1cf836b025e1e3c3f681290dfa1b9c1cb8605221a5214671439fa6063204086887b1a2a058cb92812f0f1e1fb4a4b887b073e3452b98c08f01d202b2b92d303190221ec68a949702c604a401a86ef0df61bf437a86030c121b9c1b98371199a34ac01f97ab2806481c133839b05ee33f46b482d319c62fb4074804928821dcc3b393452f5e356c27d921aa6074c0cbb58ca6a60721ec68a816302524c0c07680e701c233f45f68c112f5600ec0de804d09fe0c64a1c8d6518b65f1496c530390f634540b193030421525e3018605050e0a6c6b4849d0cc94c0e43d8d150f521eac3ec91eb199a525c1b59302a92f21ec68a81292f5633f414b8163006a180c304940304ce0e6c6b482d319c64d141a38d5b061a13ec608530390f6345409491eb199a5eac67e82970f521fa41cfc163073d47ae3d487e9060b058c149830487d3180c304973d07d2500a43dd30319fa47ac653816110f61ea4be3930319fa0a648f58ca701da0584bbf80350f2e1d9cbd797d0a67b023405651ebaed647aa981d1eb267a1e24301860926062fb401d8099175a06f46668d2b06ea06c46538161025e0424085915b009e316a981d33d2382525c9818c11011a02b4169979b2e4a3332981d49726064cf4bec8ccd0832329c0b093292e4b0b6cbee549781ce5f52981c36b27ce33341ba97dca4870c9ca4b51eba486329c99e91c1190247ac5f69303083233f2981c0e926065102921cc8123d62fb499e91c102c2510cbeb93032f9234aa8f5cc81021a5dfc8f5933d0f125e246538161025e0dac9f38ccd2e4a5cc414a92431ad15c968f580632e4a1cc46b497af08fe5f446ad87990f0213ec9798c10ae4b03fc01d8d5f2f4e5c9423e8d6902e2356c1579112aeff0124bbf5789af9a33f4be797892faf043499e8789025e0dac1ba93e719995f3e0bd91eb01fe00ec99e87b702ca05646af8c5b093644648de8ce3054e33340e48d2b05aa5132be6d1eb0076043499e878905565f34097816502b2357c62d849b23795f363048603175a33341ba9788ae633204086933d0f12329c0b0812f06d64f9c66683751a565cc4be4c40f19f95cc66538161190200d407687670efe5cc4608946b061a5dfebd28ce2ae6300d4653816101da1d9c3d491eb09fe359410985e92f9147aeb988cfd2f4a338c01a804905165dfc6538d5d2f9a47acbe4c72f1abd5dfeb988cfd267a1edcbd28ce32f964704bbf8bed03963582bbfd30328823204bb5c1b51ac14c0e301860905a60b5c9818cccae634cf43db97a519c65f2c8e0976b18225dfc5f6808d2e62329c05682d32f365f246665731aed63044bbf8bed011a4cf43db97a519c65f2c02497cf238200d40b09731199a0a243b3877f01895dfe20786090c062eb466697a519c64cf43db87891a560dd4a2682d32efe0264640810d025e0584bea577f8d1a19f4acf84e5037e072c6408ca7021a5dfabb5d33d0f6e5e9467197cb0f120134bec8ccd2ed6329c0b097d70076025c8ad810905e234acbefc375025d0bc6346867d05e2075427292feafaf5e94671933d0f6e5f2cbec8ccd17da5f5cbeec40f1a555f6e0e08d60afb30134155933d2382180c304803f27ce098c5d6836b05a62fb4994944102b2320418c8c5aaed74cf43db97a519c63334bb58bed2f935f2469597d785b65132be4c1cd1ac15dae0e4976b2f9234aabe5cd5d0c06182407880e501d603bc67e8c1117da329c0e48bad2ed634ac66697c985a6513299ed7a50f2a00d467180492f96316c0ac97c92fa21d8c99e97d71ab94cf667197cb18b61e54be8933d101e126c247849d1abe356c6b4855d0c6a1182bebc0f101de33f4beac419194d4cf6be58c5b0f2a1bbc37e86f50c0a1b9cbea8d5f0b1210bc99e8d5aafab5f2c62d879502fe5f4e993886aafa3316c302860708ee5f3cb9287311ad211fc6ad84750aaa21aab92c4770dde1bf437a86050dce357c23e85892e495f3e6ae848728661cc46af57cd8d965f1abe5cce3083633f41458049006a1cb46b497af2f9a1d8c07697caaf9b0584be5c41d194d5f2614797c78e5a35a2be2c5550c0a181c2ad85631abe5ba46ad57c380920a3c3b157bd83d6054abd7c4772f4e11fcbd6d7851ab55eae37e86e705d60e54a1f521d82164872bc4c1c91a555dae346867d2ed64bfabbfc161025d5cc6bcd82d301595c962178d5a84db0a3413651f78326456a8a1c6050c120c1c189828519c524ee076952d068d221e07080ed181521ee07682108d7f1a14347804d00a20cf2308c6cf22a61cea18bcb65062e5ebc20a860516c6184455186bf0c062d7c351833f2f5a1bf4373864f0d9e21ec43c880b0eba184c8ff823d07265e7a308c3172f5a) (q (ReplayFast.packedGroup 6 0x50bc6ae876300d6470440b85251ad62fc4a698c85015e53fc8848c150aba0c6462f4d5d806a00dc0198d5d17a95ae6bd29264aa6f0c2413f86030c0e50b23b4c10d0ed153be61b81bb1909329e6538308a92f180c3028664a90f0a64148829719b250ac692545d855e42fa6aecbdf28562f9225fc04f097d09fe18486030c0e53741848d5d04fd506e07680e717c550660b4815b18c54b3e20881dca4cb012c0248ce484ff030ca028389061209fc932868f0cfa10441d5841b05fa4b3a9fac1690f5d4b3e3018d7d19aa506c9674d479a8e35ba68acd1506114c36bd291f4a4cb1a3430186090c0e098c9328454a607059c68e52e181de51721c4c6e70dde1cca13fc08727f5030e13f80c30612547c37786e7083a1cca13fcd5b0611030e06183090c06181c60294dd1aba32f413f8c93052a00dc02680410c0a182465684892606547c658930d192e0e2407893f50f725504625811522b6025cbc993c5192a4b841b5913aa7eb33f46388773196a180c303942d08aa2f6c25e808f290d4c3665686030c0e4fd4075930d17b54fd613f8c932e4a3254981951f196233f465e8cad09120a5401b804d0082182430393f517b6025c0178109022a312c0af936ca7eb32540248c71197a32b42448c93052a00dc3018607011e4fd43b191c129de11529fad51f196205ac20d8c9aa60732f46568489183e4fd45ed80eb260650640b1816519365afc658541984fe324cb928c95009232f414a80370082180c30387632382506463891df29a55066b928c95009a1824303809f063200bc625810926d94c0e65693f517b603ac60f8cbd091209fc6498295006e0134020868f0cfa5164bc982ff11ee4c0c18c8c4b02b2180c30391df10fd4c0e47b8bdb183e31c4a2087730ece059498154159926042460f86fb0dfa312c09381bd26be32843c397dea7eb181c301930d88aa137c65a5303aa3e32c21c4c6ef0dce1644399427f84fe1bbc373951f0e6509fe65e8d5d195a180c3048607054e4f9ca15826306d60e2460f951f19620594981942d006a0b4c244868f0cfa2f6c18080eb26525f0c13f8c94a6071a349328d14a54f15c428851f78df61bf40f381e5024d477e25e8454a287056496c40c3861235740614ef7832247da061c30901861a143468ca70a2935a60ac96b89acb1a1434685149ac3180c30291ca9abf11f4a9b4d5d892a4fea6adc6030c0e53726a3cd890aba3192695c5350aa13456301860708a9329e30193ce9903364c6b7856318c9316e1f983169867013c08e966a920b4c3405645178d1a1a1428b46bf89225e121cfc55d23bd0c3e77b87a686130c24619803d061e1afc4828c11073e05b408a8d610376074490a81fd0299304637786fb009e014c2c549058d7e0c3c2b8839e8d7f0c2461986bf2ae60e7e62d8d61061230cc0dd81c719020e7c65346bf861e0c24619803d0d1a1a3c35f804f02da045496681fd22b6029c0e88d608d7f316c35f8d1519011afe1878309186600f408b8cfd032607e48ad8c111a8e1afc8a189049a2b0c246198d15038e358268acca7073e35825f6c04d254d21ee0ad811328291fae3c997b2873f056c1848c3303a607446958bed01ce0e7c3b894428f8b126c2d444bf822a456a136c15d04da0e8c3e287ea869307f42c5430f9ac20c24619830f03a22fb2187cd65061230cc1878179038e329c073872b0e5e35a468a829b02ce08443d287a90f261fa41a483a506d604f2187c30f1aca0c246198d5f0bd221ea187c30918660c3c6af81bb03a6071c0e88c811a56329c5f68169097d33f602697be999b1814303974c861f0c3c1848c330dde1bec24d81790b525d6443d8309186607445f68179093616a42aa81bb190200f437e86e701ce477c62d8115227648540e991b51a560eb468a839302ce0a94a0c82d919f90c3e1878d5d1aca0c2461985eb10f50c3e1848c33061e21ee0e38ca6861f35741848c3301de0c3c640887b02ce3454a158ccd03a6074410a8d2b17da1e9c16d8ce3a382510243dc30f19020c2461981d303a234ac5f684bfa8320e7e16982db05b23334bcd8cfc86930c246198109022a316cbe2940c861f0c240dd8c3286130c2443d8d1502520a5c1498cfd2f563332184c39f1aba21ec68a81632606316c085830917da0c3c097878d1ab61eecbb5430f90f63454301860906d60dcc1b88ccd1a560bdc1334309a606316c0858047073e357443d8d1502c604a401a86030c1203ac6ad812f06d60dcc1b88ccd2f560e6ca01826719fa338c6b4943305a61b2c43f8b5d069212fc187830922cd356e08580471aba21ec68a8163006a181430387870f1a1e4c31e847708f6356c23a855502854c0e1cf8d5d10f634540b18035009e4c0ca4b878d2efe5cc460880450ec61edc9fa8ccd06e652240978c8102120044124966b17da0b6cbed8d2aacd71824303803b2cd54fd61cf8d5d2efe4c0c43d8d1502c65cc460894970f1a04a437e86e727ea0dac1ca812f021a5f6c64053f590f604a4bd58cfd008a34540b180350c0618241cd940304ce338c6b482d327e95cc61cf8d5d2efe525c3c69303009e21ec68a8163006a180c304978919fa5eb4666803f06323204086812f06d60dc41cd940304ce34ac6718d6905a60bdcbe18bed23825cc2bd6d4970f1a5e2467e839f1aba5dfc981804f10f6) (ReplayFast.packedGroup 6 0x1943018605007e0f4c4cc42eb8126039c44380e117a65c945f0942f19d22ffc27d8bef0c6a013403286ef0df61a3c37e86030c0a2f64178803d02da0bac5f483d1163a0edc5f581fb297213fc2c291b5054a287c1e9c60f17bd0bae178803d097e024c073888701c22f4cb928be1285e33a45ff84fb17de18d403282eb17be183c201868f0dfa180c3028beb07a62c7450f80d318b62aea178c0e70126221c0708bd32e4a2f84a178ce917fe13ec5f7863500ca180c30295f305d62f7c3078b5a8127221c077805f01ba019421a868f0dfa180c30486e700762eb404992e105e2334402680972e4a34cc8ad8ce70212157c3078d850dc21d1c64283d10e8a12fc61a85f9073230dc6a5878f06ea0edc3f6913313a652140fe8d190e6236023a3c6090c062eb46688065086a1a3433e93e3186e5134169970501811d16077809318be221c03286090c062eb4668855f0c1e361415692e1009a00ec04b915b01ba1bec37e81270e8a1e4c3d28215026e0744044849f28091d1604992e1009a00ec04b915b0212017c0a046e181de024c0328609110e180c5d68cd125c2013401d809722b6042421a82f100be1ed43dd878d0bf24d7c62f45f99a6600ec370455f81de18244438603175a024c66892e12e4a339c026803b012e456c0848065086a0bc4699805f0abe1ed43dd878d0bf2317c370c4bf2fbe30da2fcc05f26bd157e115806128ea0f74125413f84560184a3f4093812618244438603175a0384603813f01c2304c070888719d230740708065110e0184be08c09293218d440a87c726210ee602f8063194d04fe0708093091e4d4460c4093812606fc0268c330076025c8ad81091902319204ac37525b1024e09f804d0076025c8ad8109110e5c9467486090c062eb402b805f00c6018406e8065007217e427f84fb170a2efc6ba8c6d19e6324466c8425097e30d41158c451aae0c5c3a28747184a04bc3c3878d101a1e7c3a987bb08b60254049910f0abe176433c818d07721b82612cc450c12180c5d68cd906ea4fbc2078d44977f18244438603175a025c09f84fb01ba2efcb9280650d1e1bf43028c7718ea31246419499045630d431a881507a631fc58e87c7062e0fcc9b04bbf8c12221c3018bad19d2025c026803b22b6042409f84ff09f62e1437e86e70dde1bec91e972500c203740328435184a30d45df831701b60c1c66597832f46526431a88150f8e09ca665c6031426175450d4c3583f60c9c06d4c258df61bf409381d118c92efe06c8609110e180c5d68ce9012e013401d915b021204fc27f84fb170a1bf437386ef0df648f4b92820f00be019421a868f040e0f4c18b84bf177e30d46728ccf2f46332c3dd878d025e52241ba8c24999751d41ba8373184b34bc2078d16977f013401d809722b6042444397250c12180c5d6805700be018c0328435084a2efc612978319961e1c4068bb908b5332eb9286090c062eb4660804d0076025c8ad8109025e52241ba8cdd081e33825dfc065084a181431a9499163a203c5df8ccb07e62a7a5dfc0650072180c302822b0c1e1d540c38bbe970b1bf437386ef0df648f4443972500ae019401c868f0c0618146778cd7191a31a46b98d9b0456109430786352932287c5df880f03f61d541e98187170933a624e8d60827f025c026803b22b61bec37e813f024e04240e88c80994f538c0a14c89ab860502640c13f00be018c03284ff09f632046b78143084a538a443c0ed01de1bec37e88872836340402680970076456c644813f1a0a06fc0e881269913314427f8c330dfa1b9c37786fb247a341426d85ce982b180c30482870522099466a4c0381da086a295c4fb18051156073809d06134b4ca69427f88f618f205ac47f0c790196184951f0612356c1c480b500ca364414797a519d10196184827f0c06181ca1680648187180c3048cdb175a47d2032c0b5182a0a3c22a8389061209fc9f880c30a56339c2f680648a575e941c4406580ca018414386030c1230945f091f527ce098c1b582d30a55305622a80b500ca01841438389061209fc9f880c30c061824a148c45261a4f9c131836b05a654dc5ff852ba65252fa292c0f72485115605a838928564c3205ac389061209fc9f892eb0186180c30385251af2364407780b5182a50b422a8bf5037612f464494d30ef2205c29586cb0836340a60ac525194e35b405a80c3061209fc9f88d7901de3644a258c3b006a4d1460a40b58612180c9e78389073a54dc6ae852517ea030c184827f27e236046bc80ef25d65ae468a84bd27f602d464494f529a6318c3b9876f0ece471ca25955b182e07f495140b5861209fc9f892eb0a4a54dc5fa8389073a3574b5c8d15097a030c6bc80ef0c06182404381bb28961d8c8e080b505a6098c66982db038250da292c389061209fc9f880c30a4a17b48ef80ed083634028efc0c30a4a0e24184827f27e24bac65396b902d2180c30391df006a1d8c03591c10f12200c22a830904fe4fc465380c30bda35ac25e84df17e202bc005800f2aae164c22d51df818614942f68389061209fc9f892eb194e5ae40b4839d0c06181ca16845529de35745f884bd2213541c3b145258612180c30391df04fe0c249f892eb0712329c2924c158f52086c0614525ad72030c0b4839d06124fc402086030c0e4fec22a807309be))))) (q (q (q (ReplayFast.packedGroup 6 0x185c30c8f091db2130c47582d71dca03dc1ac45f9885e36cc3ed895909864c6c78444518abe10bc6d980491dba1f6c19584d11db23c7c124899b12b2183c0c484511e11157e2178db305ca012476e87db0d621abc2688f1f0abe123c0c48f15049225622afc2e50d5e1ac40228e190fb6114478482f30fb6012476e82e50d5e134478f86b1085e36cc12484c312b110be17280451c32012476e87db09f63c5421786b105f21abc76c84d11e3e09242af899a89a30a8c24986410cc910be0228e1905ca1a0c33d8c6b18d24bfc2688f1a8313123c2468f1509863c2202ac0451c32012476e83311e060c8c772830700aa0014001805700b2017402d842f221a3b642fc82d30dc23bf417d83470fae1f4c1ba879f1cda06dc76283b703111b861f685f980923b74217910d1db2011470c83231dca17e416b82d51b663bf40ea8f1a8bf310bc47a88ff0092012c430455f8c1e3c24264c48d08a110be3ed80491dba190478f80451c320c8c77289390d960bce27d8f1485cb011470c80491dba1f6c6358c6905ca0ca411a82f304f9001e02a8009000e0014001805706ea5cac990424984921b2c77242f38fb6012476e82f30c823c7c0228e1909f63c5414f8ee50d9624e2179c7db00923b741728c6b008a386463496b106510b960228e1900923b743ed8c6b18d20cb4194424980923b740228e1918d231ac3ed82492d8e0ca2124c0491dba011470c8323053e03dc1ac824908363bba124c2f51b66011470c82d30006015c02d93230fb6001c6358c6905a60bcc19482e505c60922179c2d305e60bbc124cefd1db20dbc1244413a62652221e9c6cb09120d2a1dcd13d257a09f2175c3731d4d025635293948023024c00880951896072c63240ab9a0a038c60c40958022024c04a81c303a232d204ac011012602540d881bf19690256008809300be019421a86fb0dfa180c304812702ea025460f8c05021603940718cad192e2eb467497c119265db464a80ab03aa32841ba812f262651d2055c0931969025637d86fd024e02ac008805f0c0618240be81cb03920bac07280e31afa126c2d485551a0a2eb461e8d3d012a3352175c1cb02ea3062055c01105d60ee420981cb18321bf400882eb07720f4c20981c90df61a340e585c90dce18243018bad222203946be8d890c1200443018bad015216246668ce9187a019421a86030a9602ac6ba8d2f199e5e8ca1d40ab821602aa209c09300be01946588c1f180a152c08580e5026232b43c38589199a1e4c201d33b19510f4e3048603175a019421a86e701261bf40d881bd1962307c6498c0519420e642a5837501ca2ba46568ce92ed90ee630480110c062eb4049805f0df61bf40ba812703625052175c6fb002202a404986fd05d6325c6588c1f01c603c40858c05195a13ec0ba85891952049c0cd80ab8aba02aa175c0110d1a1bec37e81cb03621724093817507720f4c60b855d05d50f4e2aa80e501c634046818ccd0aba33fa1dcc3b905d6038c68242eb9816304c175943c87731bec00880a90dde11642c58d0501c630040858c1701e202aa0bac03b0c12181c5f640ab80be0194301854b26c62e5c5c986a50e72455c26440118126017c03284350d1e19f40ba80e907720f4c2c48ccd002233fc64b8c511a06157468281c7039a309ca32830102164d8c0558a6a8023100c0ba80df01260044b9284191809004620183d319d20ee42c48ccd0126017c031806100ca104c20c8cb1192a5ea465484250aba117ca738815002251fa209c40301261064625440387a633a41dc838887a70f4c0ba43b982ea0ee41e9c0eb012632b4074841f1a010ee6201817501d2037c60584fb077205f424d83d28807107c1dc43d38dde1bec27f858f0b510ee60ba80e901be024c6028c9709fe13ec0498ce92e4a5ea465e8ca9009a312c24d80dd00ca10d437786fb0c06181465c858f0ac62ec44bc940f23660a94bd5817923690bae2c48ccc82eb024c5ed8175038e2fda0bac17517de0bac5fd83b9199a0f4a1dcc065086a05d45f782eb17f64fdcbd08bd507722f5a1e9c50b17e203945e943b98aaa042c02f931885d72f540ba8bef17ae024c5ed805f00c61bf4301860905d615545fb81cd17d2437ca2d92d904ce0dd45ef43198f26050a175cbd50216019421a86ef0dfa1bd430286e7085e1244bd08bf50ab6167a0bacbd702ea2f5408582eb0ac6019421283b885d705d45eb82eb17e203c45f18bd50216024c5ed80610832104cbd58be528724d9a175cbfb05d613fc5e942eb82ea2f5c1758bf701262f6c0718be317aa017c0e68be925b20dac1ba943f17bd0bae0728bf101262f6c2aa855d17ea05f43e2417597ae024c5ed817505d615542ae8bf506322f4c07287c517e10c660498bdb07a62fc4078841f17c50bae1758bf101e22f8c049841f17b50bae0498bdb00ca10945eb805f00c60bac5e980e317c633a45ff81af17b2044c0a187991026117c31a97c117c10bae032842517ae33f45ec81130771024e031806501ce03844438093285e2f4c674972517fe2f8427d8bef084a18d41758bd706322f6408983d308be1464a0643d389f62fbc2b184ff17f50c6603284fb17de109467e84ff17aa2fec2b182f1a9ca21aa175c0e70126221ca178ce917fe03845e9972517c213ec5f7863505e2013418c82ea85e3) (ReplayFast.packedGroup 6 0x31a600d849b2355316e0ae814098a3021c26b949b04b6115a624c48723d909fe025827e988b012c6af4c2398460192136c28d04d91d861ec8760986f00dc8db48d18096234261ac49d292d088e1a98222984f12aca044c258d4a5af260ec6a52725305e1eb941298171a94aca4c098bae499a175c15905d5301e0869450980311e4a6f48ad892222b25f8c0f718690bce19182f2800f0b6c0034bed81c251aa5f2c5412cb52f86382928697bf1c149394bd98e0a4dfa1c9c70507250e663828398872b1c141ca4055808e015230dc7050c352f5e23f950097ab1ab4b114bd3858e4e425dfc3ef2ad11f2614787c897631754865449f8036127c15691be972755642f591c885d7042c097400f898654d43b980af0006003c175427f81de09fa3f8c4c312590eee3ae87f106ba4ddc33583ba91bb0d3cb5b48cd91ba2e4c46688c3173f267446a4b9391ba013402985130ba243645c988bd119220f48c791990e92234c35a87152b892e4e029804d0956145436190d9172623725cbd19911a52e4e46688c911a622fc5c2c70b2da12ba633d86810a292aee2618f9494d7014c027853f1dfd2686440939711152676b28914d2dc5266e08e93a324912666185828b269d0e5e3828396932b15c49464983806a5a124bcd1c50b4125d600d910692e3006ca67495d81ee4924255832091a311fc46843c38b5e0f0a4acc497279e536421494ab0ae6431433186ad22d24cca4abc033221125360b191eb225d116e3c08813018a003c22d4949884a11e4222493d806603ac3b24939854e0e349d6935687eb0504ab683f4926f126c9a9493385b64c92496c0e729a5249e2408489212d051614683a329920512492c311061a3ffa490ce451c7a0c2c72a490b869e4af419991392a5d241e35082b506820b72482cb9f0d4e0b4c1da8905258e202c44a977c920b2e7c35382d3076a25b4bbe890187ae0adc1ae82470d4e225c44a888f10ba1f343ef90fd219a0b74b87976f06f60f04242829702c61da247ec15f02ba416a474c01b0de61bfcbac965b005d23961f98a2291c307c492348d1806e4b52467c16501de4f220f1c16f023a078c0a648c582be050a460c2fb060208c413248b58d8a563c9e095869167006c02791e49163039406448ad8ae64f4401584749157396c18990048f3f48ccabd44eb804e12c427593ed09d9166601980e7295d0f8627b820885d700e42618481249501de71283131eb9006e8fc801a807f1a54274403b8682558a00dc90b0076268401f89492a1e00ec00d8907007e2524485888f21fa4814961403f8076268434e890b0036241c35d8077132a00fc47e83e112ba487c28f9516807f00ec34e801b120e1aec86a9561112e267442486d10d9e147c326803f12b901de01d801b120e0cfc1a0807711f901d61b98f4e8083010482583751d3d01061b782ea807f00fc02095b6807b0f64901403b803624043cf801b07c601d4458803d00760654b794075926e16641f0807511ca0d0435c803f008222ac35696610c4922ae49b890b2ac224ca1f0c03b007e0b0c1f093b88b331664496479f924224dc34e83f32aba47e44854599924a006c48089370d3a1ae428f921f112e2124368833f007600fc1a085992df223922ccc9370d3a1ae428f879f243e225c42486d106820cfc01d803f0b3223a41f682fa8b3324dc34e803b007e0fcc976859907aa0bea44ec75d2ca11e7e00d8901126e1ae434e803b007e249449c921f112e2124368833f068223941f082fa80f71c3403d459991c2480a1dec3db113901ee2eb874880f30fcc961407787ce569a03ac70523f5006e00d892c80631aa49198880803724dc49e9651112e212434e86b9003600c432689390d9900c649e9651111e430cb7188c1116a249c00d85cf127a594444790c32dc600c48cc807512e249f44a6407580ea01ec29885e3259242bc28f8956806322d449e807700ea01e403d83bd0f3d006e49e9651112e212434e86b9116a01dc03a807900f622b41ff80d9116614743689697067e193419980310f3e4b2400d4031927a1a744939651112e2124b4b86b90da20a6444c875f006217bc2f9848b0b3203b44559194916722b4255893d2ca2223c86191890bc62412456c4ab127a594444790c32dc6225c42e803b0082231427486b10d5a47e445988ad11825b6446748c5927a594444790c32dc6225c424869d0a3a5a5c32688c1916a249c49e88c511825b44964870b11a124e6496851f124924a621f87d2920b24a4b71892c91ef1c0c31348b5ad3622d247ac8a510925a5a479c5730b5123ae19f864d0fb5221e28e96968fb71ae436747d3a1aa479c86647b5808e35a23cfc79f12ea17544b8479f8bae17644c1478f8d721a748bc4747848e5aea3a2c51f27491b8616c8fba8b6b1aa42da46419ea20dd47bb46178382435a2fcd20d1f55157e2a58fca88a30364a9891ae885f023406f890526150ef61ff85d12c96006c8d786952cae14c48c442e586ba1aa41ec83bc84931a748b84189884a01ac401932708b5015602480450fb63b7470c82e500aa10bc6d9855f03121ab419584d11db23c7c1798ee505ae23dc47982490c1e3c5426a8f0885e703dcb0c4189808a38643ed82f3085e36cc3ed84511e3e09244ac81890bf11146228855f085e36cc02a82e5008a38640248edd0546)) (q (ReplayFast.packedGroup 6 0x3f9e7f98fe705320a2c7fb4fe79fe63f9c14790149fe70a3414d82971fe54fb67b1828d1ef54f769a080c092934d244a453db82ce5dd29ecc17321894f2614d95d4a78f157499d851908c14eee3c9933aa7730c8c3f2c29f04f9050614993db0fca1f9c3c987b7289e0502546cad715ee0fcc54653b582b2520ca1a529ba53600ba9d9c37125b5436e1e683cf21b61bcc34595c4a1b7462c87a90da801b0c3400653ad82ba05129d2c15b02b239ca009d1dd0a96002c00990ea801f120400751e1857247829d1c14904414e5e24a8530a72b198433180889c9f03847274a63994e10cc0174a6194c2164c5315393994e44720bdc17b020625c29c8c2bf270b180c3578696877b0adc1de52b9a1aa24bc1eb88950fbe0d7495c824706f6058c15b88970f9a2174963829b219a1214355970f226d4ace3829614a46b0fbc940924f246a4acc24c83a919b14dfe0269108a6fb12549a9537b88f652ea9b3c23104c14d8e089848723554d8614d803502c64d129afc6870d2214529aad55b0f0a11729a7c04706760314000875a86ff18741bf91b70e014ca623c8425292611744018778864b08bc192805109321874195967b194e52b2993c10b2819167e2ae810b0b3d4c960be85a8a6474cb415191b0a643020cb2e504fa5b21a5a7eacfd5209e0dcc755531b8d8e5b2298cc5bb04054b5636392d4a427484c5205313846e0a02559c16302ce398a53cc113299929c65378a7114f12ab655685d9156529be98985d50bae29ba989ca7d0ba629da5a1c70b0e1a2d0a986c35d16314c2e5bc85d316fd08861108180a5db121c2d152eb81ee02226e2ca0b1b8a2872970c4ab0d86145254ac3f315294b6611c82d100460da296bc0510546022296ac0d924754b4e2c895e8a59743ecb7d52c58466099a961c1ad004a0da20fcc1f90bc929c62ec8a7095e34b0c2ea85d715e14b0e57c85d915e53f3e5828afd0ba62bda6e2d61f14211b867e786e105aa0b6c6ed46e18dc23712944c29b02ce4f1c1d2528785b649ce3078a4ca4cf042ca6652598102021c1ac4a1985ae3792507c0d927b124165778a6d120a2dc2505ca0b1432174c5074a0b8bae1754505524b83de075a909d21314a536f601c8037006636f2921cb5916320fcc54d5233a452276a545ca8b144e0f5c548522987e627b2911d3c104d20d4419a521b8c9e58e290cc479295d485e04380830b51485619784f50d2d484e1f98a26a40b0d8413150f1852e4e72865c6c721e112e625c90ca912317cc448873ea3f717847bb51f98c9e4b1a0d1c36703460f328f6c3fd2bbd479634f851f0da9478635d8870a3bf14dc252843f256a5bac8ef885f0bce207426251df887e488c95a51c587da075a2cbc08525110abe15482af072d16562cb859523292b6634f851f2d5128de51b83db15b1470e1f590dea37f0d749624abd8d7a1ae455e51bd85ae510a8dbc499085a114a08dc5c9023604f28dac2ab054e0bea8d9c10d2eed46c61c9836104f926664cc949ca35b042ca284c5b8432470c62d46798d3e2124ad18678a357057c2d091e11189465e07594d287770f641dd50eba9aa130c9aa50978342425a871c5d521d61d343a7884521c545ce357953e991300d40b080ed0eb50f4e14c83d2801b0a2c9a7877f018e002c0068c88a2d7044c2ad8142a29b037c8e49554a23306fc86c42c985920fec19c50eb914e22642ea92ca9d131af4ba5436d8bf60dd41b695970c293a1687594c49b9b026c0604dad858a02dc0c9920a928b18fc88648538bde214c36649439112145248ac3412b2123b601b80331b5a36ec476894507ae2452487c4ad0865239e38c916091bf00cc01b8039006a3a246d384df1d09226e1ea83e307d60fb448788df1136239a487c033006e1aac4a19119121d250e86a88950fbe45348ad89429137226c8ad4dbf8d3a45acb7146359bea373431a8e029b5b00cc01b8dbf1b8215746d6514d806e00d48a651398d4644e48ff5157a2ae495c8bb517181fa0d628b0c1192b0134ae695915f90525c5a695c039006a34aa8adc037006a0f64b2051578a6e56e289fc37b227e0b828a6c8290fbe56e436f837aa273479c89c482b8a6e56e4415881b006600e435492d0a27300dc01c8614a267225cb285119856e0b84889c7cd112e45da5f6c31117d94446076887aa21f51341ba87bb0f1a0baa77bc15f02ca39aa00dc01b1ded12fe00d84bea213006c8da510780365462882c01b2ef543de00d9196a1b7006cb9d50cb80365772862c01b29ed42f600d9752a12f006c9c24fff80365a3a7ddc01b2bf11c1e00d87069eef006c9da4f5180364eca784c01b22c13c0e00d95b49dff006caf04edd803657fa76cc01b243111c600d84709d8b006c86d4ea78036562a2e2c01b0b8939b600d95669c7b006c8de4e19803646b26cdc01b2a35364600d93ba86c7006c1b14d85803646ca43ec01b10f9360600d92589ad3006c85e4d5f80364f726aec01b2209356e00d94609aaf006c9bd4d4b80364df268bc01b25ad345600d90f69a07006c90b4cff803648a2673c01b2425339600d921a99c3006c90a4cd9803646c2667c01b237d332e00d9172994f006c8af4c918036456a437c01b10dd320e00d91189903006c889402f803600ba044c01b011131de0a4820a98eb1bec37886f70dd25932636d7070e75) (ReplayFast.packedGroup 6 0x49ce71280f101d236da6d3c035006e00cc6d34027804e5682685d76d2f262932661c06505f62f8c67c8d0b250e330a493c47b124d3f96939829305363f924e3c9c713ae55844d952f1805206b27b0cf611eda3d5416a8f82a3fb1a0cb8a4e4982b6059c7754e3386de050270ac09118d5049e0938c909c13018407780e11c9e39247198e151c120dd49da502d8c0e47f242bc1bd036e215a808d02d20213b4e76386cb1da54b667b886cb1f55383e0238e0e9db700e407792f09cff011c76d4da181da3682727c0ef1c9d39e696c87008f6b39fc73c47698ed21ed47394daf9b5e368242bc64110ad39960b08e64990f056cb1982108ed31da47cc8ecb1cf2321c7d14f5b867e1b2c73f8f7f1eb646cc79347698d961da2984d4b50e0136be0788dae9ec33b2c73c8f831eaa443c7b052fb87da4bfa7e2c29905220a5c97a8fc4a0ab536c016822f266537ce046912f2f6e1e9c1a093f29be337cc3658df0a05b1b2c82a5027a04e40b423c9032a04f121423f90269f3f4bd47de47698ed211ec7cf52f9a58a099c3048700a5eb0a1c9ea8fe69f7b0a4c14d8fbca5e312049ce52eb85aa293273fce730d9639fa74fce910d963a7a7bfcf690d963dfa709c29306e6384a956c47f28753b6e02580491db5383e02480451c1d49ce7e1829520bd3f3e0238fcea3a7014414f80888c8319041b883731ea5215e42b8e7506de39c28cbc04523a504d60708134a28b17ac2f6903ea287095c0174fdd8d060b1c15f92549f9f01147064bf385362fca62dc11318b53d1604f81f503593b5e04695589d9b058c0b081591d913b0602692ea9d6f005c0604eaf80a20222714c51f260d0aae15282ab07210eb638283ad0e65389671280e701de3752712cdb501d63db26d1cccb21fd1b5636a8e2501be36d26cfcda31c5203ac0728d9e9c5336dc06f8e289b47039c07780e11b4502d681d80b5205d1ed67b68f751d8e12243da4e6582ce056c7324e8f809a03cc0444da1a5ea4bc4721413582c204d410846d581ce03846d046d38daa199c36946118d3a18423a8cb430ea11d2e35c969716861d2a745d6950a6139be97d91fe9cd703440834ab3852e37ec0ae8ab29cd30a5c7094c7382c231ca709c16329620e926fdd2af068d36be0718e289b3b135ca504d8f9b5e3b5c8de8ec09b0717b49764d7b9e8a37ec8de8fdc9acf42c42f690b49a833adc73f8e6f1d1e3abc07889989a470b5c5264d1b808a384a659c2d724e526de32789b69947038c0748d9e993b581c3d24c8f9cd63aac4cc8e8a990f11fc3da4c7382ca05647664c6baf6a0312621c15b02d239a205ac04b0169301e07c939697fb04740a84bf3891644d2578d4eb029d24b60b38211255a1ea2403c0ff0a611e5e0f891588f1715fc0aa47699cfe1ed476945278d5e110638186208013058404e87690f1a0024403844086331cd4a0783190a4e1e2c2f485eb286e35ec61c81d1037612440bc85cf0b522fcc64384bd0aaa15cc4968c610ee6044c3cb940c8f17149c18c940f0e6a360c62180ef0bda363c6ca849102f206ec97c81d1191e173c2d48bfd0e561cbc25e85731b3a348c496805502ce4f243b945278632149c3c58d830bda1cbc6c7478b8bd217ac3978d7a8a4f0c642938d230bd6346a293c3190a4e1e2c2f59437180e07540e08af0980f04a439a86f91a6a0e541b888f295e317ac5f980e70e6a50dc6438af117bb5ce4a694af182c21dc23c5c5270632058401a940f1b0603bc2f68d8f1b2a12443c581d503822ff46478af10ee616a439581731b3a01549e44af18fe2465cb618d668f1703bc0b080351a820dc410894c30f5200149e4872b1b39149e18c8161281e15542938d8301de17b46c78d950ae631ac085878b1a820dc4a61478b821605840ea81c117fa323c047814326121e548e087890fe2465c8a281308a4f155439a85e90bd650dc6bd857318c24c9c8a1879506e2470469a81d503822fcc64385cf01ce53ca18cd40f0f161cd437c8caf197632cc65b8527063203ac0788bdd193206fc0e881d5083631cc6108ca3072a327460383710f0e1e4c47985550ae621ac62648f395e23f3a293c49102ae149c4798c4c8a4f05743978c9c8633124418c8c4d0ae605cc2d44319a85a12446578527063212243958cbe8633011ca1d8c2103a206ec2d48bdd18e615549ae8113063150ee02380350eb61e4cbe94527808e50b4657873502fe05e464e8c21006a1cac2e78cbf097a122429386cb19321054a1d8ca2a86f17ac6bf542d8e561cbc65f829b19394be601a8033188607445fe478ba86e1cd43c5821f1b891e2ea1b942d28c2513ca268d8f097a36540da81c7039607346478c4317fa4be408680eb011e02bc3b9878b28a2107469154619b2a1cd4348867f0b9e072c274544f82fa535aa26c7350b9e36542f38d8aa87b0cac1c9543b86e24ed2a1bc21f081a27b434886870a22116493494371aaa50ec1f9943d04d621844f4543d8d261a1c4de841f066950ee39b89daa86f175439a89e2a85f0fcc54c542d843e50b464381b51afd50b639b840d082e353469a83b713b5506e33e868d09d132ce65d85e719655056365834ca82703ac3ad91c72989503e34386910a21502638283870e014fc636384008c3f187c22b53ef85da567a7fbc049008a388a7afc04b00923d7a7f9c2911f85))) (q (q (ReplayFast.packedGroup 6 0x38bc78241b3836606e41c14deb9d5237ac826894d1fa50e0e20283829dd34bd47cf43838706478c773c5e30a250e0e20285e3093655e410591e30e4605242ba856b0e564b241c18531100e01fc06e92d505061cac9da89211dbe226c74e8e7d1b7238ac7bd8fab1f3655540b193450efd3a76b10821102ce3a7276fc7a50f52471c0648e4b1c1639849b08e58878b06f47454383823a14bc25580890a3643fc34386850e020f148a782b1070652d276acc8723263b7a468cc8711a23b9c14d91929d9738c4468c211190e1eac7748ef111a23b52764cdd91dc6391474c94ff237621aa717c86b0f261e063d2962081631e543cc91c10f0202c41a095549c4f3e8ca668eca9c1b38c482f4e059cca3b240718e0d1c5e38149338e269d933f3c3b391370efe389c9a78ec8a02703b47184f379e6e17ac75a94351e253cde75e94351e353c860dc8e7d1d9e48047d54dd19ee2404c6ec8dd101ce464a71fce4b1be6377a714c6d525b238a41088f210f4a471ca628e5b0d963982718c2972325372698380c906220c346e44dd19fce4f047de4dc7a60e03246e883131b8d381e9778f711e6e409c81587630eb61e248e392f31c0e38fca448e30a97739f47679201a4ce3dea890ccaf0249428e71593071b7138a67228dd9206e38a43bd430981d60c22822c6c7208942462448656a05703840768e4494e329c45378a829f873f0c829905d20be183c5c750259f5217e45c74e71a15e380426190a0979339d47384bb9865a44825d3d25d2a8e0cac37149c9944227d401e89c8971f2e9c5dc976717912e368a888770fb52e2e5c78b8d0bb22e2a777c16702b63bba7bcd08921224092793c0551c9253ec81586cb21453c8e9008f429e4337e43658e029e3f19ec3418334988f3c8479386cb1e4530e67bf8f78985330a461c86cb188d3c5674c86cb1d7d3b967728f150d963c7a723c0ed01c2391a6f8c16702b63bb262dd4bb0d963c746f8905f18b64802a5dd0131e6e3b8c0b38c5aa9731b5472f90431c0241747d481671be547fe51091ff143952c60ca81a10bc94f760ad8e149cf339e49ee52e1a96a0da411c82fca4033cdc3658f4aa2e74b844a14ab7854a2ada7bac1611d392aee55d8db8997f39549838dec95c32b843278ae299571ed49008f7e8ed344a43b44c4da99a3dd2610cc4d195630849568cbe995f319c6cc94cd1a4132666578c990d9632fa12dc25b22e53e667cc8f790f6a3e8c23f94ad806a4802a07c103291d4dd635c8b4326ea1b42961c69b0d4229324ddc9d9134e274c44989baa1bb2d0c86e521b96a6193c5aa4ab7a40a09a251dcab7068228ea4a1c4ab2696250c27149f193e23ad290ac23d120d40c607c92489d270fac8b04e819dc63dc4818904320263fbc0ad940e9947485405046d599461b5253fc4a50f3d28ee526864f14fd28be58e8a3b2aba28ba6b5ce811d252ae67f29194936f01949ce8edb08f235aa4dac9b713692ade55c864f156d28561b087072409284e1f592c293e341647098fda936326c44ea89f11426486c50a54aba61216727d8c23504f93cd6255953c9d233cd47b6887b1dc13a067d88e9106de3a028ffd20f23fd339637386fd0df63392a50c991024d328e0768ca2a9331ac4180421d817a08740ee4daf8cf65a2a6d0cda11b5d51fe81b947f01c6396aa4bc3ab07253ff61468ffca90b4f5c1b48239066d51fea3f903684db3dc47678e2b1ec63dec186826ca86f0a5c8ca5023811a31aa492c65f011124864928921286e408a7aac2d71ea94cce9969332a907081402680d5024e1c04a958696a8ff3c4c82c90051cb6057400654658132030201fc683007d5186a8f944ca02316ec2e74f5ba89a0744a0d4e9f84221ea43f487ab074a3a7c80896f5000a53ea258d12900eb3d6c3da8ed300ea4b6a053c4b1014d51460238f0ca89f26a41a089bca89b19f434684e4a87719f434684eca40b48141ca529ba77e068c94d5205a40a0e42a1bc3131fdd049e37e86fb024d48761b183949f633a4c1ba83711f6140561ca83910dfa0ba2688c7b51da6011c90e4ca59a22329268dc0471a35374e01c80331ba510b624b842d0b393f160b98bfc9f3f3e7c7e28fb1052a4052217cdf9085e396a96cd2d91f41287e3288653143d50b61568ec0a81f158c0a25329854a3b02492c925124135969fb8d649c470c2c1888e22a26b059c89a528f93d2193c4f351b38cfa1a3c181513185ce0bd434b50938cfa1a3c180500f8d024a3a766c67b2c5539967328ecc980b0194bd48c05195a32a49948bda80330ac419a823104cd005e00c801703593a4e7d9900f06e63a4a174c2f905d1411619c86950a293f461ec89aa9f9300d47b4c16123293a6e242847f212539d60b08e749cef1ed47aa8f2323663de273ac1671d3d39c60b081671d3519063208e711cea0dbc73b4ea1ac4244c404e4e879d0e411475083731f9139ce1f68cd9084101d673980751ed13a1e822837106de3a1a020c0411fa1464e0b39192a08b3f0474d837520894fce1f683e326134be43019308a5e3009497853d587da10826d4c035007200cc6d4527385424c4a712ce2524e5346e0258d1a9d9b3b34731815d1ce9363e1088c870f4e47046c753b5850e0a0c7f34e499be239227cfcfc51f3d37c60ad81671dbe1b2c7784dd39be2374a712c0ed1c49) (ReplayFast.packedGroup 6 0x15540fe85670ada17dc03ace651c4a028489480751ced17de73283ed27824fcc7f38e7f0212226c0a28211232a1e943d487ab0f26050c733848908f6350481944d9a67e1eaa0f2c017039a079400b81c10e460f541f583ed21ae4b242e784d909a618841a2d2c30e7e225c42e89e713a24a3c96389a883cb005c0e0851d0e461cbc2d3871307aa16441f5840507da0f8c6d480f909ea4dfc27f80d921ae4b24280948f292a0a1c10384d30ad618840f28701068a490c6ac8a3b19f50d16961873f11321d7c44b88490bde0d142fb43838682297a1a2c3830d761b441a083452326484c68943839532175455141e58df2413a0d9cdb71eaa3db200bc0170e56507486c83e307d6169c2d28017036623343978417080a39cc38987230e564b647cf8c211d3a07943d287a9037a1e4c61c85710ae60e0c079948d25fd30e67918f9f0aaa3a1462d8f151e6e21ac2b68f1d1dda4d847864c21a2c204f489d8cae83cb4b645e481d91c525b944cd81e4981b0384109400f81d6003a5c9c0ef17252f9635c8c6c89d702e427546f782c21bda5dcc5ed1891287e3518e6e942705a46c149c9a232435a4e3c16922d52456350891491bb0fb446e428985124c424cdc1ef2dcd145e6b285169307122474d4957852e3ef2472c1611885234624a9502895b12b4b1348bf83de266a12dc66304b521f62598be490a700a477f47d7806e1f5a34fc69f2b7d04ce01a813287df0fbc736477b8d5e21f238cc0e712ad0f4e07883d28def039c3bd456f8e2a3eea1e4c7351e0509b639a8edc81571a5470c40a19d96234200bc5a5002e169c0d9872f0e56101420b80650072365c65a8d051a3e354414c8167090a028404984fb1de235ba050cd050532019401c86030c0a02ac60c8311008a287c97440199ec609b41158f56802f005c07c948f0b4e4dfc14384fb0e56105c391872f21b216940d9889b01420fac1f683e322765b9c0ec93eb09ba025cade8019187e32dc6b88d211a0e36646b1816301da012c23f8188814306cc86c85a7002e03e4a4784fb09fe105c391872b0e5e1c4c2c786f70a863a4c1f583ed07c65b940ec93eb09ba025cade8018802f005c39592c9082e1c8c39785a50366155444d838301424fac40381cf2b7a39941f583ed037a3ba42b7902b1d3a0f243d28e991dc61e4c435456f9e4a3dec73e8ecf1f560434a6643c981da3a7470687a50f52287c4da91c70ece0d0406480471c2d0e0e2d385731e0a53ac0a640a1882e1b54391872f0e260e0c7498cb717f2306c0508d06870715541c1872f082e1c6473286d5202638fa00bc5a70e564b24391872f21b214742d281b30b2217442b68571002e03fc9f58807039e0f8cade83d523fe0f240588088879356f41ea91ff0d72105c20283eb07da06f477492c3079226ec4e489c710a64b2c32789cb11ca2c721e4ce651a360c1c199829d1c0e4bbc732856f079238122b7c0ed1dbe0842058c8c9117e234c385925e802f0f8c39592c921b2169400b853100fe15c4391872b0e5e1c4c1f683eb016215bc74940b18e5e1cac20b83eb1ba206cc0ec80b125e20a0200bc5710e561c8c39790d90e2614bc00b8e9307d615be657958081631c8c3978571082e399436a84050e2606cc2b78ced18ce32dc4cc8d52802f0fac25e85710ada159c20b87230b4e1cac39787130b4a06cc2aa83ed03b2009c00b828713060a742ce8ebf024a02c24c1c72f0ae2105c73286d50ada1c8c20285a70e561c4c2d281b30ade308410887a5238e260c6e38c0c9307372460d4651a26e194c3288b5a81633f946d38e651a361b547648f2101624654242847f1dc242522b7c3e303b215bc0928a12814337c46f940198a024dfca4880a119462ee400c44cf8d1a1a144c18ce4836710440d942f78096011472c41c9a3d658820d9ce03039e380c61c92fb099e51847018c3901e601342d385a501121cac3918713012e178c0e481b3080a081c2b58573029612ac8c492690a221a1c380914f05620bdc95992f904661c1a61cce0303923ac24c1c5730a35133e701849b0e564fac40387230e26169c2678be501fe178c0e481b3080a36a4b2c82070a0213ec04b8e8f01b215ac0a5828702ea00bc16683eb07da39e465b8c3f1ac6341c6cc8d7102c212140258982828b30e47138ed3028a31343658f669a831b2c6a08f11006a09fa733ce671e163bac9b08f169f3f03b407790369dc340b4a554e959dc23a5481792ad207532be0848cae9f17012ca284eb183663ac2782c6870d22146a701ce03036607142f1840507d658fa778c04b03113afe33f869109d9380e10f8e029d6310146d44ea9855208ea742cf1321623a0653c90589cc3564c9e785410b1d380e0d981d89bd737ac7c54da9840615c41044c8f86220d1e07180c9239e0d1a058ce031e3a398475f80b128690e0e6ec8ee31d320e0c72247199c5639f47678db907073a1443542518daa376472290231ee107960849120836706cc0fa87190b4e1cac2d281e5009a06f473983eb04a238941f592d91ba238343658e3120b109460de8723036607bc0f281b91cca027c0fa81f7009a1554884828709f6163c2a08d0304a210b49778dd11e4203b474e8e0d0f4a1ea43c993451e1a4c9c7584251850e06f40dc8e65053a094473f95931b523a0479080ed1c1a4654647848508fe)) (q (ReplayFast.packedGroup 6 0x17b47c74a3587b20f6c51a46f5896a1454234846f0112357c16386f496f72dac1ec8ae496cf2dec5ba8b6717262e045b686b90e1a43e262dd253229d314e26496d4989b3b3c7cd855d1f493126bb494a8988727ec51089d9182e26e2042c081010a04f467348fd9be223f47674c39ab960e4a614d0771f0e17a483e4c21a0ee3e1c2f69072978f30845e385e90bd642aa610cfa51f52179c7d04c1b9ee20b547ab4c158bda37e25e4c2c1005d2f1e85785ed21652f065e08f471cba4f7478c4bc182d217b47a18e151cb52e4e5b98b8296df3ab482883731fad1f267b18e2b1f363dc47d5830d0f912ad66838ced183600346334a8185320a441458fae94f729ec18583111c3529ee70f830d1e59298e1b982d71469285e1fe820693f3019421a80bf2875263614b8ff2930754b4bc349678d560adcb9949539d563e3ca5e8f0091f303b40738dda9137226c7b880e91b71226e07680e71bb11bd613a83368bef019424284791ae9163e4b3898d087e254a267c065007200446328047099d15a612c8088899f0574089922a838b0cdc200401787c6005a095c5bb14d5005e00b812b0d1a177434840178256005c0e28b810c062f1c032803907da0fac54092b9160507161f6841502561bec38986030dea1b9c1f592f90ad216949fd8605002e0f542aa831716c21c2c35e8a3b0b1e15c42b681c522f623e20e2c4cf0022019401c85f7038a34146328d6f196a305490c45f798ba004403280391a0a31946b78c3d182a11e4600815929e1133e34686f50cfa074c0e081d50bee133a2c7c12b1b261c4c09586fb2eb216949fd801703a607340e081d50b1e1afc03280391a12335c6208d7319722fec1488161009611e4a0545698256181400b83d5062e2d8438586bd0ad223e48f889868ad3178c09586fb0e26180c37a86e707d64be400b85690b9e33546c985d514f62f022b4c12b003616949fd86850c0a18242d38c2721ce02244ba82850ad20ac4a1d9745039e226ca5048a98fea22a2493c04d00a6144a44dc04f0ad615cc0a58a628dbf27e41f989cc868b463c8cc412b802e0fb41f184110e461cac20b8405068a04ac5ab8345002e29441ea898325922d8435e870b23e22d3a095c3e307da0fac2d38713002e0f544938183025628946d48c21228d0d1600b8b57002e2d945b78b39002e29441ea873d11321d7c44790c3112a20a400b85910d560adc44983450a3a1b7c95084ab25922d8435e870b233247c42e88ab52312285a36fc3d5030606f40e0973309c61b7c8dc434587aa226c2f785d1068a2d3a5b7cb6f2c5e4b245be8a5f970a2d8251dc5d5142d26ce38597491129240644b89012e7d260e09590d8924f2c3c5c48a8911970adc1ae972d22ed226eb7785d50bdd1ed65c483bf15111da625597188d2314fcb0946178d3a461a1a2c53f095e584a03ac69d2a2e1cea00bc415002e070403a8345082e1b9c33e80172a3e1caca2c80932866104403280390dde1a3437d86fd0c2e15c42b68c5d1c920fac77491948c2f48f4267d7190b9d0d1600b81c1099e01d42028017082e547c301860507aa0fac1f68345009a13fc2c743459b520d12267c0750e56126c00b93510822180c30283d5009e15c40b981d307d60fb4267861721ce0d1230bc6050c120a12267c6030c12099c37786f505624dfc267458f8dde1bec37e86e7247a163c2e745f789fe33922c7c6ef0d1a1bec37a867d0b1e074c0ea971909f633922b4c6ef0d0a1a3437d868f0dea19f4373968103a607540e683ed07c6178c9059483029632422b3c47b05e112c623d935488b702445c940758e5601d2216c42508f2117a18cc5eb0425088e86b85ce83cb203422f41b3850608ea0a2c86b08b61e62095c6170b9d02d63d3975e80eb005c0e680748143044ca064075802e07540f283d50b22028403a80b50cfe1a4439a83190b9e280c50884e90d3a1cfc29b84352bd502d605087230b4e5b0403a80a1002e0f8c1f683eb03ca075471281c103a61c8c39787130aaa399405a8569025656147308ee9028a12c474f82110f563c9c2f588cb143626cca7d87d2828b39947128e771b1e3b52095c3ed27824fcc084814504221e943c981431dca04ac2f589e482573a447188eea816b169c38985a5002e15542c7853f0b9e12f41ea869d0e7e22543ef80b5085a4dacade8643068902d67328e25047a4f047f3889b016a088c0d98d110ed21ed40958144844714844f240b59cfe3f9c7328e951f32276c4e88e312edd01d600b81e503aa38940e985550ae201d46148c991c5e02d203ac72f002e074c2b8856d0ace10141f581e503aa38940e087230e2615542fb85710ada155403a40a1802e070486b8017080a07046d4965907c60fb41f581e503aa38940e987230e5e169c38985a50aaa173c25e80a10cfe1a1c34886931852326427496210f4a1eac4068793104621ac05a81fd0ae60c6432189272486088c19a8089278245a42ce921b0846361ca688d76924f0c646a694b31a9102d66378c610d96314a050c4bd07c60fb471287130b4a028410396730ad615cc7708701296a374c01f936b1dd20da411b8335016a249c0d98f5f195506ce73a8211232a1e9c0258049000647040578dca816b374c7128deb242606cc5e482110f4e1eac8e080b51af60d044c189030c7902866d48e250e26) (q (ReplayFast.packedGroup 6 0x135637886ff236e472cab78bd3264107161a581e1014a04140cd814f09fa14b426a8525038a15a625787350d5a1dec34b813d058e4c82292c36102760e4c1528088838b102c25781970a5a00b427e85d103c204a419f819b030614746c08453027a55bc27693210d060cf413d81c489ab3604052834b0b7e357c0f0873509aa35743908717027640b226ac0a51b02053c1a5819f032e13dc2df8d5f095a149426a84af09fa1cd434b852d0ba20784094833f03061474ae592bf0ad20b4467f813b038b310c0e289ea8ad3102c2e8833f097a4a5c65f83ef139e48a44fd43ef8dbe1a749ba434b814a067c0cb814f1b021cd49f580bf036e1374292802d243a0d2c9d893792da6549a1a5c4dd036e02fc9f5833f030614742e884fd09ee4d041638231046a549c312864708160d2c4e883ef120a310cbb0957c87df071436f434b9faa26ea0e2d2c326e902960cb8569029e0fbc2578d810e6a14b429780a52ae230a42e293b10dd21bfc37889750e6610841f8834b09da36bc341851b1e1e07121a5c64d29ba4cd4987865b072654c487f91d9047609ac36e86e11a122294431863916c21a7451740a5829e14bc296856903c20fbc0cb819b030612bc28e8d810ba216fc27e84f7014a13b429286830d321ab44ba957302521b5439a842107e2071411782371b7a4afc1c9813d27be1004621830713d619ec3a58d13114e1d7c1a585c9136919465398cec814b13dc27e85bf0ba2053c297852d0ad20fbc257851d0e6a135434b81e1033631bc21a819703c2066c6c087350842029420082c71abe12b4328867b87e227ac6a68665a586452cb7d465188020fc4ab986d50cca099c131973d174e0a1c68d86d513d64b0c33d86e3208e379483d8f8502ce00cc32846e3af3a4a3c3a5466587e219943718c390c9619344f592c30cf61d2c2e48a1f16bd199620083f12ae6346c09e88ed290a020c0ab92bf0cca3f9c4f5867b0b92411c328907a8cf74b0c5268a4f14a6193c3a545c98b92375c16d8fb68b930b6416a8dc08ad3053c0cb80bd036e13742e485c50cf608c46c0852d22c615a233dc52d1b024ec437f85c5032e25d49bc867b2bde060236ec5d713760f744d7467ba5ae570464c45c9829e4fac39a84fd0a5a14949a082c7032e02f46c0856992ea32621f7c19b229255bc05f8bd5058212540f082fb0a5e57c409d8568829f58a425a8597029e076c0ee811b100e12742e483ab26f108a687d8748829f0fbc0cd84b5045213fc28080f909f617142e19397295214c492486e908ee053c20d9378829f0b1c2cb814f08420cd411786270cf60c1c61482d30f6a06dc1d5874d0dba17a473e8c4d0bf23d5c1ba8af48dbb3e9481e8fdf1d72239436e474d8e9a3c6c8548ebd2142167e2a5859e8e9b3aec81f8fa71fc2058436ec0ed06ea1f5a114c3ef0b2e066c114935326fa106c04385250dba17cc55c83610d8e0b1c1c9822f06791b7625a8735069e0b0436e822f236204f40f082f50d2e1b0c14146dd858212d439a86dd027a078417682f504761a5c37f84fd0b8508a61f7819b084208a433dc3ab0be5149625a85c51abe16fcb93422987de10842cb819b029e12d46c082d30f6a4fac403849d0e9a123c2e285c321fe146c11486e90cf61b0ca9793d324d60e6c2928caf0bd231343e44caf92423974804903d216a0a3c1a348f9a11617a47c74525a11e42cc6a686df0d3a14923a6c19b07de10843da93eb096a1cd42df84fd09ee4af43a684331abe08dc95f928a8f6b07849ab82fa8e9b0fbc27e92bd09ee16fc2e884b50e6a4fac4038433093a357c32382c10d2e1a6429289211545149655e8b4324c50fbe2cb819b029e36041f785f306d61004690874d09fe03e427d852506621714a5484090452551c3da89ed0bae27823dace7f0f6a3ea447c90b920ba18d45f947b59f4e37fc85b90a720163bbc47c803329011d366c084010d8e12d43a695710b8a146c20582c7091e32bc23a474d8816102427b85bf0ba20fbc6908d8108021b1c0cd85f307e2165c0a78183096a0efc3a680a522c61acc339910d18720e4c1b097ba8e9b0cdc1638d5f19f610cc22b86730e990efe3da88fd1a9228242c98b79077e29da6a6cb3b0b262d1a6a4c6d51bfa39747d28df320791d365a1874d11421d7453387389a831a74b4b4635806618d449a4bf382d62fca690c0ff28c917ce2cb8085027a201c0f043ef896a0fbc27f80f90b8652a4204937887df12d439a8d11069e1b1c15f8697066e1a642f983ef0b7e13dc5dfc73508122efc17c910d03c20e1c95f43ef88120fba2f9c6c7069e0afc19b84b50e6a4e142cb819b029e147409e8d0707364fac40392ef08ee123c24e90ff1a3617442048e650be5344e5a1874c9a23360420045f38e723f9444c875f0be640ac8ca4d09957a1d3a55cd25926a517d60b48ab88697346c2fa8e5120d6411c80d8de508fe255c0b38df30695341e1a782bf05f64e147c94cfb892a123c219424f849e0e4a676c3db07ba2b52672c3930dc61bfc25c85c881371a5c04d971a9973484c1ed89bfa46626fa657c27b066d32ae5a192aa99470f747e84c9988021082637c177224e0e9c09e4a73914e1d7c450875d0e7243bc5394c6d8176041a630c2a11f61274e6f395551ca526ae4d389d307ba26aa4d3c3d907b6269a5c0d08b210e) (ReplayFast.packedGroup 6 0x122424590aa84db1c8438b870084af23d4b7d41b38c9e28820cfd3c30405066e5a18748814b066c2e380a50336076ca3c84b5033e05dc1d5811a833f15142a386f10dfe12d40ed81dd178e17446108d8126f219340cf927b017a02e401781b30d8e09b434c86ad0792339409d823d06562ebc325842f08420cfc12b89eb16861f6c43b8872885f0fc465589b907b65aec5c343c982362f4c9ef41b388025494210419fa6f215142a386ff03b607746108d81033e10042108b8101fa0ab412e835905da33920cfc4b50e6a1b1c1e4819f0cc2196c9c8847525fe2ba20cfc3c90e6a1acc05b82e9005e3394ad593df0235066e05281b308122e040cb8bc70b7e067c0cd8c210812106c6c0873507561c6c392870106d208e411b825d1e3e3ffa12ec25d13a10cde1ec89fa84bb0f644df41b3814a067c0cb819b184236040d9927b04ba1ab438395ed005a06dc90e89aa84bb09746c080a503660cdc1a98351178e065c363927b0b7e308439a842f23b248140db813b26b2138c85f911b2b960d2c95f8a252f622eea217cbc70ba230844f592c3085e1c1490281b70276138c85f87330e125b7a217c9a7085e0f744ce8ad6885f267452b43bf94ba0f7456e433788162e0493d81971972308212ec1b3014a2f1c0cb85bf033e066c6c0842104ba1ab43838401058e3ffa12ec42107e202940d9927b178e065c2e88c211b0213543328257885e26e20d9c0a5178e065c2e88c211b0206cc12e8337069e0d4c753812904ae476445a85c5077d095eb3f8256877f299c5038739112a20a496f8a7507b62dda19bc40b17022f1c2e081970e6a07146108bc70ba2102c5c089ed19720cfc19b86c32cf65d7219bc69d066d097605281b308162f1c2df85c1033e17446108d810e6a0efc1a786b31ffe0c84163953d04ba357c2328cff2cfe47645a196e116c2299c8a59198877f02940d9840b1702065c6108d81077e32e2217c3db13f50efe6c080a50366102c1df819713d90efe169819717020714a998bc70b821cd41df86c30a2a11bc6af82c10d2e277417a851f246610ba1dfcb81038a1a7419f8bc70ba20cde9ba851f13b90976363953d08de357c163827b0679071636f8a24836702945e381970b82067c2e88c211b021cd421081b3038a1b1c9c884d5077e0cdc0f08e6b0276095e9ca8c3904ae09746af80890892119425043378d3a1b1c1f88183036e4bfc90e8391072a54f4237910d06b6572c22c83370c9a0acc277856924e221e41ed8b6b15b22c722b4d6fb10d22284ab28b1c89df1a741f889b910d21d2c28f8a64877f1cd45e385c10d8e4e443cb8703033630848ec83bf03c222d4042813d0106055c2688bc70ba20fc4b7d88a5109213bc326938b146a2952277cbc70ba20fc4b7d88a510920c1c2be850b06620d2c7f38e7f1c4a1ae42778a610916147cb4e8569247200cc6db457d8d8e54f42be958526ce0cda268d2e709a20b6460a8db8877f1b1c38192ff28ca54f404088b5111211d488a802d066e1a0c92642e5836e02ec0c08088836710841f880a5178e065c2df819f030617446c081b3036e55cc0e284d505ca1acc7ff832f077e149643696fa85cb02945e38197036655cc0e282e502761c1421081b71cd61b1c18385bf0b821cd416982fb057e096412983870d2e02246af870108ee119438b8711177e39fc7f38e2511fa149497342e5884207140cb81b32ae606dc0528bc70b7e17040cf819b0ba230846c0873509aa0b9435991d91ffe0cbc163953d1abe11bc2e2cb432dc10b96363830718422f1c16982fb1a0e0e6ca5a850b257e171438b82e48b8b0d2cbcf8fe71cfe3894277848b25b215a697281690a4b18d491c44ef9c4a2f1c2e88dfd006613bc86e86cb1edd13be9728e490d9648e423f90a489ab065c4f544d19bfa0b649728f6e8697359c7d541b388420fc40528bc7032e16fc2e0819f0ba230846c081e103664bfc67386b300fe48148ec8c991ffe54f41638d5f08de344c43689ea8367078421080a5178e065c2e08d810e6a06cc9f89014836702945e381e10842065c2e08d810e6a06cc9f882e885cb1c84154932e8367078405d82d3014a2f1c21085c11b021cd4a9781c5057e1a5c3cb8699030206cc37a87110a1649820d9c4210f2e0c1c1f88183178e1744610834b0a160cc473f82e503661ce444b884909a24e3c0a7851f16f513460c082b11fce4b640448d6725ca11dc36486cb09a106ce7328bc70ba2344c4528849036619349c7874b0fb64bbc2918521131a48e20d9c6b903020ac47f3808908ee1344291851f0366359c3ed8f7f0c822aca268ce651d0e3d8436880ed1bf61f5c7e042e5a296344c5c88b0f05ca2e221a5ce65060e2f1c2e88c210a2a0cdc22c826b09a20d2c96c8d6725ca0a6449d434b96c2218458783d91711071621081971a2106ce3658d6b15c1053e855909b13e2152c75a40a5829e029487481db03ba151c05e81b302ee04f41d3852d011106ceaa681dd21d2137437886e92c02360439985c709fa09b4a938c98814b053c39a8197014a13fc07c84fb0b8a4ec4924852d0a021ba437f86f1252e0b1c4ba873329221ab40d982f3066210820d9cea909dd0296052841b014a066c0a784af069607840e295710b8a4ec437f93791aba1274156813b09aa1ab42b4865b09da1a2c36393350365)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369416d8e34828b05a41608db11bea15745234141895617940fb81f3032607e4a5885d1036e02f40a28c210282071420d818105aa116428482ef08ee49642498465091a11a41a5921d23fa352c8e691d9067a053c13582e310c2215c9068b0685df39940c0808923a60a1c15282ad1c1e237c1a594bb1c120f248ca42d59cca06045c08f351a3649641ac91d3050e0a9415688df069652ec7048e9d232a3b7c24488aa838b2e0461092e70842368416a83ab12ea1cb4392833b089a4ebc1c34141970212ac0e2841b030239949098f350d8e33fc2328477091a124c90e91fd1a96488c526814105c617e20a2c0bd036e12ac2f281f703e607e4a5885d109ee13f429693eb04a210c41778ea51ca641dc7c3906d1df6038423e855d028910c6128852d083606040448cff054a0aac9098fd514650d5609d8d5d01120a9461c42f3a7824d9c8d742ef8a3a106c0c08d5d011233fc8e98d4b0556191c8ec8abd0ca2066a128c4750841041e0d980a5020e30a45e38d2103c2045c1f78251032a067450582ef01f213d406d83fb246e4efc37f802f19f614c2177cfa9216605a40738bc71cbe0d5404682d92f6e10ac1838ab884a3041c0d98bc71a420fbc0f081171852029412896e51e8a266c27d82ef05b210ac1798451157110ae821903d0bd23dc2177ca6f1f5242cc78d90a901ce15746434251820e06cc5e38d2103c2045c61480a505de4f0c128435594de3ea48598e5f01ce05a4046941f042109461f7820b0812102c47e835505b209421f7ce011bfa17a46dc4355913629bc7d4905d208652e44c142ef941606b47d490b31c02397c04580e705cb05a46354107836602942f294b103f206440f981f705ca0d546cf8107083623f41778cb71ef63e846dc90a31f4a38ac7e78487157600cca62877f28264f2414993ed06960c947ab410797023084210810709a20ec44ba9213208a1b1c234923a87a7056c1084355814a07e40d982e5170230842f281f703e606440c994b1036e567ca3292e708423684040807f06763bdc1d5871b0e5a1c940e2834b05aa0d54a6c9055070f306c2f68fda86ab0b5468d904506aa1b0c141892115150d56822935f0a2a190c218842b05064c2449092ef07a63f6a19dcfa51cba2394108831119390b9e16386c706710b962f281f703e607e4a5885d10306348427b84fd05ca106c08284fd09ee17940c881f90be64df49a98ab92952572c9bc8347010e30e495f910d1fba46ba172c4210e360ec4396864324760a0c49082e505ce36e47b882d91f0d0b9e17382f782d2056c78c42e78daa094410887a5238e274c06482d91b490b965158a29146220f45159213253906ce05281b3178e17940fc81f303ee0b4c1728d9f05ce106c47e82ef1b7238ac767808d06761dbc05642ef91fa367c10887a5238e0bbc2f68f130676396a177cdfd298a3972173c57d08410b9616981b7038a0d5420d82ed05ca23f423b814105c6215c73e92db1d9d0b8e70485ed1d3a416c78c84d91fbd0506743814084db416c75c91ad1e3107165c092e708423684396834b053207146478e2a838b0a64472821112761eac18887d9282a396a0d9c0a5036602fc0f081c505c630a420582e7032a4f0c205842f08364a5c05f84bd05a6082c255852d09f6140466c81570276138c1778cbb1efa3e9c7688f9d2cf615741368f5885cf045c05f84bd05a6282c173813d02ae0bd67d482ef85823802173c6b124da364427581ac85c702940d981c5020a02fc0f084bd05a6179427f84f309fa07cc2968cd909de055c85182c117f259ec6ef8dc31bce38cc6d842c1aa424aea136c36f151908ee07380e11b49071605f81e1022e1ac48c09149201e15f416282c109da108401781f91e8a10a4a9841b38a3a02942cb826d067e0d3c9be93531aba11dc247823b0836102c29395cb068e10bc93b82e703c2045c09e93c30e0a0e4c39982e305de1c44a48820b14160fbc0e28a23036642e2173c40b0836572c93b83470a4e30a40db82ed05ce0bd486f902525de524427182f71cbe42cc07085f4847709b49a9848f0b2e35749be80a50bca13cc27e81930322106c1a795cb26f210cc01782c1068e59ec95f910b04750d1e37286ed0e6509b62cb80a5068e30a413685690afa0eac0db93eb100e2ff423b848f1f160e1c505819509c50e1e8218fa9216642e475e90a11e3603b42a5829902165ad2136c597093a52a440380f903c2403c76682fb0a36045c09e825f070e312423785491aae19fc1364569884230a42cb95cb0b8a07848078ecd05f6226c08b813d047a0dac38292350e66314c9e1871111fa44347f3856914162e3c0fa95112d76383c01c84850eb646548e38db9298a38aa2b4d0b900aa15a22e2c1b727d6437c2e08a0b07fa138a2e0d0432166417475e90a10b7f0dc42a58e68868f165c16985e509fe13dc0fc84f309fa4b3494184210afa1c6c0db93eb100e1cb43218477251624842df834705d2358c6338d71187e167c6c54347868e3fbc74c901d1dc6443c7dc434795020d1a2dfce571cba385c705859f1cb115f60f081170f69138e27188f307b24c2a2b4d05d2166428401c8bf28a8f05a48ca44ef836e46d489344e396e613561ec88f289430a5c496418fa25e063ca2144758a5e14b44ba442f91f2423a0a0cfa11e263f6c0a090588793) (ReplayFast.packedGroup 6 0x52c40fc814103ee00649218307020e02141d582e520ee3e1c0b480c8810b0cec2f2800b296207e40a081f7020e0784006801924860c1c0c9819111fa10841a88353010a032417281450276250c8b9846901110516210835306a21b1c2f2967f011208842818c8108ca0d1c0a28c3884434c6c57486950966366c314943d235d03267c38de7229a394a042c33b0bca05040fb800b296207e4083800d0032490c21083530d8e064c0c884f301924d4ca548085068e4de461c8cfb028b450c1184107801a00649218193032206dc083822101fa3a9c25e8475028a25d4172847720ee3e1c9fa907284431b1c19c83330d2a0b1c150802f050211bc98d82511a41041e210822101fa3a9c67f84ab0a5a3cd4083911f0d5a05148e682e51fca3e1c8248e4f23250066831908b1f1e3c0472a82e502d20854070836b0f4e31ac3c4808d05d637b40db8eaa80170cec2f2800d2506002c0ed81dd22064f0c05f80bb24860bdc10182d10276102c1d588fd06d61794941910324860bdc0528da10366140c28494d905d230e49918c811c1e51fc00c8287125a3b6c82942f789fe080428590871e7a422c78090810aba4d8a168c33b001a1794941800b03b64f0c101840b0676179400692830016076c9e18203220607740528da10812077405f81db2786003447e832105ee0b445b343219e76394c70a8f8685a30f641688af32c122be2174d32d156a0ba20d9c32103663e847d28ecf189a4d8a052d3eb09ee0292005c5e5296207e40a081f72486422c7c78f011caa05a410a80e118d61e94005808d0f2637b499d81b7017e42044a98eab0a9641fa19dc5e1061d0c860d98f24861f00344f242f797060f6458241458756470c0a28a1485df4f3c45a8888813712ac28a848d01364c3c4ba834685cb0b941ee91da85cb2b6c1ed8a3881374c3c27093cf013654fa171c9f307b2275a168cb6d07b22b9a118c2a52cf65d941958359046246ba052c1b301490ac62e48fcb1432406a083c2ad19023cd41ac400d801a041c9e181da826b04d472e41b385ee06ca052cf251f4a3b3c6268f9b1f2a044c60085191189003608380a503ba003461482b10816106c2178207141623f47a48fa91e360edc08983f510f60c1c07094471cbd0ac608381dd001a2f1c07f81db0562025c27d850105a2081c210825101b605dc4b892ff057e0cd415083ab0e364974140802902790b460068409020e07741588097178e03fc61481db014a13ec28084f505c6285cb5b842b11fa3e2c17280c12a0a14b416884e31f5242cc82e814f214203b414b946c85cb003420488fd020e285c61481dd014a0b9465b8f251f523e947678c4d1f360ba4271811308fa0e4c99d83630f32108c98b42e5881203b410887a50f26053c27185e906d6128482d414f9e9242cc78d814f21510b8e5058f491f5210ac8888f1a8563041c00680a5040a282c7a48fa92166397c0488e4705c909b601c9194801b041c0ee80a50bca0034101969f09fe03cc287850704da106c158835905c60ab41a582ef0bda3c947678a791ef50bbe7a18e811e250b8e8558fa51e323d1c16ac0ef10f50ac68988d7f196e17b46c5426d801a029408385e5040613fc5c0850f0a165a7c0ed92e7084205dc1d587250e361cb4321928b04da04f41588cb7023109b61368fa485633e7c2f681691e262664802426d9e3244447a3400d814a1794083820107fe09b4204840b25ce368447e8bc11e4a3e847d28ecf1ef638ac2438297001a4bcc7b1877f265a550401b8f5684db0294136852d020e077405f84dd0bca59c427e84f309ee0ffc10083fd0812102c47e82b1010606cc65b934101363ec400c41b3a05608443d291c70f2606cc63592f300163d1c7a0933b1d850ac647e80ff01120a1c15892d70552006481582110f4a1ea48e38793036631ac97980011e723d1c6228f4085a302fc26b80ff0276022415882a907261bfc4878362856313741a3934101360b4411a82b084db041c0ee80ff014a13f427b85e507fe0804204840b11fa201ca548087068e4de4ae5826d257e3b3c7bd8c4d05064eb47b1426d9a3640ac10887a50f52471c3c981b318d64bcc0008f391e8e51ec7a541b39c42397470b8e59029f044c99d414183e6179209ace5b0bda38aa083c0a50366041c25e814118522f1c13682d51f5242cc0b48135036e55cc1f781ef225e0c3c72f413583c21e5ca4584d709ba07142108135029d0b565058a71032a0f6c5b9930a826b3af47d490b31b2a4174850832106e2152c09a8e5e84db2f1c61484bd04da06dc1f782d505c6041420d82ef14160654296835509c50bbe47e81051f52417407382c123260b6c14d828d1fc642e4806849d06aa4f02171c251178d0b561f78409081623f421582d914de0b047d4426d978e078405e948b09ae0b545e38c290a5a094420d88fd030202246ae8d4b050e0a947e1902507461f9c3c4826d0bd23af48d68f1a85ab2f1c0f08c2908120604205840909ae02f429680890b8a05142e083c709c507160b88bfc829f4c845fe4145a1be5acc37983ac8283041c25e81b3014a17940fc819103e607dc0a090a32bee17b40648df9260e396a064c4bd0bca053c85195f702d208ec10887a5238e078427b852f0a5a094423a8355019205120a7cde7260e394a064c13d01064c8418382f30192)) (q (ReplayFast.packedGroup 6 0x3dba0e2cc73038a057c73144a189a21284856848521310b5e16b824a89a3121c26842e9963e0ba45b244d18902122484f44c9885e5632259c28f05323fb2250c48309164272219c5a70b4a0222218c047008a3842217c65d124910ae1888e3687930f248234423854244f21fac4870b410fbe2f485e71f050f2675183731f950f1e83c855d1df90e8e7f48e4087431ac4460439f848e1a9c1704387a0ea17b47c44355867e1b4a1a5c3f311525a9210bc5390ba6085a1a3ca75155e224c5bb43438e061984226433b8aae158c77c432b8e1e2d8a190c6c52b990b7e3508341056a0b7a187c6c308d21974ae642f78e22197c13b94a485eb05c49b942e987e62a82171c33f0a3a01d2168c8370b4109d6837906b0ab63bd2130c535237d0966361958c84a3039440f92f2834f069c1068f7684771c44381938c8463080c27f820684430ffcaa9421d87fa4ac210ac72f084108063428ccd0a3507e613a83328193032480b41c591ca31cc73d40c380660a5c16c80c28367019421a941a83173dec73e83731ead053e849940905f5051614b8299209505061538260826f19042f68e86820f4e4415f93e8818703c4061851f217503268308fc71a46378a061c0f1052e21fa052c2cb014d026e24c92d681331ca438f8700810b04340c595ba804f4fbc17680252a89006667d9350801b024c67e93e318324cf45fb400b801a002c0328435220a009c00c801b03b6077404c8085289a5d146668c91097e04e400882e51a7232846978c59073e31f204cc0650072181430480bb016e32d46c48c91097e024c0b48483026e31944bc94af0aba0a1c6b782811902030a013c00b220a003403284351a7a006400d81db03ba009c0429745192212fc09c84e31b2600640328435289a13fc101840b0149021697f8cb51b12322c60c809302d23852013c0b7196a362464884bf012650140b482110212319466687a5277635ba00ccdc50bca364a006d0f700170064005800d004e076c9e18a1713c9009e00c8d81001a06540d94019801a006401381db010a41dc7c38f3b042a1e943c989c727863bea042c01903ba076c006800b004e026c04c80851726041c1ed8a71075602fc9418b8b028a03247d293c31d9e156c59f40c997164a0c083836b042a1e943d487930fd220dc0a08169138e03249e18f0d29b24a04783843f171d021600c80848137576c6e24099abb6026a013c00b004e41f2042c00b2bb5009e013801903b6002c00682e506d60eac7d490b320ba05a410a87a50f521e4c3f483a5051a0a6c9e1900d217244940a74027804e003400580192bb602640d940278032002c7d4800d03b608543d28793216605a47a4913b25ee3c6a00cc085001a0064013836b038a2e4c53883ab07b63e1c82482150f521fa41d041c5801a0064013836b00160eac7d490b320ba08540b487a90fd20e94146829b0526403485c8fe3224a4434339832a8367280c50e8a0d2c122842013c00d00320b9404281830016009c5c988f3119629c2013c2e520f9006600c8027017e078409d86b1017e4ce4296852f19b2022412c87be804f006401380850306002c006809917164a0c0838145972606cc55683f31752051433a870d174906ce8a08bbc828b2ab41f98ba910da45420a0d05b02ce0e94146829320124cb47ef4107972a2e742ec8b9a81330dac7d490b302d208543d483ab0fd2237482e83a5051a0a4c806932d1fc50066013819105a60214005800d003212f405f81e1027a055c17a809b1f0e0b046f34019804e0214005800d0132006404d90771f0e05a410a87a9106e032483694d92e9e41a489d84831df6156c2d040c98aae11f42d0401983220b4c83e8fa92166006406481692142152c75e813d036e165c7008e7105810326a6c90a90aba3c6c4cd81f1038a144c9be84208133009c042800b001a026483e90771f0e05a410a87a9106e166c2d191d71426156c83490731de64df40f881c50841026604c809b89aa2e4a04ccfa9216605a410a87a9106e168c8eb848b08fa428485c90a90992196c4444027810a002c006802725e2026c04c80bf0d6236440f084eb022e00ba04cc36b004e3714ad28fa907562f6482e81ad2dca026411d8a1113fa280c50d92891341026e0428dc500160034171907c810b065c187401996ea0f64579400b801a0cec2f2800b0032076c9e196a1010a033c10082f724861cdcabb92b103461bcc37f813d071e020c1ac8420810b00640ed93c300160cec2f2800d04060ff4042809b07560b9204dd0771f0e05a404d40858676179400c81db2786080c205808481373e1c72980e10641021600c81db278623f419d85e504060ff4b5081dd001600340528da103660c84281850905ca0dac04284bd043a026c06482150f4a471c083892d00d20a5c3d79036820f3ce49798e4a810b080c1fe88fd1b420c84172836b03665a84a6c8141019202140458c6b1c8a12847254085818201fc04240c99b4223f47d08fa51e4a3e547bd8e2b1ee23f3c2438039052e4a42042c2150f4a471c04281070191050655283db1459041e10a87a9106e4cb4b8d8e0f28fe2ad434b92ed090e1acc4bc87af2b1e186469593b52739032610a87a9106e30e48d8864d1c1e51fc9768487177225e43d786bb268e34ac1a19470810b3d1c9798e5c8033002c19d85e5001a) (ReplayFast.packedGroup 6 0x35842498991001204bc0e8945b02723384b92926500ca168c01c8093136d030e2fc868f0dfa04bc00480130b460e24301867d0c1204ccbbc815f06021b7cb9e83930b36003c6568c9b2f1e324cbcb8c9711c6030a007c5f90b3244ec007415f83a20022099c013025e1b542fc80090b460e2403284350d1e1bf4301867d0c123d6c0e883012e7a0e4c2cd865111e2254448b978d2f320dbcbca412f83a60022007cc5f0bda318a004c0130712002400784cd03ad003e099801307121bf41ca940328721a3c1e8812f0816003ca33977902be31c42e483b715a9057e049815e825f004c1c4833f0dfa0e54a0194390c9a168c1698175025e307c2e48c9b1c26324a097c5f900ca00e4049942328c617d4086812f0f1a1e243dd81770526517a0bbd7290ec505d63028b0127c22c0a099c5f900260e2437e8395280650e436a859b026605d448b8628826732c460f8c710b9204ca0bac6d502bf508cb7b9462801f1a3c37e83d105ca18d2004c0130b460e2403286fd001230d467484cd050e0aa41578639001e057c6588c1f18e217249f284830267244c099415f871218143018c49097a30d4154828700ca00e40af845509fe13dc30c86f482bf17a461d8d1d19a625345fa400f80260e2415186850d1e0f8c20283350b8d0026009838903aa0fa420a80130dfa0e5c2d180650d1e19f436a82ff0b36057c36f8009195a1724007400980ca10d4004942328c617d4a0884c3291234043c687752379057e36a8065086a1a3433e84e90bf2180c314896511e2262c4a88929122d00262cd85f900ca508ca3185f50012152c68e948926ca0c12009c01302ee19ec0af92cf002650ac03284350c06073c3968349083605d4649976d2f2e29320bac6050c12057c00981cf0e5a0e2c9e2813902ea509ca1591f500ca00e421a80931b2e5e9c2a38d888717004c1c596630dbb44ec2c0c58900150d2634781cf285619f4b3b415f80260e2c0e8942b03a61cb4301841b1986521c2e297a50692057c2c04349822a0d222c0c6390b010d2637786fb009e4f0c9518ce109f60d222c0c06500721c1a1c5c013285605dc03284350c0618143048607071606e408b884706d64f142c0944d280e06dc2c7802f011635f466a8bf71a7a33ac26189328b03004c0dd838b80261b742c0940703ba0e2c320d13b02be019465a8d7d19162fdc26194f88b031b74009942b00ca180c39685810dbe074cbbc91b30b8a50a494385f48b03004ca1586dd0e5a074c2e2809323661a3c37e83d10bf20eacbd2841b05ca263c32085808b8b46cc03286030b891b7638b86dd19691c5e2fc80132856019401c860301261cb436e94071b1233546cb8169052a183c4c5939c8dbb074400945f599a617b466840138bea004c65a45f588361cb400986dd037e019421a868f0c0619f40e08301054e342a2c2c0650c062fa46648cb31a89004e20d85f500261b74049872d00ca00e42c283b32f4a356c383c5890b2e1c1a2bec6090c0e173c2be8d5e8e0f333437ac4ef23291b7636e841103b51b7600985f50822075c20d84db0b9e03fc34786fd07a20eac9f383b12f4a0ecc03280390df619f417e8eb725fe030423b849d284e008c20491f52ca649140088665232a328222ac06518823634646845517f518e60498c9701d22f6a22ac54b08a9171e92185c68027019421a85f900265134a0386dd0be717cc03286030b1e59ac08486391b111b7626a80138dba004c376d425202206fc0d940138756019421a868d0c0619f40e081bf09d2004ca2d858f220e0b9236ec41b0db91b962bf81528dc70194a20945319091b7ea348bda8dbb17e42fa806500721a1434786fd0c061b5439683ab2f4a104420493e719b60f4419a86dd2ef2519c1749459284650a4a3191951d420edc61189468dbb263c31442a780ca10d433e8609054e495236ac093195a03c464b467b8756211a33ac0650c06253c4b0843f12ed13be27780648ccb080c4d5465180ca00e43b1939d238232b463894e917b5191e032843519425e545f494f918f91606032803904364e743d3858123822f8c68087f118f1190665081691a71004e2fc80651a7234cc5f48013185d18e68ee8c3c8c6b019469c8c2f284231f2314c5f500ca00e431e939d107232c42e491d68c4b32541468c9a8b37166cbc582911989057ea0c815e8b47168c9818cb08c33012c0228c128bf3019424084831af117d6a2594568be701946c48d7d187a004c5fb45c980ca10d4a0045c780ca353c618942118fd0e9603280390eca1fb41d28cf52f1a42ea2e2cc9319422f6c9438cbc899b136c26645c1986a0e222d1c16b02d2326a2cdd78b19e9057e658815f1895165e0248047189d1616bd28cda8b030a441458cc08afb01cc03685308ad315a464d815d189515a60ad816718a914669e18396868f0d1c5db450f809201147fb8e390bda38ea284c7050de64dca283c5812785140e1518fb089df11e42418d6c89d70d3ca234107820e4f02215d2331379069694d81a5005d0e8e21583a287070e0c553431b8d820c6a271c29b1ff9138614d82951f7d137626e81671ee913767bd81631cf910ae185842a87df3fe480b830d1c990e1e83883ef070d071647281c4841b083494d83cf08da54c226cc02f1a065bb21a4c3490b0913560328c3d191650846c444d18bce))) (q (q (ReplayFast.packedGroup 6 0x2dc009800900ca10d4342868f0dfa19f4304811709b60c04007872b01160e541c981bb24aa0f44038813919c2324427d842109fe5d1c06b8400811700243958013001e1a3c33e80b7022e136c18084bd00ca10d430186090dce099c77485c519861614045913b0ad204ac0498047008a14ac62e412b80ca12145ff82d90581022e05b811709b6004c31c800f00121cac03284350dce3ba4304868f0cfa0c0430182672872075c2e685c5011614742c8842107e20c5c095813302ee17bc965884f15f6460c5764177862e1bbc37d85d111e61754bac801b13a904ce03280390c062b9cb368afe822f02dc0098065086a1bf408b81331eb60e52099c117016e06cc0048731026602fc15341338026019421a86fd1eb60e6208bc0b70366180c3048117017e099a08bc00f002602dc0999439022d04ce03284351eb5045e0328435001e1b9c004872b1dd2004c05b86050b9a10841f883170256045c57d8b0b15da2e14581411780ca10d4a1986d50072516489a81168257180c302891b2a9e2472061c68f0cfa0bf403284350c0634f46828d9719aa0fdc97540b7802602dc004872f0e561bf4061812b02660e4c24d868f0c0619f4304948f100e01fcbb1413380ca00e421a86e71dd244ec0088cb51b2e319424294ae8257004c004872b0e5e1bf41ca849b0c06523c403807f10ea09a40bb8d3c8187004c05b80090e5e1cac0328039086a1b54a1980c302560dac099961719b6073c0ee8cfd0371073e032803925fe06e6a138cb5226a347a099c6d505a632d46828d1f283a521c1a68167255d04ae06180090e56019421a94330daa02dc39780390dce3ba489d8cb5295e3192061c0090e56004c05b872f0dfa180c30483950186099c132829d05a6424c03284350dce1bf41ca8ee928661b5401c81db186615a42cb8d05283a42ea061c013001219f409980b7816e00242e7948f0afa435c88040b780121cac032843500261cbc347867d0c1202dc0dd81d10b9e0c04061925521ae485a061c6fd0dce1bec377923d27ee019421a94330daa00e41c9859b0b8a44ec2b48c5d232902de00986fd00121cbc1ca86ef0df6180c30486070dce173c061826704ca481c84980b7242e357c09385712479030e00480130b9e19f434782fd018627242e7801302be04ac0eb40c3a96e030c0af417780ca180c6cb8cd5250e2fda0afc6090c0e173c6af81d68267078434782fd01874bfc28b4093812615a40614013802618143038009002e5ba40328039196a35bc049804b08f21cbc3958d1f2dba365a009c1d3082a075431c86050c0e002400980172dd21cac2fb849b001e019421a86030c121b9c2d883ed1dd2099c685808b0b5205cc62e80c28027105403284350d1a19f4b8c81d50daa004c302860700121b9c00780172dd2180c30485b107da3ba41338d0b0266012c6ba97712f462552099c08b025f019421a943304d9045e68c8cf50d963492045c16102ce30aa009c72b0011003e397800980ca10d430180130712168c004800f022e33f4097815f186a04cca2694070b1e06dc6488d9f011632d46be8bf7282e53520afc6fd01060aa41c988468267003c0dd8008825f003c0dc8008801f0024009838900ca10d433e800f025e04cca038c35093a01c403f8e8b18661602099c013025e0e2437e8395280650e400780090b461a3c301867d0c0a18243038133186a33a42668071050e0a8c62482fd0c7212f46af9105003610841f8831702be05dc2ea89b1147505de6778bfb1882335c370804904564cac43f415f871230d4151828719d2147432686030ba213fc27b942709de0e9496182568267003c3768008825f003c00480130712019421a867d038204bca03400f8012004c1c486fd001e0e54a0194391232006c4eb400f8012004c0e0838900ca10d433e800f025f30d424e807f0789003e03284350bf251342f9400980260e2437e8009001e30d403882a902660e4c36e812e8267004c1c48009001e30d403284350cfa01fc24e8e8b039e04be0098389001e30d4154800900ca362468f8cd5187a152c709400f8012004c1c486030c1217e4a03812f1ac2124c0ba800f03ba2eb465a8d1f19aa024c9ed412f80ca180c0049407086a51342c780130b461b540078d89196a35f410d800b0f52155441b83f4801f003c1f58009280e19040ec400f8012501c0e784d48013004c2d1838900ca00e437e8009025e003c61a8ce9099a020c14382a3055218e41c9913b027a16242cb8109199a13bc31e87990186312c2018cb0818709b4032400f8d1e1bf409783d10012004c1c48065086a1a34301867d0c12030c6b0849302665de40af84e90dbe05dcb9e83930816519c0078cad18e25e3c26183b715a5003e03284350d1a19f427494630bea003c1db82db0526504452a41778dbe01942fc82d302ee32c46568c711952514c04784250ee643ac3fe859329a105de16986df0b46024c3b886e282eb1864b92926482671a3c37e812f07a2002400985a30712180c30481d102665cf41c982e50c8d04ce0098009025e030c0e883891322168ca2d813919c25c9409980610c4a0b4c34786fd07a2086c3d3840b069e470492186e317d504ce0098389018635842498991001204bc0e8945b02723384b92926505a617e42d18065026632b45ed80eb286104ce00983890186) (ReplayFast.packedGroup 6 0x36cc6d593b31bc10b061de82c11c590fde37f83e989f212b21e5d181081643d20ccc367033249021e3d10d045e44f4ae643c586225ee21dec937097a4c1a1d2c0bf23890dfe14f837e873328dc1ee83d914b10e5e35591770f9e0b721c9c8951052225c40d885d0a6e1aa421f92b511165bfca8e92d10a9a0a54244950a871f12f421a94d9098a128c28d8c070a21079638981e4871714fc25c912a8713164c1c442f385e64f04152960c871321143af883127fe17c42f782d52321094e1b0825286ff4cb48d8437986ba0f641bc950e869b0f64a87835d0fc50d2e1628bc880ef388c03b4349a79a144c36196e88677332cb85802e8657586c103425384a60e4a194c7030cb61abcb2a421d832a285c1f183fd22060874af24325a7860e5218bd611157d073e3898d03039d0c1635c96cc84eb09d419d83c685ff101c20783ca8013002428442f580120bd204cc00901310bf6004940885cb002489842d980124eda157c00926e50a9e004939284db0024578426580120c9212bc00906fd08c60048dcc845700248b0421b8012239a100c00912b90796004947283c30024b6041dd8012214a0e7c00917bd049600481248373002419441b3801253aa0d2c009071d062600493ca82ef00249b841218012048208cc009023105d6004911c82bf00242bb413380121a5a097c0090e0104aea178b16824f109422f41179096542207bd3bf0349035e3a88e890d82272a061c9cb07e62c7205bc33f07e21082049c6c10695022e39395cc80cb1c341954043a31e20f4439401b82d225e2009c47d278d004635583bc801f07943ad400d820a126c6c2400980ca10d433e800d00e601b400880131d1600440068051001e1cbc395811700a617dc004804f00e606c499285551916133c68f4013801e035c0064011801e003400486fd0c06071c39781cd072a481c00d400f801a014c027800900ca13bc008800f038636246b78c650b3e30f2007c01100ca10d4006868d0cfa13b40074011801a01c402180110b81003e6088053009e351c33a400d8012107c045800f0012004c081849b0cfa019421a800d03863a2a006c08b0e56003c00680110026002434786fd0c0618241ca940f2292099c061408b801a19f400780090026040c03284350dfa00441c48c35093a0aa47458393038650e410f89d0801f002420f80110012071c00686090dfa0e5430181cb28b6099c882800f0e56330c0498584801f00440048013001a1bf41c48c35099a0aa41c981b5038e50e400789d08027002420f801301160024395821f283a27aa009c00d220a0024045841f0012072c0e3868f0dfa180c33e860906021cbc1ca82670026024e004821f1355022e00680090022010c882841f00ca10d4a26867d00121a3c2068d511b1234f46be8d1f1a0a16fc61e81c3035e2fdc1808c8b05b2130c1db8a548087003437e80110012071c1ca81cb03660e24a01943928b606d4326868d0df6180c2e785cb0ba20c5c5428897111e217486191990c0618145758b0711162b8a009c6fd072a516c0d98065086a33e46178cc917d25e545318d0e80231074004400f8dde1a343478609241632440938d1523ee07ac100400d882e002603280390dfa180c30480090026022c007872b001a01cc027804300a2014c03780110ad2045c2fb80b707262eb4bcd82d3012624dc25e887f03122fba049c08b001e1bf400980b707265e6c16986030c122eb4004872b001a014408b80530bee010c027804d0126301205bc0130116003c00696630dfa5eac1cb801ba8722432006c0090e56003c045801300ca00e421a86fd0c06182400d8179016e03dc1c98bad054a5e6c63482d32866077467e8cb51b2e347c60c800d1b3e059c14d919681ef004c33e80b70012006c0bc808b00ca10d434786fd287e03dc24d8105126e3a2c0db83d12e8a216c25f840b19fe08c406d86651a7903de04580b700360024a1f872b001e019421a9433007244ec0088cb518ca3f94a5740b78012006c0bc872b001e022c009859100ca00e421a86ef0df61a3c37e86050dce06ec1e881d1016e0e4c5ec82a52f363384634972501ee50cc0d98433218a173c9e18175247a00442b485d108160d3c18b8ca5157a490c0cd88a70ebe17c48ca8117822e0a6c1478cdc822f34941468cf2816f006c004913b0116003cbe08597287e1cac8fa85692b02008c00981d10b8a516c34786fd03760f440bc80b70936041449b84bd022e102c67f823101b6199208bc0651a8a2fa463e84850e3102de045800f2f82165ca1f80090e5647d42b48011002604bc2e2401b801e022cbd586fd072e004c05b811703b61a3c004893710b6441469e801b1355045e007808b2f56002400980b7126e136ca1c86fd072e075c00d89d0816f003c04597ab002650e4004872b00ca10d4347867d0c0a1824a1980b7289a076c75381e118660b4c7cb8cd509ba33ac0088c36816f019421a868d0cfa045c274800f01165eac00980090d0a1a3c2e6885b016e1afc953868d242e4c6c8b841178012022c00986ef0df61bf430486070dce173c0af8d5f247a145c2f084eb25fd035e0268516816f02e40df81268117004c37e80b70116003c06b83950726019421a86030c1227e4ba2813904c601c464840d7811602dc301860901ae27e413340d780121cac00980c30117)) (q (ReplayFast.packedGroup 6 0xdec14d816302621e1c3d887530ed618bc18a827286db15dc1ae85fb0a060db43b6450387ce15da21cc3d92f010f9e1ec918c86db2cc438480950bf6129435288710c5a1a942fd84a510e21ad42bb915d06ba025432683d92f0216dc89c8897112a06140c3885d0fbe4ad430a837b06ee25b45d0843702c604c4322878704d608b43a94267853652b2122c0950aee182c2fd8267120a14dc122895f12b629a45b586a7048e0d741eb82b707ce1604908970f05c20a64281836d015e04b43b9837b182e1f0c3f087dd030a217487e876d0c2a4e2421c87570ed60c2c2b445818f9a225c86a4503856e0f5c1ae82470d4e1d9c3b985030a520b843e587df295a0dda2b4c63304e514a61b680ae8a070adc1eb835d048e1a9c60b913f030e02ba1f3c53709161214289436d87ae023c2548568848b182c13389050aee24a43058267120a10fc35284a5012a15dc47d88ff23b20912133c5770c1616ac1b683e30b9e0f9c12383dd04cd0f9e536970115050db62bb860b14d2091c1ee83e30b56173c133cfcd04ce4b149b495770306140a122c74107ce225c44a885d103620a495a84cb2a3a15f4122808f091203ac8ea4095966214a42bb84a50b0214dc61289a11116025491280eb10b2217c28f848722ba20b4acc96ff0afa0db22c2c5a10bb620ca1b6c43f0d3624a48f4944106da1dcc2ac82d08b0315dc3a38a6d094a2824b9a928316e22aac1ec8ba30572459a294cb3b1662222c612885922ba566429b89a1244a129404a85e7090e03ac2c094410ef2205c29445818aee222c40597908afb14dc21f96ff02ca15322bbcae515de5c0458245698a6e0adc1ae83c10fe621142db419d859e06741e745478baa2792298cb532d062d2a295c6c32d5d145e59992271731144e910854c8a134a8c0eb4503941228046058a208233046409281d689fb338c41a43038bc60c0a279c43303590c0e8b692c92c9609dc996850301760c0a277c11902790ca6388832889db0e7446e44eb87b60adc1cb44e982e612b2136c17304d913963609702881b0464af3401d803a10321fbc01d07ed02ae00e80aa871700741c5434b803a0d2a19dc01d0675073e00e81ce81ef007407b400d803a00320bdc01d02f5132600e84c8885f00742174433803a10ca26cc01d09b1137600e965e88eb007423a400b803a002a26ac01d2439134600e929a899f007473944cd803a47ea25fc01d1b4512e600e9096895f0074a2e44ad803a31a224fc01d093d128e00e90bc892700747a8445b803a3c2222ac01d1db1103e00e8ec486c700741b14389803a357a1a2c01d1ab9098e00e8d568453007485f4205803a345a0d6c01d1a2905d600e8d028237007467f40b1803a3362044c01d199d01ce00e8cca80df0074653406d803a21ba017c01d005d014e00e808880a300744ba404fa28a40d2026d14520710086010908d0bda4222010c5e92109007e7b9840f1ed9007600e8941003e24c4131804d009e2504498801f0042046c28e89852332229c3af90ef12c5013e0268941275624c2026c931003e046c00e894112f625cc38596d112c1007e00f89e5009a013c028401f809a013c00f8051843e065c2f08204803f25045cf801d00a2007c4614051803a1784461401f809a013c10f96a6803b00745358931003a2504026804f003e087c102957903060fc449585d5107d007e029804f003a161c2c88941004214740368051009a01cc00f8531095645b428d86b511a61c2c114401f8baa232200ec02109fa13cc1a280b1003a58bc00f85e3035a05d4028916d030617444a0851d00a6013c3898b971142229c8b2875d0ebe0e242c585330b6601bc4b143898ba216442f7965113250d162f183448163178c2e8894100a20d14950845501610d162e8894100a222f48b6834511a5098e2eb85d512e5046e361805300a24a92038c89d10f101be3ae9183218223ba010c927004201bc2f080211312249c251806f132e1744029804d12de116cb288ee711322604387838880df01bc036807100e62362010c9270946174402884930042046c22a869d0e72223c8618b968237249c251849300421744256402180de008403880730e6a173493d84af119a54340cb9275097216a437486ff0de2101420487332d1a046ca4b826307961ab427244938ba2124c43696fb07e222e425cc21f032e5962249c5d1092612b610f886d0d3a013402796fb07e2080c0c191871255128e029804d134a23542f08ee7130e25f4b0489688927173c4664137826e0f2222dc05300a2267c36192a488ab45b42f24425896a170c0da9690882f483c39f41f58e564b220f6d2ff03da07d40eb440f8bd61342206c70506c604ba203d01f203617a47b54277ac2245b4239830f04ee3abc0a49208880711cc33943f7896a065c2f0886e87bf0f7c1af949687d324049bb40a5817202921f3c6a914fd0f2e30e91b705f9080608a820102a10ef64a48130870b0e349e042ffa6de4bca00dc55700350b0e3d094c085830e1409742a782b64bda100c5750ad606920ccc49d25ad06060b0845a81570f9c055918108164efa055d18107ce35a405f86b103320b0c39b930501560a9c1e58195033a0804017844b09d213b41fb81bb036a0bfc0c086e907d1060622586b109d212f416986211aba21f427e81571b8a45640c082c11bd2) (q (ReplayFast.packedGroup 6 0xa347b4429fa7860224698812101520a7c60782bd22b2075a15ed3c324950a7e64f93c3185a34dc2f686f6845302a4a76416b8c0217fc0a881092c5904860448c9f083634346988bd102e6125c0b58d43055a50b41148c0f01fa2f9c14f812102a10a7e2ff85550ae634b476b878529a105ae0b980ef00be18042ff829b091205ac66382a500a63b0407e8c0f17ce0114019935d011a056c3a9810902a105ae14d803702b63f149e18c7b185a104c1264089883634342fe85fb053e34dc24b849f011205ac6a184e3054a337c66382bb251a4f0c0f481e7185a349c607837306264cda15dc0370bfa05640ad813f10290a7e080816f08363434698805f0c0217f4243829f23a6014c66f8287055a0a940248d43198e099c01b8865104a1ffc03587b1127a03941378be7181e0c1c04b81e701b50a7e243816f0bfe17f424c848d1a8634b41338865101a117caa185552f7a34fa00dcd371a6217b407781fd003634fa139c4830481093630085fb06e60932133c5fd0bf60a6c2458656848b117469642418bfe17ec2a58444834703bc18c416b853e02220adc5731a5a012c02f815908fe53c20acc5ff0bfa15542b98d2d08fe117a033c28b051e33dc24f8d4280bf017c64f815b18ae058461681671a1a05a469b815717a2080202fc05f03c6315c0ac81af1859017e02f80670bfe31ec20e8d0d02d6058c0ae8d37185a315c95193c303ce15542b98c0f05fe34b2057c6010bf60dac1c680ae830f023c098c1c317cd04b604880b3835e31ea057c24d198d029e1919532807f00fc05340ad8bc611ccb25957504ed02560d180f68077061c01d80b3048209cc1f18a53015a0f7401d80b3048209cc86a88970f9a217459d87d3087a1d1c14c864d22ae091c04a84bd04ce3f3412281b5038e072c7948e831b7604c4096808f01d202bc3b988110ece19644838908848b435444a87d3087a0f74123824484cf182c96295770262099c511427387062e22133c39b04b109163ef8f5301da09147df8167127e47ba122c39d0e5e157c1be4241815a294c05983dd21aa225c3e69211056a2a8a0c3c03b012a02ac59040b3807602cc5904131a3f22d92059d54913d902b601d8adf015a55244ec40ad93b200ec56f8095151e2c3c0558a3f0682065454786bb07fa55dc1f193bf0de613449a3852b2ee500ee56880ad1676182c1ae803b15122f3c4d186a707ae0adc3a087470fa6599444b8895087a0a6c3e687df2e1e52b41bd403b815a0ed459d8095097a47645299113231a43f49c482b7048e1a6c1cf803b2e1e14a43bb87f907f102b604a80ad161e4a5c1f68a8f2e461aec59d8095017e1ac42d5885d0166184cafa934681672c14b2888990ebe182c326864f161a1c4436192c90c862bdc47993cf2e4243ba056cb3b0d46025405680bf06ba0f643a08895111e20a487e8131030602cc94b83ed043e2b040eb955d179604a489d83f125be58ec5db40b396761a8c1ae83d90e82223c87e8131030622543ef8829112e212404a80ad017e14dc1f6821f03ae04a40594131ab5e1e7a059c6b10aa20dec21a860f047a57f417d851d06a902b605f82d3097a17ec4ec88d711b6289434d83d90e824a5c1f68895111e273c3ef90fd0d764784b0e84a70952060c0c285af143a02b41bc976f025208f412091c505f61d4c3b7841901663772056c3d90d361d0444a8829112e212442e8537015a0d34b5d86150a96194c13391a501de105a056c69b047a0dcc17d8551067e566a04ac095048a02b45b89735141102562bb8b310a6e10fc04a82450262457c2a685910c9a061cacc8183248243d420495ca82632cc48af8b310aee14dc0568187110210fc2a8854d04e6206440d880b112e04c495a4273887e1a9425284c50bce2e0a0c3c43f10862104422885d1052226495a855102630dd4bc04111894e12a43a940ad812a15dc088860d015a223c9bb40ad812a044430785770482183401b824505a6457459884a5026225b413983d9087216d48f98897030a061c29d80ac84e704c44b68577012a09140888b3121fa183c120860d006e0d7416985fb04e60aec3b6853b0a7a16b4252835d07b210e41e08897057a02b640d8757098a132c3b980eb01590aee4b684a522ba1b6421c85b7112e06140c3881b098a132c24480eb05765102139c13112da15dc04a824502222cc4252915d0c1e0904306803706ba0b4c2fd85390eda10e42b085b7112e109c0c2818710361d5c26284cb0ee603aca2041318aee02540888b3122ba183c1ae85fb0a6e22043b681310ab209ca098c577012a044459885370c1e04c4139c2730a990aee3b987fd0eae109c3188460826315dc04a81110c1a183c598915d1102129409884c51036225c21c4131812a122c2bb81310afa09ce4148895087104c62f38584822315dc1ae8245026219ac15c811115520f643a08a01112a1f7c27683768223140c8ae813105760af433b866b0aee0d7412282d304e625b44b583d90872225c44a885d0fbe18541bd8377086e058c18a8111021a16da18ac759289109ce2fd8537087e477c60592b5183a5bac3b6851310be156440e882d098a15f407584fd07e904c62bb836d0a6e2c8c098888f087104c61b6853716461a94252896b12da14f429d857706ba02542fd90fd10e20f643b08741078222540c387df2ede) (ReplayFast.packedGroup 6 0x4a8c6168bd10f1a03146a180991a1a1354a9d80e3a912331a04cc5430131031641c809b001e4b742aa92a3185a00d400d8cf7000234c4078805f053212240ad85a11a6d003e00d8cf700be327c00787ab1805003e04d80011a6217fc409800f251a15542b994d11a59003e409809b254630b464f8035000234c400d8cf700be17fc2fe8d37090e0314696800f08be34342aa93a6818b025c04d92a31a76536426f81d6812f026c9518c2d006a006c67b80011a6203c402f81e3248e51f48ac8c9f1a1a34dc2aa85ed052e121c04b883b10721ef43ff827f0c7a09341338d2d0092331c6a18cdf045e538204dc01b19ee000469880f100be026c06281e303de07c40f98c9f181e349c1c38311239222c2062c09b1a6e006c67b80011a6203c402f8c7b018a34fc0f581fd03fe327c6078d270bda47245f640c598f60004698809b1a6e121c2f380e31a5a03140f38c0f2d860942062cc7b01c634b40008d31013634dc2f385d1090e006c67b80f100be327c08b81fb181e06040488c2d018a4f0c3bf855505a1045e2148d2709a258f492140e3800234c404d8d370bce121c02f85ff2a86155c063c80d1066168204dc01b19ee000469880f117a205cc04d8c9f01c631ec0638c2d022a4f0c89d93d129fa15c42b5820105fa34b469f8d0d198e012c23d85eb27b5038e0008d31003633dc2ff811d2ea23f140f793d11a4e15546078d2d062253443c288b0818f00d404d8c9f092e05cc00d8cf7000234c4078805f018e000c048808f181e2f9c7478287232a11ec4ac8d2c818f043404d8c9f006a125c0b980011a62017c30085ff018e303c0fe8d3f03461e943a9804b009234b466f8959019e3aba063c0011a62006c67b805f03020f1469f81ff1a4d026e0008d31003633dc30085ff0bfa078c0f481e718f6349c60784b1062201140488d2d11624f443be8109022a1d5401a8c2c8003006c67b8495000234dc04d8c9f1c7a078c1438c7b022e07a40f38d27181e0c440718091018e1dfc3fe87b90f86099466f82a1053a0a8c6868cc71a8609340ac93c31859045e0f18495230a4a8c01588d1089e134c0ef409b800234dc0b98bd10242026c00d8cf701da000469b85fd0aea34ec269872f0e5656243918d43028a192449a815a8137000469b81730ae654e2000c495003633dc02f809b193e054c0b68001254630b40ee81711a1a045c00795291a59003e14b80ed009611f4007863d21e215543c6859302aa0424aab4117803633dc24a809b02a605b400081dd02e2343414b8c9f01da017c1148c0f022e34b4025800f0aae13fc69f4117822e08a65f3801b19ee125404d815302da00040ee81711a1a0a5c64f92a301da017c022822902aa15540078d2d09ee34fc2f489e4801f17fc2fe847d001d07769518053222e03fc0eb416d806a00cc6168be702da03fc02940018002350c245801b19ee0a6404d8c9f01da0a3469684f71a7e17a402f84fb181e01149ce40018136327c00d8cf717a207740008cdf046a34b4137828d052e0a446868cc7045e186c4a2825684df2f442fe8035006e24d41378c2d198e18fc01683cb2a750a3602580ed00be17fc2fe863d0eb61eac406845f0aaa4f0cb108c2c84df00dc0198cc71b3a2f9a11ac42909f24d6c11a4001851600020eec01b19ee026c64f80ed00be2f44034847d1a5a10a427b84f926b634fc2f4823519be07741324235a9c208d4278813284cb18042fe826e82a7006c67b809b193e03b402f86010bfa01fc041828702a609946a1819919be000423e8d2d09ee34fc2f482190f4a1ec4137c26f06160c3469381fb181d099614380ed00be122c0008cdf05423434133881129390006076805f0c0217f40008c0f03fa07ec69f8d270bd20c2c13781ddab8e0862000c0490c0217f4186826f0f621f0c3ad877f0002031a0a9c287010601fc04d8c9f092a006c67b86010bfe445c0a68153254631ec0118109023e155461681dd006a34342578c831a86337c245804904ca322460780910ea5026e24a801b19ee017c30085ff02de38f40f18103050e31ec04d92dd250a4a8c2aa80230212047c616803503ba34342578c831a86337c245804904ca303c07180911109099630084fb17ae34b20eecc2d00460a1c2fe85fb03ba350c1548199198e337c1b99337060e0c3406d8c0e83bb30b40118555092a2f442ff85fd0916099c4328867101a1edc22f824d1a5a34ec66381dd09a6187a04dc1e318f60a1c0b7801b19ee18042fe81e903ce349c60780e3062251ac3bf87c3102209bc66f82a1013634341338d42824306cc0a8411789f6303a00dc01b1a76134c9be40f7820a05cc274834523a60a1c1528d4319be0aec663409780be1682044c555020a017c0b684dd068a014c8e98d0d1a860a1c1528cdf198e0aec69b848b022e099a00dc0890242006c2aa8c9f1a6234dc2f6848701de34dc64f805f12f1006e0448c9f1a62048469b85ed01de017c30085ff278630b401a801b181e011404b8109023a31ec048962c812f006c6078045278630b401a8089193e34c40908d370bda121c077841b1a1a017c8e8805f17a251ec3b38d4305260a34663826519bd006e14f8be7278630b40448c9f1a62048469b85ed090e03bc20d8d0d012e2fc469382bd02aa006c696842901ee036492142bd806a00a49dc8cdf0092))))) (q (q (q (ReplayFast.packedGroup 6 0x5f40068443097a16a469d81b50445003600a8d31093600e464f817d0206014c143800d185a121423c80971a8634b43e0817b175e1edc033cd0d049a331a01cc0390e5e343201ccd3b0bfe17ec007809b17ce00e425e844308f234b400a8d31001a30b40008c570216027201cc0e7002a34c40008c57001a30b4085803900ce11e4696809d89f6303c21d80b481370054698849b26a1019e0008c57008e017ca1b893719ed005600780390002315c023805f0bfe17f42fd84810886130c69d8be7002a34340e58c9f01de1cac6a1829b2b0500562ff85fb001e120422184c317ce34ec00a81cb193d005600a87311a850056077817f0bfe17ec00784810886130c5f380390002315c023805f0bfa1934ac18287051e0a6414a8cdf19ee331c07e90c5078d003600780390bfe17ec3958d43090a110c00a8c9f00ce3434044800118ae011c02f85fd0bf6003467b829901da4fe2033c015193e17fc2fd800f0e56350c2428443097a00e404d8cf700ce24dc698409b852e000462b80ed295d02660dd8c7a811334c4033c4c300c32f9c0e88d3a804f18042fe817925ae09c466f400f801e327c40087930002315c0138c2d00c202241538c7a80c3003c64f87f70f4e00041e98c56804f003c64f80671a6e1fdc3d39621001e327c3fd879110121ef40008c5700c203b407380ef19ee2f9c698800d05d634341b58d3b049a136c0138cc680cf003c64f87fb0f22000462b8067185a042c2a595568113039c0db8be680cf00e4400800f193e019c63d806b837634ea033c7930002315c02386010bfe028408989c70aba1d4c69f8d2d0122006e2858c0e801f200401c801b00ce34dc2a5800f1859019e40487c7012e20143b987fb100200e40008c57008e017c30085ff011234c404c80dd020203d407d806b19ee303c5f38067052e0a44a49808d19be343466382d30ea60e140858c2c81330224698817d10121f1c04b8801101a00e42ff85fd048a1fec404800118ae011c02f85fd09224314143806b01e233dc8e982a519be04fc663408982fa20243e38097100220343ff85fd0bf6040c24d8053264a0a1c2aa8657085a350c69692d70111025e2fe84830902121423c8d371a62350c696817d02060664044cbaf008b337c1448cc680371fec3c8800118ae006c9988c2c8037200401c800f8002315c02386010bfe070c0d78be718f6023c089875280030004616800f002b071c69d4001801e078c63d816f000234a401c86010bfe043400d81e7181e011404887530eaa20043be82731a6e00543e2955b1a6100560008d290bfe00e400781e318f6043400d81e7181e011430080910ea620041398d37002a200c2fe85550ae610b4696401b801e078c63d810d000234a402f85fd25ba155400d880f085a34b42b98d370a964d34139401b801e078c63d810d000234a401c86010bfe1fdc1398d370ae634b40258d3b0eaa023c0e58be6801f000469480390c0217fc64f800f011230b400d8d3f03fa07cc6078c7b008a0384048810d0ea61e0200dc0970036327c5e885e91a6e05cc0904097811230b400d800f193e000469485ff0bfa17ec2aa814b012e34fc2f585e91a6234dc9e88d2d009611e4093880f101a1fdc22184bd126e1cac67b8d430532322204bc089185a003c0008d2900be17ec2b881f30afe34dc63d8d2d0a9604341de4089801e327c0008d2917a217f408a93c30aaa022469f857103fa07fc0f985070af215fc69b8c0f1a4e31ec696848301c2024409387fd0efe51ac5f6949f060e33dc66f913b034a0dfa044d3c30aaa045400d8c9f000234a401c805f17a217f42f585e91a6234dc69d849b27a253f42b58d2d034a44ec39581d1009611e40938d0d05fa2f9c40680f712ae039c3ad401b813231ec00d8c2d278602242aa80971a59006e007809918f607bc60780011a52006c69b8483193e017c12087f70f4e303204cc0011a52006c69b8483193e0264616854b04824d2404e4099800234a400d8d370906017c2fe93c30aaa022469680c7024d02269e18c9f013203b40778cf71a62123c0444099a78615ec2c18c9f00be2f4430085fb22760dac38282fd0312331c1c08d0d05261eb410c401b801e327c0008d290072017c0b9801b17fa31ec04c8d3f03fa303c02280e1012205aa04cc1730036327c0008d29013234b424885a88133017c2ff85fd08f21f1469894550345006e0008d290bfe17f42fd85550ae634b423c8127101e1fdc221809718f6006c69d4097800234a423c85fd024e1ff40078c9f00be07bca8a8c0e803712f40c18222801f327c4f292a3185a000469485fd001e34dc24185e90a96090469f88010ff620343c8809d2aae31ec08491590f1615540938d2c801f2f440d9918480030004698809b001e006c64f85ed0bd634dc4ca8d3e8037025c63d809b254630b400d8cf717a24b74942802b0052008c08f80c51a86026408b8d0d09aa1eeca9d878d01c5031604d92dd0aaa05bc00792a3185a00d400d8cf7000234c407885ff0bfa17ec14c84890d96056c32a8d3710ca179c4068d3f08be1b94696400f81364a8c0008d31003633dc2fe85fb001e4b74942811f018a212c3dd81171a860a6424486cb0ca9045e0118029005630b45e880991a1a135414b824d2a76331a062c09b001e4a1408f8023005200ac96e809718f6) (ReplayFast.packedGroup 6 0x50b461c41398bc60cea098c5dd2bb103b60b982ae816b03b405a412d8e2200b204cc70b0131049e15a87cd0cf20b7a092d0c30cda1db2069d67d273209ec23840a58326034c052412183a23a5a08fc02900460494036411785da45c2078c05301c603c208ac7130715042e1d183ee82132f6420741038e0a0b02080c1610fd650d2026c04d1ee503fe09c81d68037112c00d40fd952a2c4a07dca4d007629f207bc7cd10ba17ec15b83d7219a4b1c908839f0d921304b4340f186c2093a076ca7b1e560c4c70e40eb8d0e59ba074c14b0d8e12fc19c85730b060b2c0d6400980120c92072cb1716321754590406f96a62d7c0378b1b01ca2d2c0d090d7168226745ae40e580de2c6c4f383fd00de2c6c0ca85d521e6577c1668a4d159643541ee888f012e430c5a0919916b6592cb08406f81ca01bc59540e5966e279c8768b4b0baa5824b68918316821c2c4508b5b09ca592c54e406f93ce487c44790c322ba03945a58531275617542998b412332178c0378b5a81cb065c90f888f1132430c3af90d7166e2d042eb90ef09ca1474ad98a9c81c70ea41d3805281c30ebc09d8be081bf1c2c5d840c987e20b32063c89511464322062c8271052430c44a90c8816b29ec79940b38666511419a40af84fa44f416440a18e22443204ec0b12ec900860108f8d2eaa3e4204dc11b084102663278b8c812f1c3429c90e5111e1cfc33386690fdd023e2fd835d0a6a1db41f3408d843e0872044d29f21b500b6016852a80131be4004406f83ea4e7a035d2c922da0a8c23981f50d86146c198827d0e2a227c03e947680d30bec06440678bc60832031c07311d10186391821a80bf2c641ed8a4a808f292c1ee8ac8808b10cc928403993b60f6c4d4403593a20f644ed4033866e2762015c11f27ad009e10f89e4803701bcaeb401586124c72009c49d0a5e014a007c11d03de4912006d1c110cd0006009800d181e009c696800118ae003c61685ff0bfa13fc69f856308c6200c3ce886a801b00345f3800118ae003c616810b002a011c00d4027801a2f9c0008c57001e30b408580150026011c27d8c0f0037037c0468088801b004c00693eb1a51003e0068d290026125430085fb001e05e4019803517ce135c07f801b11a2115c0298cc70056526cac082d3249e092c98a8026806b0034694800f02f2004c24a800118ae017c2fd8035008a33dc0828345095a474c15280391a86337c66387c10f8e11fc3db879b1a5a51d4a9c836b0aaa04f40848142808b00d40068d29002601146a1847f1a5a4c7c69d40458066003c0bc800d1a52004c24a86010bf601143c1806100a6009c15487c1198e1edc16b4045806a018c019800d1a52003c00984950002315c3e380270206327c02287a507a501860308012808b004c0068d29092a00cc00787c7004e03e4607808d0f7a00540008c57008e18042ff91c70ea655540848307061a560466f80af264500d6019800f002a00346948013092a000462b804700be00d48e387b1007233dc07487650ffe01146a1802700c303e4a628c0e808b00cc2fe85fb0cad00e60078179001a34a400984950bfa041425691d3054a011201ac033001e00540008c57008e017c2fe85fb10ca1d6c07380e9193e33dc24f86571a8500ce0068d29001e05e40098287095a33dc14b8299052234346a18cc70c3a24e2007c013001a34a40008c571a6e00cc69d931f1a5a11f400781c71006327c3ce80a1013100ce009800118ae156c2ae8d3f09ee34b200dc0ff092a05e462880528027004c00ac0350066018461640139a62006c64f80ef002634dc0068d290002315c02f85ff002a34fc2f58039185a084c3d287a70f5620343db882326f6019c696403980d600e200ac08f007207dc69d81bb0b7630b42f280131a6e34c40008c570aaa15b400a8d2c80cf10a4a6c84bd0f5e57440348d43266a1cc4033408f807234c40008c57181e01ac616810b012e02345f381bf1a7500e663d801b193e000462b82d51a61006e0068d29002634dc24b8d310002315c023805f0c0217fc0be801b18f6044c01c8be7006603ac04787550ea61dbc04d8c0f01ea014c143876308f6534cb618d2c8137000462b8113012d00e60e58d3a8037003469480131a6e125c00d85552649006e0008c57001a34a40d78c2d1a6206d400a8d2d279e536435681b1267100562ff85fd0acd004e0098c9f1a62006c616800118ae005408980b2802b34c40098c9f003630b401c8c0f002a026c0d7818718f500560008c570ab6005469f409b8002315c02386010bfe23143ca809b0ea900e66988013193e006c6168039012e026e0198130812f03940008c57008e022201cc01b025a30b200dc00118ae011c01a810b007234fc00d8015181e0394044808d01222f9c0d88c7a811318042ff922c803700e469f800118ae042c01a8487008e18042ff85fd10d60bc43ca8d2d0eaa34ec0e58be7011a006a01cc00118ae042c243855b0bce46aa00ac00118ae15742858d2c802734c42f680ef090e0034694800118ae017c10987a5101a003c69694d9097a1eba007c5ff0bfa157422f400d8bfe17ec007800d1a6e120c1398443185a0224007800d1a6e09cc6168d3b038e327c0008c57037631ec08985fd002634b427d84f7181e34fc2ad9300801b003c2ff85fb002a34c424d8039193e)) (q (ReplayFast.packedGroup 6 0xc1c06c800520020c9c1978ff1037200c47b288bb00663fec1ec83db0faa1f5c01a88ae806301248038031125d00d66e782f91f59001645d8049076e3fec46380331eca00c40028e8d03a64032018c04b0092400c67880550bda402c2b9826c800b001402b805900ba51bc01887ae806701240e6900c804b012401180252002000c0cc402580aa07ec00184008047015401283310045009645b80d9265a009400188b701b2033c01980d500aa079c025819921063e4427d9089006a442c8ba88ad1ef22ee4846403588de11cc1b185188067015402582a1251622cc0cc84692105009645b80cf01b2015401282a125160c3c4594025916e036402a81e70006003c02c804b004a06648418f3f1aaa41447eb8f910a1a1414019906502b60dbc6f7842105ca238c1ed89108067074c8474025916e036402a81e70006003c0cc80571e7e3ab45b796f71f21008e0fd803301b6009401184b7050a01ac0aa403380fe01f413e80290069000e1f18002800f015c02c82c32259000e007804900964da400184fb0a02400c8378033000e0f343798c5a800f012c024900300aa07eca2392a3265a37dc75980071fb100ce198959c8007003c02a918b0006087c07a92850046036a001c00f23164da439b83b500aa000c02c804900e60f341e786eb0de60d9c34582cf067600bc9e182f5055e00b404182811d1a3cbc7fa8ffb06e200ca039d18b00aa07eca238508801f021402a899b001e0fec45f400f801e0154042899b00e614340bf809f023a07bc9df833b22b101ce02a8085023a266c053807302fe4efa053c055001e144436388be801f01540f7808503c6266c39b80570092012c27d850109ea40c48018f9d06460cb49518331001e448c7599057020e07247ec4085810a435c02a800f096a021444690d700aa06ecb18869103de063c00280490096108405390031d1a3d947fa84fb0ae605f480388cf201502160c787350b560154001805900924f0c0a281ef01b2133497186e90de20bd40cc8ead1e7e40049968b6f01090666481892307e624fa0c7c05503f6051402a81fb096a1cd4024804b0a7e435c446809f11c24a8c45f975103c60cc48058f651fea400c27d858308da401c00e85ed122e07040be418d8306185a0c4c24709d5061eb7189e083030524103417f87c6266a0bece8d06e23fea07cc36501f105ee16982db24b63d3a0bcc3db12cd05de32f865d044a089c0294171817e0e820b7c9eb07c61a7435c853713ca151cb6780df256e0fc40c1806913d105b63308449088105ae0eb84db03b5056e16d818e82b314b4ae940978bb2025a062c0c50a9d05363a2921e824f0eec45083d9234e468c869400d856a1aec1a086a121aa558444b955f072e1f343e888490dae1c2c12182df06362454368812729fe0034848413185720fcc36091a8823f10fcba084c7047a57ea086c75d0e79042e9739029166903e637f8367121e00ba06bc64f15b2454c90f40d187fe4b52060c0190e6502ee08d81f901d102d6b39967501a502be9e18395001205ccae54069859a56741e783cd0d160b3c1b3856e806b07ec0a64033821a433cadd40198756104439a85ab0e361c94397872d0812107420d83b3076201a405781e1096a04c400585bb0b720b6406081c500660ed49df81a90356462c87a83cf04fa00bc92d868b13ca075c00c94471b42145428794a709424bbc01a80b5031a1e8c3d087670f4e08447a64035938a273c4ce89cc80670ecc060873507660784098800b0b7612d42e885cd03ae00cc01483b1006a4c4c9d484230642041c2859585077202ce06489d113be277449489e6806b00d4a2392ff057e02ca01ac333137a00d4085403386d24f5c11c82590166511c4de810b017626ac97086990066452c06b40c18e6a13ba05dc9ab12160972057c5e100d3106c20e84090e361c940348197034e1cd4103820902ee0bd40f2912b273652d49a192ff065501a61d9841d08121cd438d87250e5e078497e800b00d21bfc2de83cd081a075c4f28035070e4d44247827513c101a620e872f0e361cd41d9872503c20ec420d84090e5a0b6405780bb01024bf400584b90b9a589406d8069018227941c3825d0041030639a84b5091e047ca6392e080d3496c06089e501f24e5c31389ab00d102ee25c8153061e5a449398389047255fa057c73505b21c6c39283b10836102402880bb01a202ba07cc9ab070d02be39a8333046e02bc25a811f06d102ee028873505b21074397871b07661c940f092fd00160ec420d872d017608cc92d932d29b6529c07c8c6d096a4d442698ecd0e3903e6a2380f91d9a403c28840bb80a21cd420e872f0e360ecc39281e10836102439692fd001612e42e681530b3a189c0ac80bb05f626aa05dc0bb135505660348807070e2792034c2fb00d227ac921944f080d054e39a85452059052e98c820a828b456463a96908193292c027c9a90192291c027964f1491013e4d48a5114a617540648a470c2e060c522925f009e1c2cb258a4e8193294c38680c9028a2922064c9a90192294a0a2d6d1148903262eb870d032e17848768a451486302406386a9041e20bc955917f07e25c22027ca270d7659444ce96e1111e291c38590c3149e13943a7961101922902026c0d91dcd007e00f804d0bd2013a0a1c03b161104fe963806e827b) (ReplayFast.packedGroup 6 0x2b8200fc3b507e20f3437f83cf0d2a4efc1678367005e00e40a080610682001c029847719f6037400f92e70a4603bc2f68fed208212cc15880491f920482077c077188e3d347a78f5d03fa00dc76395e702264e949b640dd9f6a3fac16d83131baa390c07792fe800f3dac80d8f311f6640840038169006e0a542459293232a406406e8cfb00a503be223846501f1039601795cf05010386aa4803881bf1b0c388925281b70c3c9e2409fa592100c326809e81af1c2c9c040c78956139c8b940c5887e1312025c5d30d3a1ce491f806d0096085a061cb1106ba2b0a015c57903fa03ac199802b05b102ce235925c8157087c01c401582ca0052053c1950071028eb9a8038813b1ce444a88290aa5026e1ff809a80ab1a4c02a4099832e173a04bc207007102161f8803907fa0214044c6b90192004458c899d0a4a2c5401a80e4810b00e41ff8aa307e200e41fe83eb16421a74b8e873b2cd2225c1ad87cd292e4854064407b8682032201cc03913d901b6b28925725bd00e64f2806d0e0a00e404283b500621ae4b28899d112e218c03d89e106b61bccb2290d70bba27a40c180ab0e1609240bc84590856032431b9383251d02164ed803900da1c144f2835f006201ee4ce81e513c100e64f189e500f600e40368547021a1cf4450888f21c645741f8885503064ac44ed407b807201b44f289e30a8e025c086955113be278445087f52da2469c8cc83eb07e21d0c4f480a7259100e603d89df13c60ed44f2854724fa460c4ee88a100724a5c21590e280f7276c0369299137a01b494c83df265a544c951835f13c6151c4f283ab07aa1b0401886172266060c42492b12ad64da41e883f108160b3c87196cf039e22842f2875d24de01ec8068f1b20864174145815d0226532a03dc06d00620eac1ea85cf135a281448a864d021101b604e89e30112276c4e8835d13ca01b403d873d111e59144f0870d0bae049429a89de80f701b404489d113ca0f6403d8b1100622674b1789ee80f7487c44790c32c8a27bcb71803080db022404c89ab13d21cf444790c322de10ac4f289e913a2022404c89ab0e7a223c8619199014612d439a85d10d7a01ec38585fd0d8e01b40998699010a27bc4d7835d252a05e42999692810b27944e8808913d202644d5873d111e430c8cc80a300da45bc1f885d1112e218c86b80850e2602aa042c6c70e161af422c84670c7609ac19a833d082a107c08d84fb0b4e0e1a036c4b50e7a223c86191990ba243f415982c7059601b40c1808513b502ae29f96432741028e04e89e2813302744f189e90e1602644f4870b0bfa02244e889e50ba2175c25a80a30062435c2e5869d13de14cc94a40a393ca17444f4870b0d7a17f44e880a307b20d74868954b0e7a0fc444b88951092220c2998425276200c400c93d5067e0d3cb4e89c081470fb44f285d713d202244f790d92c5e06fc588921f112e206c42480310d5227942e886bd0a3e5a749c580d7067e19344fa85271d9a0e3a04ec08913a227942a393ab013a26ac08688a1233227a44d5873d112e2174b97864d0cb6027e09f80c8813b27944e880890a8e027c04e8739111e430c87183f123320fb401886b90086028c05392c9030d029e018864d0e5a184419f81770841028e061929713fd027e04e8739111e430c8cc889710924eac1ea83d913de2c744fb916d0c9a0a8c32d80310d72010c3678b11067e05c204ec69d0061022604489e313a202744f28547013e466c0c1861713d5027e9d589e107c605bc4e186c101921aac1ee918722f6060c385960f13d1027604489e30a8e02ac04c883d13b90266b70803081130f8c8cf81a10946124c2e8809913ba487c44790c3233226f405989e925820fc4044409987c6068424985d1233a0fc404c86a90b1a4aac4f4870d2c8a278204cc4a313b902161ae8ca30781019e2e78ea680c30ff4aef821f07c655dc3798367006202141fe8195059a06741e7868b0e6e019c0d68139019e01840b5948e810b2a6c551899d152d01c603886d080e71a6c04c40578bc6015a035c3e501c10176415839280b71c4c2794057ac9609da02ac103029d013e237864a806300c459c404b8b264b6c087917f2dea20bc077885080632d5c5b280310a6a164c2eb8c090e1a031442680c721de20bc07781010ac900c65a289eb2c9e00c201ac197022900c601a803100962c7c1ed8b4f16ae2d942ea918324fa2284597804f21c64a5c174403180622d1401a83d500a900c601a803100ae0f64567405793d62d1401a83d516ae2d945be85370baa49f406f8b6916c21ac4181403580ae2d1402e8acf16ae2d9439e888f21862d3c87189eb006a47b41744035806a2d3a02bc9eb00b6593c02b405dac9e27aa02bc05b00ae27ac1f68025043e065cb4c834680b7015c5a28b650e7a223c87e805b00f2028a02dcb4f006a2a8202bc36b16ca27ac39e888f168a087c02a8b1f02622a841ff8035169e0064bab85df2dae065c46e84210976567c195403596ae2d944f5853701be00d202acb6513d62d5c1fe819508b601a452f8b4e809747b44f54035ac962d82019c70d04c100c61df83d907b628f2012c3fd0999008e00c84208037020403e810500360272007c1bb033d001615281168007015c02c805d00b601240258085001e000c0118cf120063cbc27d9007004a))) (q (q (ReplayFast.packedGroup 6 0x23c0004013809e087c31586c3002601fc04183b105ee197c02b84c90fca10841ea83e3000217549d58be500ba2a5a009c6c3009e04b418787110d3a087c2d586b9002600a401f807d0766015c049854908a6007c04595cd0c9a4afc899867f10921b34367851d067e1da4210401f809e004c014803f00fa015c10f8091003e13ec00082090baa063200fc30f025a1c440498453076601f407c84ab012a007cafe86b100024c842ea84210382074c03b4095876602fc8b8842103aa06f4000809702e62f1a048c30f009e04b43888013005200fc03e80570126114c1d9821f01f2055c2e8850b09ee000430b818304064f0c0b98077017e45c421083d507d607546df8be504d2042c09a8a8d24260d0404897b9031501de0eb91c507aa2f9403b9212807f1b0c187821f00a6033c2978c27015a17440a8818d0405004e361812d0e221a7410f86b904fa037c322958f0c9a00fc2648013017a5a8c19f9154807f4f3c10f806b005e03540c980b907c200fa035c191028e025c2858202809f087c2d586b907fe1b1c02180a5095600042ea805f00d6020c04a87110d3a44cc30b884903064e1cb4f8147005e013c23780e52636193444340958086000402f808f96864e02035c04300be00042ea92830d7201ac08d830f0686066c450875d150901ae1ff806b010e0c3c96a406b843e010c03083ff2c1a017c00085d50d72014c02882792d6e066c1ea831c80c302f429795b080bf036436383ff043e178c63b820b184e056405d80528087023400085d5008501761f996c51639011e382821f0212113420780e3032202f407f40339b5a0fda016c14315f9009e225861d0696216a006c0e7225e1e9c8e08bdc800300c402e8033001a00b45c18001166a58249378b75112e2124964864d1a8214740568038800300cc0168b1d004e2b6c02f8a5b07da2e0c0238000804f00cc016805f14b60fb4006864f17061ae41d58249268e009c05b405f801a193c019802d00be2a44030833f00d62b6c039c3eb07560282035d0d523ce47e2030c033005a2e0c35c934680bf00343278033005a2e0c35c9712805b2d64070803900c2017c1a0802d23da001c006956100e62c0202fc0392e6a0322016c0392aee1bcc1fe83e3012a0384016405d808e2d22019c3b5008e003459a8b4916b224bc351803307d60eac01896090e722cfc02e808d095601ac01c85e300bd01ae0238b49166a003435180310e72223c87e90c3112e2d641da85fb24862a6c182960505725a2436d83c280bf2d6435c88dd2d6e462402f82e2806700343518b35008e2d2429b892f16b22b241ec8741112e2254447885d006646fc87e8b3f00ba1c2c03c808d16aa2a6c94b809e808f003403580a70146011c3538b59167e24bc386808f07d1011e02380c88147011c0648ac90062011c0358b5911262a6c04289e5004e58da023c047011a00e400c800d166a035c051965281af10d421f956f0119028e2999711243e193444a92d326f101ae58c80250071011e8768038801b01ac037800d014600c45ac800d008e100c56480a707da00069868b3516320f64a878b55169200044d9404795922cfc00680dd16b21c3401880f52c060f6458c400d81ae00c45ac80c9008e2b24082800701c2003454d4105959200c45ac86b9261a2c640088179248619c44f240d780622d640648047167e2b2438680d70f1e580c1da835d02f217641f8924313ca009c0c196351691035e35c869d07ba580c8bc83f1000e490c4f2964716e501ae03783ab07d61c1403580d7020a490c4f296b706a60d4402280d7020a2794921821f07e22d6459a8b3f2c1258dc5a4410581ae2d640588039011200c2035c0b107d60eac018864d0cb6041c112806b02760e4411e810515062e0c042917d09d5041611283eb0d7204141f88421067e4d1a082c3eb0d3a041419f810e820f196c33086630c9a02c41f583ab00621a740298227020e043e0428420820f0cfc08d80f516b204165c6870b16a902c61d583eb04be493c12d83910cc204ec02980b12e85005628f80148207440490b93d929464c6a080d6ab27b2088207cc0e107c6108401c973506b103d6003924281e71c0c92840efa5920d1493440c3a1da0232049c30f0ce6196c9999586811b2cc40188093000e149401c85d1011a024e07780c316222b0c1ec8b290072087c0498b270e7a419cb9b85d5111e2a4c59290c32c9646645964093965200e404985d72c9e2c92049c039032e0f64093809307e258d454940ef96520fac58880310d3a1ce44ce888f164a45748618039006a178c59385cf21c61754870885481bb4a0c01c40d7a3da00e2053c53f2ca600e2050d6b7007101de6df8a9711262c52038c6cd2d2e1aec35b831680931ccc0508c38803f4d2cad4400787c600c41f893bf01c202ac05390f525620f3401c802500c20f3c34586830de61bac003833f0fca4c8492c95450192007ca1682ad040645c4b0d401f8c8a188c00f806f2ac22b2200fc01f00de558456380d71599007e35d806f2ac25bf4586400787e2038405580a721ea4ac421083b107661cb439780c907e20f3437983cf18c21a2c32286830dd64efc0a086230d3a00e403086bb059e0d9c01786950dfe0ed41a0800707ba011c00f807700e2147c2f6804880ef01dc0bd80f31b69012682082b1017a) (ReplayFast.packedGroup 6 0xffc38895cd061e52949a9811b063e09ec69a806b0409007e1ff8023042a012200cc3ff0156036400c842100c2583417380db00a10066009801107fe0bccae490ed01c2000c8ec8001002e0cfc20d8019120a03ec016801f00762ecc2c9806d02520f2200fcb7f03122f0a00cc0e10022000c00991d90002106c1a8835307fe0bccae4873b11321d7c44a8829095643b406c801701561a742c88101120a174408196ad082e17c4b4f84310a9e148c29081610052060c09484e1256e010457e4017800202ac00b835300fa01fc040801301c200e41ff80cd013603ac392872d01a21b149cc80b5019600ac0af80d30246080a00bc0390e260ffc00b96b70762014439680b325a9005e00b8013002202ac1a884330bc6038400191d91852017c2e740178022004c0558735003214fc01c96b707fe49d40cb97570bbe0d4c340868904620caa009c01300e6107c205833f00020fac1d580e100221a740018039002e29b4b8f8b9916e20adc39f8897111e1f34424802f22ba4ef416e8b330a2e02a411e91a1011a0e4406c866f003e003c06340178072004c0398351083e0cfc00083eb0756038400880032ca222544148017004e046c01796ad006604a4036854f14ee2de42c884eb047a30e2019d2050686019a017c073083e102cb1b402786a2107c20583eb075604ec0579205004e3a9c03380992bc6052a013c3eb014a011a00bc3ab07d601cc1a8833f0022000c326872b268e1adc00b813b240a08ec5b140178002594444b884900e60cfc32691e5011a004c1f5841f0e56002c2e693470d6e0d4c1b58003085e2ed45e280650095004e039835106a60eac382843324a200e4b3c8c81068a0132008c039002e004438983ed0756094c0588bd9043e36b42f181ad005e13642d285a7008621f4ba880132b1100460088003168d005e0088003168e005c1f6802706ae0bec80780392e6a087c00187132eae2d4401d806f0e061abc12a83010d260b1408c817525c204ba013c01100062d1c01c97350006005c022803321da2d4401b803b00de096c1a180530e06087c1f68433029249449d19667004e04a4568927f047a0d3201bc003164100ce00b803d0002594444b881b07da1a74046851f006e00cc03740378002023428f80392506594444b8849103600441f6869d0006096c194828300420cfc80782fb04aa00dc3268527086a54745a89757168d00de03880370d99005e01e80012ca2225c424881b015202fc046851f098e1a7c21a843f002d01161d88039007a4a0c028830f050636b40009651112e212440d821f07da0114046851f00420cfc08f82fb00de0954357816d0cc2149c1fb805b2b5a01262e7800a808b0ec41f6834308360e8201ec003167500de35d800325062ac2019c5fb087e047c06284c7067e19dc33786788043000cb4e91e50d761adc3268259157d004600080390d3a1ce444a8829112e212440d83ed0006087c59d806d245e04a421a801101ae55bc0cb808d03ae147c054869f002f1934293806e8023000c34e8b3b00da04a410f8739111e4574008808d017e47140c193ff16a1004690f888f22ba489c003cb51000700044ce8011000e000c59e4011807243b4046801100021ae434e814d0c9a00e410f8197002e174410380070e6a594c37486f101da030200bc0010d3a1ce444c875f0d72053432680390a3e5b842f787090b225bc40604011807200441d583eb010a094c019401187fa0ffc00080070d3a1ce44ce888f21fa2c5454b80791589001e01c964f000e0ff41ff83f10d3a000c35c8a99162e00f40089203158e03241ea83ab0162094c037954f2c222d32003c69d0002000c35c80a7006e005c046814d0c9a001c12492c91699001e00180070255005e34e8003014e1ce444b8849006e1ae401c821f0042005c2d285a70086085419f86d1008a04ac10f8001014e000c29285eb1f0202241cc40458006029c003819500d209245a640438e5e133a010c039043e1a740008739112e212435c804500860fb42f180210006029c01b812a808700e40228037014e010a010c01f0041011638983e3277e06740d6404380061ae45248043285e0042021c003162d00de01c803700be023201bc039043e000425e851f0bc60364aa98037007f0b9c0744037843e178c06c8c772506038405380030d720cfc20a835106a6046c03a843308ce5b2c1cc84512c921c141d580488007000c01c402984221eac7e494fb0aa5007e28e847522fa1b42001c00307e2000443690e280271c4c205821f075602145ec80bf0d62098ca4c81d70a820152001c0430026000400185e3011d000e00085d50c2e060c89988490006004c34e804f043e1ae404b8209019e007c07c8037227600a41a18053030205cc5a1819b2da2228407e810d00420f540b5403787d610844758705008a02ba014c5d50c2e060c89d83a50051007e2ea86170306087c1d5872d0e4a0144208844d065602fc0144003810e020c10f83b1099e004c02780010baa185c0c1801f0bc659cc10480d5000600dc1f580170052198c07940378e26175430b81832266212404380830762133c143807f0d3a1ae4210833f055a0a9436895c90a461484014836b292e0eb422a80f1055616440318129086a027407e8f9120a23f5c01b913480534e0438580c900de2a7cab08acc803f)) (q (ReplayFast.packedGroup 5 0xfac00080050e2600e410f808508420cfc990837f007a14dcb288897112a21244148021011a002432693470d761adc55f84ab0bc603ba004c7050e6616442a7854d025210d41c892a9156d001601c80070b56087c1f58011001a0eac042842124b24c842d4800b0b9e2f640048013054a00149948359001e080c8e181930df21bcc37f836100360072009c391187250b40074007801a004401c821f000e065c00983ab07d600d404280232642496400485a904064ca409e4013800e00e48768017112a20a444b801500260004001808d00de00f49188b46802f00440018007007200948ec873a802b212401c80070002005c00a864d0cb6030c006869d0006053456c86bb157d005e00396db007100563818013000e00e401287350022054c060910101da08ac0cb821f21da1784a478349040e10140f64013814e001a006c00d002e105401c821f07fe03642f1803f0415003600080e10022000c00991d90d3a1cfc447915d21fa007c006818300324ffc57e8b7f24f229f2006c00101c20044001801323b21a7439f88990ebe223c87e88970f9a00e41ff821f002e1054183960b21960acc064970d002a003402c894b123e08449c487a50f660fe2006c01501c20044001801323b21a74000873f112e1f3444c875f0072005c20a83ff21960acc10f801f2c160324b86960d04d603641738a0f05e6223c87e915d112a1f7c006897f16f22bdc5d5801906ba061401380291d42588486381110f4900a6009800315ee03845bc835d002247641bd824717661c0cac39522801b038400880030026476434e80010e7e225c3e688990ebe005c20a83ff21960accb86888f22ba003457e93fd2dee01b4577400d802e10541ff90cb0566038400880030026476410f8b210d3a000439f88970f9a22643af970d112a1f7c8ad835d001a090c0148595082d00a634e85211f924a4c0b3975a802b00e400b841507fe432c34a8a0f043e007cb05800101c20044001801323b21a74448851d0a3e4c6c04682ef2e310036000869d0e7e223c87e927911321d7c44a87df112e1f34170976f069a02a40b1812903b2003444885f110420052013c23f0459007eb4d8038802f005c01c4019a3b229dc5bc927915ed005e1ff80170156038400880030026476434e800100321934396872b2d6e002c19f873f0c22225c447866f0d6e21248ae86d323ca147404685cd01b20bcc00f865b001e04dc016401f976a46845e2401981c20044001801323b200041ff801701561a7400c808d0a3e1cfc44b881b003e0cfc03a866f0d6a1adc262843505e623dc3598027161a2f3458e80f7150d009e000808d0a3e) (q (ReplayFast.packedGroup 2 0xc5518007000a000c01d806f0d76002400385372ca22254414889710921a74001870300161b44b4e808d068656f421a922f0aa215342c885e7256e060c0078713168d003e0948733083a014420880bd03ad002e008807a80130044064864d2ca2225c424800d000624545514005800e003400880030756) (ReplayFast.packedGroup 0 0x62000c59d8001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32423 : (runProg 6 (evenMask 217) (s32423,get4 s32423 0) p32423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h27 h46 h58 h62 h64 h78 h91 h96 h103 h106 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s32423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,Z7602,(R u1 Z4 1)⟩,⟨Z751,(R (R Z5001 u15 15) u127 127),Z751,Z751⟩,⟨(R (R Z1605 u91 91) u127 127),Z6030,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6878 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3833,(R Z7778 u46 46),(R u68 Z170 68)⟩,⟨(R Z967 u91 91),(R (R Z5174 u112 112) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),Z6262,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z7083,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4194 u27 27) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1126,(R Z5398 u112 112),Z1126,Z1126⟩,⟨(R u103 Z2013 103),Z6470,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2945 121),(R Z7261 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,(R Z4620 u127 127),Z595,Z595⟩,⟨Z1317,(R (R Z5568 u112 112) u120 120),Z1317,Z1317⟩,⟨Z2234,Z6662,Z2234,Z2234⟩,⟨Z3386,Z7444,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,Z7650,(R u65 Z26 65)⟩,⟨(R u96 Z790 96),(R (R Z5046 u15 15) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1653 96),Z6112,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2607,(R Z6928 u46 46),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z213 65),Z3882,(R Z7812 u46 46),(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,Z6310,Z1865,Z1865⟩,⟨(R u53 Z2757 53),Z7131,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4314 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1158,(R (R (R Z5430 u27 27) u91 91) u127 127),Z1158,Z1158⟩,⟨Z2047,(R Z6520 u46 46),Z2047,Z2047⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7295,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4718 u120 120) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R Z5782 u106 106) u127 127),(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R (R Z1417 u27 27) u32 32) u60 60)⟩,⟨(R Z2267 u60 60),Z6719,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3443,(R Z7475 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,Z7680,(R u68 (R u65 Z65 65) 68)⟩,⟨Z873,(R (R Z5088 u27 27) u91 91),Z873,Z873⟩,⟨Z1734,Z6158,Z1734,Z1734⟩,⟨Z2649,Z6972,Z2649,Z2649⟩⟩,⟨⟨Z277,(R Z4086 u15 15),Z277,Z277⟩,⟨(R u117 Z1056 117),(R (R Z5309 u120 120) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,⟨(R u53 Z2821 53),Z7182,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4368 u27 27) u91 91) u127 127),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1186,(R (R Z5475 u27 27) u91 91),Z1186,Z1186⟩,⟨(R u121 Z2123 121),Z6560,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7379 u46 46),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4925 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1472 u61 61),(R Z5824 u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2336,Z6801,Z2336,Z2336⟩,⟨Z3500,Z7516,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,Z7733,(R u4 Z153 4)⟩,⟨Z911,(R Z5128 u106 106),Z911,Z911⟩,⟨(R Z1790 u39 39),Z6212,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2706 124),(R Z7032 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4126,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1101,Z5357,Z1101,Z1101⟩,⟨Z1969,Z6410,Z1969,Z1969⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7232,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4556 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2206,(R Z6614 u46 46),Z2206,Z2206⟩,⟨Z3341,Z7417,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4957 u15 15) u27 27) u91 91),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 Z1528 96),Z5978,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u103 Z2442 103),Z6836,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3568,Z7558,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R Z7623 u46 46),(R u1 Z11 1)⟩,⟨Z755,(R (R (R Z5020 u15 15) u106 106) u127 127),Z755,Z755⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6050,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6895,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3861,Z7784,(R u68 Z174 68)⟩,⟨(R u4 Z973 4),(R (R Z5189 u120 120) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z6274,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z7091 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,(R Z4251 u127 127),Z387,Z387⟩,⟨Z1130,(R Z5407 u127 127),Z1130,Z1130⟩,⟨(R u103 Z2020 103),Z6482,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2999,Z7269,Z2999,Z2999⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4648 u127 127),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1325,(R (R Z5583 u120 120) u127 127),Z1325,Z1325⟩,⟨Z2238,(R Z6674 u46 46),Z2238,Z2238⟩,⟨Z3413,Z7450,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7663 u46 46),(R u65 Z31 65)⟩,⟨Z811,Z5061,Z811,Z811⟩,⟨(R u65 Z1689 65),Z6124,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6940,Z2611,Z2611⟩⟩,⟨⟨Z228,Z3886,(R Z7827 u46 46),Z228⟩,⟨(R u68 Z1012 68),(R Z5257 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),Z6322,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7139,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z440,(R (R Z4334 u27 27) u91 91),Z440,Z440⟩,⟨Z1165,(R (R (R Z5447 u27 27) u91 91) u112 112),Z1165,Z1165⟩,⟨(R Z2055 u39 39),Z6537,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u124 Z3093 124),Z7310,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z644,(R (R (R Z4906 u15 15) u27 27) u91 91),Z644,Z644⟩,⟨(R u96 Z1432 96),(R Z5792 u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6740,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3471,(R Z7483 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3750,(R Z7693 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z885,(R (R Z5094 u27 27) u91 91),Z885,Z885⟩,⟨Z1741,Z6170,Z1741,Z1741⟩,⟨Z2663,Z6986,Z2663,Z2663⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4092 u15 15),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u117 Z1064 117),(R (R (R Z5320 u27 27) u91 91) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z6362,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2866,Z7191,Z2866,Z2866⟩⟩,⟨⟨Z526,(R Z4418 u127 127),Z526,Z526⟩,⟨Z1205,(R (R (R Z5481 u27 27) u91 91) u112 112),Z1205,Z1205⟩,⟨(R Z2131 u106 106),Z6576,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7392 u46 46),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4931 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1487,(R (R Z5842 u112 112) u127 127),Z1487,Z1487⟩,⟨Z2346,Z6809,Z2346,Z2346⟩,⟨Z3506,Z7525,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3795,(R Z7744 u46 46),(R u4 Z157 4)⟩,⟨Z916,(R Z5137 u127 127),Z916,Z916⟩,⟨(R u103 Z1797 103),Z6222,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2724 53),Z7048,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4134,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1108,(R Z5376 u106 106),Z1108,Z1108⟩,⟨Z1973,Z6430,Z1973,Z1973⟩,⟨(R u121 Z2933 121),Z7241,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4576 u106 106) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1282 u91 91),(R Z5528 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2217,Z6622,Z2217,Z2217⟩,⟨Z3355,Z7423,Z3355,Z3355⟩⟩,⟨⟨Z737,(R (R (R Z4961 u15 15) u27 27) u91 91),Z737,Z737⟩,⟨(R u96 Z1537 96),Z5990,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2461,Z6845,Z2461,Z2461⟩,⟨Z3583,Z7568,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7635,(R u1 Z15 1)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5029 u15 15) u112 112),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6070,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2581 u58 58),Z6907,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,Z7794,(R u1 Z186 1)⟩,⟨(R u4 Z982 4),(R (R Z5208 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6286,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z7107,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4259,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1137,(R (R Z5419 u27 27) u91 91),Z1137,Z1137⟩,⟨(R u103 Z2024 103),Z6498,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7276,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4659 u112 112) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1335,(R (R Z5704 u120 120) u127 127),Z1335,Z1335⟩,⟨Z2242,Z6682,Z2242,Z2242⟩,⟨Z3420,Z7458,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7669 u46 46),Z35⟩,⟨(R u65 Z843 65),(R Z5072 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6134,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2621,Z6947,Z2621,Z2621⟩⟩,⟨⟨Z251,(R Z4054 u15 15),(R Z7838 u46 46),Z251⟩,⟨Z1018,(R Z5284 u127 127),Z1018,Z1018⟩,⟨(R u117 Z1907 117),Z6330,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),(R Z7154 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4344 u27 27) u91 91) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1172,(R (R (R Z5453 u27 27) u91 91) u127 127),Z1172,Z1172⟩,⟨(R (R Z2082 u112 112) u120 120),Z6545,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 Z3098 124),Z7333,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4913 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5802,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6760 u46 46),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3477,Z7501,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3760,Z7702,(R u68 (R u65 Z117 65) 68)⟩,⟨Z894,(R (R (R Z5098 u27 27) u91 91) u120 120),Z894,Z894⟩,⟨Z1761,Z6186,Z1761,Z1761⟩,⟨Z2672,Z6996,Z2672,Z2672⟩⟩,⟨⟨(R u103 Z317 103),(R Z4102 u15 15),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1070,(R (R (R Z5326 u27 27) u91 91) u127 127),Z1070,Z1070⟩,⟨Z1959,Z6378,Z1959,Z1959⟩,⟨(R Z2883 u64 64),Z7199,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4487 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1213 96),(R (R (R Z5487 u27 27) u91 91) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6586 u46 46),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3237 u61 61),Z7400,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4937 u15 15) u27 27) u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1498,Z5914,Z1498,Z1498⟩,⟨Z2401,Z6820,Z2401,Z2401⟩,⟨Z3540,Z7529,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,Z7754,(R u68 Z162 68)⟩,⟨(R Z941 u27 27),(R Z5158 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1805,Z6234,Z1805,Z1805⟩,⟨(R u53 Z2729 53),Z7068,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4163 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1116,Z5382,Z1116,Z1116⟩,⟨(R u103 Z2004 103),Z6440,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z2937 121),Z7246,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4590,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1300,(R (R Z5550 u106 106) u127 127),Z1300,Z1300⟩,⟨Z2222,(R Z6640 u46 46),Z2222,Z2222⟩,⟨Z3373,(R Z7430 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z743,(R Z4971 u15 15),Z743,Z743⟩,⟨Z1553,Z6006,Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),Z6857,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3591,Z7575,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z7646,(R u65 Z21 65)⟩,⟨(R (R Z783 u15 15) u32 32),(R (R Z5035 u15 15) u127 127),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),(R Z6086 u46 46),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2599,Z6914,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z206 65),Z3878,Z7803,(R u65 Z206 65)⟩,⟨(R u4 Z989 4),(R (R Z5214 u27 27) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z6304,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z7114 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z421 65),(R Z4288 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1152,(R (R (R Z5424 u27 27) u91 91) u112 112),Z1152,Z1152⟩,⟨(R u103 Z2028 103),Z6510,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7283 u46 46),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4674,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1339,(R (R Z5760 u106 106) u127 127),Z1339,Z1339⟩,⟨Z2255,(R Z6696 u46 46),Z2255,Z2255⟩,⟨Z3427,Z7468,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,Z7675,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z854 65),(R Z5081 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,Z6148,Z1720,Z1720⟩,⟨Z2635,Z6965,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4064 u15 15) u27 27) u91 91),(R Z7849 u46 46),(R u78 Z263 78)⟩,⟨(R u53 Z1038 53),(R Z5293 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6338,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R Z7163 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4355 u27 27) u91 91) u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1179,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u120 120),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z6550,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7349 u46 46),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4920 u15 15) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1459,(R Z5817 u112 112),Z1459,Z1459⟩,⟨Z2322,(R Z6789 u46 46),Z2322,Z2322⟩,⟨Z3491,(R Z7508 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,(R Z7719 u46 46),(R u4 Z145 4)⟩,⟨Z901,Z5107,Z901,Z901⟩,⟨Z1765,Z6194,Z1765,Z1765⟩,⟨(R Z2691 u60 60),(R Z7018 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u103 Z327 103),(R (R Z4118 u15 15) u127 127),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1090,Z5332,Z1090,Z1090⟩,⟨Z1964,Z6394,Z1964,Z1964⟩,⟨(R u57 Z2921 57),Z7212,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4499 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1231 u120 120),(R (R (R (R Z5493 u27 27) u91 91) u112 112) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2195,Z6596,Z2195,Z2195⟩,⟨Z3323,Z7408,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4951 u15 15) u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u62 Z1507 62),Z5966,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2413,(R Z6825 u46 46),Z2413,Z2413⟩,⟨Z3548,Z7549,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,Z7760,(R u68 Z166 68)⟩,⟨Z950,(R Z5165 u112 112),Z950,Z950⟩,⟨(R u4 Z1822 4),Z6246,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7076,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4176 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1121,(R Z5390 u112 112),Z1121,Z1121⟩,⟨(R u103 Z2009 103),Z6454,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2941 121),Z7252,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4602,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1311 u58 58),(R Z5558 u127 127),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2228,Z6654,Z2228,Z2228⟩,⟨Z3380,Z7438,Z3380,Z3380⟩⟩,⟨⟨Z747,(R (R Z4975 u15 15) u120 120),Z747,Z747⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z6016 u46 46),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2507,(R Z6870 u46 46),Z2507,Z2507⟩,⟨Z3611,Z7588,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,Z7615,(R u1 Z8 1)⟩,⟨Z752,(R (R (R Z5014 u15 15) u106 106) u112 112),Z752,Z752⟩,⟨(R u96 Z1634 96),Z6034,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6879 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3837,Z7779,(R u68 Z171 68)⟩,⟨(R Z968 u91 91),(R (R Z5177 u112 112) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),Z6266,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z7085,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4195 u27 27) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1127,(R (R Z5399 u112 112) u120 120),Z1127,Z1127⟩,⟨(R u103 Z2014 103),Z6474,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7262,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z599,(R Z4622 u112 112),Z599,Z599⟩,⟨Z1319,(R (R Z5571 u112 112) u127 127),Z1319,Z1319⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,⟨Z3388,Z7447,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7656 u46 46),(R u65 Z28 65)⟩,⟨(R u96 Z792 96),(R (R Z5050 u15 15) u127 127),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1659,Z6114,Z1659,Z1659⟩,⟨Z2608,Z6933,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z214 65),Z3883,Z7815,(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5221 u27 27) u91 91) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z6312,Z1871,Z1871⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7132,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4315 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1161,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1161,Z1161⟩,⟨Z2050,Z6524,Z2050,Z2050⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7301,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z637,(R (R Z4719 u120 120) u127 127),Z637,Z637⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z5785 u106 106) u120 120) u127 127),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R Z2268 u60 60),Z6725,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3445,Z7477,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R Z7682 u46 46),Z88⟩,⟨Z875,(R (R Z5090 u27 27) u91 91),Z875,Z875⟩,⟨Z1735,Z6160,Z1735,Z1735⟩,⟨Z2660,Z6976,Z2660,Z2660⟩⟩,⟨⟨Z281,(R Z4088 u15 15),Z281,Z281⟩,⟨(R u117 Z1058 117),(R (R Z5315 u27 27) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7184 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4381 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1189,(R (R Z5476 u27 27) u91 91),Z1189,Z1189⟩,⟨(R u121 Z2125 121),Z6561,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3229,(R Z7384 u46 46),Z3229,Z3229⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4927 u15 15) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1473 u61 61),(R Z5827 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2342,(R Z6802 u46 46),Z2342,Z2342⟩,⟨Z3501,(R Z7518 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R Z7737 u46 46),(R u4 Z154 4)⟩,⟨Z913,Z5129,Z913,Z913⟩,⟨(R Z1791 u39 39),Z6214,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2707 124),Z7038,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4127,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1103,Z5358,Z1103,Z1103⟩,⟨Z1970,Z6418,Z1970,Z1970⟩,⟨(R u121 Z2930 121),(R Z7234 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4560 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5502 u27 27) u91 91) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z6616 u46 46),Z2207,Z2207⟩,⟨Z3351,(R Z7419 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z732,(R (R (R Z4958 u15 15) u27 27) u91 91),Z732,Z732⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5982,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u103 Z2445 103),Z6839,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3570,(R Z7561 u46 46),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7624,(R u1 Z12 1)⟩,⟨Z756,(R Z5021 u15 15),Z756,Z756⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6054,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2560,(R Z6897 u46 46),Z2560,Z2560⟩⟩,⟨⟨Z175,Z3866,(R Z7787 u46 46),Z175⟩,⟨(R u4 Z976 4),(R (R Z5193 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z6278 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z7103 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4254 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1134,(R Z5408 u120 120),Z1134,Z1134⟩,⟨(R u103 Z2021 103),Z6486,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z3010 57),Z7272,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4651 u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1326,(R Z5673 u112 112),Z1326,Z1326⟩,⟨Z2239,(R Z6676 u46 46),Z2239,Z2239⟩,⟨Z3415,Z7455,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,Z7664,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5065,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6126,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6942 u46 46),Z2613,Z2613⟩⟩,⟨⟨Z244,(R (R Z3915 u27 27) u91 91),(R Z7833 u46 46),Z244⟩,⟨(R u68 Z1013 68),(R (R Z5276 u106 106) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6324,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7141 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z450,(R (R Z4340 u27 27) u91 91),Z450,Z450⟩,⟨Z1166,(R (R Z5448 u27 27) u91 91),Z1166,Z1166⟩,⟨Z2056,Z6538,Z2056,Z2056⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7320,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z645,(R Z4907 u15 15),Z645,Z645⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5795 u127 127),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2295,Z6745,Z2295,Z2295⟩,⟨Z3472,(R Z7484 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,Z7695,(R u4 (R u1 Z92 1) 4)⟩,⟨Z887,(R (R (R Z5095 u27 27) u91 91) u112 112),Z887,Z887⟩,⟨Z1744,Z6174,Z1744,Z1744⟩,⟨Z2665,(R Z6988 u46 46),Z2665,Z2665⟩⟩,⟨⟨Z310,(R (R Z4095 u15 15) u112 112),Z310,Z310⟩,⟨(R u117 Z1065 117),(R (R Z5321 u27 27) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),Z6366,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2878,Z7196,Z2878,Z2878⟩⟩,⟨⟨Z532,(R Z4419 u127 127),Z532,Z532⟩,⟨(R Z1207 u32 32),(R (R Z5482 u27 27) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2151,Z6578,Z2151,Z2151⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7393 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4932 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1495,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1495,Z1495⟩,⟨Z2347,Z6811,Z2347,Z2347⟩,⟨Z3530,Z7526,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3797,Z7749,(R u4 Z158 4)⟩,⟨Z917,(R Z5148 u106 106),Z917,Z917⟩,⟨Z1799,Z6224,Z1799,Z1799⟩,⟨(R u53 Z2725 53),(R Z7049 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4143,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1113,(R Z5377 u106 106),Z1113,Z1113⟩,⟨Z1974,(R Z6434 u46 46),Z1974,Z1974⟩,⟨(R u121 Z2934 121),Z7242,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4585 u106 106) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1288,(R Z5531 u127 127),Z1288,Z1288⟩,⟨Z2219,Z6630,Z2219,Z2219⟩,⟨Z3357,Z7424,Z3357,Z3357⟩⟩,⟨⟨Z738,(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),Z738,Z738⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5994,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2463,Z6850,Z2463,Z2463⟩,⟨Z3585,Z7572,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R Z7639 u46 46),(R u1 Z16 1)⟩,⟨(R (R Z780 u14 14) u15 15),(R Z5030 u15 15),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1646 96),Z6074,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2582 u58 58),Z6910,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u1 Z192 1),Z3875,Z7797,(R u1 Z192 1)⟩,⟨(R u4 Z984 4),(R (R Z5210 u27 27) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z6294,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),Z7108,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4275 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1146,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1146,Z1146⟩,⟨(R u103 Z2025 103),Z6500,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7279 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4660 u112 112) u120 120),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1336,(R Z5753 u106 106),Z1336,Z1336⟩,⟨Z2243,(R Z6690 u46 46),Z2243,Z2243⟩,⟨Z3422,Z7461,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,Z7671,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),(R (R Z5073 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6138,Z1706,Z1706⟩,⟨Z2622,Z6953,Z2622,Z2622⟩⟩,⟨⟨(R Z253 u14 14),(R Z4058 u15 15),(R Z7843 u46 46),(R Z253 u14 14)⟩,⟨Z1023,(R Z5285 u112 112),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6332,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R (R Z2805 u120 120) u126 126),Z7155,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z464,(R (R Z4346 u27 27) u91 91),Z464,Z464⟩,⟨Z1176,(R (R (R Z5465 u27 27) u91 91) u106 106),Z1176,Z1176⟩,⟨Z2083,Z6546,Z2083,Z2083⟩,⟨(R u124 Z3102 124),Z7334,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4914 u15 15) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5806 u127 127),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6761,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3483,Z7502,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3761,(R Z7708 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z895,(R (R (R Z5101 u27 27) u91 91) u127 127),Z895,Z895⟩,⟨(R Z1762 u106 106),Z6188,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,(R Z6997 u46 46),Z2678,Z2678⟩⟩,⟨⟨Z321,(R Z4104 u15 15),Z321,Z321⟩,⟨Z1076,Z5328,Z1076,Z1076⟩,⟨Z1961,Z6382,Z1961,Z1961⟩,⟨(R Z2884 u64 64),Z7200,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4488 u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1216 96),(R (R (R Z5488 u27 27) u91 91) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6588 u46 46),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3317,Z7401,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z697 78),(R Z4938 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1499,Z5954,Z1499,Z1499⟩,⟨Z2402,Z6821,Z2402,Z2402⟩,⟨Z3545,Z7533,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R Z7755 u46 46),(R u68 Z163 68)⟩,⟨(R Z942 u27 27),Z5159,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u103 Z1808 103),Z6236,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2731 53),Z7070,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4167,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1117,(R Z5383 u112 112),Z1117,Z1117⟩,⟨(R u103 Z2005 103),Z6442,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u121 Z2938 121),Z7249,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4592,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1302,Z5551,Z1302,Z1302⟩,⟨Z2224,Z6642,Z2224,Z2224⟩,⟨Z3375,Z7431,Z3375,Z3375⟩⟩,⟨⟨Z744,(R (R Z4972 u15 15) u112 112),Z744,Z744⟩,⟨Z1568,Z6008,Z1568,Z1568⟩,⟨(R (R Z2478 u46 46) u64 64),Z6861,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3595,Z7576,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7647,(R u65 Z22 65)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R Z5036 u15 15) u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6088 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2601,Z6919,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R Z7804 u46 46),(R u65 Z207 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5215 u27 27) u91 91) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z6306,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),Z7122,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4291,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1153,(R (R Z5425 u27 27) u91 91),Z1153,Z1153⟩,⟨(R u103 Z2029 103),Z6512,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7287 u46 46),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4679 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1340,(R (R Z5761 u106 106) u112 112),Z1340,Z1340⟩,⟨(R Z2263 u60 60),Z6702,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3428,(R Z7470 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3730,Z7676,(R u68 (R u65 Z62 65) 68)⟩,⟨Z859,Z5083,Z859,Z859⟩,⟨Z1723,Z6150,Z1723,Z1723⟩,⟨Z2639,Z6966,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z268 78),(R Z4067 u15 15),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u53 Z1041 53),Z5298,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),Z6340,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),Z7164,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4365 u27 27) u91 91) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1180,(R (R (R (R Z5472 u27 27) u91 91) u106 106) u127 127),Z1180,Z1180⟩,⟨(R u57 Z2100 57),(R Z6553 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7358 u46 46),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4921 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1469 u61 61),(R (R Z5819 u112 112) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2325,Z6796,Z2325,Z2325⟩,⟨Z3493,Z7509,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3778,(R Z7723 u46 46),(R u4 Z146 4)⟩,⟨Z903,(R Z5108 u112 112),Z903,Z903⟩,⟨(R Z1787 u39 39),Z6202,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2694 124),(R Z7023 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z328,(R (R Z4119 u15 15) u127 127),Z328,Z328⟩,⟨Z1093,(R Z5333 u112 112),Z1093,Z1093⟩,⟨Z1965,Z6402,Z1965,Z1965⟩,⟨(R u57 Z2922 57),Z7220,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4509 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1235,(R (R Z5494 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2196,Z6602,Z2196,Z2196⟩,⟨Z3327,Z7409,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z701 78),(R (R (R Z4952 u15 15) u27 27) u91 91),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u62 Z1509 62),Z5970,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6826,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3550,(R Z7553 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,Z7761,(R u68 Z167 68)⟩,⟨Z956,(R Z5168 u120 120),Z956,Z956⟩,⟨(R u4 Z1825 4),Z6253,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z7077,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4185 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1123,(R Z5393 u120 120),Z1123,Z1123⟩,⟨(R u103 Z2010 103),Z6460,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2942 121),(R Z7253 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4604,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1313 u58 58),(R Z5559 u112 112),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2230,Z6656,Z2230,Z2230⟩,⟨Z3382,(R Z7440 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z748,(R (R Z4978 u15 15) u127 127),Z748,Z748⟩,⟨(R u96 Z1581 96),Z6018,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6872,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,Z7594,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7619 u46 46),(R u1 Z9 1)⟩,⟨Z753,(R (R Z5015 u15 15) u106 106),Z753,Z753⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6042,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6886,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3839,Z7782,(R u68 Z172 68)⟩,⟨(R Z969 u91 91),(R Z5179 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1834 4),Z6270,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z7087,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4196 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1128,(R (R Z5402 u112 112) u127 127),Z1128,Z1128⟩,⟨(R u103 Z2016 103),(R Z6478 u46 46),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7265,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨Z1320,Z5572,Z1320,Z1320⟩,⟨Z2236,Z6666,Z2236,Z2236⟩,⟨Z3390,Z7448,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7657,(R u65 Z29 65)⟩,⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z5053 u15 15) u120 120) u127 127),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u1 Z1663 1),Z6118,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z6934,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z218 65),Z3884,Z7818,(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),(R Z5228 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z6314,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R Z7133 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4322 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1162,(R (R Z5445 u27 27) u91 91),Z1162,Z1162⟩,⟨(R Z2052 u39 39),Z6526,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7303 u46 46),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z639,(R (R Z4720 u120 120) u127 127),Z639,Z639⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5789 u112 112),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 Z2276 124),(R Z6727 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3469,(R Z7479 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,Z7691,(R u4 (R u1 Z89 1) 4)⟩,⟨Z879,(R (R (R Z5092 u27 27) u91 91) u106 106),Z879,Z879⟩,⟨Z1736,Z6162,Z1736,Z1736⟩,⟨Z2661,(R Z6978 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4090 u15 15),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u117 Z1059 117),(R (R Z5318 u27 27) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z6358,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),Z7185,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4385,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1192,(R (R (R Z5477 u27 27) u91 91) u120 120),Z1192,Z1192⟩,⟨(R u121 Z2126 121),Z6562,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3230,Z7386,Z3230,Z3230⟩⟩,⟨⟨(R u78 Z690 78),(R Z4928 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1479,(R Z5831 u127 127),Z1479,Z1479⟩,⟨Z2344,Z6803,Z2344,Z2344⟩,⟨Z3503,Z7520,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3793,Z7738,(R u4 Z155 4)⟩,⟨Z914,Z5133,Z914,Z914⟩,⟨(R u103 Z1792 103),(R Z6218 u46 46),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2715 u120 120),Z7042,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4130 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1104,(R Z5362 u127 127),Z1104,Z1104⟩,⟨Z1971,Z6422,Z1971,Z1971⟩,⟨(R u121 Z2931 121),Z7235,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4563 u106 106) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5505 u27 27) u91 91) u120 120) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6618,Z2212,Z2212⟩,⟨Z3352,Z7420,Z3352,Z3352⟩⟩,⟨⟨Z733,(R (R (R (R Z4959 u15 15) u27 27) u91 91) u112 112),Z733,Z733⟩,⟨(R u78 Z1532 78),Z5986,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6843,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3581,(R Z7562 u46 46),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7627 u46 46),(R u1 Z13 1)⟩,⟨Z757,(R (R Z5022 u15 15) u112 112),Z757,Z757⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6056,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2573,Z6902,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z176 1),Z3868,Z7788,(R u1 Z176 1)⟩,⟨(R u4 Z978 4),Z5199,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z6282,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),Z7104,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4256 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1135,(R Z5411 u127 127),Z1135,Z1135⟩,⟨(R u103 Z2022 103),Z6493,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z3011 57),(R Z7274 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4652 u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1328,(R Z5680 u112 112),Z1328,Z1328⟩,⟨Z2240,Z6678,Z2240,Z2240⟩,⟨Z3417,Z7456,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z7665,(R u65 Z33 65)⟩,⟨Z833,(R Z5066 u112 112),Z833,Z833⟩,⟨(R u65 Z1694 65),Z6129,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2618,Z6943,Z2618,Z2618⟩⟩,⟨⟨(R Z249 u14 14),(R Z4050 u15 15),Z7835,(R Z249 u14 14)⟩,⟨(R u68 Z1015 68),(R Z5278 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),Z6326,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z7142,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z456,(R (R (R Z4342 u27 27) u91 91) u112 112),Z456,Z456⟩,⟨Z1167,(R (R Z5449 u27 27) u91 91),Z1167,Z1167⟩,⟨(R u103 Z2057 103),Z6541,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7323,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z651,(R (R Z4911 u15 15) u106 106),Z651,Z651⟩,⟨(R u124 Z1435 124),(R Z5796 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2308,Z6750,Z2308,Z2308⟩,⟨Z3473,Z7498,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3758,Z7699,(R u68 (R u65 Z115 65) 68)⟩,⟨Z888,(R (R Z5096 u27 27) u91 91),Z888,Z888⟩,⟨Z1750,Z6176,Z1750,Z1750⟩,⟨Z2666,Z6992,Z2666,Z2666⟩⟩,⟨⟨Z315,(R (R Z4096 u15 15) u112 112),Z315,Z315⟩,⟨(R u117 Z1067 117),(R (R Z5322 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),Z6370,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2880 u64 64),Z7197,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4478,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1208 u32 32),(R (R Z5483 u27 27) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6580,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7398,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4933 u15 15) u120 120),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1496,(R Z5856 u127 127),Z1496,Z1496⟩,⟨(R u78 Z2383 78),(R Z6814 u46 46),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3531,(R Z7527 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,(R Z7750 u46 46),(R u68 Z160 68)⟩,⟨(R Z938 u27 27),(R (R Z5156 u106 106) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z1802 103),Z6226,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2726 53),Z7050,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4153,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1114,(R (R Z5378 u106 106) u120 120),Z1114,Z1114⟩,⟨Z1975,(R Z6436 u46 46),Z1975,Z1975⟩,⟨(R u121 Z2935 121),(R Z7244 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4587 u106 106) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1294,(R (R Z5544 u106 106) u112 112),Z1294,Z1294⟩,⟨Z2220,Z6634,Z2220,Z2220⟩,⟨Z3359,Z7428,Z3359,Z3359⟩⟩,⟨⟨Z739,(R (R (R (R Z4965 u15 15) u27 27) u91 91) u127 127),Z739,Z739⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5998,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2472,(R Z6852 u46 46),Z2472,Z2472⟩,⟨Z3586,Z7573,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7641,(R u1 Z18 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z5031 u15 15),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6078,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2585 u58 58),Z6911,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u1 Z193 1),Z3876,(R Z7799 u46 46),(R u1 Z193 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z6298,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),Z7112,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4277,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1147,(R (R Z5422 u27 27) u91 91),Z1147,Z1147⟩,⟨(R u103 Z2026 103),Z6502,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z3039 121),Z7280,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4670 u112 112) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1337,(R (R Z5754 u106 106) u112 112),Z1337,Z1337⟩,⟨Z2247,(R Z6692 u46 46),Z2247,Z2247⟩,⟨Z3424,(R Z7464 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,Z7673,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z849 65),Z5076,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6142,Z1712,Z1712⟩,⟨Z2623,(R Z6955 u46 46),Z2623,Z2623⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4062 u15 15) u27 27) u91 91),(R Z7844 u46 46),(R Z254 u14 14)⟩,⟨(R u53 Z1027 53),(R Z5288 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6334 u46 46),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2806,(R Z7159 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4349 u27 27) u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1177,(R (R (R (R Z5466 u27 27) u91 91) u106 106) u112 112),Z1177,Z1177⟩,⟨(R u57 Z2086 57),Z6548,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7337,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4915 u15 15),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1447,(R Z5810 u127 127),Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),Z6781,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,Z7506,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3762,Z7710,(R u4 Z143 4)⟩,⟨Z897,Z5103,Z897,Z897⟩,⟨(R Z1763 u106 106),Z6190,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2689,(R Z7005 u46 46),Z2689,Z2689⟩⟩,⟨⟨(R u103 Z322 103),(R (R Z4108 u15 15) u120 120),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1087,(R Z5330 u106 106),Z1087,Z1087⟩,⟨Z1962,(R Z6386 u46 46),Z1962,Z1962⟩,⟨(R Z2885 u64 64),Z7204,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4491,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1219 96),(R (R (R Z5489 u27 27) u91 91) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,Z6592,Z2189,Z2189⟩,⟨Z3319,Z7405,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z698 78),(R Z4944 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1500,Z5958,Z1500,Z1500⟩,⟨Z2404,Z6823,Z2404,Z2404⟩,⟨Z3546,(R Z7535 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,Z7756,(R u68 Z164 68)⟩,⟨Z944,(R Z5161 u120 120),Z944,Z944⟩,⟨Z1815,Z6238,Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z7071,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4171,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1118,Z5384,Z1118,Z1118⟩,⟨(R u103 Z2007 103),Z6450,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u121 Z2939 121),Z7250,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4594 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1305,(R Z5552 u112 112),Z1305,Z1305⟩,⟨Z2225,Z6646,Z2225,Z2225⟩,⟨Z3376,Z7432,Z3376,Z3376⟩⟩,⟨⟨Z745,(R Z4973 u15 15),Z745,Z745⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z6010,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R Z2479 u64 64),(R Z6865 u46 46),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3596,Z7585,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R Z7648 u46 46),(R u65 Z24 65)⟩,⟨(R u78 Z786 78),(R (R (R Z5041 u15 15) u112 112) u127 127),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6094,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2602,Z6920,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z208 65),Z3880,Z7806,(R u65 Z208 65)⟩,⟨(R u68 Z999 68),(R (R Z5216 u27 27) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z6308,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7124 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4295,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1154,(R (R Z5426 u27 27) u91 91),Z1154,Z1154⟩,⟨Z2030,Z6514,Z2030,Z2030⟩,⟨(R u124 Z3086 124),(R Z7288 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4690 u127 127),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1394,(R (R (R Z5773 u106 106) u112 112) u127 127),Z1394,Z1394⟩,⟨(R Z2265 u60 60),Z6704,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3430,Z7471,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R Z7678 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z864,(R Z5084 u120 120),Z864,Z864⟩,⟨Z1726,(R Z6154 u46 46),Z1726,Z1726⟩,⟨Z2646,(R Z6967 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z269 78),(R Z4076 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u53 Z1043 53),(R Z5303 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,Z6342,Z1924,Z1924⟩,⟨(R u53 Z2817 53),(R Z7167 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4366 u27 27) u91 91) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1181,(R (R Z5473 u27 27) u91 91),Z1181,Z1181⟩,⟨(R u57 Z2102 57),(R Z6554 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7366 u46 46),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4922 u15 15) u27 27) u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1470 u61 61),(R (R Z5822 u112 112) u127 127),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2328,Z6798,Z2328,Z2328⟩,⟨Z3495,Z7510,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3780,(R Z7727 u46 46),(R u4 Z147 4)⟩,⟨Z905,(R Z5111 u120 120),Z905,Z905⟩,⟨(R Z1788 u39 39),Z6206,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2700 124),(R Z7027 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z334,(R (R Z4120 u15 15) u127 127),Z334,Z334⟩,⟨Z1098,(R Z5336 u120 120),Z1098,Z1098⟩,⟨Z1966,Z6406,Z1966,Z1966⟩,⟨(R u57 Z2927 57),Z7224,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4510 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5495 u27 27) u91 91) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6606,Z2198,Z2198⟩,⟨Z3331,Z7411,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4954 u15 15) u27 27) u91 91),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u62 Z1518 62),Z5972,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u103 Z2438 103),Z6829,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3563,Z7555,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R Z7763 u46 46),(R u68 Z168 68)⟩,⟨(R Z964 u91 91),(R Z5171 u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),Z6254,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z7078 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4186 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1124,(R Z5396 u127 127),Z1124,Z1124⟩,⟨(R u103 Z2011 103),Z6462,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u121 Z2943 121),Z7254,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4608 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1314 u58 58),(R Z5562 u120 120),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2232,(R Z6658 u46 46),Z2232,Z2232⟩,⟨Z3384,Z7441,Z3384,Z3384⟩⟩,⟨⟨Z749,(R (R Z4995 u15 15) u112 112),Z749,Z749⟩,⟨(R u96 Z1582 96),Z6020,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6874 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3620,Z7595,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3637,Z7620,(R u1 Z10 1)⟩,⟨Z754,(R (R (R Z5017 u15 15) u106 106) u120 120),Z754,Z754⟩,⟨(R u96 Z1637 96),Z6046,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6889,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3854,(R Z7783 u46 46),(R u68 Z173 68)⟩,⟨Z970,(R Z5186 u127 127),Z970,Z970⟩,⟨(R u4 Z1836 4),Z6272,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),Z7089,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z384,(R Z4250 u127 127),Z384,Z384⟩,⟨Z1129,Z5403,Z1129,Z1129⟩,⟨(R u103 Z2018 103),(R Z6480 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2981 121),(R Z7268 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z619,(R Z4636 u120 120),Z619,Z619⟩,⟨Z1322,(R Z5576 u127 127),Z1322,Z1322⟩,⟨Z2237,Z6668,Z2237,Z2237⟩,⟨Z3412,(R Z7449 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,Z7660,(R u65 Z30 65)⟩,⟨(R u96 (R u78 Z798 78) 96),(R (R Z5058 u27 27) u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1680,Z6122,Z1680,Z1680⟩,⟨Z2610,Z6935,Z2610,Z2610⟩⟩,⟨⟨Z225,Z3885,Z7824,Z225⟩,⟨(R u68 Z1010 68),(R Z5234 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),Z6318,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),Z7135,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z436,(R (R (R Z4330 u27 27) u91 91) u106 106),Z436,Z436⟩,⟨Z1163,(R (R Z5446 u27 27) u91 91),Z1163,Z1163⟩,⟨(R Z2053 u39 39),Z6533,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u124 Z3092 124),Z7305,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z641,(R Z4905 u15 15),Z641,Z641⟩,⟨(R u96 Z1431 96),Z5790,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u124 Z2278 124),Z6734,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3470,Z7480,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,Z7692,(R u4 (R u1 Z90 1) 4)⟩,⟨Z882,(R (R Z5093 u27 27) u91 91),Z882,Z882⟩,⟨Z1739,Z6164,Z1739,Z1739⟩,⟨Z2662,Z6979,Z2662,Z2662⟩⟩,⟨⟨(R Z304 u39 39),(R Z4091 u15 15),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u117 Z1062 117),(R (R Z5319 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1946 u46 46),Z6361,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7190,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z520,Z4399,Z520,Z520⟩,⟨(R Z1203 u32 32),(R (R (R Z5480 u27 27) u91 91) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),Z6570,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R Z7388 u46 46),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4930 u15 15) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1485,(R (R Z5839 u112 112) u120 120),Z1485,Z1485⟩,⟨Z2345,Z6806,Z2345,Z2345⟩,⟨Z3505,Z7522,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3794,Z7739,(R u4 Z156 4)⟩,⟨Z915,(R Z5134 u120 120),Z915,Z915⟩,⟨(R u103 Z1796 103),(R Z6220 u46 46),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2721 53),Z7047,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4133,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1105,(R (R Z5375 u106 106) u112 112),Z1105,Z1105⟩,⟨Z1972,Z6426,Z1972,Z1972⟩,⟨(R u121 Z2932 121),Z7236,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4564 u106 106) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1280 121),(R Z5525 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z6620,Z2216,Z2216⟩,⟨Z3353,Z7421,Z3353,Z3353⟩⟩,⟨⟨Z736,(R (R (R Z4960 u15 15) u27 27) u91 91),Z736,Z736⟩,⟨(R u78 Z1534 78),Z5989,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2459,(R Z6844 u46 46),Z2459,Z2459⟩,⟨Z3582,Z7567,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,Z7633,(R u1 Z14 1)⟩,⟨Z758,(R (R Z5028 u15 15) u127 127),Z758,Z758⟩,⟨(R u96 Z1643 96),Z6061,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2576,Z6904,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z180 1),Z3873,(R Z7791 u46 46),(R u1 Z180 1)⟩,⟨(R u4 Z980 4),(R Z5207 u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z6284,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z7105,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4257,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1136,(R (R Z5414 u120 120) u127 127),Z1136,Z1136⟩,⟨(R u103 Z2023 103),Z6494,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z3013 57),Z7275,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4655 u112 112),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1330,(R (R Z5692 u112 112) u127 127),Z1330,Z1330⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,⟨Z3418,(R Z7457 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7667,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z5068,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6130,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6944,Z2620,Z2620⟩⟩,⟨⟨(R Z250 u14 14),(R Z4051 u15 15),(R Z7837 u46 46),(R Z250 u14 14)⟩,⟨(R u68 Z1016 68),(R Z5281 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z6328,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),Z7143,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4343 u27 27) u91 91) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1169,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1169,Z1169⟩,⟨(R u103 Z2060 103),Z6542,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7329,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4912 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u124 Z1436 124),(R (R Z5798 u112 112) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2310,Z6758,Z2310,Z2310⟩,⟨Z3475,Z7499,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3759,(R Z7701 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z892,(R (R Z5097 u27 27) u91 91),Z892,Z892⟩,⟨(R Z1760 u106 106),Z6182,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2667,Z6995,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z316 103),(R Z4098 u15 15),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u117 Z1069 117),(R (R (R Z5323 u27 27) u91 91) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,Z6374,Z1954,Z1954⟩,⟨(R Z2881 u64 64),(R Z7198 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z541,Z4480,Z541,Z541⟩,⟨(R u96 Z1210 96),(R (R (R Z5484 u27 27) u91 91) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6582,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7399,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4936 u15 15) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1497,(R (R Z5859 u120 120) u127 127),Z1497,Z1497⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6815,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3534,Z7528,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3800,Z7751,(R u68 Z161 68)⟩,⟨Z940,Z5157,Z940,Z940⟩,⟨(R u103 Z1803 103),Z6228,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2728 53),Z7051,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4160,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1115,(R (R Z5381 u106 106) u127 127),Z1115,Z1115⟩,⟨Z1976,Z6438,Z1976,Z1976⟩,⟨(R u121 Z2936 121),Z7245,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4588 u106 106) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1299,(R (R Z5547 u106 106) u120 120),Z1299,Z1299⟩,⟨Z2221,(R Z6638 u46 46),Z2221,Z2221⟩,⟨Z3372,Z7429,Z3372,Z3372⟩⟩,⟨⟨Z742,(R Z4970 u15 15),Z742,Z742⟩,⟨(R u78 Z1543 78),Z6002,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6853,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3589,(R Z7574 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7643,(R u65 Z20 65)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5032 u15 15) u120 120),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6082,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2598,(R Z6913 u46 46),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z202 65),Z3877,Z7801,(R u65 Z202 65)⟩,⟨(R u4 Z987 4),(R (R Z5213 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z6302,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),Z7113,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4287 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1150,(R (R Z5423 u27 27) u91 91),Z1150,Z1150⟩,⟨(R u103 Z2027 103),Z6506,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7281,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4672 u112 112) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1338,(R Z5755 u106 106),Z1338,Z1338⟩,⟨Z2249,(R Z6694 u46 46),Z2249,Z2249⟩,⟨Z3425,Z7466,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,(R Z7674 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),Z5080,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,Z6146,Z1718,Z1718⟩,⟨Z2634,Z6961,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4063 u15 15) u27 27) u91 91),Z7846,(R u78 Z262 78)⟩,⟨(R u53 Z1032 53),(R Z5292 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6336 u46 46),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2807 53),Z7161,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4354 u27 27) u91 91) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1178,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1178,Z1178⟩,⟨(R u57 Z2089 57),Z6549,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7339 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4916 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1450,(R (R Z5813 u120 120) u127 127),Z1450,Z1450⟩,⟨(R (R Z2320 u46 46) u61 61),Z6787,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,Z7507,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3763,Z7715,(R u4 Z144 4)⟩,⟨Z899,Z5106,Z899,Z899⟩,⟨(R Z1764 u106 106),Z6193,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2690 u60 60),(R Z7012 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4117 u15 15) u127 127),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1088,Z5331,Z1088,Z1088⟩,⟨Z1963,Z6390,Z1963,Z1963⟩,⟨(R u57 Z2920 57),Z7209,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4494,Z546,Z546⟩,⟨(R u96 Z1222 96),(R (R (R (R Z5490 u27 27) u91 91) u112 112) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z6594,Z2194,Z2194⟩,⟨Z3321,(R Z7407 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4945 u15 15) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1505,Z5962,Z1505,Z1505⟩,⟨Z2407,Z6824,Z2407,Z2407⟩,⟨Z3547,Z7536,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R Z7759 u46 46),(R u68 Z165 68)⟩,⟨Z947,(R Z5164 u127 127),Z947,Z947⟩,⟨Z1818,Z6242,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z7072,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4175 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1119,(R Z5389 u127 127),Z1119,Z1119⟩,⟨(R u103 Z2008 103),Z6453,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u121 Z2940 121),Z7251,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4600,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1310 u58 58),(R Z5555 u120 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2226,Z6648,Z2226,Z2226⟩,⟨Z3378,Z7434,Z3378,Z3378⟩⟩,⟨⟨Z746,(R Z4974 u15 15),Z746,Z746⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z6014 u46 46),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6866,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3606,Z7586,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,Z7649,(R u65 Z25 65)⟩,⟨(R u96 (R u78 Z787 78) 96),(R Z5042 u15 15),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6110,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2606,Z6923,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z212 65),Z3881,Z7810,(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),(R (R Z5217 u27 27) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z6309,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),Z7126,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4311 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1156,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1156,Z1156⟩,⟨Z2044,(R Z6518 u46 46),Z2044,Z2044⟩,⟨(R u124 Z3087 124),Z7290,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4708 u127 127),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5778 u106 106) u127 127),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2266 u60 60),Z6716,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3441,Z7472,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,Z7679,(R u68 (R u65 Z64 65) 68)⟩,⟨Z869,(R Z5087 u127 127),Z869,Z869⟩,⟨Z1729,(R Z6156 u46 46),Z1729,Z1729⟩,⟨Z2648,Z6971,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4084 u15 15) u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u117 Z1053 117),(R Z5306 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,Z6344,Z1928,Z1928⟩,⟨(R u53 Z2819 53),(R Z7168 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,(R (R (R Z4367 u27 27) u91 91) u127 127),Z493,Z493⟩,⟨Z1182,(R (R (R Z5474 u27 27) u91 91) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6557,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7367,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4923 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1471 u61 61),Z5823,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2334,Z6799,Z2334,Z2334⟩,⟨Z3498,Z7512,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,(R Z7728 u46 46),(R u4 Z152 4)⟩,⟨Z908,(R Z5114 u127 127),Z908,Z908⟩,⟨Z1789,Z6210,Z1789,Z1789⟩,⟨(R u124 Z2701 124),(R Z7031 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4125,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1100,(R Z5339 u127 127),Z1100,Z1100⟩,⟨Z1968,Z6409,Z1968,Z1968⟩,⟨(R u57 Z2928 57),Z7227,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4511 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5498 u27 27) u91 91) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2200,Z6610,Z2200,Z2200⟩,⟨Z3337,Z7416,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R (R Z4956 u15 15) u27 27) u91 91) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1527 96),Z5974,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2440,(R Z6835 u46 46),Z2440,Z2440⟩,⟨Z3566,(R Z7557 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R Z7772 u46 46),(R u68 Z169 68)⟩,⟨Z966,(R Z5173 u112 112),Z966,Z966⟩,⟨(R u4 Z1828 4),Z6258,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z7080,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4187 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1125,(R Z5397 u112 112),Z1125,Z1125⟩,⟨(R u103 Z2012 103),Z6466,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2944 121),Z7255,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4617 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1316,(R Z5565 u127 127),Z1316,Z1316⟩,⟨Z2233,(R Z6660 u46 46),Z2233,Z2233⟩,⟨Z3385,Z7442,Z3385,Z3385⟩⟩,⟨⟨Z750,(R Z4997 u15 15),Z750,Z750⟩,⟨(R u96 Z1587 96),Z6022,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6875,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3621,(R Z7601 u46 46),Z3621,Z3621⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32423 ok32423)
