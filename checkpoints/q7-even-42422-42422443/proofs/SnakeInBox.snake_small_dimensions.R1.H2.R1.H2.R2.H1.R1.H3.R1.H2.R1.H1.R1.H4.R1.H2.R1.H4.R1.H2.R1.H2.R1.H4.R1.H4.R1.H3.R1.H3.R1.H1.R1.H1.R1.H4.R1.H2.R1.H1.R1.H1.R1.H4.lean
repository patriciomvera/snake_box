import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30828 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 94566925828124) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 1026907583170396190) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 792710508485935116) (lf 13893197963) (lf 13893197963)) (node (lf 16040730801) (lf 855787293360242710) (lf 16040730801) (lf 16040730801))) (node (node (lf 11476885643) (lf 963865986829303854) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994343) (lf 954857684640301100) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726246480931749908) (lf 1022424879901212728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753059381432) (lf 91270203293734) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 46731190542357) (lf 1026938371710943318) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 1035923578652721198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 882808890453426188) (lf 68725718556701) (lf 68725718556701)) (node (lf 3244315) (lf 8560118003799113007142) (lf 3244315) (lf 3244315))) (node (node (lf 52231030431771) (lf 138546787041308) (lf 52231030431771) (lf 52231030431771)) (node (lf 21475344440) (lf 8486529196882861523002) (lf 21475344440) (lf 21475344440)) (node (lf 1908967) (lf 140747018584078) (lf 1908967) (lf 1908967)) (node (lf 3342673) (lf 7305793463174249873470) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 9060483100) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 86867861667870) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534087) (lf 1022413882503069718) (lf 52232104534087) (lf 52232104534087)) (node (lf 974965) (lf 1044917583902130198) (lf 974965) (lf 974965))) (node (node (lf 81604190059559036492267526) (lf 138547391594550) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 9371900847131911159852) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641372183) (lf 140752723673156) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 140749837697080) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532435) (lf 1135033558861054054) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916399648923) (lf 6443073590) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690051153) (lf 8117540246923703418892) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375405) (lf 990895283926433840) (lf 3375405) (lf 3375405))) (node (node (lf 105014032031887) (lf 138546787221532) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377182403) (lf 1035945568885194828) (lf 125908377182403) (lf 125908377182403)) (node (lf 614443) (lf 990879888884596756) (lf 614443) (lf 614443)) (node (lf 3318163) (lf 972886377472131142) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 86867861291013) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 9298122870339612098590) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416623758) (lf 124807724400708) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1728691) (lf 8117315074638915878938) (lf 1728691) (lf 1728691))) (node (node (lf 1140973581) (lf 1135009369605242938) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 927837185984872494) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348821) (lf 846754804666581004) (lf 53332287348821) (lf 53332287348821)) (node (lf 3416479) (lf 140750240350270) (lf 3416479) (lf 3416479))) (node (node (lf 14563877015) (lf 1144001175226662940) (lf 14563877015) (lf 14563877015)) (node (lf 4228341815) (lf 1135024762163740726) (lf 4228341815) (lf 4228341815)) (node (lf 57731139018789) (lf 103364831592462) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 1153049059767681072) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 125351037239324) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 9371909873022863589454) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693613) (lf 8117423157731438084116) (lf 7315693613) (lf 7315693613)) (lf 3309929))) (node (node (node (lf 1384593) (lf 837764097751072812) (lf 1384593) (lf 1384593)) (node (lf 103915728511141) (lf 837764092583657516) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916739) (lf 140752723410980) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 8117540254620284813338) (lf 17114783959) (lf 17114783959))) (node (node (lf 7674638256168252850316) (lf 1026933973664432206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685090981) (lf 954858784151928878) (lf 12685090981) (lf 12685090981)) (node (lf 14832722075) (lf 747685508469276684) (lf 14832722075) (lf 14832722075)) (node (lf 3244303) (lf 140752253616220) (lf 3244303) (lf 3244303))) (node (node (lf 12550627475) (lf 927837185984806940) (lf 12550627475) (lf 12550627475)) (node (lf 34638307647519) (lf 1144016568389828666) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563297027211302) (lf 7305739393590442262542) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211591) (lf 990896384243367998) (lf 3211591) (lf 3211591))) (node (node (lf 15369347237) (lf 774706003769131038) (lf 15369347237) (lf 15369347237)) (node (lf 7047159881) (lf 1035945568885276758) (lf 7047159881) (lf 7047159881)) (node (lf 7449731119) (lf 792721505414152214) (lf 7449731119) (lf 7449731119)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 8925921308) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 837756397210255390) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 140752723214348) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919729) (lf 140750106050582) (lf 17248919729) (lf 17248919729))) (node (node (lf 24740957921293) (lf 1135002772535476270) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 1035922479140929580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237829) (lf 124809066807384) (lf 121510599237829) (lf 121510599237829)) (node (lf 2072701) (lf 103365905481776) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187332) (lf 125353251864672) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1405154423445192728) (lf 9371981913024715604014) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332690001999) (lf 7674701295563557027852) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359007) (lf 140750106181670) (lf 3359007) (lf 3359007))) (node (node (lf 52231030431759) (lf 954865381221548060) (lf 52231030431759) (lf 52231030431759)) (node (lf 4765294659) (lf 954876376337989708) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 720660612706942996) (lf 15638241481) (lf 15638241481)) (node (lf 3490133) (lf 1153035866567475262) (lf 3490133) (lf 3490133)))) (node (node (node (lf 303109) (lf 138547391594524) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 7896134291938117009438) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465358) (lf 1022425977131155478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974947) (lf 792721505682587674) (lf 974947) (lf 974947))) (node (node (lf 96217938927759) (lf 102263641702458) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 9298122878036193493036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415303) (lf 140752723689542) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 118759873577048) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 963857191877664902) (lf 1144052852877934716) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 102816351084699) (lf 954876376337989686) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517712) (lf 846758103335731214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359023) (lf 7969849220534656024624) (lf 3359023) (lf 3359023))) (node (node (lf 855771900802187406) (lf 1035941170838618140) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1026937276495052932) (lf 126450683084876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941707) (lf 846767999343181844) (lf 1941707) (lf 1941707)) (node (lf 3473761) (lf 990906273539784784) (lf 3473761) (lf 3473761)))) (node (node (node (lf 598057) (lf 1026907585519583262) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 1134993975838244894) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 124809335013468) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564565) (lf 855787293628678170) (lf 7852564565) (lf 7852564565))) (node (node (lf 5435957261) (lf 117656804573260) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1135002771930923054) (lf 3959873587) (lf 3959873587)) (node (lf 12691760790363645214744) (lf 846758103201513484) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178761) (lf 936857584882286662) (lf 3178761) (lf 3178761))) (node (node (lf 12416458905) (lf 94563100622876) (lf 12416458905) (lf 12416458905)) (node (lf 4228309039) (lf 139646433230902) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076771388835266596) (lf 972865489972428814) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 140750106329144) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 1035953265466703900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 9371972923417646891086) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941733) (lf 8117459186528457113620) (lf 1941733) (lf 1941733)) (lf 3506539))) (node (node (node (lf 1646761) (lf 1026915281966759980) (lf 1646761) (lf 1646761)) (node (lf 130304812916909) (lf 963864884029079596) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 1022424878693253158) (lf 14430134419) (lf 14430134419)) (node (lf 17249001657) (lf 747687708834709540) (lf 17249001657) (lf 17249001657))) (node (node (lf 1812127763) (lf 1144027563976278094) (lf 1812127763) (lf 1812127763)) (node (lf 103366442500260) (lf 1144009971320061998) (lf 103366442500260) (lf 103366442500260)) (node (lf 14765605018) (lf 855771899526365196) (lf 14765605018) (lf 14765605018)) (node (lf 3178773) (lf 7010510435711887654948) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069845) (lf 1026916379263352860) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911243935) (lf 8412643141396086767674) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108608413863) (lf 882808890587643918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 1044942878306795588) (lf 3375437) (lf 3375437))) (node (node (lf 88858040197222780681601030) (lf 783713200205316126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 1035953265466703968) (lf 15638012103) (lf 15638012103)) (node (lf 1958063) (lf 882793497961725974) (lf 1958063) (lf 1958063)) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 8926101532) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 837756398552432670) (lf 3825606697) (lf 3825606697)) (node (lf 100344237589254090412032012) (lf 124805308383252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638077617) (lf 855766398881218582) (lf 15638077617) (lf 15638077617))) (node (node (lf 81000833945388945089052676) (lf 8926101558) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 927836087681400876) (lf 97318524510351) (lf 97318524510351)) (node (lf 990910679573217476) (lf 1044959920871243838) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1711436586065690716) (lf 96767761432624) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1237015) (lf 138547525812320) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 954865381221548086) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332689936415) (lf 1153025967607234572) (lf 53332689936415) (lf 53332689936415)) (node (lf 3227941) (lf 855775194974240806) (lf 3227941) (lf 3227941))) (node (node (lf 88521357615255) (lf 1035930175722176540) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624729795) (lf 1144027563506122828) (lf 13624729795) (lf 13624729795)) (node (lf 893027) (lf 738678309751390228) (lf 893027) (lf 893027)) (node (lf 3178841) (lf 1153042463637340222) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1351813) (lf 774706006252159006) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 9298086841542593069086) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 1022424877887946778) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 882793498230161434) (lf 811059) (lf 811059))) (node (node (lf 113811198697611) (lf 963872583764852794) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 1135001672419639340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 124809066037336) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708850118846) (lf 17181409440) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 3825410071) (lf 837756396002066460) (lf 3825410071) (lf 3825410071)) (node (lf 846779546229620890) (lf 1135020364117164086) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401323098192) (lf 7010438366023221690382) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506479) (lf 7674737344151785357360) (lf 3506479) (lf 3506479))) (node (node (lf 88521290481808) (lf 1026937269984591900) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 1144040757645852748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 1153018271562596372) (lf 1958059) (lf 1958059)) (node (lf 3424613) (lf 1153049062452035672) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253511) (lf 1134993976576671774) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786292748) (lf 9371981904228622581790) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396644407632368042000) (lf 1022408385884373028) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800631) (lf 7674701303260138422298) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456911) (lf 138547391594572) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 7822257252446690033710) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 7674521151578461880332) (lf 14564384981) (lf 14564384981)) (node (lf 3293449) (lf 990906277968969808) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 94564442800156) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 1144052852273938486) (lf 8523341871) (lf 8523341871)) (node (lf 1062977070778040516) (lf 140748226936846) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408193) (lf 1153025970560024632) (lf 3408193) (lf 3408193))) (node (node (lf 88255274378863047984037892) (lf 1144040757645852700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 1026937269984690260) (lf 5436416071) (lf 5436416071)) (node (lf 15906676909) (lf 1153042460818767892) (lf 15906676909) (lf 15906676909)) (lf 3359091))) (node (node (node (lf 1812062219) (lf 1135001673023848492) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 1135001672419295276) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972369477) (lf 140752723427366) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248887001) (lf 855774099891798052) (lf 17248887001) (lf 17248887001))) (node (node (lf 14161191059) (lf 116557293027412) (lf 14161191059) (lf 14161191059)) (node (lf 103366442385556) (lf 9298086850338686091310) (lf 103366442385556) (lf 103366442385556)) (node (lf 53332555767885) (lf 990879888347725836) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293461) (lf 140750106165284) (lf 3293461) (lf 3293461))) (node (node (lf 1279072873654468620) (lf 102258474139676) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105015844126878) (lf 8486457139288823463994) (lf 105015844126878) (lf 105015844126878)) (node (lf 8781695141208057757862) (lf 7969849201842958352398) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539277) (lf 140750777450566) (lf 3539277) (lf 3539277))) (node (node (lf 96218610196643) (lf 9297942726354516951070) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564335817) (lf 1144040757645852768) (lf 14564335817) (lf 14564335817)) (node (lf 17114718415) (lf 87970997321750) (lf 17114718415) (lf 17114718415)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 116557158711324) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 9371783745845017919518) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 1022424877485293588) (lf 1695823) (lf 1695823)) (node (lf 1071986469257216176) (lf 882787996645490710) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 94567463469188) (lf 9060483126) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015240155279) (lf 9371873825534146887724) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 1022435875822960708) (lf 1761367) (lf 1761367)) (node (lf 139104127525053) (lf 936849888300892216) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84023517546404981246148614) (lf 1135032459349426276) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 1135009369000722486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418591) (lf 1153029266142167052) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227943) (lf 8560118009296671146032) (lf 3227943) (lf 3227943))) (node (node (lf 105014166282391) (lf 117653516156956) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 1035944469373550668) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 103364831641620) (lf 909411) (lf 909411)) (node (lf 3293529) (lf 8560226106682844512324) (lf 3293529) (lf 3293529)))) (node (node (node (lf 319495) (lf 927828393717252126) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 8486457123895660675102) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416656582) (lf 124806382223408) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023635) (lf 87971265757210) (lf 2023635) (lf 2023635))) (node (node (lf 7600842263877932630150) (lf 1026922978548154426) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11215841098488869093392) (lf 9371972904725949218860) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076770979996205891734) (lf 17180680286) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249067261) (lf 972881983854805054) (lf 17249067261) (lf 17249067261))) (node (node (lf 5973155865) (lf 963857187447488540) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021037) (lf 1144030862041055286) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 8117261024846317568014) (lf 1892579) (lf 1892579)) (node (lf 3326257) (lf 1153035865627951152) (lf 3326257) (lf 3326257))) (node (node (lf 10805772432) (lf 117654187327516) (lf 10805772432) (lf 10805772432)) (node (lf 127007083520195) (lf 963883576398102606) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986468854513834) (lf 990895282047385620) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3408231))) (node (node (node (lf 1253509) (lf 783720902088310828) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 783720898263105580) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1022424878559035428) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 1153025968546758682) (lf 2089207) (lf 2089207))) (node (node (lf 14026940557) (lf 963883578881130574) (lf 14026940557) (lf 14026940557)) (node (lf 12416606357) (lf 8486340039101441851438) (lf 12416606357) (lf 12416606357)) (node (lf 14564368537) (lf 7010456379322219577356) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 118757993988184) (lf 3244301) (lf 3244301))) (node (node (lf 10671579283) (lf 1144008871808172060) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 102261024456762) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 7305703364793423233038) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1153042463234687032) (lf 3547567) (lf 3547567))) (node (node (lf 11611185315) (lf 774706002426953758) (lf 11611185315) (lf 11611185315)) (node (lf 5973286981) (lf 9371972926716181774420) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 8117261029244364079126) (lf 7449927759) (lf 7449927759)) (lf 3252619))) (node (node (node (lf 13624254603) (lf 95666571755566) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 837764095133827116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 1044959919931719728) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753999036632) (lf 828753601639153702) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12013756563) (lf 1144030862511161428) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 9371900848231422787630) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555702301) (lf 8117360102938608271372) (lf 53332555702301) (lf 53332555702301)) (node (lf 3277079) (lf 6789194543922755797030) (lf 3277079) (lf 3277079))) (node (node (lf 34636696870935) (lf 117653515976732) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650795946142) (lf 1026922976333529146) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731273498697) (lf 1153035863346249742) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457359) (lf 140752253845596) (lf 3457359) (lf 3457359))) (node (node (lf 8486285992611741450374) (lf 927828389891850270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 9372081023002843512934) (lf 1663051) (lf 1663051)) (node (lf 16040927441) (lf 7305658333195195957270) (lf 16040927441) (lf 16040927441)) (lf 3506559))))) (node (node (node (node (node (lf 286731) (lf 94567060045852) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 1035914782559354910) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 1022418279878557708) (lf 1663171) (lf 1663171)) (node (lf 17248919785) (lf 891816090379272214) (lf 17248919785) (lf 17248919785))) (node (node (lf 13624369291) (lf 95666572099630) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 963864884029259820) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237843) (lf 140752723574840) (lf 121510599237843) (lf 121510599237843)) (node (lf 1024123) (lf 1044926383753330726) (lf 1024123) (lf 1024123))) (node (node (lf 10182728842672787832836) (lf 1135024762768031830) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730988573316399126) (lf 1135002771931267118) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718491165) (lf 990895281510514700) (lf 68725718491165) (lf 68725718491165)) (node (lf 3277083) (lf 1153022670817132582) (lf 3277083) (lf 3277083))) (node (node (lf 34636696838159) (lf 139646432886812) (lf 34636696838159) (lf 34636696838159)) (node (lf 21475344432) (lf 9371972912422530613306) (lf 21475344432) (lf 21475344432)) (node (lf 15638257865) (lf 720658413683654676) (lf 15638257865) (lf 15638257865)) (node (lf 3375445) (lf 7969876249829001691198) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 125353251864604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1134993975838081054) (lf 15637749925) (lf 15637749925)) (node (lf 52232104501263) (lf 124807187447830) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 140747555454998) (lf 958563) (lf 958563))) (node (node (lf 81605370651179753903570950) (lf 139646903238710) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 963864884700430380) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 1022431477910601798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529118) (lf 104466222415934) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 711652314142883974) (lf 1144040758115811430) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399583387) (lf 125351037075510) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690018385) (lf 990868890144440332) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 103365904941104) (lf 3391789) (lf 3391789))) (node (node (lf 105014031999119) (lf 139646433067036) (lf 105014031999119) (lf 105014031999119)) (node (lf 954873085387358340) (lf 1135024762163740748) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 109412288176133264657432618) (lf 87970863104020) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342687) (lf 140750776680518) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1630343) (lf 86870344859678) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 9371909846634584522782) (lf 12550758563) (lf 12550758563)) (node (lf 1071970524325265550) (lf 124807858618438) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 135255098540210) (lf 8117360110635189665818) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473615) (lf 1135009369739460666) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 963865983540707374) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 8117206980551277395980) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 972885282389688388) (lf 3514795) (lf 3514795))) (node (node (lf 10805780629) (lf 783720896249823260) (lf 10805780629) (lf 10805780629)) (node (lf 4228341807) (lf 125351037239350) (lf 4228341807) (lf 4228341807)) (node (lf 64328208785445) (lf 855771899660582926) (lf 64328208785445) (lf 64328208785445)) (node (lf 3391803) (lf 855787295641944120) (lf 3391803) (lf 3391803))) (node (node (lf 11476983971) (lf 126450683084828) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 1035941170838765646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 855765299369590804) (lf 8389501005) (lf 8389501005)) (lf 3359083))) (node (node (node (lf 1646737) (lf 94566926090284) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 94563100704812) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1022413883576811558) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 990876586725834778) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1035941172919189582) (lf 1204243) (lf 1204243)) (node (lf 12685090965) (lf 963865983540887598) (lf 12685090965) (lf 12685090965)) (node (lf 14161633435) (lf 792721504743063564) (lf 14161633435) (lf 14161633435)) (node (lf 3260687) (lf 127554087092318) (lf 3260687) (lf 3260687))) (node (node (lf 12550627467) (lf 954858784151683100) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672815) (lf 7822347331036307374138) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777095) (lf 7674674275065304383502) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 1044939579771912254) (lf 3227975) (lf 3227975))) (node (node (lf 8412490009117514285188) (lf 8412490003615593103390) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 1135024762163822678) (lf 13490512069) (lf 13490512069)) (node (lf 1958119) (lf 828750302433181718) (lf 1958119) (lf 1958119)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 9060139036) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 7600896314765679738910) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140365) (lf 124805308334094) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906513073) (lf 7231979443291280621590) (lf 15906513073) (lf 15906513073))) (node (node (lf 42333143965709) (lf 1144009971790233646) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 1144008871808434220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510599237781) (lf 127558584074344) (lf 121510599237781) (lf 121510599237781)) (node (lf 14020088513050675347548) (lf 855780696961564720) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14295408787) (lf 125353386082400) (lf 14295408787) (lf 14295408787)) (node (lf 1515689) (lf 9372080992216517935150) (lf 1515689) (lf 1515689)) (node (lf 69825498701911) (lf 7969849200743446724620) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408159) (lf 7231979452087373643814) (lf 3408159) (lf 3408159))) (node (node (lf 10551960982613777399830) (lf 963872580610506780) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13356277955) (lf 113256140750924) (lf 13356277955) (lf 13356277955)) (node (lf 1908937) (lf 6789095454835348815892) (lf 1908937) (lf 1908937)) (node (lf 3359063) (lf 972881979425620030) (lf 3359063) (lf 3359063)))) (node (node (node (lf 565253) (lf 138547525812252) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 927828391100006430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929432590) (lf 1022435872735952918) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974931) (lf 828750302701617178) (lf 974931) (lf 974931))) (node (node (lf 113810124972175) (lf 927843786745823290) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781442908838841073806) (lf 9371909854331165917228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 124808529166416) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 120958896832604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 963857191810515078) (lf 774706000279355420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 855787295844221098) (lf 963883575726948406) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401457348696) (lf 8117234003248553295886) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408175) (lf 855780692532379696) (lf 3408175) (lf 3408175))) (node (node (lf 855771900802154638) (lf 1135020364117164060) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1026937276696404100) (lf 138546787385420) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941675) (lf 8117315071340380995604) (lf 1941675) (lf 1941675)) (node (lf 3490145) (lf 140751447769168) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869320014184452) (lf 1035914784640122910) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 1144001175227203614) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 15235022942) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 990895282450038810) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 9060483148) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 1144009971319881774) (lf 1532083) (lf 1532083)) (node (lf 12691792317210438467608) (lf 666609716973174796) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211529) (lf 990900780410830918) (lf 3211529) (lf 3211529))) (node (node (lf 14563942553) (lf 927836086473162780) (lf 14563942553) (lf 14563942553)) (node (lf 4228309023) (lf 1035953265466703926) (lf 4228309023) (lf 4228309023)) (node (lf 130307766132933) (lf 990879888481943566) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 7674701319752812838968) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 1135032458745249820) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 9298194954321929224270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2072813) (lf 8117504222524730900500) (lf 2072813) (lf 2072813)) (lf 3539307))) (node (node (node (lf 7379454317793767374980) (lf 1026915282100977708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 94564442882092) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728707) (lf 1022431475763118118) (lf 1728707) (lf 1728707)) (node (lf 16577798361) (lf 792723705108496420) (lf 16577798361) (lf 16577798361))) (node (node (lf 10134659219) (lf 1144027564110495822) (lf 10134659219) (lf 10134659219)) (node (lf 103366442500244) (lf 7896134300734210031662) (lf 103366442500244) (lf 103366442500244)) (node (lf 120960373571738) (lf 882793497290637324) (lf 120960373571738) (lf 120960373571738)) (node (lf 3195157) (lf 1153018272636338212) (lf 3195157) (lf 3195157))) (node (node (lf 51129237069837) (lf 1035923578652311580) (lf 51129237069837) (lf 51129237069837)) (node (lf 140200551866543) (lf 8486430117691059191866) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 972880883135217678) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391821) (lf 140750643232836) (lf 3391821) (lf 3391821))) (node (node (lf 88859811084653856798556166) (lf 6862972508620426952734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 1135032458745249888) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 891800697216483350) (lf 17114718439) (lf 17114718439)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 9060319260) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 8412553054010376405022) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 1022407285298987028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248690353) (lf 1153025968278323222) (lf 17248690353) (lf 17248690353))) (node (node (lf 81000834017453136398098436) (lf 116557158711350) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015240155303) (lf 8412643133699505373228) (lf 105015240155303) (lf 105015240155303)) (node (lf 990910679573217428) (lf 140752723623998) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 14020088513050675347548) (lf 140749300826160) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 47832447049751) (lf 139646903238752) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 102261024309302) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 7305793435686459179020) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260709) (lf 1153025969352065062) (lf 3260709) (lf 3260709))) (node (node (lf 88521357615247) (lf 1135009369000722460) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161600707) (lf 963886874261880908) (lf 14161600707) (lf 14161600707)) (node (lf 1007725) (lf 747685509006147604) (lf 1007725) (lf 1007725)) (node (lf 3211609) (lf 140750239809598) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1613957) (lf 774706006386376734) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 9371873817837565493278) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967751) (lf 1044959918455324698) (lf 131405666967751) (lf 131405666967751)) (node (lf 679987) (lf 891800697484918810) (lf 679987) (lf 679987))) (node (node (lf 113811198828687) (lf 963872583899070522) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 1144008871808598060) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068102) (lf 1044959922616074328) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140754603131070) (lf 882809991307231294) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 5972893719) (lf 86866519113756) (lf 5972893719) (lf 5972893719)) (node (lf 855786745484361882) (lf 1144027563506122806) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 827491) (lf 1153003977508569102) (lf 827491) (lf 827491)) (node (lf 3178801) (lf 891809489551409200) (lf 3178801) (lf 3178801))) (node (node (lf 10805821592) (lf 1035944469373550620) (lf 10805821592) (lf 10805821592)) (node (lf 98531217821732469624815622) (lf 1144052852273938508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 8117396136133673811988) (lf 1859787) (lf 1859787)) (lf 3457381))) (node (node (node (lf 1384583) (lf 1144001175697211422) (lf 1384583) (lf 1384583)) (node (lf 11068532857727317475340) (lf 9372080983420424912926) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448521) (lf 1022418281489170468) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 7969849208440028119066) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940559) (lf 139646903238732) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 7896044228741662457902) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 8117243009348296425484) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 114359947477072) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 1026915279751708700) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 927843783054819386) (lf 8523341855) (lf 8523341855)) (node (lf 1062977070778040484) (lf 846767998940528654) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3440961) (lf 7674737348549831868472) (lf 3440961) (lf 3440961))) (node (node (lf 10773348921001831055364) (lf 1144052852273938460) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 1035944469373648980) (lf 5973286983) (lf 5973286983)) (node (lf 16980484269) (lf 140747421237268) (lf 16980484269) (lf 16980484269)) (lf 3391859))) (node (node (node (lf 9597722763) (lf 1144008872278605868) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1144008871808253996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 46734814781461) (lf 1022418282294476848) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248886969) (lf 990882088713158692) (lf 17248886969) (lf 17248886969))) (node (node (lf 10403111059) (lf 1026937272199315540) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796967) (lf 9371873826633658515502) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 87970326233100) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162391) (lf 1153025969217847332) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873654419468) (lf 5100716060) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 139650796044462) (lf 9371900854828492554298) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076843046387410583718) (lf 855762000834707470) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359055) (lf 140751448539216) (lf 3359055) (lf 3359055))) (node (node (lf 127005338443943) (lf 9371729702649489375262) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077641) (lf 1144052852273938528) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 1044923084547358742) (lf 17114718383) (lf 17114718383)) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 117656670355484) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 927828389892030494) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784583) (lf 1022435872601735188) (lf 52232238784583) (lf 52232238784583)) (node (lf 1153052362329948336) (lf 1153030366324899862) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 94567664820356) (lf 125353251864630) (lf 94567664820356) (lf 94567664820356)) (node (lf 131404458762415) (lf 7896161321232462676012) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775721031) (lf 1022438074846249028) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754468831452) (lf 972878685319921720) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 84023517546408279848181766) (lf 1144039658604183652) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105016045559987) (lf 1144016568389681206) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364353055) (lf 8117459182130410602508) (lf 69825364353055) (lf 69825364353055)) (node (lf 3260711) (lf 1153022671488221232) (lf 3260711) (lf 3260711))) (node (node (lf 105014166282383) (lf 6443073564) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 1135023662652096588) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 855771900063236116) (lf 909387) (lf 909387)) (node (lf 3342681) (lf 8560262135479863541828) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 954849991347306526) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 9298113863140357341214) (lf 11611234443) (lf 11611234443)) (node (lf 936862535504150670) (lf 124806919094328) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023603) (lf 1044923084815794202) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581174406) (lf 1026922978682372154) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702701) (lf 9371981911925203976236) (lf 11879702701) (lf 11879702701)) (node (lf 1108004270018969750) (lf 17181728862) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249067261) (lf 990896382364319806) (lf 17249067261) (lf 17249067261))) (node (node (lf 10268893333) (lf 86867861291036) (lf 10268893333) (lf 10268893333)) (node (lf 16980091053) (lf 117654187327542) (lf 16980091053) (lf 16980091053)) (node (lf 1859779) (lf 1153006176531857422) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 1153040263674527792) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 1035945568885194780) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 8412679181188222074958) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941613) (lf 140750106034196) (lf 1941613) (lf 1941613)) (lf 3424615))) (node (node (node (lf 1384581) (lf 783720896249823239) (lf 1384581) (lf 1384581)) (node (lf 103915460059301) (lf 783720899605282860) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167571) (lf 1022435873675477028) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 8117450182627737239578) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 963883579015348302) (lf 11879587985) (lf 11879587985)) (node (lf 12685041829) (lf 9297996778346138517550) (lf 12685041829) (lf 12685041829)) (node (lf 977398781112287384) (lf 8117261023746805940236) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260685) (lf 140751985180760) (lf 3260685) (lf 3260685))) (node (node (lf 102815008776331) (lf 95661135872028) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576082975) (lf 1026922976333365306) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273252903) (lf 7674638246268285353998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 140749837156408) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565667) (lf 7600833264370896437278) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 9371981933915436531796) (lf 7047028805) (lf 7047028805)) (node (lf 7449927727) (lf 1153006177068728342) (lf 7449927727) (lf 7449927727)) (lf 3449251))) (node (node (node (lf 10403045515) (lf 837765197128482862) (lf 10403045515) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 8412553061706957799468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995510293) (lf 140752723509296) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753999036600) (lf 103365234393126) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14161240211) (lf 1144030862645379156) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 9298122879135705120814) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 1153018271025725452) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293463) (lf 846773498109362214) (lf 3293463) (lf 3293463))) (node (node (lf 52228882915351) (lf 6442893340) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228325425) (lf 1035930175722487866) (lf 4228325425) (lf 4228325425)) (node (lf 1621353596925313064) (lf 972855591146553358) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3490127) (lf 127555966140510) (lf 3490127) (lf 3490127))) (node (node (lf 1035920284480454790) (lf 954849988058726430) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 124805308317708) (lf 5302231115) (lf 5302231115)) (node (lf 16040927409) (lf 1153012774138593302) (lf 16040927409) (lf 16040927409)) (lf 3539327))))) (node (node (node (node (node (lf 548875) (lf 95666437472284) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 1134993975837900830) (lf 3288670247) (lf 3288670247)) (node (lf 1663115) (lf 1022424876948422668) (lf 1663115) (lf 1663115)) (node (lf 15906709713) (lf 972880883672088598) (lf 15906709713) (lf 15906709713))) (node (node (lf 7453250302387237781643) (lf 1026916381478387758) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 94564443062316) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311307530389) (lf 124807321976894) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040507) (lf 140748629737510) (lf 1040507) (lf 1040507))) (node (node (lf 83418980732527781374738436) (lf 1144031962022789206) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 1144009971320225838) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 103363489021964) (lf 16980353237) (lf 16980353237)) (node (lf 3473693) (lf 855787294433984550) (lf 3473693) (lf 3473693))) (node (node (lf 52228882882575) (lf 102259682131996) (lf 52228882882575) (lf 52228882882575)) (node (lf 21475295280) (lf 9298194943326812946490) (lf 21475295280) (lf 21475295280)) (node (lf 15638257833) (lf 846759203250028564) (lf 15638257833) (lf 15638257833)) (node (lf 3424597) (lf 882809986878046270) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106501) (lf 126452763508764) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 1144001175227039774) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929465414) (lf 1022421579084578838) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958547) (lf 738678310154043418) (lf 958547) (lf 958547))) (node (node (lf 81605370723237347941498886) (lf 139647037456438) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 8412679162496524402732) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038939215151126) (lf 1022435875957178438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529086) (lf 107764757299268) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7895918115861830975622) (lf 1144040758250029158) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 138546787221558) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555800657) (lf 1153042460281896972) (lf 53332555800657) (lf 53332555800657)) (node (lf 3457325) (lf 140750106263600) (lf 3457325) (lf 3457325))) (node (node (lf 720663361889681550) (lf 963883575726948380) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1026930679425286276) (lf 1144031961552699468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 140748226986004) (lf 1958125) (lf 1958125)) (node (lf 3375457) (lf 972891875030270032) (lf 3375457) (lf 3375457)))) (node (node (node (lf 598033) (lf 86867861291015) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 1026907583170740254) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 124808529707088) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 1153018271965249562) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957263) (lf 1144016568860000314) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 95663954509870) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287332377) (lf 720657313635139596) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 990899680899203140) (lf 3547567) (lf 3547567))) (node (node (lf 12416393365) (lf 94561624227868) (lf 12416393365) (lf 12416393365)) (node (lf 4228341791) (lf 126450683084854) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280644) (lf 891800696679612430) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 972880885953790008) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 138546787385372) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 1135020364117311566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 1153025968144105492) (lf 8389500973) (lf 8389500973)) (lf 3391851))) (node (node (node (lf 1384601) (lf 954857687928700972) (lf 1384601) (lf 1384601)) (node (lf 130304007577765) (lf 927836086473244716) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761491) (lf 124807187578918) (lf 1761491) (lf 1761491)) (node (lf 17249001705) (lf 8560280126788628873242) (lf 17249001705) (lf 17249001705))) (node (node (lf 1543675923) (lf 1035941173053407310) (lf 1543675923) (lf 1543675923)) (node (lf 12416491669) (lf 95663954690094) (lf 12416491669) (lf 12416491669)) (node (lf 14765670602) (lf 828750301762093068) (lf 14765670602) (lf 14765670602)) (node (lf 3293455) (lf 17181179998) (lf 3293455) (lf 3293455))) (node (node (lf 837756402512576650) (lf 963865983540641820) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672799) (lf 7896134307331279798330) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407277777063) (lf 828740403070435342) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 140750240579646) (lf 3260743) (lf 3260743))) (node (node (lf 1368103) (lf 9297933719155262193694) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1144031961552781398) (lf 14027399367) (lf 14027399367)) (node (lf 2089199) (lf 103364831658006) (lf 2089199) (lf 2089199)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 102263507337244) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 7822257243650597011486) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 1022421578547707918) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248886993) (lf 7674701301061115166742) (lf 17248886993) (lf 17248886993))) (node (node (lf 42334217805837) (lf 1144009971924451374) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510375) (lf 7822347323339725979692) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311307415701) (lf 17181728956) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065756268) (lf 936845490254381104) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14295441557) (lf 126452897726560) (lf 14295441557) (lf 14295441557)) (node (lf 1515673) (lf 102259682132022) (lf 1515673) (lf 1515673)) (node (lf 53332690001951) (lf 8117423153333391573004) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490079) (lf 7674701309857208188966) (lf 3490079) (lf 3490079))) (node (node (lf 10551960982613777399822) (lf 102261024309276) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13624713411) (lf 1035941170838618188) (lf 13624713411) (lf 13624713411)) (node (lf 1908905) (lf 8117261028144852451348) (lf 1908905) (lf 1908905)) (node (lf 3424599) (lf 1153040264614051902) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155205) (lf 139646903238684) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 8412643126002923978782) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 124804636852246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974899) (lf 103364831690778) (lf 974899) (lf 974899))) (node (node (lf 96217938911371) (lf 927843786880041018) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 1026915279752134700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804250415255) (lf 1044959922079203408) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953151) (lf 12617777246) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1253401) (lf 783713199668314140) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 113256140750902) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585320401457348688) (lf 720658413281001486) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440943) (lf 1153025970023153712) (lf 3440943) (lf 3440943))) (node (node (lf 855771350710796430) (lf 1144027563506122780) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 139646433230924) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 846773496901402644) (lf 1958115) (lf 1958115)) (node (lf 3514795) (lf 990910671586295896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1106053) (lf 1035914784774340638) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 9371972897029367824414) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 127558583844968) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800679) (lf 140750106083354) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731956877) (lf 125353251864652) (lf 9731956877) (lf 9731956877)) (node (lf 1466531) (lf 837765193303277614) (lf 1466531) (lf 1466531)) (node (lf 12691792317210304249880) (lf 720658413146783756) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227913) (lf 108862389338182) (lf 3227913) (lf 3227913))) (node (node (lf 14564139161) (lf 954857684640038940) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 1135032458745249846) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 87970460450830) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 7969849224932702535736) (lf 3350935) (lf 3350935))) (node (node (lf 55528357437477) (lf 1144039658134208540) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 9372081009808703979598) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 8117540251321749930004) (lf 1941677) (lf 1941677)) (lf 3285391))) (node (node (node (lf 1006739467) (lf 1035922481221517356) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 1026915279751790636) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728659) (lf 1022435873809694758) (lf 1728659) (lf 1728659)) (node (lf 16577798329) (lf 828752502127525924) (lf 16577798329) (lf 16577798329))) (node (node (lf 10403094675) (lf 963886877416013908) (lf 10403094675) (lf 10403094675)) (node (lf 101167016476820) (lf 927837187193028654) (lf 101167016476820) (lf 101167016476820)) (node (lf 14094516378) (lf 936836692819181580) (lf 14094516378) (lf 14094516378)) (node (lf 3227925) (lf 103365099634724) (lf 3227925) (lf 3227925))) (node (node (lf 51129237020685) (lf 1135002771930857500) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866527) (lf 9371873833230728282170) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394310) (lf 140750105985038) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457357) (lf 972886383780364358) (lf 3457357) (lf 3457357))) (node (node (lf 88859811120682653817520134) (lf 7600842271570151194654) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 1144039658134208608) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 972865490509299734) (lf 16040911055) (lf 16040911055)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 113258623778844) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 8486340030305348829214) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939107644646129676) (lf 1022408384810631188) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1153052362330144976) (lf 7674728322658879438870) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 774698310208405636) (lf 117656670355510) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 8486430109994477797420) (lf 97318524477583) (lf 97318524477583)) (node (lf 972894631594852500) (lf 1022425980218163268) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1711436585663037532) (lf 103366442352696) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 84022336846697872777953286) (lf 139647037456480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 1026922976333217846) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364418639) (lf 7969876222341210996748) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309861) (lf 1153040263003439142) (lf 3309861) (lf 3309861))) (node (node (lf 105014166282395) (lf 1144016568389681180) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161633475) (lf 116554675683404) (lf 14161633475) (lf 14161633475)) (node (lf 893003) (lf 792721505279934484) (lf 893003) (lf 893003)) (node (lf 3227993) (lf 1153049060707205182) (lf 3227993) (lf 3227993)))) (node (node (node (lf 122887) (lf 783713205506916382) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 954849988864278558) (lf 11745468587) (lf 11745468587)) (node (lf 114912858267791) (lf 124805576917028) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 972865490777735194) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6420178585566483398790) (lf 102263507648570) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719405) (lf 8486529189186280128556) (lf 3288719405) (lf 3288719405)) (node (lf 972895731106496662) (lf 140752723837016) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140754603065534) (lf 891817190561988670) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 3825410069) (lf 927828389891653660) (lf 3825410069) (lf 3825410069)) (node (lf 12685107373) (lf 116554675683382) (lf 12685107373) (lf 12685107373)) (node (lf 843875) (lf 720660612304289806) (lf 843875) (lf 843875)) (node (lf 3244337) (lf 1153030368069730352) (lf 3244337) (lf 3244337))) (node (node (lf 10805821584) (lf 1135023662652096540) (lf 10805821584) (lf 10805821584)) (node (lf 98531217821735768226848774) (lf 954876377143345230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859755) (lf 855787293226024980) (lf 1859755) (lf 1859755)) (lf 3506533))) (node (node (node (lf 1646727) (lf 1144001175831429150) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 783720896786710572) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448465) (lf 124807187562532) (lf 14027448465) (lf 14027448465)) (node (lf 7986798647) (lf 8117423161029972967450) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 139647037456460) (lf 10805715085) (lf 10805715085)) (node (lf 12685090995) (lf 837765194645454894) (lf 12685090995) (lf 12685090995)) (node (lf 14564384921) (lf 720660612170072076) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 140751448309840) (lf 3178765) (lf 3178765))) (node (node (lf 10404098780955983101962) (lf 1035922479140667420) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576148527) (lf 954865381221695546) (lf 34638576148527) (lf 34638576148527)) (node (lf 1044961022799544484) (lf 1153012773601722382) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473729) (lf 891813887597920312) (lf 3473729) (lf 3473729))) (node (node (lf 10773348923201055662084) (lf 774706000950558750) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7047028807) (lf 1135023662652194900) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 720660612841160726) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 10403029131) (lf 1144008872412823596) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 837764093791649836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076869) (lf 1022421580829409328) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248755897) (lf 90170691665956) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013723795) (lf 1035944471454072916) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 954858784957300782) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332555767837) (lf 140748226920460) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211543) (lf 1153040262869221412) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 113254932594716) (lf 1302559) (lf 1302559)) (node (lf 139650796044446) (lf 963872581281824826) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870067985174806694) (lf 1153025967741452302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408207) (lf 118759873036376) (lf 3408207) (lf 3408207))) (node (node (lf 127005338427555) (lf 837756396002263070) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 9371981942711529554020) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 140748227002390) (lf 16040714415) (lf 16040714415)) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 117656804573212) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 954849988058906654) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 1044959918052671508) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362061512880) (lf 8117504223624242528278) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1171471) (lf 126452763508790) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 954857685445673004) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775720983) (lf 124807723860036) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754468831420) (lf 990893083829436472) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 87421443301523) (lf 1144039658134208519) (lf 87421443301523) (lf 87421443301523)) (node (lf 105016045559979) (lf 116553870311478) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393488019486) (lf 8117504218126684389388) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309863) (lf 855787295105073200) (lf 3309863) (lf 3309863))) (node (node (lf 87421577519247) (lf 125351037075484) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926090784102505085681668) (lf 1144030862041055308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909355) (lf 882793497827508244) (lf 909355) (lf 909355)) (node (lf 3244383) (lf 140750642462788) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1171591) (lf 963857190602063902) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 9371900839435329765406) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 15235252384) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859795) (lf 140748227035162) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574514024582) (lf 1035930177802911802) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702697) (lf 9372080991117006307372) (lf 11879702697) (lf 11879702697)) (node (lf 1108003719927611542) (lf 140753059471464) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105599) (lf 104464342827070) (lf 2105599) (lf 2105599))) (node (node (lf 10805780631) (lf 1035914782559158300) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198956) (lf 1026938369496236086) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 747685508603494414) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 1153042462697816112) (lf 3473719) (lf 3473719))) (node (node (lf 2617548835) (lf 1135024762163740700) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 8486466157483194499150) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501029) (lf 7674701299961603538964) (lf 8389501029) (lf 8389501029)) (lf 3457383))) (node (node (node (lf 1646725) (lf 94566925910060) (lf 1646725) (lf 1646725)) (node (lf 95119232770189) (lf 8412499018511429255212) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1022438072698765348) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 8117459189826991996954) (lf 2023639) (lf 2023639))) (node (node (lf 14027071633) (lf 113258623926350) (lf 14027071633) (lf 14027071633)) (node (lf 12685041813) (lf 9371783754641110941742) (lf 12685041813) (lf 12685041813)) (node (lf 14832787659) (lf 693631314737446924) (lf 14832787659) (lf 14832787659)) (node (lf 3162383) (lf 120957017243740) (lf 3162383) (lf 3162383))) (node (node (lf 10671579275) (lf 837765192095219740) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705583) (lf 1035930175722324026) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 792711606051405838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342661) (lf 891817192441036862) (lf 3342661) (lf 3342661))) (node (node (lf 15369281699) (lf 7822194193255813709854) (lf 15369281699) (lf 15369281699)) (node (lf 5973352521) (lf 9372081013107238862932) (lf 5973352521) (lf 5973352521)) (node (lf 8523735119) (lf 738678309885607958) (lf 8523735119) (lf 8523735119)) (lf 3187075))) (node (node (node (lf 11476787339) (lf 95666437718062) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 8486340038001930223660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327135043605) (lf 124807187726392) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753998905528) (lf 855775199403425830) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 7748434236364146507923) (lf 117656670437462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 9371909855430677545006) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718556749) (lf 8117396131735627300876) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326231) (lf 8560081975002093977638) (lf 3326231) (lf 3326231))) (node (node (lf 34636696870927) (lf 125351036895260) (lf 34636696870927) (lf 34636696870927)) (node (lf 175926021652528) (lf 1135009369001033786) (lf 175926021652528) (lf 175926021652528)) (node (lf 15638257893) (lf 1153040261392826382) (lf 15638257893) (lf 15638257893)) (node (lf 3178833) (lf 17181409374) (lf 3178833) (lf 3178833))) (node (node (lf 1035923583082487942) (lf 963857187447685150) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198019) (lf 1022408384273760268) (lf 13893198019) (lf 13893198019)) (node (lf 17248936145) (lf 1153018271696814102) (lf 17248936145) (lf 17248936145)) (lf 86870344319004))))) (node (node (node (node (node (lf 286739) (lf 95666571690012) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 1144001175226859550) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 1044959917515800588) (lf 51132727140421) (lf 51132727140421)) (node (lf 17248919761) (lf 103364160110614) (lf 17248919761) (lf 17248919761))) (node (node (lf 1155085) (lf 1035923580733145134) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 1026915279751970860) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510330785941) (lf 124807724630084) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007675) (lf 828759099197292592) (lf 1007675) (lf 1007675))) (node (node (lf 10182981044251920580612) (lf 1144031962157006934) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825655833) (lf 9371972905825460846638) (lf 3825655833) (lf 3825655833)) (node (lf 16913244372) (lf 140750105968652) (lf 16913244372) (lf 16913244372)) (node (lf 3490077) (lf 972880884745830438) (lf 3490077) (lf 3490077))) (node (node (lf 52231030431767) (lf 927843783054671900) (lf 52231030431767) (lf 52231030431767)) (node (lf 1597507) (lf 9371981919621785370682) (lf 1597507) (lf 1597507)) (node (lf 1908965) (lf 8117243013746342936596) (lf 1908965) (lf 1908965)) (node (lf 3473749) (lf 1153029269497610302) (lf 3473749) (lf 3473749)))) (node (node (node (lf 172037) (lf 126452897726492) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 7822347315643144585246) (lf 15637815465) (lf 15637815465)) (node (lf 100949364581849158054887438) (lf 1022424877619511318) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958515) (lf 747685509408800794) (lf 958515) (lf 958515))) (node (node (lf 96216999387275) (lf 102263507484730) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 8486466138791496826924) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748167) (lf 124807858077766) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902398014) (lf 114361827065936) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 963853893275631750) (lf 1144052852743716988) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 139646433067062) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 720657313769357326) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 7674701315354766327856) (lf 3522861) (lf 3522861))) (node (node (lf 855771900802187414) (lf 113256140750876) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8412670170696942895236) (lf 125351037239372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941731) (lf 846766899831537684) (lf 1941731) (lf 1941731)) (node (lf 3408225) (lf 8560262142076933308496) (lf 3408225) (lf 3408225)))) (node (node (node (lf 598041) (lf 1026907585385365534) (lf 598041) (lf 598041)) (node (lf 6862972516324592599178) (lf 1035914782559698974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523156041) (lf 124809066578008) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566549) (lf 8117396139432208695322) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288473613) (lf 1144016568994218042) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1026916379263418414) (lf 1466419) (lf 1466419)) (node (lf 103971162662587912732344344) (lf 6789068428839538032652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 140750643003460) (lf 3383707) (lf 3383707))) (node (node (lf 14563877013) (lf 837764092583575580) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 138546787385398) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 936836692953399310) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 990895284463304760) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 139646433230876) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1144027563506270286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 8117450179329202356244) (lf 7315497005) (lf 7315497005)) (lf 3457387))) (node (node (node (lf 1646745) (lf 963864887183458348) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 954857684640120876) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 1022421580158320678) (lf 14430134467) (lf 14430134467)) (node (lf 17249001689) (lf 1153042461221421082) (lf 17249001689) (lf 17249001689))) (node (node (lf 1812111379) (lf 1135020364721520718) (lf 1812111379) (lf 1812111379)) (node (lf 12684927125) (lf 1135002771931103278) (lf 12684927125) (lf 12684927125)) (node (lf 14765670554) (lf 103364831576076) (lf 14765670554) (lf 14765670554)) (node (lf 3326223) (lf 140753058922600) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 95663954444316) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216607263) (lf 927843784262795322) (lf 69823216607263) (lf 69823216607263)) (node (lf 135805324288199) (lf 855787292823371790) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 107764756758596) (lf 3342663) (lf 3342663))) (node (node (lf 56628540203047) (lf 9371720695450234617886) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 9372081014206750490710) (lf 14564270279) (lf 14564270279)) (node (lf 1958095) (lf 855771900197453846) (lf 1958095) (lf 1958095)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 102263641554972) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 7896044219945569435678) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 1022424877082640398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248886961) (lf 7969849206241004863510) (lf 17248886961) (lf 17248886961))) (node (node (lf 80999653353768227677749252) (lf 102263507337270) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155307) (lf 7896134299634698403884) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510330671253) (lf 1022424880303865918) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436586065756252) (lf 990888685782925360) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 954846693886673028) (lf 138547391594592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 927843783054671926) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 855760901323079692) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 7969849215037097885734) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777367054) (lf 1026922976333217820) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 14161584323) (lf 1135020364117164108) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 693635712783958036) (lf 909421) (lf 909421)) (node (lf 3490135) (lf 990896377935134782) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1220741) (lf 139647037456412) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 8486430102297896402974) (lf 3154485291) (lf 3154485291)) (node (lf 114912858300615) (lf 124805308432410) (lf 114912858300615) (lf 114912858300615)) (node (lf 811091) (lf 855771900465889306) (lf 811091) (lf 811091))) (node (node (lf 113810124955787) (lf 954865384510095418) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715618958) (lf 1035922479141093420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118211661586583) (lf 140752723771472) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754603131118) (lf 127555966599272) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1677910037) (lf 86865042718748) (lf 1677910037) (lf 1677910037)) (node (lf 855787295844155546) (lf 1026933971449659446) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1585320401457315920) (lf 846759202847375374) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457327) (lf 1153029268558086192) (lf 3457327) (lf 3457327))) (node (node (lf 88521290481808) (lf 116554675683356) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 1135033558256894028) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 8117360107336654782484) (lf 1958091) (lf 1958091)) (node (lf 3375461) (lf 140751984640088) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1187975) (lf 1134993976442454046) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292772) (lf 9298194927933650157598) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502259728) (lf 17181728928) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800663) (lf 7231979445490303877146) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715087) (lf 126452763508812) (lf 10805715087) (lf 10805715087)) (node (lf 1466515) (lf 7600896323561772761134) (lf 1466515) (lf 1466515)) (node (lf 119311441764553) (lf 7231799293808627335180) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260681) (lf 972891879459455056) (lf 3260681) (lf 3260681))) (node (node (lf 7969822190145161576596) (lf 963864884028997660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228243487) (lf 1144039658134208566) (lf 4228243487) (lf 4228243487)) (node (lf 130307497435301) (lf 1044923084010487822) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 855785090578890808) (lf 3375425) (lf 3375425))) (node (node (lf 10773096719422698307588) (lf 1135033558256893980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4899528773) (lf 963886874932985940) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 990873288190951444) (lf 16980484325) (lf 16980484325)) (lf 3482023))) (node (node (node (lf 1812045835) (lf 1035922481355735084) (lf 1812045835) (lf 1812045835)) (node (lf 130303739076749) (lf 1035922479140749356) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1044959919260631078) (lf 1744981) (lf 1744981)) (node (lf 16577667257) (lf 103365100175396) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013707411) (lf 116557158809684) (lf 12013707411) (lf 12013707411)) (node (lf 103366039732372) (lf 8486430111093989425198) (lf 103366039732372) (lf 103366039732372)) (node (lf 1810525) (lf 972865489838211084) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 1044938478649671716) (lf 3277077) (lf 3277077))) (node (node (lf 1279072873654468628) (lf 1144009971319816220) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200551768223) (lf 954865382027067450) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076870068535266394278) (lf 7674701296663068655630) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490125) (lf 108864268386374) (lf 3490125) (lf 3490125))) (node (node (lf 88859811120685952419553286) (lf 783713203023888414) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 1135033558256894048) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 990879889018814486) (lf 16040911023) (lf 16040911023)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 113258757996572) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 9297996769550045495326) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 124807187431444) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153052362330144944) (lf 8117450180428713984022) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 79174300680324) (lf 8926265398) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403519221927) (lf 9298086849239174463532) (lf 131403519221927) (lf 131403519221927)) (node (lf 990909030104334484) (lf 1022431477776384068) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224522429) (lf 855785095008075832) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 84023517438318590189256710) (lf 1035953267547095140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 1035930175722176566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232641437727) (lf 8117450174931155845132) (lf 52232641437727) (lf 52232641437727)) (node (lf 3162407) (lf 140748629196838) (lf 3162407) (lf 3162407))) (node (node (lf 88521357582479) (lf 116553870311452) (lf 88521357582479) (lf 88521357582479)) (node (lf 8338874188302428700867) (lf 1026937269984591948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 828750302298963988) (lf 892971) (lf 892971)) (node (lf 3277145) (lf 7969930296323065118788) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 86870344515614) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 8412670147600688250910) (lf 11611234467) (lf 11611234467)) (node (lf 131405666967695) (lf 124805711134758) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023651) (lf 990879889287249946) (lf 2023651) (lf 2023651))) (node (node (lf 7600770206283894702214) (lf 102263641866298) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288702993) (lf 9298185928430976794668) (lf 3288702993) (lf 3288702993)) (node (lf 1108004270019068054) (lf 1044959922884509788) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204243271870) (lf 936853186835775550) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5972893717) (lf 954849988058529820) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 1026937269984591926) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 7010456380421731205134) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 936845485825196080) (lf 3309873) (lf 3309873))) (node (node (lf 88521290481808) (lf 1144030862041055260) (lf 88521290481808) (lf 88521290481808)) (node (lf 113812943986883) (lf 9371900865823608832078) (lf 113812943986883) (lf 113812943986883)) (node (lf 1663147) (lf 972880883537870868) (lf 1663147) (lf 1663147)) (lf 3359079))) (node (node (node (lf 1187973) (lf 783720896249823237) (lf 1187973) (lf 1187973)) (node (lf 103915728511147) (lf 6862972516317008347180) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912791167120) (lf 1022421580024102948) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986667575) (lf 855768597904474138) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 954876379626373198) (lf 11879456909) (lf 11879456909)) (node (lf 12416606373) (lf 8412553062806469427246) (lf 12416606373) (lf 12416606373)) (node (lf 14564368585) (lf 6789095450437302304780) (lf 14564368585) (lf 14564368585)) (node (lf 3195149) (lf 990910676015480920) (lf 3195149) (lf 3195149))) (node (node (lf 102815008776339) (lf 1135001672419213340) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148511) (lf 963872580610654266) (lf 34638576148511) (lf 34638576148511)) (node (lf 1062975421309026468) (lf 846773496498749454) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522881) (lf 936849883871707192) (lf 3522881) (lf 3522881))) (node (node (lf 11342749859) (lf 6862963501421172195358) (lf 11342749859) (lf 11342749859)) (node (lf 5436416069) (lf 1144030862041153620) (lf 5436416069) (lf 5436416069)) (node (lf 8523735143) (lf 7010456384819777716246) (lf 8523735143) (lf 8523735143)) (lf 3539315))) (node (node (node (lf 11476770955) (lf 95666437537838) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 7600896322462261133356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51133264076821) (lf 1022424879364341808) (lf 51133264076821) (lf 51133264076821)) (node (lf 15638143161) (lf 1044925284241702948) (lf 15638143161) (lf 15638143161))) (node (node (lf 14161207443) (lf 1135023663256404052) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 9298113871936450363438) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725987057741) (lf 846773496364531724) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227927) (lf 1153042461892509732) (lf 3227927) (lf 3227927))) (node (node (lf 17044242358287) (lf 116553870131228) (lf 17044242358287) (lf 17044242358287)) (node (lf 1144019321196232862) (lf 8486466146488078221370) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1908841) (lf 1153030365788028942) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 140751985410136) (lf 3440975) (lf 3440975))) (node (node (lf 783718705347707014) (lf 86866519310366) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8560262142083443769540) (lf 9372081021903331885156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17248936169) (lf 738672808569372694) (lf 17248936169) (lf 17248936169)) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 8926265372) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 963857187447865374) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 124805308399638) (lf 52232238784527) (lf 52232238784527)) (node (lf 1153051262549885104) (lf 1153042460952985622) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 43433863667727) (lf 126452897726518) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904807) (lf 8412670155297269645356) (lf 105015105904807) (lf 105015105904807)) (node (lf 48934106488855) (lf 1044959921273897028) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104060407996) (lf 101165807943736) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 118208171548823) (lf 1144039658738401380) (lf 118208171548823) (lf 118208171548823)) (node (lf 105016045559963) (lf 117653516156982) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051161) (lf 1153035863212032012) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326247) (lf 972880885416919088) (lf 3326247) (lf 3326247))) (node (node (lf 105014032031895) (lf 126450682920988) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111478853827) (lf 117654187327564) (lf 117111478853827) (lf 117111478853827)) (node (lf 811051) (lf 972865490375082004) (lf 811051) (lf 811051)) (node (lf 3277151) (lf 1153035867104346182) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 963857190736281630) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 963857188119035934) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656526) (lf 124807321747518) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1859763) (lf 8117306067439661121562) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 1035930177937129530) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 837765192095285294) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 720654015100207116) (lf 1777753) (lf 1777753)) (node (lf 2105597) (lf 1044939577892864062) (lf 2105597) (lf 2105597))) (node (node (lf 12416393367) (lf 1134993975837704220) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 1035945568885194806) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 792721504877281294) (lf 1876069) (lf 1876069)) (node (lf 3309881) (lf 140749300285488) (lf 3309881) (lf 3309881))) (node (node (lf 11208532131) (lf 1144031961552699420) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 9298122896727891165262) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 7969849205141493235732) (lf 7315693645) (lf 7315693645)) (lf 3211625))) (node (node (node (lf 1253521) (lf 837764097616855084) (lf 1253521) (lf 1253521)) (node (lf 103915460059277) (lf 9371729710346070769708) (lf 103915460059277) (lf 103915460059277)) (node (lf 1745107) (lf 1044959919126413348) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 8117504225823265783834) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027202705) (lf 113258758144078) (lf 14027202705) (lf 14027202705)) (node (lf 12013838485) (lf 927837185985052718) (lf 12013838485) (lf 12013838485)) (node (lf 14832787611) (lf 738678309214519308) (lf 14832787611) (lf 14832787611)) (node (lf 3211535) (lf 1044956070567280732) (lf 3211535) (lf 3211535))) (node (node (lf 12550660251) (lf 95662612267036) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 1135009369000869946) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798886) (lf 1153018271159943182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 972881985733853246) (lf 3162439) (lf 3162439))) (node (node (lf 11611218085) (lf 7895981169550786134046) (lf 11611218085) (lf 11611218085)) (node (lf 7047094345) (lf 1026938369496318038) (lf 7047094345) (lf 7047094345)) (node (lf 8523735087) (lf 747685509140365334) (lf 8523735087) (lf 8523735087)) (lf 3219847))) (node (node (node (lf 13624270987) (lf 927837189676056622) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 927836086473424940) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1022421581366280248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135255501242552) (lf 990883188224786470) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1220629) (lf 117656804655190) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1026916379263762478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995575837) (lf 855787292689154060) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162395) (lf 1153018272770555942) (lf 3162395) (lf 3162395))) (node (node (lf 52228882915343) (lf 126450682740764) (lf 52228882915343) (lf 52228882915343)) (node (lf 175926021652528) (lf 1144016568389992506) (lf 175926021652528) (lf 175926021652528)) (node (lf 15638257893) (lf 990869989656068110) (lf 15638257893) (lf 15638257893)) (node (lf 3244369) (lf 140753059151976) (lf 3244369) (lf 3244369))) (node (node (lf 1035923583015338118) (lf 86867861487646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695947) (lf 792710506875322380) (lf 1695947) (lf 1695947)) (node (lf 17248936113) (lf 1153022669743390742) (lf 17248936113) (lf 17248936113)) (lf 86870478536732))))))
set_option maxRecDepth 524288 in
private def p30828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44e44738679227a016402b81b91dc944f6487850b1206134489dc5071fdd44e689c850f121d44e620c913b0bd244e430a513b8bba10643428889114219441b186ab0fde1fc43a7888906c644e4863861ea273015c02e8456a26f14dc2c38550a26b134425947b38f9e1eca899c5d70ab91b363ec86cd0095113e227910da21a012a888c04b2222073a898c6450b7a14cc17681cb0a8e1a34897c7b10fb61f9a896c13f00d544ae88c91170cf944a63c886f38fba1bca88bc149222d1f4e3f287d30c69449e3c986eb8fbe1baa892c0e5022d448e0a08122a2430f1c221511f8fb61cea88ec7db0faa18d23cac7d90f291b763ee86dc96330d1c1a68b18a23743943a346d78fbe1b5a88cc14b222f036c035511587e219e2889c0dd00d5444638786ca8d9f012c3678796a21b4434366510f8f2a44363ec877ea21700f415847118fb21c42884c91b123e01aa883c0d300d544160a6806aa207099c19e5101857643fe2f482aca1fb11941c983c2a1f7082c0e750d789d2139c2d790d6a1f313ec29650f787260e2c24850f58b8a1a42840c5f3210143ce34383590f5543c6282869aa1df036c0db478d8fb61e32876c7ad0ef543ae0a6822521d3037c03550e78eb21d2a872c7cf0f79417e2d1905f0e8d4176343835920b9438e34382c906ae0c42870c3c10ad9437e3f7874121bb1a14352862d0621436e80a87e0a1b313b486bc6390d6d4356343834120b9434e83985b8a1a306cc62750cf8fca1e9a830c53520c1433632685d70d45432e06880b6a19316cc31e84eaa18f0acc1c150c5875e1572861c4f90b8e023480850c1811a0e6c20a507b8fe21d3a7e0c4450aee18527dccfb906623f04168907a8dff1f7437f50bf8d9e012a7dcc5b7048609147dc473f8f421cfa85ec5e90c3542ee3e385a2a173179435750b78b9a0ffc84450b58226388a859c6610d5d42c6341864f0d4d42be19990ad8c820b441699077a0ee13b2855c46b004542a622f84e48d831b043f150a78c8a1b1e36387e10d19429611f85b8a14702cc21f46a98d0a1aa2850c24502c60cc284fc06300ce06c284ec76b0d821e9c296509b8bba1aa284cc5e50d69425e34185c5056a1a4484ac38320271f8c3f287508ee7404c3b950938bce39da3d5c6510d4d1b0e36187aaa12303cc09544a589821292841c5c521061a8a847c46108c6008a846c36d0d6d12ee0af81b4896b12ec31c84b4a117177c342865106c61a92844c5e70b710ff620083fd00451a2e342868b210f4194842c6850c9a175c35245618a6a158234ac6470d29420e8328690a1030dac358507f843a085c2a9507d8a7214f40fc47c38d8e1f0c2d1507b85a641de2029076a0f3020c0b090778806008a83ad0630fe941ce29d853d004541c632785150d451db63e7876ca0df055c0ad8022a0db1a14352506b847e4162834c0b3047e0da4156506782be3f42832d0570fdd418e3ed87baa0c30ebc2b0505f8f9e1f1a82ec2c90621416e22d84a2a0b3057c1994fb588be3ed2351c6850d45415e3f887e08e5f1f3c397505583ee17bc0fd5053808207dc2f790308d9f1f34367456587160f1214bc0410aca0a5c0fc505181b606e204ac02d04ce0252078c46509cd03be07880ef0c85413e165832aa09b00c411a81c10b0e078a825c63b0c8212ca824c02f028a01aa81ec56907d240f22b5c5390ad616e2823c1bf03c5411629b853b07493a0e75a83d51d7d39de11c85b89cd339a474182031ced39a6104820f1cd140f6020903ca087084c1078e6aa0830dc42f98374a07f018c030804f207b07ec01083c6a077010c1f4806aa0730c7c0b2503781aa06ba81ac02d01291c3e3ef870ea05f01048175031842e40c2819c149036d40c602081bf03f540be0fd800f00d540b6020821903f91d7e3ee875e8e171d0c3f2870aa0570d6c04f818ca0530fcc03550278b221a4c3e8c7e10d8e1d043e883110b3e18d22c8c5910b2e18d418890258faa1f6c3a24ffb8d0a0d7c7fd8fe30d55408e7ee85a10829408602f84daa03f116c26084a2a03b1304295501b8bea110a80cc15902ba008a80bc403078940563f8874086331a14164865106323f8c35250138fe21e92808c44907f6104a807c243048a06d60da84eca01b0eec011500b889214b2804c2b507053f762e38fdca00f0b2c1775005834e0a640d250038982149a800c5370aa13ffe37b87d90dc13ff60e582b3049d3fee342835f02a63fe611883148eaf1fec1c186c58d8a1d5a7fbc3ed0cf13fd67e387a49fe706cc756418b8226062a7f8c6910b2e0c427f7c4651fdb0ffc2724feb87fe13b27f4c45f09d53f9e3428fe69fbf1a147ef86c70fc23f5c3a186c10fe63f9e35386a90c42163c3464fd78626189c7eb4fe58a261a140a984fb1fbe1b1c3f0868f0c42189c35383131fc71fcc7f0c7e50e853f7e34287410fde0c4c31686a69fbb02341294fdb897e13bc2954fd98892149a7ebc3150b2e1a323bec6dd0fba1df27eac15f1fa70ffc7e8c46509d93f3e34285df045e1a943e2c5a30fe61f943e24fcd85920c5a7e5c2b50bbe0d441bf86a51f931d3c7e3c7f10fdd3f1636187f89f8702346734fc189d619041984fbf811a05c27dec46509c93eee278847e9f7313ac0dac46b08da008a0d9c1b300be06d27dbc39107953ed628284e49f6714241fd83af0849) (ReplayFast.packedGroup 6 0xcc7798d1108e20dfc3dd824d06f9108601882cb005e0bb41828f0b006644dc19f8421063e3ba466f88229dd31a0c2de86450d1a38c63f187e50ea20e02213c23f0bd21a0c019913700b2015c017803100b6017448d82cb05da16f4322882d1c623ba431c86370cb61974336866f0b7240bc49189050c2a12541fc82b1088a23e404e84310a0223a434985d9075e1fa43bc84269dd308fc16583331146016402b8ee910a606bc1a58c3f0b72138c3214ee9847e0b2c82c4e319e1620b4210831f19bd1ca632c90808e4b1f3c39242938bd216042b782930f8d0df62c0886c809b00cc89b8729009a18dc29c837d228e3ba43aa8c9286fb18dc85c8372809b1ca431b853905f600cc89b802f005a3e0c1be914706da38c40268f0b063e20147cacc1117f6059c6174e3180b2015c0d7404d809a016c83e853900ae38c47858c7103ce0cd4162886d056a30e23f7c3af194d1ca617d8033226e1ca47e486a1009a003c02d875503ee0dcc60d8f131f2a177c3418db70ca2079c35289170fde16f485350578bce185a7e4c729006644dc026800f00b607dc60d8f839f060d341a888769f073e0c7cac885110e3e1e2de864508e13e0e341802f00623e0c44e82cb1e1619441768335060a3f2c4364f83805e00c484287ef0fe21d3c16582ed1f030c141c04f0b805e00c48034db7913619146db47298e52013402d800f03ee306c019913722823ba6026805b001e07dc01880331146222c48d892306e623141a485330bb619540f38f0b1dd208cc2a090d52236157a394c04d00b6003c0fb8c1b22820df601780311146222c49183490596176c0f382ef05da0cd41828873045e0ad4144837d20f61ca2718c057005e00b4018805b05960bbc19a831f058a217440482b51c4b38a46ca816719c5382e7e483809bd316f41a684709b6f226c44e85bd08e1364611990d48d1f1a0c3474cdf805e00b43ea4c1b8b02196c8a2484f84ae16e23eacda519ea059c71e47c78b02178c30b47bd8d1a415c86f47bb9f2a15047c347798f9e1de23aac351068e21ea3a9cce702ce38b239dc02f005a00cc6ce8ceb02ce38c2363c6c70e811cb63f686c506fd11c634190870d190bee17d86370b5a18f431f91390b0224842bb8033226e246402c8057005e00c402d805d0e5a1d0c43888a1205e19543a982ed0cee125447b847111821d5439d8c3e88e319242e085330d0e1ee416487410e8a1fc43ed87af0faa151431a847308e2306a3aac8a10c6e18f402c800d009a10841b4884f0246307c25b811312051cee02b802f006208fc16582b105da0ccc0c9903285f70bec2a1c05900ae06e2210c05900ae0da40d743018ff6421217dc72d0bd244e401882fb11420c0421088c106823bca210c02f00620b2c176866d0ea639c2180c033226e246489c85770e5a1d0c43882fb1142015c02d80590b02017481785c10bd214cc01780310602186c21088c10f721d043f887af0a8e192447b85430d630cf417845438cee1d52180c033226e246489c872d0e8621c417d85c10b0224842998543005e00b401882cb05de0c7c4148cdf1b22059c71242fb8e5a1d0c43885e9227216044908033226e246402c8057005e00c402d805d114240bc17d861b06020bb431d82cb0ea623043dc874b0eb21fec85c9085124d0c0643888a10caa15dc29983050cee19b43a987bb05521ac411f892711821a142eb82c90f721d1c3a2874b0f9e1f6c3ac87bd0e761fec89983010d560eb408884a1096a240a3ddc65510e21704017842111821a1c16487b90e821d143f887db0f5e1f543dd875511ed1eee29986490a8a18d422c847308e2190c16a8db68eab00bc0188033092a190419e82ee8843015c005804d047e0da415585b9086202da17dd1390b022484019913712321cb43a18871114219542e085e90aee14cc01780310c220bec176863b05961d4c460868704621ee43a3874b0f9e1d643de87c70ff6150c35889270bae1aac89985a3075a0fe4210843911cd150e3a18871114223043dc87470f9e1f1c11886870bd20a3c2dc83f90b4617641ff88e685f7016402e88a10b8224842bb8533005e0034026801100660c1433b866d0ea60bec324854311ee125422e8903078e049c3aa87bb109e044c6f447559f063e0424f8e0a8ea70cfc1a686b1124d0bee2e085331d820acc4508059001a013414787bb0b72213c09183f905f6230411890e3227a0df217dc655005a0b2c8408643124e116434285d706fa1d543a987cf0fb61ef43e387d50abe168c31a824b05f633323ddc28f06d20dbc2dc88c1124e0fe434382310f72175c82f47b9846243523a1c02d00620aec11a82768e5b44e42c089211112176c2bb8033226e24642999149114219540f3855f0f721eec3f287db0e861cb48aa914f10e244fe15a913ea2ab222402b802d0062016c15982c5051208b4119827b066a23028a9c5b10c3545463978746a04b409431a514986a2452432c8926a29f00b40188277045a08e446090d5114145361018c6ea2970a4414c8332a2930cfc1a88927228f179435851458bc615ba89cd139124e450632c90b8a27b40543a75139a272239c2f38615088a243c468913d0c72192c32d865d1242240c2eb850b0d461fbc3f887a5228223dc8a1c4f1200545060178033092a125c25f84ef0a4d44fe1178288a27b)) (q (ReplayFast.packedGroup 6 0x41941495181837e154a8bfc38b0785431627b9131089243143f5517d852645ee86d83128f0f16fc260864908b613c41cd847f081e1db43c3517988ba1242053c241014e0ab28bbc21d03ed45d60e281f6a2e70eb421c51718c8e44c23aec08d19e516262608fa480970e743ae804a8aa316242a847d38fa61fca8b7c07b016945b633d83f50cf945ae0799169827e048a8b3c4450849459615682af047a07ea8b1c23f0655458603d80bca10716fc841515f83c20ba28aec5c50d253eee1cd84c108b619247dd515b80f6432a8acc07b016d455e0798164a2ab0ffc7da514789ee44ce2e186908f13151423f87890f6944c627b91258b861a4a3ebc4490fad445e119869321b60c5287dc5f1216543d606e81b0a18b1b0c293500389e6400a85dc0f30245420e1cd8544a09b19647eb47778eee409e3c684a29ff3034405d443b8b5e10ea7f8c38b078d3f5e2f886ae9f9b1a0c8984fcb8d06420a7e4c683204d3ece3418ff08fe300f48a347e580263f222c9c21f209916462c985908fbf1a0c7eb47dd8d0a3f2a2a8c5370aa11f6e32990c48fb313ec755431986b20c623ebc5d91f65157e29a855e8f9f00dc89247cd8a6a44ca3e5c225222d1f263438ff88f8300a487d47b78d0643d23d5c6850f550c5634383148a8b14cc2a24103804e040a2aec5350ab9074601481d083a700a40e941cf8052073a1cec02b0739023e012808e812300940484093804a024a08cc0370231045e01b8116823700dc08d4115806e0452083c027020d028601a80a0814b00d405240a3806a028a0f5c03903d507b601c81ec83d300e40f44109804e04220eac02903a907be01c81ee820b009c08247ad8d0e3f321d9c03b07650ec601d83b0876b00ec1da46a78d0a1a9a391c7e50e451dae3f2876a8f171fc43db47658fe21e2a384c7f10e111c6e3e6871a8e271f3438946db8f9a1b6a371c7cd0dc51d8e3e687648e331f6438c46f78fb21bda376c7d90dd91d663ec87628e4f1d64393478f8f5a1e3a3c4c7ad0f111dbe3d6876e8e1b1eb438647078f5a1c1a3d8c7cf21751e163ed87848f471f6c3d8474d8e9a1e8a3aec74d0eb91e6e3a6879a8f031d343c047678e9a1d9a3d0c7a10f811cde3d087368e3b1e8438e47158f421c523adc7df0eb51c5e3ee87168c6b1f5c31a45a38f96168a369c7c90b45012e369804a8da31b4402546cb8d96012a364c6c90095426e342909a86231a1c18843138d0e0c4a18bc687062d1a4e34186928d231a0c34846ab8d0a1aaa2a3c5330a8d15262998548a02f010c80b50a7807a429a6dbc53b1b6d448e01f9122a19700f486551458a72451287ec04321f9440611a9100852f086414b5053842e414a82ac04120a9025606b8094a0ff14dc83f456580861592834c5f520d1424601f9090a0e317748385047842e411a81ec21d207907de02081f683f301040fc41fb808207ea0ffc04103fd0f1e02183c68797010c1e543c580860f121e1c04307850f2602183c89f6f010c7db41fd808207f20f1c03103c502660168098812f00b404b41c98a7a07221cbc53b072d043e017810e817300f405c40bd807a02f22bac5390ae9049601f8124824f00fc093412b807e04aa094c03f025102ee01e80ba816b00f405a40b7807a02da04dc02d0135048e01f81228aa714dc2a945558a6e15522b9c5390ae515c629c85708adf14e42b7456d8a7215b21d2c03307490e8e01983a2875300cc1d443a780660e9a1d5c0330755155e29b8556a1bf00f486f51378b9244da3a1c5cd0e8541f6020907ca08b00cc822514f8b4a452632c86aea28f02d403e913d80fe16e21c9c3c70a760e4c3215139999a360c0b38dd4a243190c07e8fc4a1c3119c23480229f8b16d42d9808520e5157e2eb855e8ef73f143bd50df81a610c48535017885e405a867c6370cf1429e03f80b6a10f00f402082aaa103161c33c507b8cba179c29c858121c13e0e7c18043096941ae1fd84490851417e6ba82831e253fde7fb850f0a162efa7fbcbc50a2a2f8a2a8cff70aa1416632e84d10cf93f2600d840122413e0e32e84b5096e0e4c1e24ef3880202bc0424e5b829606e26dbc3e707da0e5a66fc141027e19f260dc45f0c851f8e6748d9b02da3aea3decd35197e059c69347bb9c6e37bc0bb8d4a8e97371c72d81671a2d1d062f384550c351b1e2f3858b08a61852180c23106b241743a5875906011a96404850111251a362de86450ad708cc210c35d0841109e86787e28843177c1bec6830f790bee32285bd05271a0c346428d8a72306a026c04d0e8617a417d8683006644dc1be8421052622e44348231068e226c328905d0e961d643fd90850d4a245c2ee85390b02196c2b787c711c218542b6828d085e15aa149c2fb084201343a1837d006644dc2de86450526109c1a68347111d109e34185bd0c8a1a343f087f10e8200c401984711de6109c2c087ba85271d0c341868d0fc21fc43a08033226e0cfc23884270a72196c14944279b6e21b43dc88bc88430bec026874306fa45043418033226e231448d8873114616f432286c70f710df6026874305f600cc89b802f00621ca421382cb05da0c14210837d0d0600bc0168031113621a4411834d1de63714688824d02da0dfc80990f486fb1d0c1be834d20d60d4c41b437d8d0619142de868d0fc61f943a8802d0062) (ReplayFast.packedGroup 6 0x29637686e081270f34049844724a9024e93487131ce200c492c83cd014e007400a80e3014a088c035854f1a86034c75b83d71d661534049824903c5153e1e6801f0a9e3ad41e78eb30a9a0e922a7c46308de366c9268eb9079a30fc2a784a924de059c93040f981f2190a2a7c01f078e159c1678642814b029c0718017003a007c23792691b361c4c7388031010e493475c9259008e01141e68c3f1d7e3a0c1ef83db1d6e3acc24487e3020a1ba436e92731a8601b493791fb1fe245fc1d282490bda1064217854f1d4602940518ebd0b7209fc0bf8247064638ba939c017002a034c21a80b900d645fc2b285ef03e612a42b740a788de49a43898e71010e0acc9268eb9079a111c75f8e8307be0f6c75b8eb309121f8c053821724e6350c21a917f0aca12a48a252739cfa3afc1ed8eb31d0649a46cd9259008e01141e6806d24de0a0c8bf8419014a1b8409386ed1bce49c60728104814f3a0c75f83db1d660e2c1ef8eb70086366c0189259079a30fc03580d31a860e942a7926f1fe245fc2f6842f0b72070432d80230ade029c0fb526fa49a3ae4023849909563af46f380e5030a041490487cea4db0b7c321526b81de043a934c7131ce20b9c7515267842e07da92bc48d021d1c4e223824d010e493475c8047008a01241e68ebf1d060f6c759838b24ae11bc24684891b361f8c93386d9011e00040018105074a1bbc29f871303a1499e043924d1d720f6c7598489091a1f8c6cd846f24b2011c376810501c603946f392658956049a931c66b0c851b6e076810e8127021c9268eb9008e0114237848d0912366c3f18ebb020a102c37786db0125111e92684471d7147ee043924d1d72011c022846f091a12246cd87e3011e47ec08252618c8603e471746f18de20e9292fc0e702ce041292cd2591d7249361ee8eb707c2493475f525d8fc6496e03a80968de315f41e24109808e01240e981090e2a1bc292cc4d9088e495e1e692559d7e3a0c1ed8eb307160e8a36fc06d0146024436b86dea4a717442dc825d0aa549460819209022d493e1e68ebf1d060f6c1dd83a31d6549363068ec0a19701b405244a78916043a223c6711d8106ee0748155022e1bdc380407f808e01141e68419187e0f4422383dd07be3ad475c8ebf008615941c583c30ace158c24c84a70956379c75e841f1a86190c0dd90cb1c5e069c074817b249602f408b8ce900fe01f437a85b90dae152c04883a702d6122475d50cb806601ec07c81ef859a008a0ddcc3f07a23ad41ee8eb9079a0e2c1e184a707be3afc2b285670c8612ac6f384990ac615a40218033008e012413f81ef1c5e01ec07c8023037608f492682a90e3a034486582270df605d403587cf028e366a0f7c3d11d6a0f7475c83cd07160f0c75e84ab1bce0f7c75f85650ad239f424c8559008e0124074817b022e1bec38e924d03de06f417c8e711d2e0b84751524d879a0f441ef8eb51d7e15942ac856903d639f2925c073019a02da86ecfc7202a4372924c7510e9e3f847e390dca48f1a1c92287b10e8e1fdc86e52458c5218c4921d06d24833f8c188522381b2025a806d0e1244612cc090900ca47f08840f1523d8c8e13cc347523b86e602cc1ba52398f6e436c3dc5237a11e12522a2d12f0a8948d63168310a4670b245a15231847a0dca917c071014548b62ef823306f948ae2f3843ea45311dc08247a18da21e842bd522788ca12da912c5c50c8e0a4a911d0e1096d4886326908520ea1f3290fc0fd00453fc61f18ff0a43b06f40e7426384c6078a815c6450d150d6e1ad823320561c2c18a521b8d523fd429652198596468619891a106594276224909d2185485e3928fdca42b41943485213811a05ca908c0d50135483e09e8128a41b033c05d520b8206482637586f4a40f17b42dc5205819a026a901c1771a851d963b28528a4030ccc169812aa3ff044c6f351fd841e42fa8aec64722b915262df8548a3f71b6c37751f9847e0cca8fbd0bf0f2e13228fac5d306721a728f9c0f302491d963b287a4a3e30d3c84b51ef8ff21fac35486a70b1e188434951ed8ba61a728f5c5ed23d3198c1e0856ca3cf0d943d551e586ce47828f1c62d0d5547862ef86a8a3bf191c34751dd8c4e165c18b51db846a09e28ecc2350559475e2f9836b0d6d15261cd8548a3ab0c8432151d387fa16e28e8c69320ca1a9a8e7c6630c85464e2f69192a39b04ec09151cb85960cc28e4c1e10aa5471e0f38288865f091419750e38462438a8e2c6cd0dc141ae04f85e120d51296089865708b612928e1c2c9062547060a08128a37f086c0fe51bd80c201940d850d382c6058419390d2a3770b2c175518f8a36463a8dcc4450a5909b613685b8a36f04f409151b58a26402a8d9c1e10ba2155a8d8c3370d3d46be2fa85b8a35b193c26091ab8d4e46a67fa852a9fcb0d7c7f251a784720caa8d2c2cb0c85468e32384c10d1e109e213852aa34308fc1bc510da21a11328cfc5bd0c8a1a4a8cec239209d466e1218245211d466603b9034a32f05240355195875a12ca2b9c65b0ae505c63838170a3270f0421c51918c8e193c26091890a55463e1a9909aa31b3ed42d490f0871f190c1c783a2a317171414951898f4e1e943608fc7230f1a4c2c786a2a30306cc76045738afe15b42b985a50bde41fe83f918103ed461622f8490a307))) (q (q (ReplayFast.packedGroup 6 0x1ec83952e3a62a4b8a995c5d306761afc34e5319825e039408a514d8a823152656d319193e0f5c6564c5198a2453462f5329806200b413d456780ce159a993c3ed07494c960dc8c3aa64704ec075810ea643050c0dc531f86de1ada98ec14301aa06e2628c20f0412314298dc02b0052316298cc3df07b6325a888c1bd22214c5e24783a8a62b004c0278096a62701cc05c5311988e312c2918c44a61f1be408b530d8f621d1c18b530b827a06640d75309802e025a983c54118814c1631b863d096d4c0e055843ea60314e429e81fa8f1316fc1cd8788a5ff0b0c30d48078a6e14ec24483a6900b2014403806aa5fb0fac1d252fb858208a430b52f985f2307a972c02f25c94bde3f98fe106254bb61a392eca5eb036422b52f38b161852978c6371d054bbe28a8a2a921b057497748ff8a362ee23f7c6370b5a16cc31e8539007e00f4021890d097a110c47f87ef11bd4bbe0ac907299630aec1b94c2d994e32c424f8c2ca5db0d3458952eb8576185a974c15125cf16cc31e84eca5cb03b4971c07520e54b862d9863d09c94b7e03081b88fdf14543f752dd80e6025a367c6cf098d4b6e2d285ab05594b6626487630f2d49960a09264a5af0ffc21f52d5895e12c432152d3843607ea968c0eb0276049a77dc0d720690cae1438efa85a30b44121832a9e4715d48bb856c9a0b3414776824d1e454b0e3348642a57f35346f881831d7949fe067916ea157182c30085b8a11b00fc01e81ac9fab057c85692c292bf16dc12190ab09c924b693f8965211a25bc7ea892d0a32257c4b681b30d7e3b924afd08d12de3f54496835324fe2594327851912be1a9a8c9d00f06613f56846896f12ce3f548c992bf251a3e4a961c15f201e0cca95fd08d12de259c8c98fd524fe2594327833f0d4e1fcc36092c3066e4b428c9d27f12ca193c40288070d7e25b40af900f215a0ccc19f92bf20ca464a807c5b7201d4af606d8e5aa11b49fc2f292bd0cb2423295ec96712ca24b40d9850d0d7a3b9293fd27f12cd257e4af85c3257949fe94d896f1faa4b4c3f08fc7219a49fc4b552d3a59e4b4695f896ca4ff41ec4b085dd24fd4a6e35e929aa59f172c35f92c6a5430a343e392cd04324a82966c5e30b021852965c5390cc64b12381c6e30e054b262e592c7866e1a72962c45d0c854b0e95f896d2583172c34e52bf9286187e898895e8c3b187c2d2861ca57b1fcc360894305251f6e29a87daa57717c484652b9a1224ade28681131be14ad609f8128a567017c0915183a30641b2958c1d925094abe1e08663096549fe93f86a2a55b419c0af85b706653f562858fd512c94aae282869e9fab143c28989611faa24b270dc3af1c354aa67e390cca54f439c3fd906ca54b057c7f552a387fe10e28f4c21f0589464e83690850d4e17542ee896b0a1625844b291930c1a47a28c9d0850d4e25ac285896507fe464a950c0df05894a7e836859d06214a76331856ca537179485952998f861c823dac76f0f694a5e1f783aa9287250c4b3529587de0e92948c57f0cfd45061d790710a2a1fdc3bc84249287250c4b786bd128645044b7504d8cb225a635c90b892c71ae4826494392c625b435f85cb0d3a4a4419d896912854a4e22f84e6a523258c4b686210d7e1a7419b895d068e1a9c842907f8a16143c4b5896520f625824b4c7f31fc2258c4b686bf0c4e1a7419b895d068e08c4188496392be191427b896912c61fcc36085c90b0e154c0f087b71285258e32289690a6e191c4b19291219a25ac2bf85c920fe0a32948c805100e142c289850f12ca24b44b0865d09a23f4c0ae8c1b059a4032947c23112854a361a6895aa517100c1d2528986ca062a943c50315c94a16165900705d2051408752839f8e41b2940c4f70d2149fe328895aa4fb18e433f527b89f61a4293cc3ff215149de2328642a39317448e4469589e61a5293ac58d009a01aa36fc16b02ee1b7a939c0ef23f549be093926981ee03d4321526180e6033404b525d876249663b386e6a4ab122c8fd47178e2e1b22929c479249f0394083524d85a2090c19851fb8286043a38fc55b03d60ed43b3871e8e2f1bcc38b811503d205d413f80b4a22b009406486c88bf318142fc85b888830fbc053443b8876110281dc5eb0d6d1b46368873705713ad61a8834306922c6a741c3f322291c4e08a800703d11b660a481b88dab0fa41e446b58c72124a2b3c0630371153e2f9836f0d69152e2918f388a7f1d3c1c0410988ca12ca049c0f32245024606a8e5a80ff174c34f4047825e03940c28105014a028a022c3cd008a011c92c924d1d72024c745810901be034406b8eb71a8633a41e883d700da3ad4759807f07160e8c237848d0912366c3f18ebb24de102c04886d90daa1bb436e81050146038c0728175024a379a084c1091d660f6c75f80931d160f5c3088eb68213024c74592590066042475b83d107be3ad475f8227207504260498e8b0c2204247414447886a02e2084c0931d160f340199259008601ac10f8e71043239f40de838b0a96493475c83a3074a11bc246853f1b36111c084454ba49a3ae492c83cd09120eac26d84570b0e493a223cd9b1d7649740b48e2e814f152c1d24093812633a422380a6885f122c24284e4814f0f3461f8ebf1d060f7c1ed8eb71d6603641c583a508ae10cc21792530135) (ReplayFast.packedGroup 6 0x17448d9838d287d510e018802d04e509f62ab827d0aa5510600d801f02c950fe8d9827d239150f62d48618a28b198c8a2543b811a171c128543980ca017c16250d384f6076483c90d2a86f366c0b38ce8a86b171c3d85433844a0b126a4cded030a3522a18cd411bca0614756542f82da3aaaa16cd4b1bde061476e542b9b06368c0c28d26828b051436d542984720b2c19a8330a33b0cd48ce5423a01e508aa13c5b70661436619985b10b6e4362a12cdaf1c86059c67c51f986d647e2a11d0ad0661508632e84b6a6634d2c04b427ba66201d413d438d871a16e2a0fc0d7013538a67148e8ea83b196c2b7541b83ba008aa0cc38d0745505e1b494049c5336540b48e289b6736cc723816719f9505602183bf0045504e2d784eca7e74fcc2725411807e00f40d550afa01e42baa07c3530a3242c2851c5f52145503611f83690665502e03a8098a8130b2ca0480ed200e48fc175540985964a140f180650442043c17554078b9a186a39ec2330592079c17f82890e5e1cf2588cb11068e0d0459c4b1196e60d345885405847e413a8c9c15f232501f68b080bd00fa0cc2a01c0eb0249500695a812902760baa9ffc6511f8e4054836859d21a918b617d87e1202a3f1c32285bd22fa0c54316859d20d94ff6159861c8a8f16f43228546a0ef19041679076a7f7139c274846d27f3101401153f788d6100c27253f583b207229f9c63d0b714c36343930ca7e308cc17d90db21a94fbe14987e1202a0d1c32890d50b3a460a9eec7e10b3a4f729f6c2350b9a16e2849c5cd07fe424a9f5c019046e4cc29f4c7270fd949d62c592748f8b1a143e2536b82624daa4afc24512bd1c7e1ea871ea34713cc8d151ad8a1646b21c9c04307254176328905ca7930f849e446df818a1b7a9a2c0712689473607591cca28317748a053e787d6115a922c59924894f7e16493de899b0f842665113807e444a99dc13526754d1e0629346a67b04cc99e539d89f64e72971c02d25c54bee2e692faa4a704cc92953e18a26479a835c51120d54f660a093d8814f0fcc053443387d210ca91bc10b246d495e0a39256a6ff08749bf535387da4d4a90ec20324391f6e2ec87daa1970304865515d8a024572131c21f04c5157e326855e8f9f04bc3e747cd8c9a1f324aec92d12b94c4e0a186da819b0334989480787da201a81dc65f207545fe1f1917ea02f0f9480b5053837e414a2b2c3e30ac9411e0189046a54f17d405982b0a0bb0d64953905ca7bf08c41ac83108f8b14d43e2908483df0b3c0f75127826e449a8edc2bb23b54ece32c93b2a7bb405418845bba7ba2f5c9f085bb27be2f5435d93e386761a729efc5c317294f769f18b6f27ba0d1c9ef53e58b0e44dc2f1856da6ee15b29f1d3e1172a170c5ea86bf23e94f8654e85c717294f7e9ed865116694f761648b34a7b7163c2cb9242a20b089488253d9895a049a9ebc14524d54f5606c809aa7a703a408c53d1833a45629e7c03702661b329e6c06900c617a416241d1837a074299ac0d101724cd489e53cb8b5210fa914c0e7026e05a491453c9842a04e436653c78b9a1862266c13909994f1606b93a0a78703448b753c18efa112a9dfc0dd03714ef606c925a84eb16942d88274a777197425e53b981ba396a814c0d30171158e11390288107020c04085b88867158c21983c4a4cf06fc93353b781a6115a9dac1b502c2008a889c13d22254ece35e90b8a7630b3416783fca75f0a7406887f0881f0fec20753ad8c7219f29d5c53b0a7218f431b84b307ca0f12157c143035d0a9e15785b1054d4a2628c9288a75314ec29b83a6a74f033c8ac5289a3ce4a2438687f8a74b18ec17553a381aa4e8603a9034a73f4e744d784fd13354e76281850117293e9611983189f433fdc5f94d7b9af63e9420e8fa0a7371e947e390708dff055437f86e8a7330654274535d87ae0e2420d935ca4e304bc93853978b92154a9b5c30926d604529a6c3c3269a0f1a07cc0fb01f133de0608cf6a5bf019496f539584ba16e29b9c38926e51476290851ca7270f9c035534780e24d1a36fc40b0dbd4e4633780eea71f033c9ab538da17e1e5c265538b8cb615b29c4c3f108ad4e1e0bb815484fb0fbc1d1427384e616ac13e5237802e0054006801d246d4e163368642a707052c3ad53818cb607ea9bfc56903f54df61f483c6a6f7035404b537981aa40d29bbc38b07c60e8a9bac3ed09b54dce1e883b0a6e308a4035536f82964db606781b6a6d71cfc37d51f3832247ca9b4c06d0182028a9b3c58726cb172430b5363a4d204929b0c6bd21314d7e0798126a6bb12841d84fff9ffe4d0a9adc85510a601aa9acc0ed094d4d5e006801500d54d56005801300d50b5e16b8642a6a712241d153518cba196c1e3534f85b2190a9a6c5ed0add4d2e03b80790b714d2614380a0a68f1074051534582ee0a0c050534382ee48ba9a0c1a122dd495e0769256a5ff173497f533f828247ca3adc02d01aa01aa218c431086e16e21cec3cf07120ec41ce875b0ec101fe19d807e853b0a4414e85b8a67b127c08b533b81ce040a8fec029026600dc1f091fca24f041489384c6894f051c253502180c6408299cc0190169074e10181bd03a54cde22e84d109294cd603e8291017140a606f9028a6670fac24783a2a66309d413d80d7012d4cbe0a3867ea65b)) (q (ReplayFast.packedGroup 6 0x71c80d93e3048d55d611e944caae744ec5b550fba1f62e1aab8c6c10d2129f65ae850313211dae27b876b0d82103c861919f073229f2ab7c45d09a212da53eca7d23662e022c7c58f15b2177c2cdd3b3170d163e2ea859b0b1e22f445f9493170e17745b58b5d2ade0ffc7de945d121a406c9f684ef088a264411e8a7d011a16e420985cb0eda2e143f487b6a03702cc1ff90190776406aab7d493170e17747e98b6aaadb196435b556b86a62652888c20322211c4e37b87190e2555a603680a0a78b099c9e2556789be190aab2c12902461974934556387da00cc01e80d1220955867638edb08f23692aafc09928160914198555d8bfe4d2a8d7c23f235d556e2a3912f233d51b6a3687b8a5f70b0497d54b58c8e52d29a2c0c32689527e2e4949eaa37193ca8d45498c9215222b0c64d0ac1535e32394d6a1071924841471780721c5a3bac7750849540ea8191c2aab352b406881aaa83716fcaaa528f9dba368c0b68cf2871b17a41c650e384664a3a820c22305e11ace2e290e28d5f1abc82086b28b9f173ca0d5557811a2a62aaac39b2a99554e02f8456aaa3502c04c84051fa1553e059901aaa9b11242074731a1da1cc2928c0e524a1552e1198310a2f745ec347551d8cc65472aa4c2bb0555551e88f9244aa8b0aec9e355438aee11149e35541846e07daa9fc38b07494bae2e685e925d554f62f48616aa77111430c5539a8c63fac22f8506a86b1774a1a500b8a1e402aa4fc5e3293d474e2f391d2aa6f1c3c3df5535874a125aa99c4f50a5554c6287909aaa3f547c3fc552f8732125a9f1c5d327c554962fa9524aa5b08d42f482bb055154ae25b86630ac954a62f482aaaa4f159424a552581660aaaa91c50525255486222861aaa3f1b0c7ecc50f1fb154761e084bcaa37177428a86aaaa2f177ca8b54b985920d64a5c5519846a0aaa2b7c5a90b5e185a0b8c1710e91099633185ef0add095612a82650b71545e2ee8af08ae345fc2b84fa58bbe3e921dfc4650cc6473c1df84b2aa2b141c272551384720b12a88c5c904f9543e31c86aeaa1b4f6c8c151cf8a72473a94ec5ef2539542e2eb8318aa1303d409555078b9a185aa82d5030621438e8719503a1b61a4aa80c5af05550efe1669077077e40628e7c465239d53fe118905ca5f7088413a92faa9fb00740b254fb80c202a48b2456d8b9615b2957c465255e3f4aa7cd269025553de28380f0a9eb498413b54f3854e08748b254f187e6115aa77c23329c553b6118922521b60c42a75c337209e16ac96354e98d0e08c4a1ac3fb28694abe33183c1255e024c25e52ad82be42b495654e78bba1a8a9fec07526f54bde2ee815306be146c97b86aa8b8302341cd85c10f661db43929083082e50ec2bb844527f9490e1ae85df0466490aa72c08302c9538e2f083fb0f85538605981aaa9bf16c413c50018b924002a6ec5cd04ed4fe69fb93f909c9536e7e39015253d53662e68278a89f14d4a2745618bae1582210c2310b8a10821fbc3a907ed535e27e91249fbf0d1c7ef44eb8132502c03c84eaa9ab4f54a0f861aa9a7057c07854d18cc2190a35dc5cb0d761a6aa67d0db0f9152c62ee94a4a48f171c92354a9a95252c45bf427da83609f2a66c2db0c85509e1f58438a38f08bc15a91c6a0cf057ca139066a9972eac27f89c4a993119425b819f291352247e854c788b64092a62c031005e0bba923c5dd07f6491aa61c5c527dd530612385b8a80704eca0154bf86a24bba2b6c5e30afa15b480054bda52e0eac1f58614a977057ca0646358d0a18d2a5cd3db27dd4bbe2ef906c91ff23fc28c92ee91ff23fc51f54ab8bbe52aaa5bd2830fc152d6280868ea96727148cf89c0a96352a41a98a10a48b1d1492246358b3e18d488e90e7248b1fd494f459f8b3e4912a57c35115a952b60d581a700f602e2a55c5dd15d952a61a38345149542962f490a4a94f3ddc7b584791b7552962e29182a7db17a49f6546186862c12234c2190589119e25b84b50c7a11a4233804328c105860b1816120e5517e041945ea1b30b2c86c54a39efa35b40c28e08a1b30db40af90d8a9430c8c2dc549f8afa1862a4ec45b0b215186a3085b8a9370e6c5bc54998b862e9a905c0e5025e482aa4bc14b036d458e1b59162a92b0fb41d554938cc24c7aa0dc0330062155a13ed41b04f94c7e2f9931ea88b17148c582b5045e51143f44ffd8b9218647fe8552a92317a41bc548f83b209daa46c22f056a50eaa45d34b01311f4615986188b231a0c1a082c90cae16443e88292a91341dca43c5b30c8551a6164864728d141de1669076a90b07bc321548382a65152a34c45b28d1520632e9226a8ff0234593547d85960ccaa3dc3df0d9951e60b38cf0a8ef0c7c75554758736103aa39c2cb281951c631d867ea8df13f428089a2a8db436c8c5546ba3920cf2a34c6571f9115d602080430ae91c6e0f4871b0df1519e1a5838083f306fc0fc546586f63aea905d20b02291206013802b09014c2602f9308a8c70ffc2745461848208f4011545f81f20592a2ec3ff2145409634382c90f72195c812545b8f1e1d22a2cc34304660c52a2bc4791dad51561a091c2a8a7178c9e35451a4c20692a27c5d90f8551362fa944b87fe16e2a24c0ff02dd511e0ca81aea88b1c94128543f822212f29fac2cd046e4fd21c6c2350a6e) (q (ReplayFast.packedGroup 6 0x230e2c5858d00d510f621e88b6916735e42118f9e915b3eac7d1841d1b0110f621e88c300a201544548a7d09b522a6021803f115110f6021803f087a22a623293ba887b4ecc46384bf1166142c45484f7273622b41ff843ca7374e6c7ec52a98cc21194ac6443d916e010c020803d115213dc2f3843d088a149c14687a52552109232fc3fb228117ae2f5865f0ae9553e851929f2a9d3b8e771855b1d994a8e2f392a2a7f74fdc80c93faa7d716049c5526587ce4994255801f0785404e1a8901283b717440ed93eaab1b00fc02184bcab170d3484255898cba49da2b0c45f1fd50c0e32681e721160d8c3fb87f521ca447c1818560ab0f0ffc28384e8a56341cc321846b08be4ac401155858a463adaac1c097013617349a55393826606ea3e4c043272505c604681710f91506e278941aa55f11941ff94b1255d3e2e1a08f8a8513176c14454898462521e1ae94858bbe0df23e2c5d70462171c3e253efa5521f822afd08520ea157a94fc3e5078d1aae32785190d550a4e3138292a0c3194c8304fc98b661014a424635a90e13b2318c4650cc25222317c45b0c9e18d2314c64d0d5509f6235846d08be16a413e45958fc21a4220bc62f0c4618a43188fc88823105c2ca8410a44b48943f0512fa9ae44bc2a4524189de49e28a8c64527dd2e161a3837d86fa2e143139240970b41b4310837c8e931fe43a482c90ca24a7a1aac34717090a261aa8d9103ce454414455818446078aabfc08d19a94a0e0468cf4a027177c80490130e9e188494150618bb24182abec6230d2554362018396a7bb01d4011502b8b7a40aa50ac335142918ce0e585488c4b18cc3158625068e4f6ca8693dd052555ee018802f05d955e617493d705dd09f6202827c942b0b2ca628a14a1b7436c18b557780724442ab9c153135d55562778feca01f0c9c8074a15942a50a2809d18b20264022a8ec3e907891ed62df908309e21ed28edc5cd23b553be34394ee96ef502c5bb55038382091aa1fd43f2105285650a919ca99f185430b80df08ad52e628489ac88d3034414a8468a74f064c9d354b18bda0f04a8e819d0885517e1a39182a87f44bca6b5235869a52c2912cfc721154856277919ea3cb08342a342518196032412851e38fc23f1c84a51e189ea13c44d051ab8d4e43ee1a9834d125d434e2ee85df159d42561a687aaa0d70d448f04f238a26479234ac5bd0d291ed63da9554849716841254b87869a42142124b858d521a9c2ce923488ff116c23f4b818b9a09d430d447f898211fa3d8c6850bba0fec3d887470fee478c188430386060eb4a1f4b7b86b2540a316c3470c592dde0468d1896e3141c7f64b6ba12a0bea5aec3bd1e452c5e32894b895b3057ca144a15864e434a4b4d4cf24491f4622287d0917f1404347901328cd166e289859a8497092c20a47878bca19642a84425884a2dea2cdc353235510965ae8787170e43ec2128a15162e166c5b888bf09822ddc32e8991170a13c43c38b8721f610943fc86c320162dac7e985cb0d7e179c65d945e917f166c5b884f10f0e2e1c87d8425142a14ac3d28fc7162d1e1e4c88b850d722dec4b48b770b362dc42128a15117a22fc32c8b5d1fae2dac7d483fb08921ea43c38779170241ac56c85f30aa125a6330899112d22e1287dc991170a43ec90a86b9170d48562128a150a262dea87dcb7b084a2854288850d0a262dac87d8b76932326445ae4b17a3ce2c5a8cac43921f30f9c1e3501d8a1a40724c8c59b16e213f43448425142a26445b58b7b0a0e06cc2888edc93232dec344859b16e2109450a85071fde2ddc3b5c50d2345166e5bd8425142a2d743b58a7d170a2d745bd899109f6109450a845f0bce166c5bb8fd327662e1c28991950a5614b425f844525ae01ec0b280f32841166e2cd8b7b084a285453e8b8516ba170c4c884fb242a503a3b5cb6b0a222dec2248a7d170a170c4c890f90ed61e9a9b8c07b02c946565bd8a7d170a170c4c884fb228755c43d350eb8cba19fa2a8c5c90b0e4d9c84085510c2a43ac33d4faf8a36426a2c7c5c30b1d3eb6322918a8ef70fcc9b84425884a2dea3bac3ff2a9d10962128b770eea1dec5b58963170e142c2e586bf0d8e45545b884c11f5e136c0a58ee49f53112428491428ef72d74224842516ee14243ba877b09de14145b884c10a4e1e947e390710b351dee5ae842516ee1dd43bd8b7114fb3ed42d486bf21e11dee2248509083211bc26084f11f5a3ea481093888eeb2e145ae85c3170a29f45bd93b3170e10945bb850b0d221f843f587750d8646e23bacb7b27662e1c2128b770c9e142c7e390710d462dac2ef945d15b1163e2818690884b2dec3ba8b852ae6163c32e8969170e143cabb8b71084a12fc5ae84f11fb246543d2442588ca1974ab98775170a25a45c3850f0b1e12cc5ae8b17075a0fec2248651084a1dec3515577aae61dd45c2841909a2117432e85050966159424847758eea2d728cacfc70d46194458b47758b3655cc232850f08920fec2e1858f0cba1dd45b886950c8e1fa48628779097e465421247758cba55cc232850f08920fec2e1858f09a22644259876b075a1dd2ab9c59b162e19442c7834d20da1fcc3609573170a2dac7f784ef22662d72ab9cb6b07fe3ed45b588bd117e55cc7e9890d08ca1974321815d07fe179c2e586bf0b72) (ReplayFast.packedGroup 6 0x5ca601ca5f03a6300c98e8c3a98cf319c19a82f298cf098c6328b0b0a6e2c1c2de86450c6e18f431f8add059245f40a8863498cb1afc17983372656074c31b863f0a6e169c29e869b0cf645b433e858d2b02248c1768147094e4d5cad68c5f86e6324a62ac19b036530960cd81b69847074c35f8c82981b06cc61f49238a7214f410e81fa85e7321449181d30c7e16d41988c7d181a14e4abd82e905d6056c81882f292473094611892306e930960e98c7d0c7e14e417c8c6520620ba2606c03f008231525fcd2f9186d248e0cc8c3c85e7473462a42638a7214f413f81ff12460dcc63381e703a631fc13182f32a961d1c3928c0d17f24cac55d89d1291a2ec2606c5390a7a09fc0ff892306e6319c29b81e717ea4fc41314923a5ce14e429e827f03fe248c633831f18c9248e606827f03a614e4ae181e71246056c1bc8c7f05f230fc612813d21dd303613f853918be570c0f3892325ce056c1bc8c3f18ea49fc1418c0c98bf14e429e827f03fe319c6328c5d863e4b9a62acc2305f23192131c42503ce2b720e9c1d3208a098c0e995a10c6e0fb435f867884c7074c62d95a10a72098c5fc8c5500c60f8c36c8c15982a310a62ad04503a50e1629b853b264d098e0e985370a76098c1f183a484c7098c62a82b30a7214dc5fa864517e20c145d884f7224a1fb4362838498ab14dc0e995a10b5a169c29d8c51a5fa1862131c26303a6411462d95a10ace305260ec5370a764bf260bc14920a1305661b855b1899098e0e9904500c61b6462141d384c60b8413182e3182e19d429b8c5518b656846288c1d0c7a12545ec8c130af61efc38781d298270f6c1f08c9883a7317460981d318da11e460a4c5d98b2074c6344c5584c60b8c62a4c5b8a7214f49694c55982e1afc31e8c170cea125460e8bdd0a0e31725eecbdd136e274c27989c697bb2f745eb850117e52f7627d84f517b9305e13195a10b4e16b430b953d0c2a037c11286371d0614dc867814d18c24422131d5a10c6e317c33c826305ca3074ad085390a7a0c2c0fd8c51190e315463283db0a82074c5fed5370af5098e62f8c1d0c7a12541318c1717f9304e62d847918252ff629b8bd9229a321a131c63d18be125429b85390a7a40c411081e318f2184c13182bb182e2f6c59c8af9173a079c5fe8c6a98f3317c35f853d0a6e08840f18c79061a00c431e84952b4216b42da85a70c3209e404380d9182e2f5c5ee88fb173a566c2de919f00d61fa4229876d2b6131e631e84950a6e305c5ec4c5fab4216b42d3867518be0fc430a4c5f829a3074ad085ad0b4e14e429e853b0cea185430b869d044a037c0fd935726aa013401187c9124a31c42ad8ca8983b568465e86752b423074888806318bd31be0ad940c98bf1b646264c1dab42322cad0821b18de089463c822118be327c65985ad0b6a14e4983954905c6307423c8aa12b760934aca8af8aa9318f4aa45307ab4232cc64f863d260e55261718494a60f568498382e318394c1ead0821b18de089403085ad0b6a14e423c95bb15f254b415595b318994446ad08c9f19660f6401585390a7a07ec63780392b2e092498395492b82571417182e1183a317c09b8479222223e405f806aab8b56840a48c4caa9316b42da8539007a5524ae15307ab4218f49838494ab2f568498395a10a7a14e40fd8c6f1966327c31e8c1d092a11e447d88f9154256ec57c830d00d60afcacb55c3914a24940f3888cab835684645530785c6322a630ccbd194215046304c89a60e31320adc15702b641ca60bcc89190e11e460b4bfd98d210245fe55bd86822312addcbdb03ce2ce2ad6c5ad0b6a169c15f82ab01a6186aad0d5a10ce614e429e822903f616b42da95ad05520ac406895bb2066313aaddc5ad0b6a0ac431b863d0c7e313c0c98634ab6f068431a55adab4216d42d685390a7a08a40fd95ad0c220aac06995bb2b67066c81955ad8ce618dc31e863f189e56cc0a490ef032a18d2ad0d5ad0ce656f4ad095b72b7f2b2c1a589f2ab4356f4ad6906f2b4256ea837c5b50c7e14f429d888b159622341a08add20de0ccaadec673192656b6339837306f256ec0ca86d9285256b2addc673189d56de62795a18ce616b42d395b72b42186cadcc0dd0db1568629b830d0ce6169c88380db265656848ce9275114a24a49f888c6ab6f018c36c4c9b8a6e14f464d55978b5a169c30c8c790a6e14f403080d903c6565aadac6c105f556ce2d685a70c3219cc30d55b1a0222edaad7c74310e556b62d685a7220e56ae06e861aab532fec61c824d186931ce02d80570589314e3229116980731cc629824d18051d7e3af83b0ab4f0e6424a55a58c6e19fc306867cab4714e429d84ab078d568616082c32211563e246958eab3f04f40d7559d82ea43bc627559b8c7a13bc248939d28de26daaccc4bf09291cb639682faa60f4c1c61a559798be09346035595980e4814155559398c231ec1268c08ab2306e461c51218c6e18f431f8199032a4482a8ec5390a765472ac7c3ed275154f629b853d04c2326e10f81e298bb31742a08c9aa86718f429b853b07da124c1d4532d81e64cb29e5c2bf2a794eee2d585b10c2d4e6e71e816b19e91cae3958da4a20f036ca194fab87e2441a395c16d19e91c8e391872a9f47035413b4f9f8b4a4f2a2bfc5d10afe154a6bcc4d10cf1))))) (q (q (q (ReplayFast.packedGroup 6 0x4d12601c149288d2ff629b853d0492093491f8c5897f34f3c3704b51982e3102131cc9701960314064826318ed07a662d81e88a8f0f3431b863f0a72151c64c41e998d207a4613812f17f200e40138bfd16a1151e1e993050a8d2ff605f86cb111a0374620488d911a325a5a8c1e9184e04bc07286f517fa05d45a84bfd822e2dac64e488d87ba32b433b8c9883d316b42d3888d17fa07a430c4bfdab723102446cca1027e31a401c80270ce6223464f86750412326409b86cb17fa184c64b4bfd819203146208c05181e065c81b4bf9841207a464f4b6b893214e429d849d0942326487c8c9496a340cc6204b39830a32720f4c67319410296607817503d255a40528102960f18fc1828abf8f420bb248ec91d060a18dc95e867e923b183c650488d911a183c64f488d879a304c1ea87d1ab4632523d0c63f2a7a0baa34fcc55191d098e6438c0f180a01cc04a41e9810e07a413181951881151e1c98c9484c7038c61880e701d23064613802f007e3f120f4c5ad0b6a07a41588b07055907a66078c8f03aa01b4060817504c61b8438c80070a7214f40ff8c690a8e309c07282fd183207a4103820319020b9462c4547981e323c0ea80e3010e00fc2a38c311f8a039c0178c188a8f00fc64786370b5a1adc0e985470b170d3443b454782b60d1c179c34d157d075629c853d04fe0a1c0ea42638a7214f4050934904fe07560ff8c6883a7098c0ea834903a6075419f906f2b7d074e0ea833f0b5a16d429c81d320620aa415d8c9a83a7074c31f826303aa0cfc2d685b505da0bcc8ce8341118e0aec1568c6725cd0bce0e9863f05da0ba417981d5067e16b42da854700822c1c1568c6706660cf22a3c1d30c7e0bb417482f303aa0cfc2d685b505520ac401e858a860f0d2c1a08a1885e71afc13181d518460bd41bd8c71160e31ea131c54703aa0cfc2d685b5060e2c1c1318acb056222940e982bb19360bcc64d863f05da18fc2c5cc6722960cf22a3c3070a8e183c183932b14e6075419f85ad0b6a2c1c1318acb0562260c902947f1811151e2a383072656326c0ea833f0b5a16d4583826315960ac445281d30c7e32f4645869705da32dc4c1920518ce301c0b58c328a8f074c31b85770d7e19ea183c5ad0a72075429e833f0b6a098c56582a903f60194030959103a6075429c85ad067e16d41318acb055214f40fd806500c20dec9924263914622940ea833f0b6a18fc75a834f0666056c50341d583a618dc2d685a704c60754627867d2b56396a0eac263191a07541838b5103aa169c131869b2a7a14dc5a781d30c6e18fc33e880719422c9c1cd8b3909160bb2183c53703aa2d3c1598b6a84c7098c30783070a6e07545a786bf16a2098c2bb82fb0fd21ecc2a381cb114a16d42d382770b164b94973458b83aa14dc5a786bf16a2098c2bb81d30c7e3f32183c1d5114a14dc5a786bf16a2098c2bb830705f61fa43d985470396074c31f8a7305da16d42d6860f1246162c15a8acb0556319c19e940d18da281a2c5c53703aa2d3c35f8b6b16a10c1e13181d50a6e074c31f853d060e162c5a8932b2b020ba22c5c5770a6e2d3caad81cb05e50c1e0ea898303aa169c277869f16a2140c593426383aa1afc5a48b5104c614dc0ea8b4f16a219142de863703a619fc25f86930fd61fb436186c5130616b42d384fb0a621f441c142f383a618fc174426389f6260a0eac1d5123a098c62f41d585e6319413187a103a9098e48e81d505e6319413181d30c6e169c33d804d044e162c183888d2256313a183c5a7009a0c1c5fc80512b3a21525fcc5a7160e56b431b81d30cf619f4a9e863f24ea051c1764b078a7214f410c81fa860f0c1c0208bfc923b0bcc0ea891d0a6e098c6328b070c6e074c307867f0a7214f415e81fb2a7a074c31f957b05da4af45fe91cd17f230ea5fec5ad0b6a0da48858306960f0acc5838b6b1615247617981d52a7a31940e986370c7e183c33f82ed2b1e1e8417981d52a7a098c29b8b0706e6324462b8541191d1e8615d833c83ab18dc2d6863d0b6a18fc60181d518c61e841ba891d2b6e0aaa48ec5390a7a07ec491806100ca06e462647a185e6300c0ea8c5d18c5075631f81d32af616d42d68c03210e0bcc0ea830725ce0c7c60643078c7e31ba0eac2f318ca300c31f81d32af631ac63a87a103aa04b42da85a7060e30ec19e8fa303711e862bb81d30c6e0adc98d41d58c7e074cabd8c7518d6075215bd58f0cfd07562bb81d30c6e16d42d3867f2b1e075419e931d04ed07562bb85372086322461c8c35188224741ed8bfd03aa0adc3d04c7583a618fc63582ec98db0b9c8e68c6d240a56a406782ae98db16b42da85390a7a0aac0fd806100ca06bc6178c1f02ee302a635c5b50b5a421c31e863f0a7214f429d903105ce0aac1548375015a068c0d0921e98cf00bc29e853b00f603b40114c638b5a16d415489231921308611895049807098c6328b0b0a6e2c1c0e986370b5a169c29e8c6712de300cac08619088a0bec3f586c30cfe12fc58284fb0a61300e1318c6712de297c6328b0b0a7214f40ff81d30c7e0bb407f8c0318d631b463a8c6306f2066417c8c2098db297c4b780ff18d6050c29b8b070b5a169c17d87eb0e0e06e458280dd09f618640b98577049a556a635c537160e0bec3f58707160a13ec61c8c35049a) (ReplayFast.packedGroup 6 0x308246cc033226d223644688d90a162372446c50f0a2a23f23c4c6490f11201e35f869a8eff442428a88e08ba708d42e9932887c70f8ca9f471ba0aa47640fb471786a60d1456e46cb890a190a34ad0cd20ca1a5234fc65112e113361c483b089731c6c08a44518ce2313a1c2c3d5217d0ade068888c84570f74225910f098d056e0ff822a811f023c0ad85370a76304a0adc08f070a056c60585370a764a5460e8c4d056e30d41078029007a00cc29c853d188a0f7c365958f188e12e461c8c190196114438893cf183e03ac83980732b524b4c90e8c3688a3032c3bf84cd08a23122266c5370a764c5a228d58f188e1494228840b24c22fea25cc6cb2b1e18dc33f86cb007a14ec29e8033188a13340648bfb00e6008c0758c1f2b1e311c29b93171892149434f80d10c6e18f429c822520920f8c6218c150972127c5f044cd856e30d434f8c37037a0344365958f188e1f446268c4507be083c014803d006616d431f853d0a7613345fd80730046038c0758c1f02661c5c17e82f9187e30ec14c82e3019a0cc435e923a899b30dc01c958f188e313462283df186a083c01485370a762d4485f8797100e30ec1d4846f091e13342928c4896a3563c62381391876201e112904907c6305461785370a7214ec1d4848f1892102c0b5899e8d97313462283df182249845fd80c9100e1b2c09a81371876558c62346cb856e30d434f8c37037a00e4626820f005200cc29b853b0d961bac5a88c2f180e497a5a8c69f186e034401e853d0a7601ec9968023183e038c38b82fd111a30fa403c5ad0b4e186215bc807056e2d4260cc637097e19fa15bcc190c6e0ada403cc190c6e201c33f4c1985c230f21c2c08f070a023c82283ef219d304e2b383a4981f04bc9284c098b5a16cc21f4c0788de0ea2602c6370cfd2eee247931296a318f429b853b07520e941f68492960f0354157456580a206e20add2e7160e2d4404785370a76056ca1983a482b7027404785ad0b6614e460e843f0aca056c491c92319561074653415b811e201c29c85650c7a18dc2598b6b17fa30745dc8c050d7a074c04780330a722ef42eb864d0a6e2eec46d86bf03662efc0ad85bd0c8a517c5b24c05995e32ec2918cb497fb30b45fe849b093a30a25fecca5094230aa5b5c13d23e52d4604e808f0c6e16b42d9863d0a72312c60e843f188a159420f8c4325c2201c62393110966126c5dc46d7807e03cc36b4b39982231240b68bfa960f023c0768b07091e4b82583d3a900ce043a4f6c1910361248e20f8423194521e6381815482070bf443c408f8b6618f4272808f1832040c620891d82864efa3e8c03d18cd098e29c853b253d07a6551808d173d075631b863d0c7e0752081cc4103d2325c64e808f183218dc2d685b30c7a14e429d8143036606e40ba8063019e4ba4607843f1862107c1e28103192a12f461384a1177107a664b8c9d011e306431b863d0c7e148c64c81d5a6b218d2081cc97193a023c60c802f0b5a16cc01f932d0322303c21f841f145502960cb936c811f31040818c7703d232040ea808f180a03540818c7703d2320409a85390a7a06cc0ba81950332066c6188c27181e32740738b6b022e1be40dc86e300ca07ec9a28c68811f02940478167186231041318547832a06ca131c1e9020631dc64081d586f6323a081c1e90fa23202052c1e9190203fc108820d18ee1e8462c408f814a07a46408135011e309c072810304c6039401b8c9703d2320409a80270a7214ec37486ef0de642fc1e68cad07a232541e3849902320be44918c68811f029464b81e9190204d407f8027007e07542a386ef123a27b460780350d961c3c0478c592676040c61880e3000e073c36b8c05049a2c1c63b46d78a7a14ec01693dc811f029464b891d004e07540f48c81026a27b460780350d961b5c2a386ef007e03fc2d685370b4e14f429d80310f42040c071800101ce008c6188075180a023c12495810c3127b62a386ef007e07a464081352676040c61880e313da4cb248ec1e91902032c63b87d1923a31022a3c0a504c6151a34fc219052a41f22a3c027014a325c0ea81e9190204d485f803918d207a407f863f0a7240c417641d5879a0f741e887d1193102960f48c81026a03fc013863f17fa029461880e705da040c3d086ef18ee07546078035018642fc62080dd0372052c09e854683ab07a407f863f05da1e8463b8c8106f61a7c62040a583d203fc31f82ed18824ef46028c0703d2320409a8c09181e2ce40ca8c8f03aa029259ccc09181e07a431f80ff05d61e846208c81181a309c59c920b05ee2d446474c0d81ba567a604c1e90c7e03fc17587a1006231046408135007a01ec0c9932d20e6327461380e316d6040c92886e9030e1bcc6478b510231301e0f48c81018e247463b4bfd842a084464f861118ed2d4618f80310b5a16d429c903118d20be4613803f265a0aac1b841e9988256e40f449ed80b20674091488d85324d020f4c1e918810aa634b833c83d31b645a88c7718b631a44468c8f050216b42da82a903d2098c36b8057009e03540678c05181e2ff4036808f02ce30c44868c0f192e16b42d98c9d087e062420f89ec911b03fc4468057009e03540679121036522360a48c5b18d22d4463b820504c600e44468027288e06bc61881990336309c607812f238a)) (q (ReplayFast.packedGroup 6 0x20f400884710c92191c2098bfb18462062209c4130ba60044237805900ba53fc2ee85d710321ac447089170d7e160432d907b09b619e2238c83d092e0b1c165853f0b9e11c400884130b321a24a7f88b90d7e172c3d6869c8d131a24406c6bf25811eb63d6880c8b330b1c165853f1012104c2eb85cf0022245c35f85cb0d3a233c2cc8824901318ec35f85cb0b0223e433d453f88e2004420988a111822c64a7f862f0bba175c48188e720f6248224bc413107a11c4a628689069a004424b882918462034a7f82c90bae18bc41291cf1035125e41e84710a7e125c40c453f88260044abd8305298a11c4344853f0b9e308c45c87ad8b32229a29fc34d27fe14fa344c0110ba6228440488910b3300b4019839b011a13fc3d68d1888e3104c8c587ed0d8a11c42cc957b060a1a2444794bb106e0d4c1c04689aaf60c142098347070116660088413058e0b2c447834729d911c62e28689082619441a6946d294a11c42ea85dd0b32210c165899120f622aa421c65d002211bc93b85a70b6a16cc28393f28b33104c328834d294a1664a36918b0fda1b143f388430022104c34282c70596447422d88b09087104c1a68f812af520f6209885d107a21c40088647162e217c165957b060a2004a5d88bf106120f6344883d0b9e21a4008805900ae00cc277886303720e6c60e8ec6907b1d0c43888078b96201a41dc65d09b51ac62e78818892f0044468839b10e2015c016803310520234680833d059652ecabd903319d50dfe2e390c08023004424b86b118520dfa358c033226e226a1bfc49700221ac440c88d9119a104c1a68033005e4cdc480837f11724ffc3f087b709ee24223bfc1e505190dfe20986a100b2015c02d805d059655ec41183050a061edc3f087ed1f8e1b14a0790b106fe211c3bf82b320d12066019913712311ac6019913711d1125e0088033226e23ca19cc65b0b0219e2008c011005e00cc19c8819092e13bc8cf8c291141125e24b86b109de467c614890e8d6300cc0178818892f104c019802f266e20ec35887f90d8600bc01984968d63104c019802f266e1ac441dc50b111a117c6148fed242a240a2a1c64522610ce620988930672150c3584339912600443f98fe1107a219419c883b115d20f64298fad11ed0ce619c82fb11ed20ee3dc8c2a8d634254209401188261f847e388430022224c84a854391de143c285851311ae23b441d83ff08ca3f4c0af94b1115e23d41ac908480231f847e38033005e4cdc44a8011082601640068127060a212c41e8033005e4cdc02c800d024e1ac42a1484b882600cc3f08fc700621eac17b8e191bee16042a08e208a8700cc017933708262234059854303551ac6017803106d230a43a186b09087244c44a8033005e4cdc3f08fc7112e0046209805900ae004402d805d205e0f1c425888d0eea20f642188fd0a2620f2421c50b0a32210a425c4130ca21a8c866884b0bba238a425c4130ca243cc8f386a7219a212c19f88bd047e4a9a44bc895051a079432d8539082619443f3911f18360b1c1a682fe912b00cc01793370fd61b0c2098895112e142c24bc45f092e3f6c24a4c2f851a21b2489c893122630ae3a1886492271f846158645122623da615c4130ca21fb436287e1202a244c47b93df115e0d34a3394a50e5a20ec2ee82b320d2235a489d01510a71ee445788531e1523a63a1886890a70cdc45747ad8d2e345a156c2ad20aa0a9a34dc45f0929104e34d93b3005e00cc429845f092e244c2778505124e20b446985c32b5e44dc046891b0c8a1a4c3f487e10eda405480888e928ba1584222815102be104c46285a10f5a228a482c34b0315214e02c805703621a6c9d98033005e4cdc48288531226003402c8125185530b62e1957098574adc4514c29805e00cc22f8505092d309e27b9570983305fc0bb8df0982335340bd8d2c9033117c24b473b9c5e480c6f3469b8e761a6a40ac64729391cee32c931f0cb200340058c110e76016402b8819107606bc32c802f005a003460c86b9184e205260cc83b0be60164017802d001a42cc40ac8ed024a224c089913890233684a3c8e368e7719642f9805900ba1cec26d90b30d72309a39dc73b103e196460c86b90b9e3f5c4118679102220542bb87b49833207c98f87fd00b2015c0d88c27103613042868ed88e77016432c805d1832309c26d873a984f4c7c006800b29ee30468eb81648e77306432c931f23ae1cea45acec528ae368239dc05900ae06c4017802d001a002c0b288b509ea1cec6088c270a0e3682613c16708f233ba45ac02f116a210c0a98c110e75306602c80570be6196498f81b1005e00cc02e86b92166136cab048f985aa1a7234dc8a311f21a6c35f89270c8e3064ad74c1d80663b1434b8ea498270e6c68c469b914623e460e869b124e191c46c891b0b7a309c4398b51118a56f4164917d182600bc0168dd11a4a059c4164c278c8e228c60cd46d118a0b2c60c469b8b961a6a60ecc1d124e30869f18c2110e5308e19b8f0a9843016402b802d105a234c0dc9282983b13bc45188f90c8e307416588c528da56ba60ec8a303a6306446295bd28d256244824c19aaf60c1432394bb105a22fc4294c138a0220b2608ce3508f23622603c3af20b52fee45c85cf1181174e44d85cf11410ce619c85d296a30cd478548dd8b8a) (ReplayFast.packedGroup 6 0x22c600593fa915f002c807478780161e1a455c00b2035229e00591d2877f002c1df48a38016508a450c00b2031227e00593f8913b002c956489b80165322233c00b08cd225e0059414912b002c7ea4893801641da448c00b2325223e0059112911b002c9d841ef801607ba445c00b276922260059104910f002c4af48858016243243fc00b233521f600590ac90f7002c806487780164382439c00b22311f2e00587ca90e3002c7dc43fd80160ff2436c00b20f121a6005908e836b002c0da44bb801612ea011c00b004501ae005806a90cf102466941e783ce2172432cd07049a3bc2431c5e52921217e31e952f011d217683090752a3521662ee864f0a121a8c7fa8fa88efb002c1f890e8822b04c408a444b883e14840c2844b0efa4da2018c3dd006115462a8926690a7051c935484b805255da423c5bf28e9092e2cb824a908716f48a84829827a27b2183c34d060d1d261ac87488d6313cc8f044cd8a1620a2200c0d30d610f3e1e784cc80b3100402c483d818255a241bc19324fd170632485c0906b1a14a1a4831a8ca3a3a416c34d27fd1c7e104871e905313cc8c8482583224732411c185025e03942508005261d00c62918030903f3b0477281891aa1206e32e92c4903348948924161801605848644805a19a479c44f480188ba134424947fd808600fc25a47dd999e102c70a41b780a2013c0db47bd808600f47698d4d083a3b323d6c5251da5154600585e92062196c2c092eb0aa2411a3bdc0f3256645ba3aac33d06420bb23a1c00b0ef51b2e0a386cb24d500163718763014600141d8473d81ca4cf2396c02501821b22358c435016d1a9622e865d22691a2e00586390cf24eb411491968d13143ca7345d3804e00946624599828e1214935456b8016058493b45638ac62fcc27c89d28ac713dc28189c6888f19746bc422780160b349fd40b581a6111a058ca4b13fe0d64508405d833e45aa02dc133022d016612080b10109015e19b9006809b002c0359105044e19ea023c00b01be158c882867a806717242c38552806304dc24e8185099644a43e7402f801600fc896402d85ee4c62008c02b08120f5c025400ba76600cc00588d91235002e026800b00662314008888b27e2228a005c04d005e00c480383350066002c43985c5105a004444588d30a065234007c725001b1fa4348400ba1b2011c0178031200e0cd4008805900ae016c02e800b100a0ad4400400b805e00c48038335008e15ac02c800d0246015c0d7800b002202d4016800f10b24d8418f91390f7a21f40bb957e801f011c0178031200e0cd402b8059035e016c008800f03ee00b415a8c2f10ba079c9b08ce11b260c7c0b38e268ad7004441a82b51061011e02c800d21b2048c02b802f0062401c0d7800b002202d432c833518e60134016805b00ba15ac3fe8801103e338c6ca8d3f1bc201b4060880523e213cc748809f008d15ae02b8059005e00c480381af00220cd4639802d19c6365461c859902da469426f8e8e809b15ac0198011005e00b40188927111223442e9804d200e0cd443888290b8e08bc15a808d291a2ffc600872129c6239c344865925751a262b588d1009a00bc0189007066a21c4414808d0022222415a85d300b2015c01681af19c50136026856b1182228402d8011001e07dc4448289051a2482026c56b002222240198927056a013443845d38ba615ac0198927009b173402645d3802231ca026c56b0d7a01322e7c4231e610a2611982888ad74ecc2b54599805e00b4712456b8d7e00cc610453f83ce418224bc1671c8900ce24b83510a7e0ad42b580330ca2228432686510a7e092400885cb0d7e4a8444e458b856a0d442b5c757297d14fe29f8033101a21c4a2185cd05664ca42b58239118115ae40684970bbe00cc008802f001e00c402d835d05e207dc4508305051a194439e89208a7f125c2ef80330a7e21c42b5823320ba22822b5c03316a2230229fc4970bbe0cec19b885f0466417442e449780660044444880d06762164019801111120924005800f066e21ec12384970066004444485cb0baa17742eb887f110e14e4a254497a9fe21da210c35d0d11104e327853e806700cc00888d9092e104c2cc8858882700cc20988d9092e170c2ef842110d222e411785d2884300cc20988d9092e170c32284210ad6217a210c64508420bec3f08fc72116223a24bc2cb2af60c140088497110a162c7744497859655ec1828413092e21a441187dd011a1884a22449786a2177c165957b060a104c2e184970c8a3e1c3969183056a193c432886d2596219a019c02f006200cc19a9006806700cc8d984130b8600442e7887b1172177c1a886452306194444745cf806646cc20985c300221d54344888522a221da238c5e327d5104e2e78011006200cc238855710fa233443183510c8a16f42098335245a229a344c2332909173e46c80110b9e0b2cabd830510fa233415a83510e59173e45385c50462521c2e745d386ba0df22e7c01110f91666442887b10ee1914a61453f8a161a8a24bc4970c8e11bc008887706a2016c00781f7006644dc146889b113a16f4352868a892f125c323801100b6003c0fb828d110e00cc89b8de91109125e019908b0fe61b04a6b913705f62332238c5cd10c500463a18010882700bc018944305e20acc182872c8023))) (q (q (ReplayFast.packedGroup 6 0x106c4114865915a107c20d8d768f4721947924497892e33ea181d32b0606089c31d86bf0f4625ec4a885cb101a00cc3dc82d513821d1c33d87b30aee226c87889ae9137420c4cd47a38d7e18ec2e5880d21e20b5433d857727660c0c0198809044e311c163889b130625fc4be897312ee193484187a32489226e18180331012172c1138c47059a0b3c31f82c7113e0c443dc822d10062d4444d8948913f1d1c87387b30ff6227c32a88ab139a268c84189b69157175c836489f9392267c84189b29137253445387b512950c0e16d880c844f0b2c44f89930d7e0b2c44f8993131a25c44078c47059a190431d89852172265462487f50ff21e343618947044e4634277898918ae262c18189870a1e3f647c984bf11350c0e165880f112625c416686410c760b1c95788ab084a0c0c4ae4c5792e22654328850b203e3ea47c983ad130e1dd41b94c5588e210924a3c1b306ea3b0244fc2cb131a190416582cd188e25c49d9899518921fcc36082cf113e1edc8cf894711c6263a624c65125de1eac9f0895d0a1624c4624898a913f203c277889e9893524c4ca880f0a1e261c4558fea988f0b2c6248971188e18ec1a4834d12ba4c7c4ca4c49988e18ec624931f06820d0c4ad4c4986823122626c38b209531261a38982988f311c1a28341125d311e1658931069625c2622d50d0045310677081691b490a4e11885c505260c423edc15128c51e1e35e878688570ebc3ed9543085515d632d85748e87052406e874286fb08c41be4c398b8a522261ac45d099e1252461c03d118530ce07483dd121930c63208490985f04dc09c8d969857001c0834c2981b24f9a2a6c3df08990a5e0df829707de1534823928b04a9308e0a584da98430d1c8d647898aee1e22600c45b0f112fee32785191ff52a962fa8aa483f707140fd4b8594d6044c5514ab99686044c5ef4ab79c9e39442048cd8955b2ab46918ccb02d23372556caad1cc605b46c74aad82ce05ac6e7435b82a614441ad4aa5816645921d5c3e3284e0eaa1abd33707c61a92058c0b106be0d5a2a0c54106d12a7e32e956e952702cc96d435796920d5c5bf4a87950e51845bf4a87a95e0d741ac8ac494f74ce40fb4a6da05a072252ec65105fd278e288850d178123fe4518a331496142452148a391fe144c287850b1451227675f85411d6521ae26c806a903301a403284da85430a8486f85b886d32ab440c8ab718020da45fd8a5c8d77179c96b436986d21aec53d93b3157221ac28988a302be278a1b4cc0110322adc1b48a9f08be1aec53d889d27662ae418f8a870b861a443f08fc714ba143c27683ff1525297644e833f27662ae43d58a6c90331aec53d8369153e227440c831f2a45257e3fc86c3201520661b48a9f0b964aaa1b4ca8706d2257c55b436989e21aec53d889d27662ae48b886470fc23f1c536881927c229741b489e292bf13c435d8a7b113a0cfc9d98ab9235a2a944af87f90d86402c5498fd3063e203235dcb51156e1aec54f864727662ae458b8a6c8d772e1435d89e2970b4ecc0ba830f06ea227255ac1b31d45257e9d98ab9210a257c55a850f20f62a4a4a9c2cd03c522765368c2105964ecc55c834d113a2adc2e5833705a20cb49559408913b254c55693b3157221ac27d8b85154a22740d98c3f2b1130869d98ab914f62d4455b859512a613ec5564c1d88ca53425ffc23306ba0c524afd09b210a2a4c83d8ab48d7721ac4af85050d762a947de82270b6656224afcab727662ae44af84ef150e2ab42e18b850d222a943f087eb1f8e1b0c8058a931fa641ec0af8ab514f60d1c842495fa7662ae455b8a8712be2ffc53d94d3155a2e145524bff8b2a29b235dc50517fe1aec55c4bff955a455454990710ff21b0c5ff8c0192a613e45434bffa0162a1a5c2cb8517f71fcc3608bfb0d212e162858b8497f7170c5434b85a12a29b25a8cb5127662ae25a8c807155a1afc54385cb21e22a7c2778347235a2a94536865d059219441a3886b13da2adc2e5924314ba17a435f8575156a42143f98fe128aa2d060a88b1988ca3f4445ec403117927b627b85949323450c296495f8a06254a493c659263d0b4ea5b94b482af0b4c0ab832c924324840fb439f873e135c24a49218436087433d4595869a1944164882d27b6165248dc231170907b600481ec8afb411c2be90308f83175c46b4733a0ca1eda2bec57d2001000e06187350e661c4436e87c10006028248cc2352a81245e8ba82e892270364998490f804a031c85f490d8266132c894805a92130d347059094920716a42d7934b26f5240607493868e2714dc32144b9842a4792000c2050e261b840508001000612e247ec147091a4dd247cc1a72476069247bc21f05d123d61f28435276d15d62c087c7259a15d433d867907e2053402348f3968241ec59846298bae18a20fcc21703f123be22a9302801f170c281800f1fb923b62e387250eda023481148e982a21582473c6590cf9238e2c391c891c3077494548d980ea059246bc34720da1fcc7f086c10d1e189c7d948d3a7d2094a468c7db20ea41c20f3c36303cd233e32e810884f7174411c83352852078413d48cd827e0664ab248c583fa07fc03480210789002e0058c6a9187002c7d548c18016230a318c00b0c6122fe00592b0917b002c7e447c980161f2245cc00b215d) (ReplayFast.packedGroup 6 0xd1c8d4909a8fa71a1432687d32199157632e8e6d24ee13442328e3b09aa22a471e85cb0d7e1f1c299855d17b62e745db8bd90bb20fec2df833b16e60b1c6458aa08abb134473684650cba49dc71d85cb0d7e1f1c299949509aa22a471e8b770aba2fc45d68bed0bb20fec2df833b16fe0b1c6458ab296ef1afc5c88bc907360cec5c889ad15322c265bb88928abb134c2688e6d08ca197493b8e3b0b961afc3e38533292a13544548e3d17062c2419d85d90cba49dc16388a908ca0b3445e82d51126228433d8151072e15dc1d68e2304620c5c3a390e529d2157432a8b26961314cc5d88bf5283616fc3da87690aee53bca6785e916112e0e5b08b830f6a15dc65b4e798a1e10945aa951f21993126624861a9cdb1344735c65d1ccf1194ac68dea9cbf2df45818fa5168d3976a4d8b589cb32c5c59647418ce21d044604e518686552a727c30b00d5322e4498151191538f635f85cb0bce0ffc47788c10c2d38ee32e8e35a99a00ca719c64d248537ae45e8dea8307135432e92772aca0c6c0c1936f1d81389600c94fc9c472a6454587b506d10e3e019913705b60e3a710c4d10b6637ae2838fbc9bb7429c14e4cb5807a32d214dc15f06790a3e147829b0b7137169dc81aa9b7b05fc6a14d55a2361f3269dd05f05020a146aa4427884e1a42699cdc51a22059c72c4497892e36c2490ce511a12059c6de41839242060c0bc817d1a65060e69d81831bb524866ba8e1302ee39620e2c1c5124133b614f8cec9a8b35146f581771c650c8607c8165064249da70cc6970a0d38560ba81b29a7f496c04b80791fa124de4fc850f140d1cae8e6872a89ff34fc49b437f89fe0dfa2a2c5bd0a89278e28989e291df179c477439f88c20e7a2bac5cb0ae9154602085508e5b00d43964e0b825e493a6ffc3eb0745074610181d08ef706743bd45998c721662318d2a90c61170627f85c0808f0fc40234011819200426fdc989131a13cc4c94937927e24ec27989368e2f0d3c38b4df989aa55926fbc3452ad5372618f83729a37372472e81671a3537ce656841f198537a67968dfd05ee3c6a462c56911893336666816d1b0532fe65f816d1a4d3776674824d1ce100067498d5101860002480c0711201360631f8c4699c7388c6e98f5b1b023e4c79f8f17025e0bdc6714d3f9a7e288c27f8a3a98ef31dc735820d1d0d374603081e29b9f14ec29c85b30b5a46526e5d26119ab3b7471c816b19e5331676e8e3902d2368a408c811198a33540b68d88998b05ac0b48cc4998734ac66181671a71369671b8def02f63b726d0ce3d1bea05ec7724d9781a645ba6cad39b1dc122ce28388ad88be13b2432c865116622b2135c33d04d60bb26c7c0c5104535e606280cb1abd35de92d81a49ab70f544874d4f9bea3b940c28d509a8f0a843f84d3f8a06140450e4d25a4de0692691ce671ba2059c6924cef8c92531a000ce931aa233bc6fa80011d09345e51a8a4909fa2882680c06124b533be7508df505f23a12676c1c303ed31066208e3c99d7059c6834ce381860002670c2fd05f23d4217ace131bf60bd46ff4cdd9a9e38ec0bb8df299b30a647fc4ccf85c619ea665c267283d29ee1518a7a997b190c65bc2d50cf532d6068804c8e571cac7704cb38b0a01aa657d47d067932b66e58d1d02ce397a655cdef0306352a60fc131183d31e635c8c79067907ee81881fb05d9173e2e78d5a99530dec7444ca792a60baa197c2d102ae0cba4a9c95305e1329618f833c9947122c2734ca186f63c82621c237116130ee02a805109b530de17582f10c7e09ba60fc2f900012cfe29c8c4b1876310c60f8c37182a128417c8b3e993f051c36d4c9d87da5062427c2cd05d91c3e11b81b484d309a442740078dd61c3c083800701ca073c6ee4c9b8b4a16c42d694cd04ed31e663c863f0b5a18d418f956c98f3190c63c8321282655b264ccdef1d7605e471b4c9585ce09da16fc273192a0b7a64bc45f27ee54d22abc537091a0b7c2ab4c958b4e16d413c42df85be1b2a649c5a529bd3246673942f1b31323e1f383c884db096c1364c8da6be06aa645c231261914ce299853517e9322618389f5068e281a137c26f272921a60118869072d321e0a0935e990b3b4c6a384231d9131c66388d830262365a641c039006e377a635cc6b0196031c6764c819d163a440c38de098ff3224ad4836898fb0bdc17e8e7898eb00dc63a48ab88463d4a39dc73b115634d40c18dd498f70bd46ef4c798d5a0c6c3214c778416084473646dd8e5a1b748654c75807600e46fc489d913a39c2639c041043201aa638c135025e378a637c04100d531b617c8308843f087c11282f098d7338c0648e8c98d338f46a881771be91bc610f822505d90fbe1f7838b0de1319e44b83968a8b0bec322854498cb090489e82aa98c707ec81882ee837f01040f78023037e0bba62fc137025e37b21c2c03b070931760cf909098b319fc26c84d1024d012e3e7920924e100ae015804a98af033c0dc4c498ce21862623c2dd0d95306620e934724b20f3a608c1a323992d465a88c11042608147804c1196a23be41048f1896a3081c10a82111df926ce10a947a933f0a544bbc21903ed0cbe19780228ea71d4c6cc48ab8e7605f40bc8d2c80030a0c000489f913e3064608489f9a6a37540c28e389137066c906482387a2)) (q (ReplayFast.packedGroup 6 0x1c5e38b8ee48f6b147c2908ece8f630764abc4741839600ca398c51f1d511c5e28f8eda8e27034c9c443038bfa0c0a349ca332186279a346c5cd211115ee2d485af0c3514a66e08e5502ce343221ecbad011a2aca1c7cda319e6059c71c435b90623a72181c6070b710b0e2f38442857f3a3c0638cf083e30a9c2f481f503e2459202bc3f507e21872003c65d000e18f4ac68056816323c4485839b1195015e00385b30c7a1394003805701621a5c86840b18b6622147e840579c42001a026ccb51186186a003c4d509a219742698007087a214c93b835b05b6015c21e86bf000e332c95e84d50cba134c65a85cb253649dc268885305860e3c166949505aa0b3c181867b0bf61844026912306ea539439d8a11144202c4a1b8ab6809b197493b846509aa134c4548893009a22f40ae82bf298110f6232865d2536469426984d5000e0b0c19e82bb04c2060c4418033122210f448a868d121511ce01e80430875105e32687c085870b0c32e846523490ff61a98ebc86430ff421f42c3a536105c00382c3100e4af427784d50cba134c35f8cb50b96134442984bf24ee0c84665838f1bf20b5418182cf10120dd433d85770bf6539439d85290af611cc513457b8af60d1c699457b9412282c3da8a128a5328f45128a4d0f6a28ca20bc00705864af435f84d509a21974269846524ee22a41c79495059a0b3c02688bd11260afc477815d188a0dcc255955886b722a40c1431782ca1cea161c00709aa134c16142bd857a0afc03542c391520cf40c1c2c1058601aa003c007209a001c268865d08ca4aa46f5400789a2197418b84650306001c2e586bf24ee0c843e382c706b62f5c51a89af176a2f4c32692f7234a2dba1adc65d08ca469432e8317000e172c19086bf0306135426883750d261c4c5b98a3d176e26dc1ad8af8800f119432e91a50306119418b84d509a219740d98853067a5334471824924ee0dd4ab282d518e22c4463b8ec1008a366ca4a80070ce222743df857b1d7d0a2e2e184f7089226420c1c4650cba469418b828b06ea105c39883170516172c35f87c70cba49dc1638183082e13541ba86931422291c71989ee882f135414585cb0d7e0c5c1ba86930306292c38b85288307197418b828b0b961afc93b846509aa105c3a091d506361a4c3d8835303051ec68c0834d06a227a23a0c417062e0a2c1ba87138e261cc61a985288e2713542e586bf062e0dd43498529068e0d444f546938f8e17a430b861b0b1a230ca7944178cba0c5c14585cb064211948d284168b7f377474543218bce3f4c0418320882f0c5c145837509a613542e5865d0d7e105c93b8529068a1c5c5b685e926ce2e0a294c31703661afc76044178366215420b85e90c2e1d042944417943227cc1a184168a5328cc51294cf26ce15dc3da8a4c882f0ddc760428b88ca19748d284d1227614a42328317082e1a4c1a9828b0c8e16fc8c787f30d8218cea6b94b5133516fe72c8b668517134432e84d317562df45e285dd0a360a2c58185bf17de14d431487f70f6653a455885cd27da08d464e87a9226e4bd45f5863304ed16fe5d584d108e24ddc1ba91371f0a0e6c5f5428b87f6146c2ee8233013e0a2c5f785350c521ec43f985bf1fc22fac389954a85170a3423881e5075a0a2c398842c8d2728445248d170b2a27fa20bc4d1227614a418b8bf314962f1c5d68b7f0c8e51bc2e18345082e1a4c3f487e10eda53bc582884727da2acc3598b48908f2eb464e87a9226e11144238bec8e270b1c389452989a212fc24c8529227629dc28987d3152a1e947e393e1231e43344798bca952b12fc358852a94ef134489d852908ca0c5c32e84bf234a29dc323923d0fc23f1c80a8a9506aa282c8628a08952b143c5058a1b13da24da53bca17144628c41a384f10a1e3f647fa909a8fa70d4c28987d28a531194268865d097e29dc89d852909e6477c3f586c30a621114a8a87a98b5216bc6244529897e2ecc5e684f10a22112429487a90eda211c71a8bf694ef0c5c2688a5309e6477c3f4876d144a170c53b913b146529deaa6941b073244dc52647d389e614ac36191ee862f197418b815f115221f493b455d985a1fca23ed085160110e62f3943d08710c5e26a84d10cba12fc73685cb100e214c35f84ef0f8e119493b88a91c7a38eca4a855d062e11f45c48a9516c511f632e92771152172c35f87c7100e13bc2ee847317a62e5429a83fb067616ec5b782c719162a72239c50f16ee39e218bc4d1292a13544548e3d08ca172c35f87c70cba0c5c239847d17160d1c3e94473862e1344a4a82c709aa22a471e84650b961afc3e3880709de197425f847314ee2a5619d8347059a0c0c45e82d51126228433d8151072e15dc0b883ad24422a5253bc347171a193484292430ff22b7c36185e92a4214c2239c98716a62da41cd8ec72772024430d8c9b1a32023453b431789a2525416388a908ca172c35f87c7100e13bc32e84bf08e611f41a383170fa70b1c16688bd05aa224c450867b02a20e5c2bb8313075a1d1c3d990e521061f345f44317897e197445484d1292a1afc40384ef0b961f1c163847308fa11945d4833b058e0b3454288bd05aa224c45082310cf605441cb83170aee0eb46aa447d8d7e397419d8b59131a2c2453c44738a1e32e46e98f9d08e611f43e9842516ef) (q (ReplayFast.packedGroup 6 0x4b40a088d30bce4d9c30d86170b720eac93181c7188a23d40d58ced00012dee5578be90b822ea2469c05709b6050481093890c3617a43f7c37329591c4e0078c9f204230ec4a9815f0a0e496c4588c91067a173411b948e85bf20648108c3b029a19bc26d87c92ace0fb41668c44801f254c00782de8afb11c41d789c285bf13642b088ad0b661ea438981a524de199c335856e801f29f400782a5938a271c15282df0cb6175c4e142df938a271c4dc864f02a2057c4c68fdf11ae490468c42a59042271c0a8815f02ba120c60d898d0c5a27040f783a1226d0a6e3168990801f29f4007404d86e606aa007c04d001e254c758404d8536003c4a98eb1001e173426b895308be120c026935905ba49e485492630b5e533a026c15f190e238c26b8c97054a13849f6837303560134335861d277642dc389404d88be173426b84d9197a326c2c6804c801f254c33a866705be0a6c00792791d5a39e4755400f8906306c0ae815902be054427793590912138489b82cd05e2329c0e5857d00a60a344348c8f001e08b42cb9525090a2a1c469400f8fde2dec5f9800f15652dee5bd8b4716fa542c5f74b7ba266003c3f08a79105a29aa3f7cbad17562d642ca8b2085bf1fbc3338b7b26b20b7a5bdc7ef0ce2254c5bd8c9121524ef46fc4b7b8906057c3f7895309c24fb41b98a871d451fbe2e686670ce2135c4a9815f08be120c60d8c47059a238c6438c97054a138464d93ed0c320dcc6e2941111ea3922241c1d30fde2212152c25f04e2321c03a848909060564270931525c649842dc81ab06e6513415285ef27ea323c62248d391a62dec62948d396f22b5453c8b59233e08bc04688d296f72e9c5628b7b15fd2e9e119911717fe19143a38ba7242e0da2629cc531609397e06b8e86890b397c5f942df890a42a416f9315117939665ba8e5916fd3ace64681a89d43504422f8e5524de069a746cc8729593a1e92d809700f222b24a9c9531d0b19d433b93b9257a1872199c6410665395631f88850c69254e4a98195257a384672d93b9204235d63d488ac8dbb00d436e4953a772254a688cd111e5a031c6ba4d739ae63d3c7958e111e22307e0618c1e9c7716b4131844292a7396c0278895257a396c06793b3204202fc0278061012205d44a9861d1c9e15ec335845f115a46342728b6b110a559c71d8e5492a74af472d9021009e018404886710cce1afc7428dd31bf2221422f84e518364d6424491371d0e324c4a94e87867a5334a6e4e858ce237e44564e838b5216bc30a4b7b8c8a2dea629cc5317d939e67d08d1916d2140c5cf8515171539be1758e6d8c7619ea72cc51516cd39260ae8159116212246224db59c9236d40b38cfe9cab2a1c8ba8e549aeb3cb47098d751ea2307c7894e559e0a3c747a18e01183e359a727d2db217938f66e990fe9c770cf464d92fe9bab16a42d79330996b32d475e4ca9995238bc0c38dd49c6b317c6cf4e3384d2182c14782c490ff18f4ad3808e866721fc1994d559aaa3b6a111c223194d38b616185810725388e1f594189c43437c3058601275d37e62d485af0c3137ae6b98e5702ee38426eec5e726ca4bf2649cc93278d374e2d585b10c31355677285231da932a60bd81811bcd24067518ca91d291c0e480870326851c3e1ff870f0d19045617b811498ef4a2c63b4d199a32271a699c89305d534664dc8515134d145e4518be51496145c5e34cab99563aea68bc6510c8a4742665c5bd293132e6673816b1c592a569cf8a94996f04cc09c8de2996b38e40bc8df0993b114c22a904899170f8ca4f8ff098ef0f8c161451f8a3e3af2628c64f0ca225e2624c6650c85124e22f84928a3f3ae428f8eba988704c46f64c2daaba3bea5fbd503048e071c1744bf587d60f941cb4bdb83ae0ba25ecc5b92696540a577c6a3219a17742ef8aee979716ac1554b73a52a31420edd2e103b52b7e32786511675076e40681da8f6b1eb43da4a77868a2c6a438c24d1cdd1f0627c8ba28e631f0477047178e2e3b820edc73103b621c40af8adf1d561cc40ed887116e6057c53b4bc387fe310c34641db83b63aaa48dc5d70f7f171448d41db8e62076c5be898d0a062d620edc1db0e621efc5b4834716e62e324b4c96912a12e365bb85c506fa17745c58503134d2e0e2ee8bc296ef2a1428189508f7f2f8c5f987bf178a49e454ad4cb17a91efe55883472a361fcc7f087b9168d076e3df8731116208dc85b81db16ea2dfc5b385151d59076e3df8731152a076c5b4c5631759076e458939f252605440ed862d156f27042818ba6952b1efc4588237216e1cc45f98ff71d59264647189c08f7f1cc43df8b7516fe264450847bf8f7e1cc454a89e1149629242e283471236177451583ff28c642a40a8896914692a563988b69152a2dcc55b4a9596e62a540a89293273d2dce1ff90a9273d2da63988be313222fca588c7f316133f84360829295f307d414647bf8e6217343df8adf956e228c7564ab797ca2f1c52585171d592a564518fde94ef2f8c5f98a491323146475648f3861a393a441d47105d1215681881c1054e091a3daced71dba148c76847ad8f6a1eb2423c0672aa51cc63988eaa906308dc011480993c6228c521850914651f1e10990be8e631cc475647c19db6149476a47ad8f5a3b623dfc3ff28c6179c27280fb29c9) (ReplayFast.packedGroup 6 0x2dbc28091df0fc23f1c8388b6701660ffc3ba945d08a62dc428386410c7211ac4588e2d072607d49a642df85a60a3c5bf8b7d001e4bb416f8b7911c600cc89b8a7903960e645ac85c50a061a4447687e885bf22dc5bf8f870fb61092169c28f15aa2dfc589908b0fe61b043fb872516fa0bec5bc88e314f252345ac428f851e2f8c5f982d317aa2d1c1ac82c9105a18bc390864917d600cc47181cb156208c47ee8baa85a70a3c4888bf317c6003c5a3835905a61f6c5f790850fee1fcc3bc90e51fc24f7c558823505be158424190b685bf0aec5f985d70bd22f8c7d08bc50856217404e81e52a310b4e5a382c917e6193c9218b02851f0b4c5f282df067e16745eb8bdd051d167616f833f05a6074c5f28915001e2d2416488150bd216743f487e121ca405418887b9045a2acc85b85cd05764fb45e3840508061f6c4718bf116e6418491b81e527ea008a40acb49160a364487387ed0b390b7e1698be516920b7c40a8bd685bf0b4c2ce87e905be00cc89b81cb07322da45d688ed11c62aca16fcb490b3a1f8480a8d91160a1fa48728be5059224540078bed0b7a19143ed8bf106822da416f47db851a11c42c0865b113116765b4913317590b7e8be88dd02a22acc2b0952d178e079483042d392160cfc16982df11a60b4c48582df067e2ea419f82df0c4e4f6ca6d87e10d22140c277895324f225a2169c90b067e003c55b8adf051a160432d81e50cfe0c1457f8b35296a0b4c3f0859d0bba405418a8b2d0a0e1f6a55bc90b001e2c041b9490b801e2b7c55b8b8d25da234e5d4864711a62cd45e988e30bae242a5c6cadf051a160432d81e50cfe4bb41828aff166a38c4a5a4ab7a5da2e9c55b8adf1752189c9ed895311c600cc2c39137067a40c47f88f631e0a1dd47ae8b8d0ab61a445a2882d0fc1254e3228b4317d242144a9859497532c5c5a285d71f0e52945a188e314d52e9e55b800f16030a3423885810cb6010444cc1f5113219fa57fc2c92a8e297244cc65b0a72117c60d889905b245fc24a4a938a722a4caba889991321dd255bcadf156e2e9c5628b01162e175c32294ff15fe238c52d4ba78842490c2e182c916412ade146926700662adc21092430b7a48ca55bcac510862bfa4b4cb9f17522e2c59088d106b215dc8e48b8c92a71fcc36082fb156d242ea7f8a9c91a7191c3228bd091330ef4389c8a11fd5185e28384e68afb196c94842a985521f52242c23f2a25095ea2c825688e7199c6ca43ab8bd20aeca0342df8c9e19345f042a990221a5c3a942a58c7649ba147d4691691095ea2a8ac4801f4ecc00741c799aa122c1c7400f801e071c61d90211032095c4e389af051e0a9435f880d0b961e2416f898d068e12144dc89c70c9e12fc68c89a72712546c96687f513861e3460342a5851e071c12b89af097e561c4dc89c70c9e34644d390710fea1e3482d83ad0af90a3e0e38257135e271c40c9021001e254c0a8815f090626341d589c50d7e203440385cb09c20a942f386c704d2136c15482c484af071c40c90211876003c4a9825708e6141c35f880d0f120b7c14784858bce3fac1ff857504d211acaa782c485bf47d443e940d05890a3e4a9800f038e30ec810881904ae11cc28386bf0b964e243c4848509ba185c14782de8c2f203419d82c48aaf50dc717448589da3a0c4608141034e40141b9447389ce43242cc861684af071c007895302be120c12b86bf101a201c2e584e1054a179c363826909b650e4154c141051e5382152c5cb20424e2415284db02821fbc147829d03550a962e586bf25e617a464387ee84af071c64f8483204230ec007895304ae0a9492d8c90854b057c19e82bb178637247464299867a0b340ec82ec84af141c0e3c00f12a629f412b81c70549095e26b84d90ac222b42d485af04ae199c33594ce84af22b420285b30ac23a8469280d1053202e20e3c15f02a2117c26b81c704ae49e485485a90b5e533c3358587117a244448a890b0c5a22da12bc1c702be054400789530552095c77242a989b2135c0a8815f09de122489b84e111de31cc14682a9057a010c3ba42a985522dfc5bc8b7d084a2b541a88f868553121466586910fc24054a2c8b050c5a2bfa12bc4ef091244dc7d08ccb1cb2135c26c86910fc24054a2c945511320af456241c782be003c72f845f09ae254c33886670c12071c85482570aae22f444c89151216244442188b684af3244a358c96838f120c3338c1b058e003c30485ff0c26057c0a884d709b2254c277848909c244dc2dc822d038e11cc3898ead04ae0aa2239c15d02be51742398183048d1c4e7d08e591996436c34842df853a06a202bd2610351003e16f800f12a612fc469805709b605344b48ba7100e19ec27785770b0e1c4c4dc89af133630044e0471392a60b7c00788d300ae136c4b48147029a1c4a5d3cba70a0e3b94a318d18974f015c26d81472042141c30b49698c7219ac2b784ec8c2f432430b48d385be003c81086710d7e141ca3184e9271237e23c4c63d0c6e3952389d16d09b605040d292610fa9185e4088dd509d10b7e0a8800f12a612fc0af82df138e26e44d7898d08b60eac4e286bf100e172c277899b11a6179c9b386170f1227021d5c347053625a216fc48302ba05640af800f103230ec4a981750e261afc40385cb00ae137c27084db05be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4eac22a802e987f074c2d98c3f001e143c3c4850b0f9a236a61fc1d30b66228c22a87cd11e521fe43f8506816330f4973887f011e16b429b93110a0e02c434b8bd90f124524a548375187d310e23c810697b316cc29e853b02c6222a0a2c637193e051433e426f84de2f6261cc01500a2043a61ac0d92b05301e630959306d12f7e8e682ec924317a48b245258a5224842928bde909f499c42781f685fb482470542f585ea0bdc17e4c018b92411a220c5c908824bf430e4bff891e141a448cd21112239825f8c63b1b012fa65f482f718f52fa65f48de697df2fbc27c84fb14452fbe510850314912fb665f8d4a97d73a5c5f4c2f91cf9229e00c8013002e08ec4534be59e2633847094be18bfe09a25efce531a16059c6df4bc787fe211a5e2ccb718863a6a195c53907fe481a140c28106552f0e9308d76975b4cdc1f786a485fb0bf47814ba99c9a36ec0b48f78974f03547434b8d87d630d25c1cf931f1a148c7c44b7f88ba549c8254b7796ee3ce2589d2db16252df60b48d3496f7383c6b88f4d1e1e307c7944b799a763cb477f82871abd2dde79a8d5f1e5e30647224b758b56454a5b8c57b29e215ba0ffd17728a607fa5a2cb451c8d08ae204822a96d336146d48d29183e36b252dc15f06e515067bd8eed1ece34142a042818502296a5b3cf051e3a0a0c6b34b4787c20f647b449919d52264475646cf81aa34fa138c25f04e216e2197c5230d9d0cb61968c4d065d242e681890b1c952d166ec8d391c86307c720416d9b6605b40b58169198d05b666b816d1b152c4e11a8b1304ed2cee71381691b252cb665c8eaa964338bc0b48d9a95ff352c73f8def1d3a307c7474af998be38d40998d8287b72bfc57c8fa707b63e5a57fc3dd15fd2c4e8ec9053054d2c0e01380291b4d2c0620f841b1ab129b6536827695ff0f5c1ef8f9a95bf2b7ca0e4af987b20f847cc4a7994f23c7a576c4d509a601aa572c037006a34ba56fc58319652ade6cc81371d512a1e63d8de294f33d147028d6b183e3c1a438cce710e23a2252dc2851aa50bce1a382f28d9f0f7436749918a463a9a4b4c37b284912de25a8f83096e0fa493e40119d4a3a9c6738c830021257e70592092631254e7ba849f1c0d0cae1958d569217059c6dc48dd827a49ba469c14d09b51eb646e87ad11a5237622287b50d2e3ab42918ea891a73b4434b8ea6916f211c9df48998a120a2a44ac15f28e51f0627d87c08acb013c2b2489182ce373243ed43920a11dce7d487730fad21764af90708ca7194c603468784621a1ca2745758d7e178c2ba465f8892197a41acd1f0d2e347240ac4f509f22e723edc49b094238123e6c03d00860b0a3e2ce9d1c5605ac67247c390220c7c3f146838b8e14d411785db0d051ebea5f90130fe656d41b4478b8692176c8e347418b8a0ad4117824e8e471edc8998a808e430d44804470f82be21f44484683a5325232324d37d087518be45081b48b834b4493785858c7212520f9c1f30b0a50722cfc8f30cf904fe09f926e85e70d44179457f9ede3db424e8e02860307842bf429b8d724262007d3b3001d094e08580fc801f0a6c967829b04a626344e3800f2656254435f833912f60c044e1429b85360b2c12989c5138e26e4327815f297650a44b389510bbe52fc1a882b5045e17143fb91830e4a1914127874113810a6e12989c5053625442e2898d1042271c1a3837d1872175c2ee89671386269c3ba83bd2a722be4450429b84a626344e289b91042271c14d83470b3e34643c483ff0d1a08ec387459fa1620e4e3f986c105f6264214dc25302a226344e2829b138d0a3e31d867c84a7094c967828f04a60e4c5f98ab3175a170c3418b6902be54e45e383fb059652ec582822f291a178439087250f861fa4abe439395b2094a147c25315be0b2c0af94bb28524b3c0af9539051e1fdc3f987250d82167c1c987b720264a1a2cfcab10b3b2a145bb913288fb057c2e585e707fe3fac131863d0b720c74406439397565234581428fa9560a3c8364315818a4f0491742d3a0262a72147c33f04c7057c846889484af3ddc704849d1ef9094e007828f0726094c5ba8b7f16de1afc19c84250bae20342e58b5927c629e458992ed011a095c56a85e929aa098c2bb8587252e2de472e8d1521061ebc7e3878b0b3a126c3e642638bd222dc30a93cb0d020b8447980330d8e0fac1f28e5d16ce0ebc6894257a91a1c8c8e3425387260a3c007825317ca2f5c22d86bf06722eb45f8853527c62acc5a48231204a1ee4324874717da1c94169425387260a3c12b8bcf173e1afc9958aa303d208c42e38b3b27be1d1c39285c104a61d045ef4257801e0a3c1c9862f04ae172c35f833925da17a423e859f01661dd4a2e83ff0d8e23bc3f283ad00864ddc13188f3226e16e4aba8681045a06d42bb815124420c545bd87468b3f167c3e294ff0bae2e0a3e2cb21168a2cb41fd87c48b3f2a145578a9111a23f0432f447d966a2a741808bd285a71d047ee4257950e193c2e586bf06720dcc2cf847d0fee1fcc7f0825702a20b4c1ff86c711de3fac84688f327590b4ea5582d30fb62b94a748a5a8fb708cc6c88b21106a29aa317d32b051d11f6a5f847c8b3b2dfc84a8b12890717bc9c5439394fa0a3a16fc33b22bd0b4e5768d9116590a3e1478b7f16ea22dc5be82d305be) (ReplayFast.packedGroup 6 0x3ad465c4917a4ce245a667c4fb0f6d332e1a689d4894b129428c851b151d331e1a689f898f705d463d8cc499730bcc65c4831847620c265fcda31a4e05fc6c44005818a10740024cbd868251a265dc9950682260a42fc5cd10bd32e6565834115b932de14782ea996b2cfc86f910099674b441754ca982a2468264dcbfd06f1254e673941f1d111f6e03d90288aff15fc3ed8952992f19643574c958bb20cf2643d441003531fe24288d298f7500c44f453f937e260c4d6853f13a131e632e867d05aa2fe2639c39b1479192675186491d59229e06991588017002c4534c35801630d2152c00b05492f860058be098db002ca504271801609c246ec00b11b904fe005813e8b83002c2e04c65801632f2630c00b1c65317e005938498b7002c7104c53801649b2627c00b29f131360059574985b002c6164c49801631223d8c00b0f610c0e00583029897002c85b468d80161a32623c00b188d311600592c284df002c1374c3f8016539261ec00b26c5307600593309837002c6a34269801609a260ac00b2915302e005926e84db002c1364c0980165332603c00b18c90a8600582a0980b002c60e429780160a5a489c00b1225240e0058902919b002c4664bfd801646ba12ac00b04a9166600585988d97002c365481b8016206a429c00b10a52fe6005927697b3002cab34bb980164292041c00b01052e1e005944c967f002c9f64b398016424a55fc00b2669272600593d692ef002c9a54431801610c214ec00b053903e600580f885af002c16b497180164d3a491c00b2721236e005926a91a7002c85548bf80164b52444c00b24d1221600592728bf3002c2fc487f8016498a3f8c00b0fe121ae0058c1a81df002c077485f801639da2dcc00b0b71190e00586428b3f19742cf47e5a39a2eb21b8c37126c11f461a8928c8f4342544ba45f18b5616c430a43218be20c8205bc12b0252005c02f80b68f13061c6f146d78bd2551235bc3a103c519eeaaf87528037006c0108403036919260c38de4896712cc7514125a816049231fc3e117f118f62ca8b868c37173430d46378b92186230dd19d10c62852092d2610132026c44f801700be04922ecc5cd046a0aec64a91da8b6b04340a745b380160b649c245ad801646922d3c00b01a2376a29ecd491db112ce2598eac8a770d1c4b84539869647fa29bc00b05964b0c8dd44eb995232d210ec21d03f512ce0c48d40894b277c28a89da86570ffc7f5843f1f3e11ac2d8832a82fb12940be8181031234d20bec4a51c7205f46a644a59d7a36f47174451a4c2114444f432b86561922228c129261204aa225c00b04e2522a0ffc97703fd10be6ee861c87fb144c1fe442b8692471a0b0c40b02c10df6a849400811f04c4047426b8a1a12920f9c5ef03e507562ec842a83a70b2c45f41618192112a0a2c5c506f9023e1038c6c80e72e5c7c38b98808f037c1f88888805f065c8e6400b896600bc0278e5b001500be43f800b987a4b8401781d5189e00bc03980470d7a13bc22280070d2e002c1f886370b6618f431f81d30c6a141c26c808f08aa1f345ec806b03be0cf2047c63f0c7a18dc31a93891146013c442400b897e002c04786bd03a5023e29b808f0a7243344e489c31376273c293864f0c8a4622047c7f30ff21b0436185272965011e023863f05d901ce023863f157e169c2d6861908a200ba023c02f001618dc29c853b0cea053433b92e700e6316c00390f9011e011c60a8826811f4ef433b82e10cea16d42d38277011e0e6429b8c0680e700bc33b86750b5a169c30a400b987e30f404784b30016051403982e70732169c2da8537189e19c4309827718fd002e61e800b167218f40b0932b09d50586259814507e2001c005885f11a618fc59c8c3b02c209aa005c4b3000e05141f8800b0d2e4cac31f85370b4e14f4878881911a6078c176400b8966001c0a285b300161e2401e804f1c764e22005c4b3001619c433a807318963e5429c853b000e43e40a286370c7a18fc99f82ed085e186c63c442f8a7214ec259800721f216b42d981d31146110c01e80d317b212cc1f8833d0a0e077c435400b80e6312c7ca81450b5a45240e984b3000e16cc005800f0f12142c287803d1c76236a005c5ad2292074c29c853b0966001c87c83f10c6e16cc31f88a3088600f46cb80d317b223cc33d82ed0c22002a039c5390966001c0a283f10b5a488c97a80730fc9051661e84b3085e16cc0a286370c7a333c272848b1c3110be25987d1085e051425985390a7643e435b86750f1200fc0208b3e8d6f169c0a285ad0c2910be25987d1028a12cc31b85ad0c7e14e429d90f91b9e10bc61e8b391f2a312c99f88a303a6452435b86750d2e3294176861b83be186a217c4b30a7214ec87c8145085e19d497386d71a02186e9808b3e885f12cc2d691490f42074a0a2c4b30b6619dc1fa86710c36051c0a2842f09b5051631b863d0c7e41640a286348c3712cc33886770b5a18fc2d3861a8fa3001c61e47a19b9e228c65d461b85da1e8430d44b3987e00be01792e70fa2311460295a50c6e18f49888c092a3a12cc007940317fa2ee44918c0a988b00bc1718c3c805f00bc61fc1b30aca1e2243fc789036500be2d9863d09ca30f4017869710fd02c6285850f11b500be0588c4b0c6e16b48a486790cfa4bc41148c3f260a)) (q (ReplayFast.packedGroup 6 0x179c3638c15099e2914a5e8c12899f44dc01983a305ce51043ea449b8b8e14d449d82310d06168c36989ef0e4e1dbc2f4943b06fe0acc9b38a44892f003c49d438987ba4452197c60118c10c56003902080633a4c01881b2837701bc0dd4287a4ba48ba018c0311d25055616e86428237001c26d41038e020552018cf3f062a37f4432817500623cec0a581031c8a03a408d8d5f007a033c461819b0f9201ac79c8f2d1e6a0fb42508f2f26ba1d643b3879d0dfa259c08a87cf050e3cf208dc1031c8a00c479d814b062a37f4432811b0932128479a804307ce1f249c18c23017e03740078f390a42142479e87030916125a08dc09d020600c479d817502360fc41f683e716ed046e18a8dfd0206391407480311e76052c4328175023601ac9c193b9017e33ec79c841f245e1b7c3708f3d0dee045c3e78131050f36c478d892324a9046e08183151bfa391407481750086013c79a842302361be44b586d91e35046e371876326d24d1c1e78cfb1e721d84797410380623cec0a583151bfa21940c98d5f02063ce420f811b1b624d649898f3d24ae11bc4b085211e5e003c1eb8499099e05841ce8cfb1e6a010c3ad411b8326357c0818f39083e35e40188f3b02960c546fe886502ea04bc07288231e6a010c1f387c9270633ec9b486e10dda1bdc08b8499204211bc0834103832a3cb40c98d5f00623cec0a583151bfa219406e83f118de01ac77f82a7050e040a018c3151bfa05d424e849b1c8a064c6af811b028636c43e780310df23ce4371832f12ba33ea197c17526d21064423411b8ace159424d8e45062a37f424e8133006e21941c4811b03721d6c989891d017e33ec2378f39004a0cba24dc3151bfa12740ba854b1e720c546fe81510ace247424d8c0f1b61152e24e85231865046e0248195062a37f424e813302ea0e243fe8de902361bf43cd891d0a96132a3fec38926260c541728eeb041e080c7a08eff00821d0c79c8523153e003a1c4c1951e5a064c6af83151bfa127425f88651b6203940188f3901ba0e240358c6f0ffa3bfc153828711012226a31888892d70c546fe813102ea045c2508f3e92cf05d428e8f3508363cfa432d2df1d251d8661485e71869126e4a98496871336c41e683f107d60f9479d8f2f1e6a04dc1c4842309360ec43b086eb1885102e32e867c862b04f40d981b9062a36c40c88e4501ce3cfc06a80dd092e259c79c40a5827a029218ac31505ba3c9218ac8251c8a03ac09e840b1e7a49548fd848f1e7647347978175032e3cfc1ec8d5f0372247406a8f3919f6107c20485230629102e4128e4501d604f48db92d1037224740ba8197117e3cfc06a8f391abe3cd44328cfb0a42102c1e8831492cf05d40cb8d5f1af201c420f887990f2028a4b0c40b12c10e1610a838492cb03cc0c891b6803f007c9a84961a7fa33ea0b5c16b00de4e4a4aec06712a7488c9ea92f5001717340054943915635947ab841d1ea922ae4558d610836358a455c41f1155245e2e58bb891e351dc3dd48c986f2218c155489b9302274c4de89ab03ce273a44ac00721d5222687e84e687eb0fd4035822920811f9644491228ad7086448b444b99be30f217ec2fd0f9d0d7e32e881b05a722243f2916928e101f6464835f16de01f451a800f05a62f54165833720cd0b4e03e8a3506be2dbc0af835f16de15ac57a942905a501f64d7835f16de01f41ff85e716722e5454e808d0ad62bd41b3817506be2dbc0d982b52026254c5ea85cb089616e418e8ce880fb15ac57a8bb5013e146c1b3817500fa141c54a8f8f1afe458444d8dca80fb0d7c5b782cb0ad62bd45da809f02ea0cdc03e81b31a9915ae1af8b6f259e22545eb835f16de2f542b58a9d059616eca5d8bcf146a503c3f986c1152a1eda44ac35f16de0dae1b585f38be655b22b5c35f16de2cd4165833522c62f5ca0b8a35285205444789289179e19742b5469d82a218c21afc8c90d3a2cd44218bd106be225451a469d97aa172c35f85750d3a4f8c5e98a9d1192175c4a1895b800e31e24a1c9af179e003c5fd8a3491934ecc5eb45bb8cba2fe21afc35f0b76250c3f0869109de232487387fb231e503c5da8fef179d2326ab987de912b22543f0901511922f5c4a1c82d16692326478800f0cc2524c57a8b4128b122562dd88f10d2213bc45881dd00651f0632e872185962fe203fc07f27662e9203fc8c90f821c84541807f16ae0cd4387407f80fe2e7a390c7c1173e250c4cc895b210a2e8439087510d82333c2ba8ba28e431c84571807f112a2d5a4adc7f30d82333c5d186bf2592256a4a1c34d163d1f065cf8a1f12862a0c0d987c109de01fc5ab8b1f27c21fcc36087b7259e2e8a4a1cb9f0366250c4adc07f16ad250e5cf8a1f0a260cd475647c1900e287c5cf851313321f0476e461f832a50a203fcb1f00fe2a0c4a18ba327be171487387ed0c3d01fe328835905924f6c41687e100fe2e8c30fd27b133101fe03f84ef0b2a2e8c4a1861f1505250ea7f85d70aea2e8230fc59526562e8a18cc96712860c644b6895b0fc2187a4adc95d276625bc1a389671f8e4054842907f06a90c664ad86bf063124b60d983fc86334ecc4b7896712ba24b4285850f12ca2584232907b1fd625ac0a885d706324f8c871492d92ba4ecc4b7892d06e60d1c7c94ce1854e32e266bcdb51973) (ReplayFast.packedGroup 6 0x4c00d479d802634ca190c0130641011e00980468b3f004c2cf474380261d0a3c3c01315bd0cb6009832c8efb004c576462f802618ba387c0130e1d1c4e00987128edf004c549433380260cca3b3c01319391d8600988f283b7004c0ed42bd80260af20c1c01303051d6e00988688d17004c345473b80261df2394c0131181074e00981d28e17004c45e427d802609f2381c01311711c0600988b08dab004c50a46b3802622ba342c0130f0d0efe00983be8bd7004ca884565802622822adc013112512ee009888c83df004c0f744438026222a20ec0130eb50d0e00988868553004c43d41b7802621da0dac01310e502c600987ca80d7004c4364055802606d2029c0130975008e009802280a3004c035404f809e31f45f5404f950e379a021cfbb13ed01061a18341158100fe4358506807b141c435845f05ba1252009c5650025005636582ea802706dc15480150026140c27d88ca802b010c01e85e707fe110a009c01300a200fc4548014807f013c02a801308ae22a433d87bd00a2010c23880130082054441c88e502be433402987f2802b02c433d401380a2010401e803f285a13843e680130a26146c46f4013802a004c0ba8165007a00fc756831f257d014e15481b70d821edc8cf80531176238c43040538d823f8493d91dd0d1d01469d98915036e0144029804f00aa10749ad804111aa0aa427d8043007a00fc2ad942c883b4ecc46a89150082013c021803d00aa10742adc4e10f9a1b54475441da8220cfc9d9804102be231c46a891502a206dc15484fb2766010c23888a9124a229448391c328d21d1c47d877924f21f5c475404180821c0401e803f113e0032020c7030ab206dc15484fb0e024ecc028804f007a00fc02980550e164d6c45286850082570c2ad841d0bd2337443a8587123e191435988c7047e17ac843470b8e160cfc38181b7055213ec38093b3007a00fc32685d7205641b43f986c10f6e1ca4342804106f2156c20e8cdd0b0e0da2394c84911c620ca385c703036e0aa427d870127660144027803d007e014c02a873b26b622a441f850b219a1fcc360919f1092238c3db88328e071c04021803d007e1c0c39d847110991c0e38093b3055206dc0218471124a213428988050fe61b041bc841d199e21ba380c03d007e069233dc00f00190aa69d9867b007e159401e82a910a2227c00a801302ca244449483fd0a261b4e18f8eac8cf70aa49d98929007a159401f81a52822010c52d841d194a3ab445487751fed17ae3078c688083010401e803f0bd50aa64038013036e013c04b80150cf61b4c0b28051035e141461c82a88da719ec40385051152003c61d86bf0aca013c021805528224ecc6aa83730eea115a33dc03d007e19ec2b2815f034919ee98a8337009e01440d792c90b9646c400a92ab0cf64a1411c94d9285217fc27082548cf70b2c8d88337036e00549558c39250a19ec8dd84df0cd20b5a2f5cddf1a7a05dc713441d846a0aec2f4908686df13f403e4317883a3cca0dbc051009e06e40db86d3101a20aa0dbc6d3105606dc19d8802836f202c18b8701101e06dc3dc874721ce1cbc3fd87030bd60dbc413878b06311c0e0db833f008620bc2389085104d1c06369833710550c5e0db8015002640e401f87ff007a227a0dbc051009e06e40db8015002600f401f9411062e1ffa0dbc1b704c61ffa0dbc6d3105600f401f8175036e1cec403804f008600f402a84e10f9a208440988170dab115c2248c848da74ecc41788210086010401e803f0aca1b4c3ff85131a9e37c47408ecd08e222a4413881d1dc6127c338853c8da715949d9882f007a00fc36981a52822209c0a8833f0c9a175c83687f31fc21b043ef815f101d1b4e02184708d0b010c01e803f1a891a0e2ee87be85a71984268886b05a62a7a20ecd5d083a3cda314c6090b71168e3da800e8ae7190c29a82cd16b914d60f7864289e300640f788f317b50f061e08572899f110c01e8868895b010c00d83ca893713c48d6444f991e1b5433c43b3896a1174a95917883db0f542ad81ed076510461a98b1a87370dd4751405992ee01620a9c15329061c2c482437d86fa1afc9f1895106fe125c4c68345001e26e44bd87b921ce1fec64b89c70a3218a42ba89c286fb0dfc007833706fa0dfc24b89b90d7e0e6c39489c70a3242d44bd439b86fe003c35f94eb258e453c1bc437f8d7e256c4064251a0ba25ea125cdcb18f5073619b9218825b227c8e68cbe82031f9425691c0801b00349d98a4a801b00349958101147e04b459c8a2b149224ec83887f30d822fbc8998a20825b4cac5248a1111c6291442189fe82034cac524865d08ca238c2d68a4513fe210c508400d801a126c9678a10801b133c52289e112762924006807d22ba1fa4392876d0a02171442288411442141c046912f287e0dfc1cd8411039a092c1fc83fb04a20f7c22793f709ca04b408083a90c72236c6e344cf93c224ec524800d00fa45743f48501099d00364f08a490b8a24ec5f785a3148a14d4006460188ba16b22d1c49b1422117c2d6893b17de29248cf87e11f8e27fc32d958b148d14d649d84cfa26e00cc1cc81cb11da288224dc9e10936292449d89ff27be439c3f68bef0f6d126e403850500fa15d452385d7061e20340d986bf0b962784342893b1442023424d83fb1456))) (q (q (ReplayFast.packedGroup 6 0x45c37c81d11e9207b462d803103d6031c7b2838502a618147bf41ed883210d47b88f7d094203a40bd81170df21d8c1e78f6b0df61c740cd80b31eca0bdc0f586111efe08541ea81ed07620ed478483870ab207e401c41eb86f600c20e8c74301623dfc01882131ab506f67a48207042208547848f25052e3dfa01cd39725f900a60de8029040a00e4061820f0e6a1b44388871903a215e40f5420f841e030c14182b887270f9c61184ab1c1212640a5883b1efa10743e48d0701ba033c7b98d6d2946107c9b486e10dee1f3c4298dba828b25fc4c189450bae05121b3c0210d6d0abea40800e8387036402840a7871610cc053937f0ad2070c80b85b8836b08640da428788460a1a044c00d239a06cc044817f9d7a379c674818524c2350a044c1b3239a05fc076800d04a200946f3803701124d6475e80451d720614099849d1a8601ec0b284df055e4e3405f80c90116456475b8435096a01fa157c201055e3a5c17182d905ca317c32182d1270239a2157c3670422081c1688c81133e39f2044c17f04a206cc75182e3239a379c01b8025001a3af40228e97055e061409883671d72350c24e938d017e031c044916f22b232042fa83ff1fde09a45c24367841a0b9c73842af993e166492b84d117e221fc173889d0aaa2ae20bfc00d055e05fc0d9817c82ff00340bf825124c2155c8de909f027a4e3c8db42af836613aa0bfd1cd09d60abc0678deb06ce05fc0bd8d3086cf34dc0c28dd686c30d9c1b2836116090d9e562836716910df63ea825086d70d4c1a58b4884a3125c2ea836b131a0d149d989c704a2254434187bf134e175c4e1907b13722c44a074251892e4ecc4e3836b131a0d142ea8251063208d462589a707263eba1b5c25106320dac128831906fa0ffc5fe85c91382125c2ea89c706a63e1c17d89c30fc241ec7e3940f13710df62ea82510632266c2f4849702ea269c1fd837d013a10ac4e383531f5e177428d87f70fe61de436082fb0852270422285c90b4e0dda215c25106d60c621bec25106320dac4cd849702ea06cc1be85d5138e0d4c7d7851b0fe61b04a6b807d0d5625443db84ef0596206c2158ebd113e3294a1846ab84a20c6431bc5e90b9a1b52128c2510c6e2702128c5d5092e4ecc4e38251131a0b2c2dd89b9281e1fdc39288e3006625440e587408c6f175424b93b3138e09444c682cb0b7626e4a0795b50fe50946128830f04fe125c0ba837084a308cc4e385df04a1125e006849708ca19749d989c70c6e2a7c090897b0d5600cc2c382d718b11aae32e85d51382210c2d6898c888f197482c8447210216cc1ab4637892e197424b837d1ccd176e1a3921a8bab0df44e2454f897a4ecc4df44bd9316153c4a78231097a15d44dd85d720ba25e22a7d32b097b26f403f898b12f227b44dc444f868e08c492341d3a142074a221c2bb046a5372215cc4f2382473435a43bf835a069c06780b886ef161c31b4227844e16ea179c4550ec1004e9d98add06ee004c569842b09a2113c56d84430fc23f1c1799085077e1092227c6bf101a206c16a905888872b548a38acc885710ac0098e6b15a510ae009837f15a5004e56a801315b64ecc56e850b100e15d42778425219a1fe4361852b09821414568401386ee0c649d98add15aa142c32784fb08561f842218fc715a2433483886a3084a2b3c2ea865b08be15840ae801288571edc8cf842a8887142c32787e70fc21e347e3901f219a0eb462a442b95ae238c52b4377a7660ddc56e89eb125a2b521c6c16308850b7e3e18bed03124a3a096cdcb198a03fc09642a996423aea149c1b709790a2674d8e990a463a7a0e6c77d0551054e0698c1a80e74ecc16f815315c22e740e68b9b05262d541a8828900e62a02144c2df02a62b845ce8b990bb619341a8906d0fee1cbc2158b1c80e709ec03941cd82a62b8416f8b99101a0cdc19d8b5515020ad41448b1c82a707345aa815317360a4c5ce838d17260b7c5cc8b1d0cb21af44938c4f1fae28745c4844f0226386a0a9c1cd02a628742a78b1d16aa0b7c5cc8b9d0bae203419d94ff1501054e0e68b55071a2c745c9807d0a1a054c4cb41cd859652ec1b586ab1736172c8d8891709c20732355c36b173a0e345c982cb297628741a982df1732175c35587f30d82265c30d939d0e450e361bf8b9b253616ec5ce82cb05262d5216fc2df27662e7216fc07d0aea2e6c2c08471071a2d5458e834d0ca24ddc89b8b970b7a191416f8a8116722e242ee918285bf0d34328918b246a1f845c48fc723d61a9c285807e85270a4c16f8b96871b0a4c5cb857517360b7e4218b1c85270a4c3f98347210a2e6432d93e485270d1c7f086c105be2e6c14988e315010b7e2ba8b99068e42143f98fe105be2b841c68a8127be2c7216fc3470466177c7289249058e0e04804830505be2a0235ccb750e864eea2a7c6b90a9d1f7e74880c719e515ce49787df127e4ecc4a087e523c615ca3f2c7e5127a4ecc4a087fd126a143c00647fda766250483d89390a1600323f2c7df127e15cc3f08fc72766250487d90848fbf1f7c995892a8fbf4ecc4a0892f259e24c4118905d0aea175c49e45739266170c34884f700190c4616483108027004c2b94535802614d2278c01309e10fd600983f48f9b004c58c47cb802620c23dec013190d186e009861a8037) (ReplayFast.packedGroup 6 0x528c02d8eb10dfa0374081879b00921322025c071005a3ddc7be85231ee6012c1e683d303da4eda025c02d1eee01c47be85231ee6034c758800504ae38240048dbb025e009c01b804b08de529c1f58dff014e4edc9bb83870d9210643af8f70809700b47bb80711efa148c7b980e701a63ac400282571c1200246dd80e5025e009c01b804b083210d47b8810507620f3c1c38f6b07d6029c97e81530d92172472686f300de016a082c02d000a095c7bb8e09001236ec09792d8809700246dd80051c124e9c9258e4d19d605ec02540e7805a3ddc0388f7d0a463dcc0698eb1000a095c70480091b7603940978027006e05d402d86f50df21bac02490bf014e494c7b540a787d608040de814900a101c6016800504ae01c4024802d1eee001470480091b7603944868eb1000a38247be94a302f6061c0678e4d18063d92038c049005a3ddc0028e09001236ec0978027006e4e340168f77000a38240048dbb025e06f47b594a7098e1e4c3759252809300b47bb80051c1200246dd80e5025e01241ee83d907c20f4c7b98f6b1efe3dc475887431e9201c408c86fb0e7e0c22038c0051c120be40538f08805b3ac40028e091efa00b4726817b020a01c47b980091b76382c17e86e90dde126425086f31ee24c641f380e71e9239bc17c8156805b3df408280711ee600246dd80051c12041c0ba8eb1032606546b68f65018a208c7b883e71c161ba437786f3005a039c7a441079d624dbc7be810500e23dcc0028e09001236ec072812f1ada528c20f8eb1029640dc68393690dc21bb408341059d62385403880051c1200246dd810507da0f9c7b881610f9e12847be41619ed63dcc0028e090df21d8c9ae8f7c820b11bc0388f73000a38240048dbb01ca04bc01380371d62308c24c81170df61be439f80e71e92023c78481b50062032c10890bf07a23dc496f839281cf001470480091b7604bc0138037016219dc0188f7f01960f7c3e34071a7723ac2037c175000a38249d38837086e3df415081871ec9002675881051d6201c40048e4d017e033c6b6806f01cd055e81e8f0881cf3ddc0028e0902ee03a47be8257083e3ffc02d406f9d6201c406a8d07019e35b403180091c9a00147048f7d083e1b7c7bc848b00dd01c69908eb0801301c47bc8eb10012050c0028f7d0a42039c0ab8257147e06c406794a282af3ac407381331a0e3df40388f7926260014704848d1ed60f5c0b0936f1ad904ce5d3931281cf01c47bc8f7d0a420024007407181da3ac400492551eee01c400780e38a463df2038ceb101da495400282571d624c4c2478f6b160e341c204807f00133ac40d98eb101c601c4004931327fa341c23780051c123ddc0998f6b0932064c7be8d6d020a0304291841f0455038e0388f6b00123ddc1ec80051c1204cc24c8e4d01d23df40bd805b0dfa1e6c26580091eee3df475885230209002675880e71c9a00246b680cf0326525a004c0e309163de40388f6b01ce39340ab8f73080e0f5c7be845d08de12640028e09083e05841ce8d071ee201d40044157923a3ac2073c0e302a2039a082c91d1ee5039e22e8ca281c7134c4298eb1028620ea038ceb100e212341f6806f828601ba038ceb1000a38247bb8f7d096a0e2c038933317763dcc726817b0a9501c60028f7d1eee12647588e091ef24c7468380711c9a4c4c7f783b280e305ec0b5406f9076214a004c4a927ee14d2002ceb11efa01bc7b98071000a107c0178d6c800b01c48e68071104a393407580051eee01bc7b983dd1efa148c004849902ea065c6b680c5245e1b8437387590f2a1d3428e8f7923f6123c2378f6b098e4dcc09c8f711e920b6445f4071801236ec03880e3032239343678cea81c701c46dd813d035e035467581d080e3001400484991eee01bc7b983dd1efa148c6dd89651c9a039c89394a708de4ddc038857303023d94466840a80e33df40378f731ee2106c0048005032e0664196843b1eca25d41a0898680df00240028f7701ba01bc72680e3020a30340ba8197024235b48fd80711b76040c09b80e702ae33ac28391ed27a9041603780f10011038e48e800908de01bc72680051eee36ec5c6813701ce07ac08286ed01c507b621a8f7081c701bc726813d21ea05d40cb80e31ad907ae4a98cea80df03744144009a41e2dac72680051eee3df40ba81971ada01c49688dbb001201bc7b980dd020607ac67593d5120647b445941eb9b76039c7bb813700e205d40abc6ff0209040e23794a71c460fac22b93770585038e038810280df148c00740099c9a36ec0738f7917521bfc9144005827a01bc0028009024243d2004c00507e2223c4b28e4d00de12ac24c813d1efa048c0cb81991ada3d940fc80091b76495407840099ada05d406e8f7101fe087c01880c300120f541fa8f7e8013009c6b68071040200ec05182870dc2002436681351e9208a4112821b1efe0a0438f8f08800b2594726806f09563dc424c8f7d1ee60f4420d810102ea065c6b680c518320a1c0028f6b070e1e7c28e93531ef101be09e812723822dac72681eb1a0e01bc0758dbb19d6038c7be8175032e06640ab8d6d018207b20fccf7d0832108c9328f7083db09442a7850910f107ae06a813d037107464b28e4c837b3d2410681bd1de1054e9308d07004a10d47b88f7d094210dc01b80e902f6)) (q (ReplayFast.packedGroup 6 0x78c0e088c905a102d616591bb2766011c028872907d60f94340870f21ea46840ed80ed0db6086c2708302808f0b2c05a810b05d60bbc0a680470442230c33786770cea190c9dd8551209e218c155950f06f108161b3839682170b2c0a382050215086e2db824504861d6a102c2190e75042e05182cb0cde0ba433385510cba19ac32c810b028e02d41f893bb0ade0cc4076886306f20aac03d88a70802230c0eb84db11fa133a085c2cb233a413ca0286cb0cde19ac33382e9040a4eea05ac15f2772505c1f882cb28520cc492685b10b6e091410d81470d9620ec085848d27b21d6c05a81a484370bac17780470442078c33a93668433089447b420f9aaa003a103c14703b5081606f91e883f3035460e41ed867a00120f5ccbb069a14ea0e8c3190fa20d244c141cf92ae13dc4a441bd890e16ca0ddc31b10d506d62d687bd0a6906c622d87d7075e13043bb41af8fce1fd48c341a98f061e147e387e7230d065e3cc87930e2a1bac61581ce815f02cc0578246830319fc32d81fa82f7555c5c84179894a2aaa0bbc5a5179505b66d78dab050634aa0b5c23929b1059e32d903082c3505c93341578a0e076a0a9c1a902fa003209bceb92b0a3af209ac3cb07ed04c60589107279a0ac208cc07f171e2ecc5928ae703ce2eba08bc81b05ba200208ac0030223064c0d940bb8176179c3f84107820e030c67b41079aae031c660410588d60e5a081c00d06c20222074c02109e1039e7e9832a81cb1f0c64840e38c1230b2060c0031985029e035838c80b3020c02c40a38b3216b2050c2730a81023e11b8a6c80e31eb46aa406f84e230da036c5ad0d5d016e74a8de505f239ea025cca70b0e39ba024c4d709b20142017c2f517c90026502850113f5000e9308003009238da001c003005e2cb4171802f0f8a012c76b8139000600246088def01d233546d2805b093a045c76886f900de19ec47a806d1d9501be60888f5096901b609c871719e2184c30680251dbe0afc1c2405b9bde33546d2854a809700bc0018b2d08e6311a017c0090006033c0a18c248013000c017800905ba4c8c40d92d0801300bc001804900123b5c171804b19e10026004802f00062fc433386ca8097000c017800900921f140258def01d2326475d81150de604c401b83891da2184c024835a809708341738e7280930124001402f80b600bc02582950ad5016e59680cf0db1012e7a38ca11ec100be001802f0093050c62b402f805e000c0248def25264c8a024c111034d00be0018b2d05c61f141738e73041a473464c8def17d203a49b540099f22000c6ca800905ce0b8c77b8f59005e387c17b8f59041a03a40bc936a805b139c94980278c722212001c8110366204405280cf1a46000c0138e5b1122361c0ba8aad0336370436c854b02da32b41bd86132849009e40880a50006033c0b38e5b1122334c013807102ea2ab424e82fd08de11e49bb874a804f000c0b38811019e348c72d8891022201c40cd8aad096a003c29186d9195a184c01640039022033c66d8d8d004e06bc0cb8dd9000601b2013cd8d19b6204409e814b1bb222440d98003826e03fc0438811019e000c485816702ea066c98c85290df61cfc073814902da0dec184808f1c8608347208e3f04c211a2001c0ff010e20440b38003019e009c29480491bb20bdc36c816c809303fc0438003014a2042013c8110336038a001c0a701fe021c40881671986000c02488cd1bb2009c9b4804b11224ee4072404b82ce03fc04388110092000c4668dd90096059c07f80871022012400188cd1bb2242c1708e3f1986030405387cf0df247f473286731a45012e0b3805a804f04bc0b380ff010e012466180c1006a029c37086f70f9e009c02d8890804f03fc04388111216059c01393b9195a1b6406d94250cee012ca3d8e64809303fc04388110006330c0b3816d01464c2c6ec80490dc201bc036ce5b1121012607f808700062044556816702da028c9858dd905f23904661806d0182029c050936904fe37cc42780490432390a037c16705f239040608035014e021c07f80270dee4f243e7873d00dd03966f98e6280df01bc73240a3810e03fc40880dd195a036c030816d026a000c661806d018200d40538167004e06cc55681991be637645a280a3104607ec3708d1b136615a4732400381fe021c661881102ce14a4001816d05ee376409e80e501cf03fc04381b91021000e04380ff0a52029c485881102ce1b6404388110182036ca1282e1050a38fc105824d00060ae2072c0db12d1038e40880cf237a06bc819813d02da376417c82f71c8229ec29440a781fe021c0ba807183662042037cd1b093240f2025c211041605b41708e3e809303fc043881102ce4ee4448804902ce012c720806d0182021c09780ff00de1be437986e301424da413f841924ce38fc10591fd0e5a39941e988c51a3501be0b387cf00b71274731404b818203fc043890b02ce0814141804b02da016c41e86e50e6e0b8471f824d0571016e0b380488097307c024c1851cc500b667c8d0d06f633f2002ceb10092012c6b680c51ee602fc01680051c1200246dd82572946040c17e404ba4c200b40028e09001236ec0978d0704ae06cc0ba81931c9a33ac0dd4049805a3ddc038804901c63dca024c04b005a3ddc0028e09001236ec072812f04ae) (q (ReplayFast.packedGroup 6 0x13040cd8d7a862f20540468835089215d489b8bb717822ccc5b68bc90a6633ba183caa115320c1c5454297a42220540a8819505ee0a5c5508a99060f2aac22485090b110bde5c8807316c201fc593850909823e2a14bc08d1f7e0a5c382876d21862ccc1a08b6c853f1194145800712ca5082126c5091555039e4d689d1075e26fa01ec0e7007a000435f880d2592256c0d993b3049a0a6e4f18516848313743854109848208f402a40e7a766203419b8573001a000407381090aea2944512833b14660fec4f386930b8e1a1c3b441098366003401e81090a1e09361ba8ebc8213039c006800114fa201c35f8a2709de256c6108a2881cf2864073833b13ad039e01e800114161774006850f0d521fdc3b6857321862822052c573069e0c6201ec80d067e0a6c19b82f480030ffc403880d0d32039c00085e718d900061ff880712c600044068699014a06cc0848307007a52a2084c3ff100e258c000880d0d32029434b918081cf201c4068697000206cc4b18fd31fd618e422580e709d61c0c6448ec081cf00044b192cf06e9029664d8374807b32241fe8a7680630dd455a4029988a0baa00fc65d0211000640688070a0a0ffc01e86990d2e0cec05286391fd60564000866b10320c5472d93d90bce415c30a832f29c20b12000c0a50c723fac0ac815d100e0ceca05865b0c7600f434b847d02ea258c28283ff003e083c073805f01a6037c9af810f1d662be41b9827f0eea40fc000866d05c22be40188cf5005235446fa81e31dcd00a677a8f151afa3ec4126802881cf201c34b803d07fe14144b1847d0676029431d865b0c723faca05815d003e083c34c80e70c221b1c3b0868081cf05d41ff80e703420dcc62e8775170e553c1db829f0ec22f1400040e79d8232e405982f71549007e2b392df003e064c0ca931311de1b6434082ed03f6039c30888550bf1039e0ba90a319720b1468840a5900e1a5c01e847d12c60c5c33e867906160c34112813f09be23e42b3868b014a033c0734317900e00f434b847d02ea258c28283151cb6214c17e88f909be31941128c71062e51743ba80b30c2240f400043179cb60c2665c83731d810bf60a08c0a85ef019475942f5860e32241a28410808301040098349161d07460e8947303d5062e286818a85df0d649ef8fe30f550b761a98cca84cb099494e81f5112d0ac615888b51d8611dc6ce42c385860c5a168c01d002e03e402a42c39602173a15fd1611a860c7c6a042b1916a11d423d8d9e836f008c0db8c66854b0dcc65c8ea285433b940c38df4824f06948028abe814b0fcc06e8050803f0294447843b054204f446e801f024d0a8621d83bb095e047c45f84b1032214d420e84bb05410a5e6878d090a46342a084c10907760a5a01ec03d0d2e256a01ec0070cba141c01e86a5052e0e841f142a1887e16c4779429788ca3f4c14ac15d0a690a2e32e87cc850f009404686d0850b43dc1e3428185022d9a138c2e1237e072212bd16b05962f7a115c05f217505de13e84e88193227c11540c58bd218649e38c0102ed02fe06480c5017e353406182571d2102fe05f80c98fbe33cc0648ed304af184c77240bf817e4b72062c0bf1da6031496e8d4c845706942b942298916166430b422585aa190a014c283005108862c1806700c617bc2418787077207d4011421f987e0c9c10dc4e10b71005633386750029084e27c84f500e501662f683ff189a1dd402c83bd0c5d078e1098025018e18fc41e41c19fd605e457e850915e505e6285850f15d505c600d88ad02af1014011414d854a32ca085c50b297103a65b884ec81772d0c06c8b4d0d7e25f406c8b4d27662d3c05d85cb02162cf496393e3162a0da41a38b2302e2113c0a88fd3165d03660858b3d029a2d0c0858b3d08ca03640748b1502be51cc2d69429158e192c3d740e992fa13ec0858b3d08ca03a41b483470cba16ec3e6870b058e054459f917b158e188492140e992fa13ec3db87e1202a3f1c0858b3d068e0d5484280e9169503665a1810b167a280459184f722661f843f58fc70d8603640a6d29b169d03660858b3d0a2643348da80d882172d0c0858b4d27662d3c4be84fb029a2804a0787f30d8244cc591414da7662d3c0858b4d1686133459b845f0a16053458a92a516460a2c597414da7662d3c0858b4d168625f42668b3708be13ec285864f1fbe235c0a885dd1fd62cba085cb430b961afc40384ef258e2c5453e8b3718424ecc5a740e9a0f62cbc2878b4281b32d2c83d8b2e817713e4591406b8bee180c2dc4069a1be034c5dc80ba808f011c034806700be0c3405a806b0b3e183487540b58d7a239a035c04700d20c348dd8143021a20340ab4069816a01ac18580470b1a1a0435e82cb24fa01a4030821908ae036495291a081b346ec193891d120101ae2c6804706161a04034806101d20b2c198806b060502d616585bb008e0b2c9d980b501be121463f904f0662151c27081da816b4ecc02382cb016a1c3c87a91a103b64ef40b580d905ca203402382cb007e141c33686690b0a4eec1b383eb209e10bc2208863299d036602393b303b60b2c8d093bd02d64ad440682ef00661d9c26f8bff18be311405087a30a2e228c0bc8a73256e279a05ad3b3008e0b2c8dd82e9016a037406c80d303b605ac387880d02162ffc89b410ba08e) (ReplayFast.packedGroup 6 0x4c633a8669003a1af40388673240a038c9ea8df91ba61ed427484e505a201d4232800f0cf6059409f81c080e30b8c4b8846503b500760d9801d061a19cc36c905101ba374a00ec1750cd219d4339819127ee1c0400c801d059a21ac5fc813f026a13a49cc815f03264c4c03893a3067a06fc09882a703c501c60c887010cd204d427482cd10d601c40ec93fd048904d635e83ff116e04d43398df8826b19a40c893f70e02006429a84e304fa0ffc2d785a9059a2fe409f886b003a19d433980b10c2604d41109107077e1b5465841918ce619a41e9870f061609041ea81750cea08a462284ed059a1b640c98191032a0ab406a81f703c70a040f186bd1971078e7008d6719fe3d7c7b181e31e390f562ff8628845319a4120822887a70904112822989be0f42000c0010451073e00081ce807f000401f43d1800222ca1e7c00119290f2e0009102878f00045f7429980020a621ddc0010c2d0ee60008a94876f00046fd43b5800213fa1d9c001195d0ec60008754875f00042b143a380022f721d0c0010d610e76000951687370004a7b439580023fda19ec00106790e4e0008a40871f000457d438d80022efa1c5c00114610e2600089f0870b0004502437f8002255a1b3c00113010d8600089bc86b700044c94359800226d21a7c001139d0d2600089aa868b00044d0433b800228ea19bc00115ed0cc60008a52865f00044e9432d80022b22195c001142d0c6e0008a4e862f000458543078002141a17bc00115cd0a7e0008a22852f00045af426780022792132c0011561093600089ca8383070429e942b08ee0c0c3da807c848b2f84a6e400980020022104c0012a71080e10482031ddd090e122824300a9081e17a839a812b24dc2888513166501de000809504ce01dc6574157872a11b40ab41ed8286081a0e0c8f1195502fe5be8d2680b329ac9d9800114e207040008a73017e01645308a7103da1f847e3901506a9016600080bf14c20164534846514e629c42878a651fda41ec277841714dd02fe02c87c114d1016624c8945000229cc5388a6909f6016453290710fe61b040f64059800229c427d8a7314d2142c1268a6708be01644ea8fe514c216b4531865b017e29ba02cc00100b229c2126c00107fe29c427d850b0c9e191c2609189035e149c3c685e7088a45cc80f405988be4ecc53481ed0fc23f1c539800f0a1641c420990cd0c9e29942ef8a6f0d4e295402c833f28ba182c3b741ed8f6e44cc53141c189f625120dbd19d28520cd40ca8eb08233227c0be86ad189d039e00080e717e614345f340e78002144c28c8be2807700040f64017a85200ec04c8019002e05c201dc2cb09de0464a5d823f28fa0cfc22f81b310d6196c325881b007609440e081b7170e22b42568ecd01ce1a9c0858ee50ff20acc62486c3237237e20dbc0010b5222ca01dc2cb09de0464a5d823f28fa0cfc90c81b310d6196c40d81b7038200ea0e3c00115522aac55380bfa7de163a01dc46f0ac212b467980bf071e071c7668025239a0b9c1718ed9178a00ec1e98df11cea3a7c24f820d23ed07062b08808836f0b2ca5d881b285206dc2b08516836f0004165886b0c9607040db8bab0eba2ac20e0c43d19e506de35387f30d8244cc3db8a8482330b2c435865b0c96206ca14811906f21c0a08cc45f001e158400081190632226c0db87b70fd21f848728fc7297e14fa0dbc1c1129e25644aa865f1295046608c81c1036e079c547850b1531079e287824c838301fc53f8a591512298c0f38a8a836f07040db8a990aba2bba0e0c001089214b43d386c10b1e2aa442e8abc8233000414b858b038209940db811910ba2bea14bc29f052e427486181c10ee21c9ca46429780022ecc593829715d10a7e0db8b3315e60a5e1a4909684cb1ccc57741b780022bc45e68b31177e2a5c32b858a82f7017c031833f197217a415e94fa82171d5c3534071859a1ec201ec4c12a6500061bf880d100e13bc2ba803d00e20d1c085800102f606dc1328bbd210a0cec3f98a8f1fc21ee4595426580e2042c01e880709de0d1c8d680710216142c01e83470c9e1a9c3f98fe1000229f440384ef101a05ec0db833b151a1ee459441b78a1e177422485da82f7201c2778a7d007a01c41a3810b00e646b403f403da59e00f40858071000229f41bf8989130e261442c84bc807b00f400092cf161e4b3c0bd87f90d8600f40858071161a06c627c900a82f70004038803d02162c3c28790cd0aea109201ec03d021601c4000834d0ca205ec842906d212a177428592cf16ca109486984650cc6473c38587cd05a20b347da815d04ca06dc2b6929682f729f4038834d02164b3c0bd807309ea46b41bf807e82f701c43fc86c3021613e48058a7d069a00045b1849b06fe2d92038c071021700f41bf800e80e329f403893b3000226b44db89a3259e260c2ba89d10caa042c1bf854e8217042c0d84071a766203419d8a7d052e05ecaa8809b27aa4084038417b852e0cec19b8a7d00020a7c35f857506fe33d40bd844900fe14242248a8b00e62d8403f8bb1164e1ee4260945b0ca50a7e40a833b0d7e15d41bf829f25062a8454c8aab0ee62aea14fcb9100e601fc5d8850909821d943294297800229f401e833b116e0a7c2b38c23060e484419b829700360e8c1e18317172201cc03f82f70a12))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc7f087b906fe1b5c0568b3f088a0d241fc9140809301240e9809d065e0d1c0d1803b128e00c432d834f04060c640b28235057605142bb855111a254941a441a38a9e1974018419380ce017c26a859e813b027412840b38bbe070446b87e10c421a3a04ec0d9013a1734018863b0c72197432d81f7063217a415d8b3f0166051481895192a5a301c0d081a3030a244c8ed83cf01fa07642018022830b0aec2f483ab0cca4f1a0a2c5e90b9a06fc2218665030902ce0f5854f0ae606cc1ba80b281b3196401840b38a1a3af204ec09d0d7a00ea04ec1d3006218e432d81eb028a0754aaa8192809319640f1403183c61af40f5809d009200c40ea80b3130625fc7c388e301b102ce0f186bd013a012401881d503d609440e982c903e6194405987f311c61b049ed82fb250226720f9c1d303c61af404e80490062075412881f30fc2405486a94550b2e05440fa846f09e632f41cd854e83eb078c35e81f706320274024803103aa07cc3f487790eda26b44e889b7134609441d787d720221124207854f010e0e6422e84d123b60f3c24a41f385f6238c4e641d583d609440e98145032613dc4a482310622439c3fd89a3016743cc842850f135100c6024809d03c61af40fb831903d6074c059833d028a064c277803107fe3fbc9fb954e8327165491c89588167078c35e81f7015b02b418c404988e2078c35e81f70632160402486d707ca02cc83d90fd03231c2c59f40b38dae0f9405683c307222cfa056c2351895012623883ad03c61af40fb8319051a07d40f281f30b0202742f481eb03a602b44ac8983046217143dc946d05921d1c3a286210c8a191c392911f05fe27344db8305226e3ff42be804909a211548bf40ad867a09440e980ad128a1894341897523d6153c628850b029a005425f82c7204e4912056c2510b2a13bc27b894905de144c3808572813b078c35e81f7063207ac12881d3065e0d9c32882c929b61d2492287a50f1e447c04e8581051a079452e8305015a0dfc177850f0a160d248f5854e815b160433f84bf08e20eb40f186bd065e194412881930dae2254222854f0a16416c251852706b21164277870b215102760f186bd03ee0c641b381d3065e0d3c2eb94ff06fe17340f585e9013a0794818855f0322110a04ec1e30d7a07dc18c8367065e074c2eb94ff06fe0aec82e85a10ca20b240f5924520c61d2487685e904a254b49fa951906ea027405980ad03460d24287842d03aa0eb4149854e832717348ed85e9032507de0e9823303ee074c1108d9121ce1fb43fd908b13460ebc899422183a6260c21085c312e5078e01d93b303c60c64101c1d30406238c11089cd27e2260a110c2330842177c2de905d01b1080e11981f7865e0d9c2ef905c83c717a401d85cd07562cfc0df891323b630240ec815683a709440e993b31329074e0f181d3130d078e1ad89850b86078c27b85dd0a1e1a8c3fb87f30eda1b04aa68543073244dc4c741d383a6089c2a741d383ee1f847e381d308be078c350850b0826433435385df084a0c64146847103ea0ef46fb87130ae507de1ad91471309078e0e9864b0c9e19342a7842509a216040a641d3802626240e9854f0a161a7c1ad8647076e06bc3c6901f075a462480184451f524a8c4c341d38d3e074c3f08fc7060e3fbc344898683a726241ad94d70025070e1e884e8838308cc1ae85df21b906fe2f485cd0756244c22141939226160436b41918aee061648986d682cb4bac01d4013961a4ecc5b0834d052e05945ad801305f63e1c3f084251f8e41ec84a807f0a162d620b2c29702ca0c0453a85c500260f0403f93b316c22d6428590950fe61b0493d898482cb238c9d98b61084a29d4ac587f30d820a5c5ac8ccf1309054e1678252802726149d98b610ca22d4c009842516b24ecc5b085dd052e143c27d90cd1f961fcc53a86c1233e238c5ad40138b024ecc5b080130ca24ecc5b0898516a60a5c2ee8471075a2d6428784fb0d463f2c3fb8a750ef22cfc36b83f922cd004e2c093b316c2004c1b1865116a6177414b8b5920da1fcc360816516b6054c8cf41658bc61724800855324ce45142b8415389f626120a6c67f003a19e20a0d2d105d605340a0947080e3000c0388810827f187c8ce41319c3a219c70b4001a6b20002066c27504e62e0497d950707e6070a045c1851a8501c60ba91cd0f75007635e8071003a19a433a808b044a0b8419a846508da11ac09f87cb189604c412084df167e0c0c1228373197204dc0668152826311ac23687cb08be11942e681310b5e138c09a87b50c26244ca6e41358772369433d413189d20c0c12285a311b1022e00e86690cea022c0ed84650e161392045c071003a19a412082d1167e0a9416581d280e3007418586690cea19cc038846f08be21ac2d6870b05ae089416c8b03156e1254456940b00660f8c1ab8471027e318c2bf8c750a9e01fc7578ea91bca39ec1f08203099247dc3c9808b0dd6382c6644071860e01c207cc5ad09be1c0a064c33d1321020e22982f280e319d4334801d0d7a01c4098808301e213a42ad84e728c6204409f81db0b6e10140ab825101920b841d987b520520a8c0e44083a7ee01c407c80830f6a01f409a807b0bd60ea415840838bfa181c041853508ca138c0ed830306460cf209ac25119220cf416f815f0019) (ReplayFast.packedGroup 6 0x32e1c2832b031e0d34416874f0706063c1c2865106560b249d9924307120dd415980cb0636175ca7f905d024a08b42e6952d220240c4a7a40cb831e194416492430712160400680cb04ce53fc17785dd0a16030c83d8392819732d436b403d859600f42dd800e807b00f486c805b0196297c09c8ccf063104e63f4876d21b2032c02d8a5f0632042c57990c315d1042e0af82088197098c19f815f051600f402d8319019608240bc40cb89f605ac8f786c50d860e041c1852b0a5a084409c80cb07ba042c3db87e11f8e42548588ac28217216c42b86d080b70b2c0db8335027e011c00a8990807b0cb402d83190f824d840078317071e142c327834d212a042c3fc82b30d8600f419b815f26c20b2ca3e801702c20ccc2d585b11f2214b4624953a80b71f041c7836d062e0cb418c800f0a16425448487f9060a1b0c01e833700b637240de4161863213e417b405b86da0b2c00282eb05d20054968816100b60a342a38567002e0a142bf412d825a09920f9c213077107ae2f989e883170d2c0c541e388c20812045c187011501de9e2807682ef05dc27341c58c760712092c12504cd054e2318152820b100c08241d5867e33820e9c17508a1073632e81cc839f2b6430d41c78cba12da0e0c65d175a05320dfc151037906ee1318030836b327c6aa41af8422083474582551ce102c605886b921fd068e9d281b48263068c098402f805e338c565850b158506a614d88fe83471f74206840719a106464359020831f4ecc19841738b6e54020b2c26105d9030e1c580c302ca01c494d8a3282cb030c32e860102e5030e5148165144e116c00684c1018628cc32788a3031e0e2c27981af0f1a128c1d681a908fe0e6489b8471145a1a5451740c3801a0e2c0b28a2709e628a406187e70f0a1a145168fbb143505960b981650cb24d8435e81bb000905965198cc702c9063e0b9800d071618843228647145a289c13d82cb13b6206c3428587200228cc50d917f114613dc2388a2f0bae3f2a0c6c4fb0b2905ce0b98a33071600340c68a27247a1f8480a84f3141627e465e94550d3a28a20c6c17314660dc40b98a33031a28a450589f90cb20e2c3428a2d0c8a1644a3684590322276a0c6c17305a628ca0b9c38b1416003450d89ed13f10596006838b1452228c32786a714361fcc2e18c2680e31f0403840c3a47a0bec51b87b711c62772038c00d00e21fcc360923d141a0ed42ca89fa80e300343508c89210a54c4038864709e6030c5058b1713f1030e83d863d140501c651c907b144d01661508ec0806b04940b2835300b200d41c04059824a05941a987510e9e1b047e38fe71f5e4214a078513034500d6092816506a600d402c836905f63e1c3f487e10fda1ecc7e387090d8a12e47d7940f0706068c28993e11e4601c409c817309921e643c887370de60ae4061818d27a6063a0b9c3e107b21512038c2fb0fd61b0c0b9852f01960ae439c8781089a15341eb854480b301640df84bf00e106fe2c3814c80e304940b28071025a1344289817300fe193c2cd84fb039d01c60b28035024a01f42898071000e3fca038c03500fa05940928a9b0c9e166c27d894c80b318ec9d980710366197402c8ca9040d0166092816506a6196c02c9289129e2a9c84287f30d82163c03f4071824a05949d9807102a2197432d805925122a8c03f894f0a26071a038c33d024a4ecc03881bd802e4a4a0b2c035024a4ecc550845f02ca06cc0de833d037e005c27341bf863e19745558059212214e20dec63b156619745558059040e4ae48d04165806a04949d98aa11566059425f84d11556143454581738b8613dc2134165806a4ecc550845f029a15dc2c3836905f615143f583990e0e461424a84ef01fe06f44ac81b3028a2a2c33e81730c1a10247534035806a48f43194035824a4ecc3f586c3006a06fc279901d1556197423293b3028a06cc0b241bf806a4ecc55940358fc23f1c09283531f5e4214a078035034706fc551403586a61fb436287eb0d861f843848fc70fce1e1432384f30fa63c8c28981a307020e0c26284c30d4e032c108862b0572120439a80350da106fe548907b155d068e27985130a5900d69e78035031d05ae3f687fb1fcd04b69d9812d0366117432e814502cb16b410341458b5a0cf2096d3b315660494551940f0fe61b042ce4125a76600344f382dd00b215cc27d859513ae0b2c2dd89df0a1642c43f986c10b1e2762089c31f0009039e0d98ee081b34f0c0b5407182ea06cca1480d90736049403e80e70a0201c2073c0d9073605d40d993b301ce044a092c12d01b20e6c0ba81b3285213ec038c175060e0494038412d81b20e6c0ba81b3060e04b4a3185110a1a0e32089c30704950366165942904a20364089851302ea43ec0a2894d00b248f483287aa828b05d487d85130b8a16ec62886a70fe61b0491e928100e5044e128835906a60e848d685bb06c10366128817503660b2ca1480d9065e0dfc1ac86590c6247e41b0831909820ad41b38c4f022637b46f0831510320b1206cc251059603648fc8983136e48f43f3878d04d61f044df40d9863203649d9809c81b30944a1491f112b22534318876b129d02b628589fc813b0ebc4d140498b9a181c0644031813a074c128804901b20cbc018865d0cb619942a7836703ee0d3c28590f30632)) (q (ReplayFast.packedGroup 6 0xfe41278fe9039600cc4d8409d95b200c202dc65d0e4200c201ac0310596094402d800503664ecc01a809d0b7626fc2868edc806b00c416585bb09de016c9d9800504a200c44df809f0a1a1dac01a89b70f6e1f84384801713060544482405b84a200c416593b300b6256404e87b70fd21cbc872815f021652ec2dd81d1135a0c642f0853f0efe44fa04fc0310c6e029418c8239000a312c4d6809f03660afc045400980124afa056cbc70b7101f66f28e7b16d20be44af402380fa01b418383d1080a100c0a98023015a019c0a48143012902b604581ad18ae01b203ec0ad000a01b40d6807d1cae3e3c06781b90286370c0b48703006101f607890d701664a4ca3183a3072a01f403f84f706dd01f6285851500fa13f45c540b380da02b400281ad022a06ec00240ad82ea022a01ac03506fd026e19e82ea81331ed4181871680d3181c034408b838602b404584652842022c1cd80ad07fe0d7a045c1b301320ffc002808b013602dc0be811906e9022e0d98099015a022c1ff800500da227c66c855b1bf2312422f84dd0f6a04d2056c405003607bc0d983ff020202b40028099113e199c0c890a6815b040454f839a813302640808da1000902660028da1013203dc1dd80f50116473400280ad1036074a056cd5506f9022e1ff90df0115026e04c80f70776139c9d98016813347341ff812b224607041cd4095880a07bc17688e10d35022e002884721ea227c0918847000a43d444f8129073603d440d40739fda06a2030c12f1bcd0026004808b1bcd0106039805f26be037406a80cf01b6018403184e109be0c1c0d98175001e05640ae833d0532008c589871b011a40ec19083c9072e122404a8d7300820b0c1bd8942812b021c02088ab06f60b0a043c0870a462dea046ccb91ae6021c2918b7b09120a3408286bb0791021e7068f0d1ade3c9c60f8f4a80e706cc02ec2990e0100560d98335002a49848ed80d8802b001400a91cd09660c9402e82ea80e31e2474b406d89d6069c00240438cba13443528c59008645e41f4858718ed010e32e84d110361a9462c83ef18610056a188004802733346f7400d96fe0c1a004c08b031234b2002c009002a4ecc50c8005019600340098a0f00e215cc0d981170fb1004e00987e11f8e0034004850b212a27d2009c0cb001a00248a38012803319cc6e94015800a15cc1e380e70d7a032c0028573078e06cc00687d9066a04943db87eb0e0e1fa43b680e7059600742dd80150086430c0469213018633c407f85e727aa0264a0f809b05da00641bb8dd08087032c512807f099a01ca00ac45f10d6139c33381512892124a002c0050f82005402180050196002450c807109a21174237865d036612641ba82f5040e011475c833d044a05546048895185e092474b8d9b1ce217dc2648241035e065a021c6bd002b001400a8661180a1904036401586ea0bd48c040058366001400a833d00761af41034015a76600240028a0f001a13bc0658a190a16238c00989f505ea284c2e18d16800b06cc00682cb2766010ca148335234e058c26f8005002a14dc1bc899124461762021c0cb09de04943db87eb0e0e0b2c00685730086290c04391a3147a005c0bc8a24810f04940d483ff019613bc3db87eb0e0e15cc0c78a248087032c27787b70fd61c1c0068573008606a428583ff07a205e403f40438fc23f1c8669095007e196c50140098196058404a80870166002434787e1202a010c4fe8c050c620b1c0a88e5106260cfc0f54043801a032c0b080ad024a025404380090d1e1f9c3c289fb08fe0e648d98043017502ce04a8087015a04940658a0700e227f432785cd0166002600485728167032c05988d713d2177411a8138810f15cc056812502c20254164834101962c5c9ce917b02a2021c0398a25197a18c403f408781964e7434787e90f660d04164917b02a22c5c0b793b3036228f40c285490396021c2d4830709d1061663981b082df17448d981e10732021a04ac0ad024a238c0c280bb012a032c17d87eb0e0e1b0c3f090150fd21db42de80ad024a15cc22f80cb001a13ec0db815128b205bc4f480ff046a27dc0de8c4b018506f6aa684490732566429841b788be032c3188feb13ee27f444c80c2812b032c17d87e1202a3f1c22f8a070c5a0d540a88feb012a00320c2c45f02c202b4092830f01962c5c0db837503624fc40c289f2836f19642b980cb02c20b241a0845f0e16003427d917b02a2070a0d8c0cb01762c5c5264161819602b409281b102c2189c310830f05ea4f6ca6d87e1036e1a420c2ccb5167e061438541b7878e15ca0d8c0cb0c8e19140d88685146d06c622f80ad024a19643858b3f061e0dc2043c7e1202a43542cb85030fda1b143f090150fd21db41a090d5045a168420a8087218e09da0b0c0cb0c8a238c52640ad819608c40068161015a281c86a90e70fda1edc667809c815b032c0068347015a188431394db0fc2333c2b940ad81960d1c58487f30d06030c48d918b28da1f84501901520f602b41aa416182c21af4002418f9f7e05441e8416184920c3c19e40cb870a058419d80cb07260a7c0c7834d09360032065c7c1019505e60a88fbe82c315cc14f80cb070a063c00683c7039e117c13385ad02c21b0c38381b11f7e23a40614161831e0d343fc90850cb60c6a09ccb870185) (ReplayFast.packedGroup 6 0x2d444c883db025a3ab463581a919ce3a9c7e1841919060094886401980020c9c192831f002e006493082b719223ab4270830300d600fc18386670cba16140d48c8b087100660008327064a0c7c00b801500323ab42708303245616ec0d4401980020c7c19f800501ca50c403a822b2069005e0008113002d004e00987e2802f001400b881f00b24984395401780023ac4191919d0596001440f8059239a024c3bd803304ae42ec45f85e900ce0194270821b060e1a6c2e481e30749000600d80170b9a00640008027004209e460b879c8043005c00d81b3027e00849d98373197200f482892bd027a008a01ec001002e006c01e80270032312c45b830708be159c2e6827703c23024456845f251615ec3338494807b009c00b801b036604fc010801900024ecc62580f106e632e445b800f0a5214940f992bd0f523fa2013c017003606cc09f92df0ace00842e6841d03f2498409e85e506e606b2010c01b036600642f480170576159c59f85cd000207e413b81d903c24a2c0108e5b0d360c1c3804021802e173415d801904ee006c59f80cf01ba54a46fc85812061006e010808b002e173400c8001004e16e401e94d904ee204416d81d903c20c1c0ab81710036090407e811d02422dcc2e086670fa900f600b803d0b9a006401385b90042000448992610af637e4a9486730b02087201ed3b3002e022ca14804706e6015a013d3b3002e50a42d785e907a2009a010c01728520aec0104027800232e41b982a880434ecc00b8cb1008e32e403b8ea2802f0004013806d01160cf486c80170096204200bc28b002e0c1c00b80210116003c013833d0596503443e8019076606640cd92df0ace436401e806d00022ab400e810b003622240bb884f116e0e9c0f9807f02da03046568d1b1b1e04c200bc0530116009c19e90d90002005c24940538116009c19e82cb281a21f470840218116009c19e82cb281a21f42b38021277235d461140218116009c19e82cb281a21f400c83b3033601b419c80210db209c406e857b010a014a010c027067a0b2c2b3800105da4eb434085872b0200842768095077501b6045802700320244036937900f24e641d9406d813e009c00080d707960b2ca06806c813f0244013833d29a60244007809f27aa007439886770c39027e0078027013e0cf4165827f012200047148175240a0bb493393d5015202dc57f87b50cce0bf205bc001017e0a0c59d40a98002310204fc027007b0cf4a39803c8123009c19e90d90097005c1834027804e012c02ac01d1d61012e00080270ea648149ea801923960bc40258e6f0d7a038c06282a48097161c111402780024b7c01380d501221b641758ca70b0e51c2013d3b325be00648e58001018617a4013801d05d6329c2e485870b7251c495e93b90f51009e2f492df003200040258e85182e1b6419c80cf18c60aaa00cc0010b5616c400c802700aa30543a94055804e16dc121833c804f00642db85b110be2cfc013825f2766011e00083731972155a013c5b70b620064000875304b209740378c35061a02a406640198b6e006411b823b00a900669d98019067a000c3814019800202dc01393b3013e02e406191bb008e0062061c00106e6335a05cc5b7021102de60b887d257a0bac178859328e102a633993c6813f2dd435c93b9196d01b637882c4804f03548cc4003863a0dcc11a833c8003022c013800105b2000c0368635090e2722036c0030c720c1c00093b30cba005c33492d1015201b41b990050185000604f863909da10142d785a9077604342378feb0ab64ecc0138003000216ec32d801725a23edc05481a500da2f145e181270e5202e46fc82a3016e115c63a8b510afe3aa474483cd09921e5c4878ce6813f156c9d98027000600043e6863504824b44243806d275a49f4306809e8153069403680a906e5009e0a19051123a000c0138241008715ec3328df8804f22b401384ec805b00742d9861c8007000c98e800301e24b44a28808a8007022c001802d165a0b8c0d2932325a203ac021400380064a4c0f9402f854e2de40174041832a3a140208e5a80e301c474f40e7801e040a06dc66701de129a06cc67f02ce220a065c2df1921030e10480e88177393c3388e3c80ff01fc2858509172102dea3983ce8167137c14a40a5826e032459f8cb8813f003c00e809d0d66057c035927d077502760648b3f06e5016e0438d72806b2d941c68b2b031a2f02019d0912401004e9478187002500c601993b3065e0274002809f00620274002803327660cbc01a824d00b60d84327851904a246ac3fa87f90f0a1c34052835906ce06fc0c540a584a200cc7dd8344806b00c43e0803327660cbc2e48031006a0dfc1b0864f014a0ffc5fe858b0631029601993b3065e0d841289137069245fca8d84710fee0d3c3bc87d70689027e1b28366813b00c4019836700664ecc19782cb29760c641a8810b073a00d41bf82510692143c83587f70e5e44fc0f2878b051a0d3a01ac1cf006100ce0198035011606cc00282510a2600c436983fc806700d4128805b006200cc08589a50bba143c62886a30fe61b048a3807e8067094401a850b0062042c01987e11f8e41c43d040338062057c04e8251006a142c32786a1228e0bec91e89490b8a462c3db947303a2188c277831902d63f3c11782b50e4e))) (q (q (ReplayFast.packedGroup 6 0x1d6c9188eb2801b0f945fa875b0f9608f419e8bf6800f000400180ed0012043c9d9801107fe49e4477935903721ca400f814d001e18ec32d800b08a6020c00380510d020cf41e782e70582181c047815a8017027405240078002000c9d9801101da0024087927926b20ffc4778729029a18ec00f935f0372123c20c815d08de05d4229808300a21a0406c8883178a08040eb82190606077c2b28247015e0e1c5728a79020e3a2413f8b4719ce0a1c36e802b1ad1000e9d980030002002c2f48013000e496c06b940b003a501a003d3b30006002c0068011001200040038c910a8e044482881f10e01001e00593b300060034009800700220004183801d01663ac41cf8547022202c2009c00b2766000c0008083277a22dc02a800d867a0b84221400ba766000c0088009000232e41b9800b01061f6c9de88b71d661f8c751865d05aa2f62005d3b30006004400e800b0b76256c16681c50e020a34009801f0019004e9d983731972000c7428ea280174ecc001801d06e632e41858011001200049af800f17063a1433b8eb30c3a17c406882c518965562003d3b30006004400486690cba19bc336820f20a21872001c0070006002c147860f28e1002e00c809a8007001c00b828d0022002c00a800f000200249af80030036008439480130d0251c402482ed05d6186419e825b2a5a10c43ed402181a605ec09b401b8022001c0058015001e000c00080091919000e00b80010342000a00bc0170b1a085ca3882ec802f07ec2c0818080070dcc2f482ab2a3200ec00180c905d61834a38401580021974875867d0c06160410e85f70c1e00541b9819f034205cc2334015a1d6197433e860d0c1e17dc2c080090e52180c00094fb002a067407084650e1609bc03783b105e1005687580090e5216040d580ab038d002e0038011001200044b2854702224b7c82881b901ba0abc0ba800b05d651c42c0821d02f6016a005c33d0532440438d8cb900b5001e00880010016001c02080110016001c000800926be0a6419e8175002a159427084df1b6e2cfc08d8cb906e611bc2448eb3072e23d40ff804f1bce257c6cd401580220174005401183660012005c2eb059a1c040ba82eb059a002400084e1060e13449af800f0aca0054005940b24c22cfc026400b8002002418384d126be05d400782eb059a159400a8c71070e122416784e102ba1d6c26b846f00160bc474a801111ea06ac1b982bd23b6411c03e401180123ac43388eaf042a005c8238010802f060c649401580020024268935f09ae151c08893b9257a4b7c05d884f0119002e89b8489060d0026000806500be0c34004833d2742002c65382eb0b0e51c40a584d9060e3242005c10d060e0c34004833d0286051c05a8005001607b2004d3b300120aec65c8cb1061a00542fd80170296051c33580190c821c2c1348ea2802f002400a860f0002064c30893b3057632c4186828f0032050c08681b501cd00569d98009061a005ca388019028604ec00a401985da0984175401780120aec00b902d27ea0c340a58147003239b40b28e6e80334ecc00282bb197232c4000856508062f847514017861a019414685810cb64cbc42740098b9a4ecc0328009051a16042f18919015a4f1a004c01709b20c1c004801700ca0c340a381fb27ea1c0400240178012001418680650002002c0078015033a067c968892119720c2409b851f0bfa18342709471028209b41764015800a002c007830d00be16d40a780050002057400a8cb906e60c1c28f4015812e1762009c0050bd2179c3f7400b8cba047c9134009861a017c032800112ca151c0a58143022206cc0fd93f50012071c00581cc80130c340ba936103aa35cc2e6800f010e00bc2fe860d24fa51c401482ed04b602b2002c01506ea0054000801301da4dc48e680090009004e00a83750032000400a8005002e0024930801309c2174c00d817f1d46366c6f382e1006e39c401180611902031c1058020804700048ad93c305221a3419e40219ce2011400092611c4a0acc2df86d1109609fc73e8d9703fe0cf200dc01505e900660008015000a005c0049261002613849b880fb288201ec0f781a305da0cf459f825b189602f200bc001002a510404980f3217642448ab80670102005c19e85cd189630fc2f183c5119d005e1038015803600640008015000a005c00490bb2122017c32e93a101f2032a00bc01b0032005c0029261004200940098069000201ec26f84e100462ee405e85e70b7218641948c48804b000485d877b00be08fc5c393d08043000400b85a90c060084049916b212251c493e865d007e1392010c5c90002498400d8019002a0014009830706ae00841b5817f1d7a07a428c843c80430004930801b000a006400b8013003a01c426f80690c1200540108667028a1922010c0251901006e00c8017000200148e6801b0012007401080db09c2008c0348c81051200961bd8136804700049e186090539008600080ed000a473400c8009002e006c1a180210cce028a010c7b521be026200dc00506d6022200cc019239a000418f80052862000400c8379064e0c9418f82a300364fdc75680a70392008432e846518a500860ed859900e5006e00b8001003203b400e8863239a0adc18f837905464984192801509be036c10f8307189250845e28607091e) (ReplayFast.packedGroup 3 0x117c9d980110016003c32e8447153e1c2c0a6800d033a1ca430780e08017000400180ed0012043c22f93b30022002c27084030e16124438087170f6a199401c81dd25f9002e9d9800b000600040768009021e117c272848f226e001c9d9801102ba0034223830926be17641e780150e52115c34083e505ca1d6c2bf823d006a234c009401580064ecc00683090bb20f3c000800901da043c22f844726be0ce4272848f226e001c008815d00c6037c1e4875b0afe08f401a85f90d020b94009c0a110e2079a006c003000203b4004810f08be13942478007276600440ae801d0c1a0c0c33f90eb0cb6003422b83c901a6)) (q (ReplayFast.packedGroup 2 0x24087845f000e002c4b285470222247496f9051037200b400785810cb60532007d3b30022000400180ed0012043c54f800f02ea24840bd81fd00b50036021870a800f000400180ed0012043c003845f276600440ae935909ae1c049fb90a9059a14d42d485af10fe199ca67400b8002000c0768009021e) (q (ReplayFast.packedGroup 1 0x6ca001c0010006001c09980030002001c0768009021e117c9d980111d0e4ef4930940b01ae00b40068b3f06e63acc32e81551201001e000800301da) (ReplayFast.packedGroup 0 0x1880030002057c00393b30009001e000800302be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30828 : (runProg 6 (evenMask 217) (s30828,get4 s30828 0) p30828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h90 h91 h96 h102 h109 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s30828 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3978 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z4960 u91 91),Z970,Z970⟩,⟨(R u117 Z1913 117),Z5983,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2895 120),(R Z7248 u30 30),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4220,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1134,(R Z5128 u102 102),Z1134,Z1134⟩,⟨Z2161,Z6502,Z2161,Z2161⟩,⟨(R u124 (R Z3104 u122 122) 124),(R (R Z7420 u16 16) u111 111),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z453,Z4598,Z453,Z453⟩,⟨Z1364,(R Z5293 u112 112),Z1364,Z1364⟩,⟨Z2367,(R Z6840 u30 30),Z2367,Z2367⟩,⟨Z3445,Z7586,Z3445,Z3445⟩⟩,⟨⟨Z721,(R (R Z4811 u78 78) u91 91),Z721,Z721⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5572,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u124 (R u120 Z2697 120) 124),(R (R Z7035 u64 64) u111 111),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3696,Z7769,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4024 u78 78) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z4995 u102 102) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1988,Z6186,Z1988,Z1988⟩,⟨(R u57 Z2914 57),(R Z7290 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z302,(R Z4362 u91 91),Z302,Z302⟩,⟨Z1169,Z5156,Z1169,Z1169⟩,⟨Z2207,(R Z6626 u64 64),Z2207,Z2207⟩,⟨Z3211,(R (R Z7443 u16 16) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z532,Z4702,Z532,Z532⟩,⟨Z1479,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1479,Z1479⟩,⟨Z2456,Z6874,Z2456,Z2456⟩,⟨Z3527,(R Z7648 u30 30),Z3527,Z3527⟩⟩,⟨⟨Z745,(R (R Z4847 u78 78) u102 102),Z745,Z745⟩,⟨Z1746,(R Z5675 u102 102),Z1746,Z1746⟩,⟨(R u53 Z2735 53),(R Z7078 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3756,(R Z7824 u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4093 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z5027,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2028 u111 111),(R Z6318 u16 16),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2944 121),Z7328,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4414,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1221 120),(R Z5211 u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2243,(R Z6721 u30 30),Z2243,Z2243⟩,⟨Z3331,(R (R Z7460 u16 16) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z581 68),(R Z4750 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1554 32),(R Z5479 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2576,(R (R Z6936 u16 16) u30 30),Z2576,Z2576⟩,⟨Z3589,(R Z7687 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4883 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5724,Z1808,Z1808⟩,⟨(R u53 Z2760 53),Z7141,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4136,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1113,(R Z5088 u91 91),Z1113,Z1113⟩,⟨(R u121 Z2117 121),(R Z6398 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3037 121),Z7388,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z384,Z4530,Z384,Z384⟩,⟨(R u90 Z1325 90),(R Z5248 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u109 Z2330 109),(R Z6780 u16 16),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3385,(R (R Z7485 u16 16) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u109 Z644 109),(R Z4773 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1570,(R Z5531 u102 102),Z1570,Z1570⟩,⟨Z2639,Z6985,Z2639,Z2639⟩,⟨Z3644,(R Z7737 u30 30),Z3644,Z3644⟩⟩,⟨⟨(R u90 Z908 90),(R Z4914 u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1838 4),(R Z5797 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2822 53),(R Z7190 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3990 u78 78) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z4967 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R Z6026 u64 64),Z1937,Z1937⟩,⟨(R u120 Z2900 120),(R (R Z7256 u30 30) u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z242,Z4246,Z242,Z242⟩,⟨Z1151,(R Z5133 u102 102),Z1151,Z1151⟩,⟨Z2173,(R Z6550 u30 30),Z2173,Z2173⟩,⟨Z3158,(R (R Z7424 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z466 u26 26),(R Z4650 u112 112),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5306,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2406,Z6850,Z2406,Z2406⟩,⟨Z3460,(R (R Z7596 u30 30) u64 64),Z3460,Z3460⟩⟩,⟨⟨Z725,(R Z4816 u78 78),Z725,Z725⟩,⟨(R u1 Z1663 1),(R Z5653 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2706 124),(R Z7053 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3713,(R Z7786 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z5003,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2001,Z6206,Z2001,Z2001⟩,⟨(R u57 Z2920 57),(R Z7295 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z315,(R Z4376 u102 102),Z315,Z315⟩,⟨Z1177,Z5163,Z1177,Z1177⟩,⟨Z2223,(R Z6650 u64 64),Z2223,Z2223⟩,⟨(R Z3235 u64 64),(R (R Z7448 u16 16) u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4732,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1490,(R Z5454 u91 91),Z1490,Z1490⟩,⟨(R Z2476 u16 16),(R Z6891 u30 30),(R Z2476 u16 16),(R Z2476 u16 16)⟩,⟨Z3536,Z7655,Z3536,Z3536⟩⟩,⟨⟨(R Z755 u111 111),(R Z4854 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1763 u102 102),(R (R Z5688 u102 102) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2740 117),(R Z7097 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3761,(R Z7837 u111 111),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4100,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,(R Z5040 u112 112),Z1076,Z1076⟩,⟨Z2032,(R Z6334 u16 16),Z2032,Z2032⟩,⟨(R u57 Z2954 57),(R Z7353 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4480 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R Z5220 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u60 60),(R Z6738 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3351,(R Z7468 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4756 u78 78) u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1558 32),(R (R Z5493 u91 91) u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2585,(R Z6941 u16 16),Z2585,Z2585⟩,⟨Z3595,(R (R Z7696 u30 30) u64 64),Z3595,Z3595⟩⟩,⟨⟨Z859,(R Z4889 u78 78),Z859,Z859⟩,⟨Z1816,Z5742,Z1816,Z1816⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7154,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4166,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1117,(R Z5093 u91 91),Z1117,Z1117⟩,⟨(R u121 Z2125 121),Z6418,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3085 124),(R Z7398 u16 16),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4550,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5257 u102 102),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6784 u16 16),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3412,Z7492,Z3412,Z3412⟩⟩,⟨⟨Z659,(R Z4778 u78 78),Z659,Z659⟩,⟨Z1593,Z5536,Z1593,Z1593⟩,⟨Z2649,(R Z6993 u30 30),Z2649,Z2649⟩,⟨Z3671,(R Z7746 u30 30),Z3671,Z3671⟩⟩,⟨⟨Z938,(R Z4922 u91 91),Z938,Z938⟩,⟨(R u68 Z1854 68),(R Z5838 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7194 u16 16),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4002 u78 78) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z4972 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1946,(R Z6110 u16 16),Z1946,Z1946⟩,⟨(R u120 Z2904 120),(R Z7262 u111 111),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z250,(R (R Z4322 u91 91) u102 102),Z250,Z250⟩,⟨Z1158,(R Z5141 u112 112),Z1158,Z1158⟩,⟨(R Z2183 u122 122),Z6594,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7431 u16 16) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z493,(R Z4668 u112 112),Z493,Z493⟩,⟨(R Z1469 u30 30),(R Z5421 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2410,(R Z6855 u64 64),Z2410,Z2410⟩,⟨Z3491,(R Z7602 u111 111),Z3491,Z3491⟩⟩,⟨⟨Z732,(R Z4821 u78 78),Z732,Z732⟩,⟨(R u65 Z1698 65),(R Z5662 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2722 53),(R Z7068 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3725,(R Z7793 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4050,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z5010,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,Z6262,Z2007,Z2007⟩,⟨(R u57 Z2927 57),(R Z7299 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z323,Z4386,Z323,Z323⟩,⟨Z1181,(R Z5176 u112 112),Z1181,Z1181⟩,⟨Z2235,(R Z6678 u111 111),Z2235,Z2235⟩,⟨(R Z3259 u125 125),(R (R (R Z7452 u16 16) u30 30) u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4737 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1498 u125 125),(R Z5462 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6908,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3542,Z7667,Z3542,Z3542⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4862 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1787,(R Z5701 u102 102),Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R Z7117 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3778,(R Z7848 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4116,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1100 u30 30),Z5050,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2056 u56 56),Z6350,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3012 57),Z7364,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4506 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z5225,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2271 124),Z6758,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3357,(R Z7475 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z599,(R (R Z4761 u78 78) u112 112),Z599,Z599⟩,⟨(R u32 Z1562 32),(R Z5508 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2607 u122 122),(R (R Z6945 u16 16) u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3615,(R Z7704 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z887,(R Z4897 u78 78),Z887,Z887⟩,⟨(R u4 Z1825 4),(R Z5768 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2786 117),(R Z7169 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4182,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,(R Z5100 u91 91),Z1122,Z1122⟩,⟨Z2138,(R Z6446 u64 64),Z2138,Z2138⟩,⟨(R u124 Z3095 124),(R Z7402 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4564 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5266,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2359,(R Z6789 u16 16),Z2359,Z2359⟩,⟨Z3418,(R (R Z7530 u30 30) u64 64),Z3418,Z3418⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4799 u78 78) u91 91),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5546,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2662,Z7004,Z2662,Z2662⟩,⟨Z3679,(R (R Z7753 u30 30) u64 64),Z3679,Z3679⟩⟩,⟨⟨Z944,Z4935,Z944,Z944⟩,⟨(R u68 Z1862 68),(R Z5846 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2846 117),(R (R Z7199 u16 16) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4010 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4978,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,Z6138,Z1977,Z1977⟩,⟨(R u120 Z2908 120),(R Z7269 u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4344 u91 91) u112 112),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1163,Z5147,Z1163,Z1163⟩,⟨Z2189,Z6610,Z2189,Z2189⟩,⟨Z3204,(R Z7438 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z517,Z4686,Z517,Z517⟩,⟨Z1473,(R Z5429 u91 91),Z1473,Z1473⟩,⟨Z2420,(R Z6862 u64 64),Z2420,Z2420⟩,⟨Z3501,Z7641,Z3501,Z3501⟩⟩,⟨⟨Z737,(R (R Z4840 u78 78) u102 102),Z737,Z737⟩,⟨Z1712,(R Z5667 u102 102),Z1712,Z1712⟩,⟨(R u53 Z2726 53),(R (R Z7072 u16 16) u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3730,Z7806,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4080,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),Z5016,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2024 u111 111),(R Z6302 u16 16),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2937 121),(R (R Z7304 u16 16) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z330,Z4398,Z330,Z330⟩,⟨(R Z1205 u56 56),Z5182,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2239,(R (R Z6705 u64 64) u111 111),Z2239,Z2239⟩,⟨(R u124 Z3291 124),(R Z7456 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4742 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1535,(R Z5472 u91 91),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6928,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3551,(R Z7677 u64 64),Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4869 u78 78) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1794,(R Z5718 u112 112),Z1794,Z1794⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7133 u30 30),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4122,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,(R Z5061 u102 102),Z1105,Z1105⟩,⟨Z2083,Z6370,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7369 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4518,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1317 90),Z5230,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u124 Z2284 124),Z6770,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3375,(R (R Z7480 u16 16) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u109 Z638 109),(R Z4767 u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1566,(R (R Z5525 u102 102) u112 112),Z1566,Z1566⟩,⟨Z2613,Z6975,Z2613,Z2613⟩,⟨Z3620,(R Z7729 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u90 Z895 90),(R Z4909 u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1833 4),Z5778,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),Z7184,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4196 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,(R Z5108 u112 112),Z1126,Z1126⟩,⟨Z2151,Z6486,Z2151,Z2151⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7412 u16 16),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4586,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,Z5276,Z1349,Z1349⟩,⟨Z2363,Z6825,Z2363,Z2363⟩,⟨Z3427,Z7567,Z3427,Z3427⟩⟩,⟨⟨Z717,(R (R Z4804 u78 78) u91 91),Z717,Z717⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5566 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2669,(R Z7026 u64 64),Z2669,Z2669⟩,⟨Z3684,(R (R Z7765 u30 30) u64 64),Z3684,Z3684⟩⟩,⟨⟨Z966,(R Z4955 u91 91),Z966,Z966⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨(R u120 Z2891 120),Z7220,(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3980 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z4961 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5986,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 Z2896 120),(R Z7250 u30 30),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4228 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,(R Z5129 u102 102),Z1135,Z1135⟩,⟨Z2163,(R Z6530 u64 64),Z2163,Z2163⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7421 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4614,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1367,(R Z5296 u112 112),Z1367,Z1367⟩,⟨Z2368,(R Z6844 u30 30),Z2368,Z2368⟩,⟨Z3446,(R Z7587 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z722,(R (R Z4812 u78 78) u91 91),Z722,Z722⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5576,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u124 Z2700 124),(R Z7038 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3707,Z7771,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4026 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z5000 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1995,(R Z6194 u30 30),Z1995,Z1995⟩,⟨(R u57 Z2916 57),(R (R Z7291 u64 64) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z303,(R Z4366 u91 91),Z303,Z303⟩,⟨Z1172,(R Z5158 u112 112),Z1172,Z1172⟩,⟨Z2210,Z6630,Z2210,Z2210⟩,⟨(R Z3232 u64 64),(R (R Z7444 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4706,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1481,(R (R Z5448 u91 91) u102 102),Z1481,Z1481⟩,⟨Z2459,(R Z6878 u111 111),Z2459,Z2459⟩,⟨Z3528,(R (R Z7649 u30 30) u111 111),Z3528,Z3528⟩⟩,⟨⟨Z748,(R (R Z4848 u78 78) u102 102),Z748,Z748⟩,⟨(R Z1760 u102 102),(R Z5678 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2736 53),(R (R Z7079 u16 16) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3757,(R (R Z7831 u64 64) u111 111),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4094 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5028,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2029 u111 111),(R Z6322 u16 16),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u125 125),Z7339,(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨(R u4 Z340 4),Z4416,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1224 120),(R Z5213 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2253,Z6727,Z2253,Z2253⟩,⟨Z3337,(R Z7463 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z583 68),(R Z4751 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1555 32),(R (R Z5488 u91 91) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2580,(R Z6937 u16 16),Z2580,Z2580⟩,⟨Z3591,(R Z7688 u30 30),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4884 u78 78) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R Z5733 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2761 53),(R Z7142 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4142 u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,(R (R Z5090 u91 91) u102 102),Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6402,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3039 121),(R Z7392 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,Z4534,Z387,Z387⟩,⟨(R u90 Z1326 90),(R Z5249 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u109 Z2339 109),(R Z6781 u16 16),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3386,(R (R Z7486 u16 16) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u109 Z645 109),(R Z4774 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1571,Z5532,Z1571,Z1571⟩,⟨Z2645,Z6986,Z2645,Z2645⟩,⟨Z3645,(R Z7739 u30 30),Z3645,Z3645⟩⟩,⟨⟨Z913,Z4915,Z913,Z913⟩,⟨(R u68 Z1848 68),(R Z5800 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7191 u16 16),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3992 u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4968,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1939,(R Z6042 u16 16),Z1939,Z1939⟩,⟨(R u120 Z2901 120),Z7257,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z243,Z4250,Z243,Z243⟩,⟨Z1155,(R Z5137 u102 102),Z1155,Z1155⟩,⟨Z2175,(R Z6562 u30 30),Z2175,Z2175⟩,⟨(R Z3179 u64 64),(R Z7425 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4652 u112 112),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5312,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2407,Z6851,Z2407,Z2407⟩,⟨Z3462,Z7597,Z3462,Z3462⟩⟩,⟨⟨(R Z728 u16 16),(R Z4817 u78 78),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u65 Z1689 65),(R (R Z5656 u102 102) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7057,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,⟨Z3716,(R Z7788 u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4044 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R Z5005 u112 112),Z1018,Z1018⟩,⟨Z2002,Z6214,Z2002,Z2002⟩,⟨(R u57 Z2921 57),(R Z7296 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z316,Z4378,Z316,Z316⟩,⟨Z1178,Z5164,Z1178,Z1178⟩,⟨Z2224,(R Z6662 u111 111),Z2224,Z2224⟩,⟨Z3237,(R (R Z7449 u16 16) u30 30),Z3237,Z3237⟩⟩,⟨⟨(R Z545 u91 91),(R Z4733 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1495 u125 125),(R Z5455 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6897,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3538,(R Z7657 u111 111),Z3538,Z3538⟩⟩,⟨⟨(R Z756 u111 111),(R Z4857 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1764 u102 102),(R (R Z5691 u102 102) u112 112),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u117 Z2741 117),Z7103,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3762,(R (R Z7841 u64 64) u111 111),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4102,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1082,(R Z5041 u112 112),Z1082,Z1082⟩,⟨Z2052,(R (R Z6338 u16 16) u111 111),Z2052,Z2052⟩,⟨Z2999,(R Z7358 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4488 u102 102) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5221 u91 91),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2267 u60 60),(R Z6745 u111 111),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3352,(R Z7470 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z590 68),(R Z4757 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1559 32),(R Z5494 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2598,(R Z6942 u16 16),Z2598,Z2598⟩,⟨Z3596,Z7699,Z3596,Z3596⟩⟩,⟨⟨Z864,(R Z4892 u78 78),Z864,Z864⟩,⟨Z1817,Z5745,Z1817,Z1817⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7159,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4168,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,(R (R Z5095 u91 91) u112 112),Z1119,Z1119⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6426,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u124 Z3086 124),(R Z7399 u16 16),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4552,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5259,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6785 u16 16),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3413,(R Z7511 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z661,(R Z4779 u78 78),Z661,Z661⟩,⟨Z1594,Z5537,Z1594,Z1594⟩,⟨Z2658,(R Z6996 u30 30),Z2658,Z2658⟩,⟨Z3672,(R (R Z7747 u30 30) u64 64),Z3672,Z3672⟩⟩,⟨⟨Z940,Z4923,Z940,Z940⟩,⟨(R u68 Z1857 68),(R Z5841 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),(R Z7195 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4004 u78 78) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4973,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,Z6114,Z1948,Z1948⟩,⟨(R u120 Z2905 120),(R Z7264 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z254,(R Z4330 u91 91),Z254,Z254⟩,⟨Z1160,Z5142,Z1160,Z1160⟩,⟨(R Z2185 u122 122),(R Z6598 u64 64),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3183 u30 30),(R (R Z7433 u16 16) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z512,(R Z4670 u112 112),Z512,Z512⟩,⟨(R Z1470 u30 30),(R (R Z5424 u91 91) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2411,Z6856,Z2411,Z2411⟩,⟨Z3493,(R Z7604 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z733,(R Z4824 u78 78),Z733,Z733⟩,⟨(R u65 Z1700 65),(R Z5663 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2723 53),(R Z7069 u16 16),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3726,(R (R Z7795 u64 64) u111 111),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4052,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z5011,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2009,Z6286,Z2009,Z2009⟩,⟨(R u57 Z2928 57),(R Z7300 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z327,Z4388,Z327,Z327⟩,⟨Z1182,(R Z5177 u112 112),Z1182,Z1182⟩,⟨(R Z2236 u111 111),Z6682,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7453 u16 16),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4739 u78 78) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u125 125),(R Z5463 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3545,(R Z7670 u111 111),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4863 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1789,(R Z5707 u102 102),Z1789,Z1789⟩,⟨(R u117 Z2747 117),Z7124,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4118,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1101 u30 30),Z5056,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2062 120),Z6358,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3013 57),Z7365,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4510 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z5226,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2276 124),Z6760,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3359,(R (R Z7476 u16 16) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z602,(R Z4762 u78 78),Z602,Z602⟩,⟨(R u32 Z1563 32),(R Z5521 u102 102),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2608 u122 122),(R Z6961 u30 30),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3616,Z7712,Z3616,Z3616⟩⟩,⟨⟨(R Z888 u26 26),(R Z4903 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1827 4),(R Z5769 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2788 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4186,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1123,(R Z5101 u91 91),Z1123,Z1123⟩,⟨Z2145,Z6450,Z2145,Z2145⟩,⟨(R u124 Z3096 124),(R Z7407 u16 16),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4566,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1343,Z5267,Z1343,Z1343⟩,⟨Z2360,(R (R Z6790 u16 16) u111 111),Z2360,Z2360⟩,⟨Z3422,(R Z7538 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4801 u78 78) u91 91) u102 102),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5550,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2663,(R Z7006 u111 111),Z2663,Z2663⟩,⟨Z3680,(R (R Z7758 u30 30) u64 64),Z3680,Z3680⟩⟩,⟨⟨Z950,Z4936,Z950,Z950⟩,⟨(R u68 Z1863 68),(R Z5852 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),(R Z7200 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4014 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4991 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1982,Z6150,Z1982,Z1982⟩,⟨(R u120 Z2909 120),(R Z7277 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4346 u91 91),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1164,Z5148,Z1164,Z1164⟩,⟨Z2194,Z6614,Z2194,Z2194⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7439 u16 16),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z518,Z4690,Z518,Z518⟩,⟨Z1474,(R Z5430 u91 91),Z1474,Z1474⟩,⟨Z2421,Z6865,Z2421,Z2421⟩,⟨Z3503,(R Z7642 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z739,(R (R (R Z4842 u78 78) u102 102) u112 112),Z739,Z739⟩,⟨Z1729,(R Z5670 u102 102),Z1729,Z1729⟩,⟨(R u53 Z2728 53),(R Z7073 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3732,Z7810,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4082,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z5019,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2025 u111 111),(R Z6306 u16 16),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2938 121),(R Z7305 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z332,Z4400,Z332,Z332⟩,⟨(R u120 Z1212 120),Z5186,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2240 u111 111),(R (R Z6706 u64 64) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u120 Z3292 120),(R Z7457 u16 16),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4744 u78 78) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u90 Z1544 90),(R (R Z5474 u91 91) u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,(R Z7681 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z811,(R Z4871 u78 78),Z811,Z811⟩,⟨Z1802,Z5719,Z1802,Z1802⟩,⟨Z2753,(R (R Z7136 u30 30) u64 64),Z2753,Z2753⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4123,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1107,(R Z5066 u112 112),Z1107,Z1107⟩,⟨(R u57 Z2086 57),Z6382,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7373,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4520,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1319 90),Z5233,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2290 u112 112),Z6775,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3376,(R (R Z7482 u16 16) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z639,(R (R Z4769 u78 78) u91 91),Z639,Z639⟩,⟨Z1567,(R Z5526 u102 102),Z1567,Z1567⟩,⟨Z2623,Z6976,Z2623,Z2623⟩,⟨Z3633,(R (R Z7731 u64 64) u111 111),Z3633,Z3633⟩⟩,⟨⟨Z897,Z4910,Z897,Z897⟩,⟨(R u4 Z1834 4),Z5782,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2819 53),(R Z7187 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4198,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1127,Z5109,Z1127,Z1127⟩,⟨Z2154,(R Z6490 u64 64),Z2154,Z2154⟩,⟨(R u124 (R Z3100 u122 122) 124),(R (R Z7413 u16 16) u30 30),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4588,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,Z5283,Z1355,Z1355⟩,⟨Z2364,(R Z6828 u64 64),Z2364,Z2364⟩,⟨Z3428,(R Z7568 u30 30),Z3428,Z3428⟩⟩,⟨⟨Z718,(R (R (R Z4806 u78 78) u91 91) u112 112),Z718,Z718⟩,⟨(R u32 Z1611 32),(R Z5567 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7028 u111 111),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3686,(R (R Z7766 u30 30) u111 111),Z3686,Z3686⟩⟩,⟨⟨(R Z967 u91 91),(R Z4956 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5970 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2892 120),(R Z7226 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3982 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z4964 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5998,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 Z2897 120),(R Z7252 u30 30),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z225,Z4230,Z225,Z225⟩,⟨Z1137,(R (R Z5131 u102 102) u112 112),Z1137,Z1137⟩,⟨Z2166,(R Z6534 u30 30),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7422 u16 16) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z462,Z4618,Z462,Z462⟩,⟨Z1394,(R Z5297 u112 112),Z1394,Z1394⟩,⟨(R u109 Z2380 109),(R (R Z6845 u30 30) u111 111),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3455,(R Z7588 u30 30),Z3455,Z3455⟩⟩,⟨⟨Z723,(R (R Z4814 u78 78) u102 102),Z723,Z723⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5579,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u124 Z2701 124),(R Z7043 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3710,(R Z7773 u111 111),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4030 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5001 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1998,Z6198,Z1998,Z1998⟩,⟨(R u57 Z2917 57),(R Z7293 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z304,(R Z4368 u91 91),Z304,Z304⟩,⟨Z1173,Z5159,Z1173,Z1173⟩,⟨Z2212,Z6634,Z2212,Z2212⟩,⟨(R Z3233 u64 64),(R (R Z7445 u16 16) u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z541,Z4708,Z541,Z541⟩,⟨Z1485,(R (R Z5452 u91 91) u102 102),Z1485,Z1485⟩,⟨Z2465,(R Z6880 u64 64),Z2465,Z2465⟩,⟨Z3531,(R (R Z7651 u30 30) u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z753 u111 111),(R Z4850 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1761 u102 102),(R Z5679 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2737 117),(R (R Z7081 u16 16) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3758,(R Z7834 u111 111),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4095 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z5036 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z6326 u16 16),Z2030,Z2030⟩,⟨(R u57 Z2951 57),(R Z7342 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4418,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R (R Z5215 u91 91) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2255,(R Z6733 u16 16),Z2255,Z2255⟩,⟨Z3339,(R Z7464 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4753 u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1556 32),(R (R Z5489 u91 91) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2581,(R Z6939 u16 16),Z2581,Z2581⟩,⟨Z3593,(R Z7692 u30 30),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4887 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5736 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2762 53),(R Z7144 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4150,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1115,(R Z5091 u91 91),Z1115,Z1115⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6410 u30 30),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u124 Z3083 124),Z7393,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4536,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1328 90),(R (R Z5251 u102 102) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6782 u16 16),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3388,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3388,Z3388⟩⟩,⟨⟨(R Z646 u78 78),(R Z4775 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1572,Z5533,Z1572,Z1572⟩,⟨Z2646,(R Z6989 u111 111),Z2646,Z2646⟩,⟨Z3647,(R (R Z7740 u30 30) u64 64),Z3647,Z3647⟩⟩,⟨⟨Z917,Z4919,Z917,Z917⟩,⟨(R u68 Z1851 68),(R Z5801 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7192 u16 16) u30 30),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3994 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4969,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,Z6066,Z1942,Z1942⟩,⟨(R u120 Z2902 120),Z7259,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z248,Z4252,Z248,Z248⟩,⟨Z1156,Z5138,Z1156,Z1156⟩,⟨Z2177,(R (R Z6566 u30 30) u64 64),Z2177,Z2177⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7428 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4656 u112 112),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u124 (R u90 Z1436 90) 124),(R (R Z5419 u91 91) u102 102),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨Z2408,Z6852,Z2408,Z2408⟩,⟨Z3465,Z7599,Z3465,Z3465⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4819 u78 78) u112 112),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u65 Z1692 65),(R Z5658 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z7064,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,⟨Z3719,(R Z7790 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5006,Z1023,Z1023⟩,⟨Z2003,(R Z6222 u111 111),Z2003,Z2003⟩,⟨(R u57 Z2922 57),(R (R Z7297 u16 16) u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z321,Z4380,Z321,Z321⟩,⟨Z1179,(R Z5172 u112 112),Z1179,Z1179⟩,⟨Z2225,Z6666,Z2225,Z2225⟩,⟨Z3244,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3244,Z3244⟩⟩,⟨⟨Z546,(R Z4734 u78 78),Z546,Z546⟩,⟨(R Z1496 u125 125),(R (R Z5457 u91 91) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6902 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3539,(R Z7659 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R Z757 u111 111),(R Z4858 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1765,(R (R Z5692 u102 102) u112 112),Z1765,Z1765⟩,⟨(R u117 Z2742 117),(R Z7108 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3763,(R Z7843 u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4104,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1088,Z5046,Z1088,Z1088⟩,⟨(R Z2053 u56 56),(R Z6342 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3010 57),(R (R Z7361 u30 30) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4490 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5223 u102 102),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2268 u60 60),(R Z6749 u16 16),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3353,(R (R Z7471 u16 16) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z592 68),(R Z4758 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1560 32),(R Z5497 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2602,(R (R Z6943 u16 16) u111 111),Z2602,Z2602⟩,⟨Z3613,Z7700,Z3613,Z3613⟩⟩,⟨⟨Z877,(R Z4893 u78 78),Z877,Z877⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7163,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4170,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1120,(R Z5096 u91 91),Z1120,Z1120⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6430,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u124 Z3087 124),(R Z7400 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4554,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5261 u112 112),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z6787 u16 16),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3415,(R (R Z7528 u30 30) u111 111),Z3415,Z3415⟩⟩,⟨⟨Z670,(R Z4782 u78 78),Z670,Z670⟩,⟨Z1595,Z5541,Z1595,Z1595⟩,⟨Z2660,(R (R Z7000 u30 30) u64 64),Z2660,Z2660⟩,⟨Z3675,(R Z7749 u30 30),Z3675,Z3675⟩⟩,⟨⟨Z941,Z4926,Z941,Z941⟩,⟨(R u68 Z1859 68),(R Z5842 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),(R Z7197 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4006 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z4974,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1949,Z6118,Z1949,Z1949⟩,⟨(R u120 Z2906 120),Z7266,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4334 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1161,Z5143,Z1161,Z1161⟩,⟨(R Z2186 u122 122),Z6602,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7434 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z514,(R Z4672 u112 112),Z514,Z514⟩,⟨(R Z1471 u30 30),(R Z5425 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2418,Z6858,Z2418,Z2418⟩,⟨Z3495,(R Z7626 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z734,(R Z4825 u78 78),Z734,Z734⟩,⟨(R u65 Z1703 65),(R (R Z5665 u102 102) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2724 53),(R Z7070 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3727,(R Z7796 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4054,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5014 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2010,(R Z6294 u16 16),Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R Z7302 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z328,(R Z4394 u112 112),Z328,Z328⟩,⟨(R u32 Z1184 32),Z5178,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2237 u111 111),(R Z6686 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7454 u16 16),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4740 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1531 90),(R (R Z5466 u91 91) u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6917 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3547,(R Z7672 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4866 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1790,(R Z5710 u112 112),Z1790,Z1790⟩,⟨(R u117 Z2748 117),(R Z7128 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4120,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,(R Z5058 u91 91),Z1103,Z1103⟩,⟨(R u120 Z2066 120),(R Z6362 u30 30),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3014 57),Z7366,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4512 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1315 90),(R Z5228 u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u124 Z2278 124),(R Z6764 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3372,(R (R Z7478 u16 16) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z621 u45 45),(R Z4763 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1564,(R Z5522 u102 102),Z1564,Z1564⟩,⟨(R Z2610 u122 122),(R Z6970 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3617,(R Z7715 u111 111),Z3617,Z3617⟩⟩,⟨⟨(R Z890 u26 26),(R Z4906 u91 91),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1828 4),(R Z5772 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,(R Z7173 u16 16),Z2806,Z2806⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4188,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1124,(R Z5103 u102 102),Z1124,Z1124⟩,⟨Z2147,Z6458,Z2147,Z2147⟩,⟨(R u124 Z3097 124),(R (R Z7408 u16 16) u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4570,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R Z5270 u112 112),Z1346,Z1346⟩,⟨Z2361,(R (R Z6792 u16 16) u64 64),Z2361,Z2361⟩,⟨Z3424,(R Z7560 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z705,(R (R Z4802 u78 78) u91 91),Z705,Z705⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5552 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2665,(R Z7008 u64 64),Z2665,Z2665⟩,⟨Z3682,(R (R Z7760 u30 30) u111 111),Z3682,Z3682⟩⟩,⟨⟨Z956,(R Z4952 u91 91),Z956,Z956⟩,⟨(R u68 Z1864 68),Z5856,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2848 117),(R (R Z7201 u16 16) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4016 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4992 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,Z6162,Z1984,Z1984⟩,⟨(R u120 Z2910 120),Z7279,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z281,(R Z4350 u91 91),Z281,Z281⟩,⟨Z1165,(R Z5150 u112 112),Z1165,Z1165⟩,⟨Z2196,(R Z6618 u111 111),Z2196,Z2196⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7440 u16 16),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z520,Z4691,Z520,Z520⟩,⟨Z1475,(R (R Z5444 u91 91) u102 102),Z1475,Z1475⟩,⟨(R Z2423 u45 45),Z6870,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3505,(R Z7643 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z742,(R (R Z4843 u78 78) u102 102),Z742,Z742⟩,⟨Z1734,(R Z5671 u102 102),Z1734,Z1734⟩,⟨(R u53 Z2729 53),(R Z7074 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3753,(R (R Z7816 u64 64) u111 111),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4086,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z5020,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,(R (R Z6310 u16 16) u30 30),Z2026,Z2026⟩,⟨(R u121 Z2942 121),(R (R Z7306 u16 16) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z333,Z4402,Z333,Z333⟩,⟨(R u120 Z1215 120),Z5192,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2241 u111 111),(R Z6710 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7458 u16 16) u111 111),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4746 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5475 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6933 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,(R Z7684 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z814 1),(R Z4874 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,Z5720,Z1803,Z1803⟩,⟨(R u53 Z2758 53),Z7139,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4130 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1108,Z5067,Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z6386,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7379,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4526 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1320 90),Z5234,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u109 Z2326 109),(R Z6776 u111 111),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,(R (R Z7483 u16 16) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u109 Z640 109),(R Z4770 u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1568,(R Z5527 u102 102),Z1568,Z1568⟩,⟨Z2634,(R Z6979 u111 111),Z2634,Z2634⟩,⟨Z3641,(R Z7734 u30 30),Z3641,Z3641⟩⟩,⟨⟨(R u90 Z899 90),Z4911,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1836 4),Z5788,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2820 53),(R Z7188 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4206 u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1128,Z5110,Z1128,Z1128⟩,⟨Z2156,(R Z6494 u30 30),Z2156,Z2156⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7414 u16 16),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z436,(R Z4594 u112 112),Z436,Z436⟩,⟨Z1358,Z5284,Z1358,Z1358⟩,⟨Z2365,Z6835,Z2365,Z2365⟩,⟨Z3430,Z7576,Z3430,Z3430⟩⟩,⟨⟨Z719,(R (R Z4807 u78 78) u91 91),Z719,Z719⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5570 u112 112),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u120 Z2693 120),(R Z7030 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3689,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3689,Z3689⟩⟩,⟨⟨(R Z968 u91 91),(R Z4957 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1909 117),Z5978,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2893 120),(R Z7237 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩,(R Z3974 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3984 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z4965 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,Z6022,Z1935,Z1935⟩,⟨(R u120 Z2899 120),(R (R Z7254 u30 30) u111 111),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z228,Z4234,Z228,Z228⟩,⟨Z1146,(R Z5132 u102 102),Z1146,Z1146⟩,⟨Z2169,(R Z6538 u30 30),Z2169,Z2169⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7423 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4620,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u32 Z1400 32),Z5302,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R Z6847 u30 30) u64 64),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3456,(R Z7592 u30 30),Z3456,Z3456⟩⟩,⟨⟨Z724,(R Z4815 u78 78),Z724,Z724⟩,⟨Z1659,Z5580,Z1659,Z1659⟩,⟨(R u124 (R u120 Z2703 120) 124),Z7049,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,⟨Z3712,(R Z7775 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z5002,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2000,Z6202,Z2000,Z2000⟩,⟨(R u57 Z2918 57),(R Z7294 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z310,(R Z4374 u102 102),Z310,Z310⟩,⟨Z1176,Z5160,Z1176,Z1176⟩,⟨Z2217,(R Z6642 u111 111),Z2217,Z2217⟩,⟨(R Z3234 u64 64),(R (R Z7447 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4730,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1487,(R (R Z5453 u91 91) u102 102),Z1487,Z1487⟩,⟨(R Z2475 u64 64),(R Z6886 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,Z7654,Z3534,Z3534⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4852 u78 78) u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1762,(R (R Z5687 u102 102) u112 112),Z1762,Z1762⟩,⟨(R u117 Z2738 117),(R Z7085 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3759,Z7835,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4098,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1070,(R Z5037 u112 112),Z1070,Z1070⟩,⟨Z2031,(R Z6330 u16 16),Z2031,Z2031⟩,⟨(R u57 Z2952 57),Z7349,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4420,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R Z5216 u91 91),Z1235,Z1235⟩,⟨Z2264,Z6737,Z2264,Z2264⟩,⟨Z3341,(R (R Z7467 u16 16) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z587 68),(R Z4754 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1557 32),(R (R Z5492 u91 91) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2582,(R Z6940 u16 16),Z2582,Z2582⟩,⟨Z3594,(R Z7693 u30 30),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4888 u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R Z5737 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z7148,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4154,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,(R Z5092 u91 91),Z1116,Z1116⟩,⟨(R u121 Z2123 121),Z6414,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3084 124),(R Z7394 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4546,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1331 90),(R Z5256 u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z6783 u16 16) u30 30),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3390,(R (R Z7488 u16 16) u64 64),Z3390,Z3390⟩⟩,⟨⟨Z657,(R (R Z4777 u78 78) u112 112),Z657,Z657⟩,⟨Z1573,(R Z5535 u112 112),Z1573,Z1573⟩,⟨Z2647,(R Z6992 u30 30),Z2647,Z2647⟩,⟨Z3651,(R (R Z7745 u30 30) u111 111),Z3651,Z3651⟩⟩,⟨⟨Z935,Z4920,Z935,Z935⟩,⟨(R u68 Z1853 68),Z5816,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7193 u16 16),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3996 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4970,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1945,Z6070,Z1945,Z1945⟩,⟨(R u120 Z2903 120),Z7260,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z249,(R Z4314 u91 91),Z249,Z249⟩,⟨Z1157,Z5139,Z1157,Z1157⟩,⟨Z2180,Z6570,Z2180,Z2180⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7430 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4666 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1447,(R Z5420 u91 91),Z1447,Z1447⟩,⟨Z2409,(R Z6853 u111 111),Z2409,Z2409⟩,⟨Z3489,Z7600,Z3489,Z3489⟩⟩,⟨⟨(R Z730 u16 16),(R Z4820 u78 78),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R u65 Z1694 65),(R Z5661 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),(R Z7065 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3722,(R Z7791 u111 111),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4048 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z5007,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2004,(R Z6234 u16 16),Z2004,Z2004⟩,⟨(R u57 Z2926 57),(R Z7298 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z322,Z4382,Z322,Z322⟩,⟨Z1180,(R Z5173 u112 112),Z1180,Z1180⟩,⟨Z2230,(R Z6670 u64 64),Z2230,Z2230⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7451 u16 16) u30 30),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4736 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1497 u125 125),(R Z5458 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6907 u30 30),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3540,(R Z7666 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4861 u78 78) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1782,(R Z5700 u102 102),Z1782,Z1782⟩,⟨(R u117 Z2744 117),Z7114,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3775,(R (R Z7847 u64 64) u111 111),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4114,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),Z5049,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2055 u56 56),(R (R Z6346 u16 16) u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3011 57),Z7362,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4494 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5224,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2270,Z6756,Z2270,Z2270⟩,⟨Z3355,(R Z7474 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z595,(R Z4759 u78 78),Z595,Z595⟩,⟨(R u32 Z1561 32),(R Z5498 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2605,(R Z6944 u16 16),Z2605,Z2605⟩,⟨Z3614,(R Z7702 u111 111),Z3614,Z3614⟩⟩,⟨⟨(R Z885 u26 26),(R Z4896 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1822 4),(R Z5754 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),(R Z7167 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4172,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1121,(R Z5097 u91 91),Z1121,Z1121⟩,⟨Z2136,Z6442,Z2136,Z2136⟩,⟨(R u124 Z3088 124),(R (R Z7401 u16 16) u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4562 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5263,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2348,(R Z6788 u16 16),Z2348,Z2348⟩,⟨Z3417,(R Z7529 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4783 u78 78),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1599,(R Z5544 u112 112),Z1599,Z1599⟩,⟨Z2661,Z7003,Z2661,Z2661⟩,⟨Z3677,(R (R Z7751 u30 30) u111 111),Z3677,Z3677⟩⟩,⟨⟨Z942,(R Z4930 u112 112),Z942,Z942⟩,⟨(R u68 Z1860 68),(R Z5845 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),(R Z7198 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4008 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4977,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1950,(R Z6130 u30 30),Z1950,Z1950⟩,⟨(R u120 Z2907 120),Z7268,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4342 u91 91) u112 112),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1162,Z5146,Z1162,Z1162⟩,⟨(R Z2187 u122 122),Z6606,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3200,(R Z7435 u16 16),Z3200,Z3200⟩⟩,⟨⟨Z515,Z4674,Z515,Z515⟩,⟨(R Z1472 u30 30),(R Z5426 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2419,Z6859,Z2419,Z2419⟩,⟨Z3498,(R (R Z7631 u64 64) u111 111),Z3498,Z3498⟩⟩,⟨⟨Z736,(R (R Z4839 u78 78) u102 102),Z736,Z736⟩,⟨Z1706,(R Z5666 u102 102),Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z7071 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3729,Z7803,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4062 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z5015,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2013,(R Z6298 u16 16),Z2013,Z2013⟩,⟨(R u121 Z2936 121),(R Z7303 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z329,(R Z4396 u112 112),Z329,Z329⟩,⟨(R u32 Z1196 32),Z5181,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2238 u111 111),Z6694,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7455 u16 16),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4741 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1533 90),(R Z5467 u91 91),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6923,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,(R Z7675 u111 111),Z3550,Z3550⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4867 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1792,Z5716,Z1792,Z1792⟩,⟨(R u117 Z2751 117),(R Z7132 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4121,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1104,Z5059,Z1104,Z1104⟩,⟨(R (R Z2078 u102 102) u112 112),Z6366,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z3015 57),(R Z7367 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4514,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1316 90),Z5229,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u124 Z2282 124),Z6768,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3373,(R Z7479 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z637,(R Z4766 u78 78),Z637,Z637⟩,⟨Z1565,(R Z5523 u102 102),Z1565,Z1565⟩,⟨(R Z2611 u122 122),(R Z6972 u30 30),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3619,(R Z7720 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u90 Z892 90),Z4907,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u4 Z1831 4),(R Z5773 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2817 53),Z7179,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4194 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,Z5104,Z1125,Z1125⟩,⟨Z2149,Z6462,Z2149,Z2149⟩,⟨(R u124 Z3098 124),(R Z7409 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,Z5275,Z1347,Z1347⟩,⟨Z2362,(R Z6819 u30 30),Z2362,Z2362⟩,⟨Z3425,(R Z7563 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z716,(R (R Z4803 u78 78) u91 91),Z716,Z716⟩,⟨(R Z1603 u96 96),Z5554,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2666,(R Z7021 u64 64),Z2666,Z2666⟩,⟨Z3683,(R (R Z7762 u30 30) u64 64),Z3683,Z3683⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4954 u91 91) u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1865,Z5862,Z1865,Z1865⟩,⟨(R u120 Z2890 120),(R Z7212 u111 111),(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4022 u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4993 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,(R Z6174 u16 16),Z1986,Z1986⟩,⟨(R u120 Z2911 120),(R Z7289 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z301,(R Z4352 u91 91),Z301,Z301⟩,⟨Z1166,Z5151,Z1166,Z1166⟩,⟨Z2198,Z6622,Z2198,Z2198⟩,⟨(R (R Z3209 u122 122) u125 125),(R (R Z7441 u16 16) u111 111),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z526,Z4692,Z526,Z526⟩,⟨Z1476,(R (R Z5445 u91 91) u102 102),Z1476,Z1476⟩,⟨Z2455,(R Z6873 u64 64),Z2455,Z2455⟩,⟨Z3506,(R Z7647 u30 30),Z3506,Z3506⟩⟩,⟨⟨Z743,(R (R Z4844 u78 78) u102 102),Z743,Z743⟩,⟨Z1740,(R (R Z5673 u102 102) u112 112),Z1740,Z1740⟩,⟨(R u53 Z2732 53),(R Z7077 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3754,(R Z7822 u64 64),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4088,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5022 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2027 u111 111),(R Z6314 u16 16),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2943 121),Z7316,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,Z4404,Z334,Z334⟩,⟨(R u120 Z1218 120),(R Z5208 u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2242,(R Z6716 u16 16),Z2242,Z2242⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7459 u16 16),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4749 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,(R Z5476 u91 91),Z1553,Z1553⟩,⟨Z2560,(R Z6934 u16 16),Z2560,Z2560⟩,⟨Z3586,(R (R Z7686 u64 64) u111 111),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z840 65),(R Z4875 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5723,Z1805,Z1805⟩,⟨(R u53 Z2759 53),Z7140,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4134,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1110,Z5072,Z1110,Z1110⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6394,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3036 121),Z7384,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4528 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1322 90),(R Z5247 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u109 Z2328 109),(R Z6779 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3384,(R Z7484 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4772 u78 78) u102 102),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1569,(R Z5530 u102 102),Z1569,Z1569⟩,⟨Z2635,(R Z6981 u64 64),Z2635,Z2635⟩,⟨Z3642,(R Z7736 u30 30),Z3642,Z3642⟩⟩,⟨⟨(R u90 Z901 90),Z4912,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1837 4),(R Z5796 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2821 53),(R Z7189 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4210,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,(R Z5127 u102 102),Z1129,Z1129⟩,⟨Z2157,Z6498,Z2157,Z2157⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7419 u16 16),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z440,(R Z4596 u112 112),Z440,Z440⟩,⟨Z1363,(R Z5292 u112 112),Z1363,Z1363⟩,⟨Z2366,(R Z6839 u30 30),Z2366,Z2366⟩,⟨Z3441,(R Z7577 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z720,(R (R Z4808 u78 78) u91 91),Z720,Z720⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5571 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u124 Z2694 124),(R Z7031 u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3691,(R (R Z7768 u30 30) u64 64),Z3691,Z3691⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4959 u91 91) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5981,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u120 Z2894 120),(R Z7247 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩,(R Z3976 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30828 ok30828)
