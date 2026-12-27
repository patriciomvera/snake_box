import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s31277 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293455) (lf 990899681167441956) (lf 90119)) (node (lf 3154485291) (lf 1080976068271767580) (lf 3154485291) (lf 3154485291)) (node (lf 1035941177416278210) (lf 9372063008604333998182) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 57731139018789) (lf 990896381021896716) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 3178821) (lf 1044957173300133968) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 117653516222494) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 137999446966298) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007727) (lf 999903580410855438) (lf 1007727) (lf 1007727))) (node (node (lf 98966248267908) (lf 3506539) (lf 98966248267908) (lf 98966248267908)) (node (lf 6936804533563976614036) (lf 136351119769646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107603027) (lf 1022435874480783408) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488242360368) (lf 7969840197942238478356) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2617548835) (lf 1026932874152804428) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 9150548944137946316878) (lf 69823216705583) (lf 69823216705583)) (node (lf 12765696388194831515674) (lf 6124958620587021942796) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2039929) (lf 6493992592248802672672) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 3326241) (lf 999902483180912688) (lf 1597587)) (node (lf 26941055131685) (lf 136347495596060) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399367) (lf 1022421578413490188) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 7674512145478718750734) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3457359) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 15301640222) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609573945487) (lf 1022407286104293408) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958059) (lf 882786895388688404) (lf 1958059) (lf 1958059))) (node (node (lf 1777817) (lf 3375481) (lf 1777817) (lf 1777817)) (node (lf 1107989974287270054) (lf 1144013269855010868) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12544308436063486509076) (lf 891816086956720188) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974947) (lf 122060555845652) (lf 974947) (lf 974947))) (node (node (lf 99517413499043) (lf 1080987064797626464) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564861) (lf 14630469716) (lf 1564861) (lf 1564861)) (node (lf 123710025195735) (lf 990873291277369356) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712016057) (lf 7969822190140798730272) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 204805) (lf 3440943) (lf 990896384243122236) (lf 204805)) (node (lf 130304007577765) (lf 1117024657037197340) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107521091) (lf 846754801915494414) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243881) (lf 6936696425724523053070) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5435957261) (lf 3211609) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 1008900880974118956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62128917192783) (lf 1044959918857977888) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 7969714097152671875092) (lf 16175177901) (lf 16175177901))) (node (node (lf 33537319477275) (lf 1089543) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 8265060181606887161914) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 124809335259198) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056403) (lf 846766893925957658) (lf 2056403) (lf 2056403))) (node (node (lf 10847144907794593103878) (lf 16643981319) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4765294659) (lf 1144050653250650196) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 6493974566855176880140) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783967) (lf 8560145022098342395936) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1138699) (lf 3227961) (lf 8560262132181328658494) (lf 1138699)) (node (lf 34637904994343) (lf 1144013269854748702) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531386436) (lf 1022413882368851988) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835915977) (lf 990883187016384526) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422773267) (lf 3375461) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 8265069182209072152622) (lf 1482805) (lf 1482805)) (node (lf 132505178595473) (lf 846767996055027750) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 6789194534027151147028) (lf 17114734831) (lf 17114734831))) (node (node (lf 1288063580436160526) (lf 918828890909671468) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1126004373065261226) (lf 136351925076026) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 103972048137830297449857048) (lf 1022435876628267088) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023543) (lf 1044938474622779418) (lf 2023543) (lf 2023543))) (node (node (lf 7046766629) (lf 1144008871808172060) (lf 7046766629) (lf 7046766629)) (node (lf 125907840311491) (lf 125359358771296) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305041) (lf 6936768482219049484300) (lf 15101305041) (lf 15101305041)) (node (lf 3416479) (lf 6936723459416915230756) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 990888686185218086) (lf 155659)) (node (lf 3959775243) (lf 113255335444508) (lf 3959775243) (lf 3959775243)) (node (lf 1646665) (lf 139654620758136) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 990910674673270796) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552835723) (lf 3293509) (lf 127558248792168) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 688158) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 103360737280026) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 990900779202691086) (lf 811051) (lf 811051))) (node (node (lf 1761427) (lf 3408241) (lf 1761427) (lf 1761427)) (node (lf 9002857884217955877012) (lf 102266661453876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 846777891659677752) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 7674701299961603538964) (lf 16175194289) (lf 16175194289))) (node (node (lf 11208532131) (lf 123151745449989) (lf 11208532131) (lf 11208532131)) (node (lf 1432213954964602910) (lf 9150611994532729618510) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 122610245066955) (lf 990869992742436876) (lf 122610245066955) (lf 122610245066955)) (node (lf 13872496543863466164280) (lf 999889287967440928) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 106501) (lf 3260709) (lf 7969930285327948841008) (lf 106501)) (node (lf 33538124849165) (lf 1144031961552699420) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 1022435872064864268) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777063) (lf 747675606019424270) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95667176464522) (lf 3342673) (lf 95667176464522) (lf 95667176464522)) (node (lf 11879702701) (lf 16107044894) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 846764697520144416) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056363) (lf 120956211380244) (lf 2056363) (lf 2056363))) (node (node (lf 12416458905) (lf 3473785) (lf 12416458905) (lf 12416458905)) (node (lf 1405154423310975000) (lf 123157382692916) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1540279456911474758) (lf 1022435875286089788) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 811059) (lf 747685501624123418) (lf 811059) (lf 811059))) (node (node (lf 125906229502117) (lf 1117018059967332359) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564833) (lf 15033172052) (lf 1564833) (lf 1564833)) (node (lf 140202833862871) (lf 747674506507796492) (lf 140202833862871) (lf 140202833862871)) (node (lf 1040507) (lf 7231970441589584003104) (lf 1040507) (lf 1040507)))) (node (node (node (lf 79791760605869320014184452) (lf 3178801) (lf 990906279847919676) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 1144050653250650140) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698520779) (lf 1022425976594284558) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738633) (lf 7969714093854136991758) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731956877) (lf 3391835) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 123156845821996) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192777) (lf 846766896543399972) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 131948911755271) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064487979) (lf 8855364999165921312826) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002144061571270) (lf 1044959920871243838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 846773490995822618) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11745419427) (lf 95660598870044) (lf 11745419427) (lf 11745419427)) (node (lf 14161584323) (lf 125358687682646) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 7305631306099873546252) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089209) (lf 999906880153747488) (lf 2089209) (lf 2089209)))) (node (node (node (lf 5033271307) (lf 3359035) (lf 7674737355146901635140) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 1008918473160097822) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 855765299705135124) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 7674638246268285353998) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1466515) (lf 3506533) (lf 1466515) (lf 1466515)) (node (lf 31339638464533) (lf 11677630510) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 1022431475763118118) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 990888684977258516) (lf 16040911055) (lf 16040911055))) (node (node (lf 18144022470673) (lf 11677319173) (lf 18144022470673) (lf 18144022470673)) (node (lf 33539064504365) (lf 13690896460) (lf 33539064504365) (lf 33539064504365)) (node (lf 136903762043033) (lf 1044959922079203408) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800679) (lf 122058541875226) (lf 8523800679) (lf 8523800679))) (node (node (lf 11342766245) (lf 1035926877187244060) (lf 11342766245) (lf 11342766245)) (node (lf 1026930679425286276) (lf 9372063005305799114848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101272225) (lf 999895883695128588) (lf 15101272225) (lf 15101272225)) (node (lf 3178761) (lf 990888686051000356) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 999902482509824038) (lf 1138821)) (node (lf 11611234443) (lf 1035941170838618140) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 124803965206540) (lf 7047028807) (lf 7047028807)) (node (lf 128108474179749) (lf 666610811921399822) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 1117010363385823262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758551566) (lf 124807723647002) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958125) (lf 999917874062229518) (lf 1958125) (lf 1958125))) (node (node (lf 3825410069) (lf 3506545) (lf 3825410069) (lf 3825410069)) (node (lf 1564857) (lf 112162266251316) (lf 1564857) (lf 1564857)) (node (lf 14698569875) (lf 1022425979412856888) (lf 14698569875) (lf 14698569875)) (node (lf 16175145169) (lf 8560172037099036901396) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013854883) (lf 1089620) (lf 12013854883) (lf 12013854883)) (node (lf 1564847) (lf 131955220676686) (lf 1564847) (lf 1564847)) (node (lf 1126020867820241098) (lf 6124985642184786214924) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16712130793) (lf 6936768493214165762080) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1155205) (lf 3227943) (lf 999917876343930928) (lf 1155205)) (node (lf 97318390292645) (lf 15033171996) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638143177) (lf 1044959917515800588) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 855761998686928910) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113261375774858) (lf 3473749) (lf 113261375774858) (lf 113261375774858)) (node (lf 11879702673) (lf 17046683678) (lf 11879702673) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 1022424878290599968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194661) (lf 6125039689778361270292) (lf 7584194661) (lf 7584194661))) (node (node (lf 50029859676187) (lf 3416479) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515701) (lf 8855473082258443518004) (lf 1515701) (lf 1515701)) (node (lf 1540295949585891398) (lf 122058407960636) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2056437) (lf 855771894291628058) (lf 2056437) (lf 2056437))) (node (node (lf 8412526040113556504708) (lf 15435874309) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685025441) (lf 1117018059967332436) (lf 12685025441) (lf 12685025441)) (node (lf 140202699612367) (lf 855760899175301132) (lf 140202699612367) (lf 140202699612367)) (node (lf 2056411) (lf 990895282852429856) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646725) (lf 3309873) (lf 122060556173372) (lf 1646725)) (node (lf 6936768500368374268044) (lf 837765192095219742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 138003474399246) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 7305649321597894688782) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10805715085) (lf 3539291) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 136350985551916) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461164236816) (lf 1022425978070679588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210991) (lf 7231862348601457147924) (lf 7584210991) (lf 7584210991))) (node (node (lf 10477894764999764770828) (lf 229383) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 124809335308356) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131061) (lf 855785088431357978) (lf 8121131061) (lf 8121131061))) (node (node (lf 1035923583082487970) (lf 125351036698652) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8338874188302428700867) (lf 139652339056726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 999887087601975308) (lf 123710025179345) (lf 123710025179345)) (node (lf 2040049) (lf 990906277968871456) (lf 2040049) (lf 2040049)))) (node (node (node (lf 9597722763) (lf 3506491) (lf 8560262135479863541828) (lf 9597722763)) (node (lf 97318524510375) (lf 113255335444510) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 1022431474555158548) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 7305739393590442262542) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 119858445107246) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906966728) (lf 1044959919260631078) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040714415) (lf 7010591491709087449108) (lf 16040714415) (lf 16040714415))) (node (node (lf 53328528777241) (lf 1008905279020367879) (lf 53328528777241) (lf 53328528777241)) (node (lf 11658617006051033448476) (lf 125358016593996) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1117012018962432152) (lf 1044959922616074328) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130775) (lf 122059749982234) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879653541) (lf 12482723868) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 9371981942711529554020) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 999900281741705228) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 7674674287159932289060) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3178785) (lf 990893084902883376) (lf 1204363)) (node (lf 12550758563) (lf 123151745450012) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 1022413881831981068) (lf 5973352521) (lf 5973352521)) (node (lf 8707908163813707907236) (lf 6493920524759159963662) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 25840603766799) (lf 3457357) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688749) (lf 1080987063388209182) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 16846127130) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941675) (lf 792714901499101204) (lf 1941675) (lf 1941675))) (node (node (lf 5973155865) (lf 3424627) (lf 5973155865) (lf 5973155865)) (node (lf 1466535) (lf 963869282075836468) (lf 1466535) (lf 1466535)) (node (lf 12544308436063486623812) (lf 1044959920468590648) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8892402629997261095088) (lf 999913476418306068) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 55528894341157) (lf 14362001415) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 1035945568885194836) (lf 17114325179) (lf 17114325179)) (node (lf 15034196186) (lf 7010429357724455305228) (lf 15034196186) (lf 15034196186)) (node (lf 16712114393) (lf 999895885037305888) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 122887) (lf 3440941) (lf 990895284463042616) (lf 122887)) (node (lf 95119232770189) (lf 15301640220) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996995) (lf 1022407284896333838) (lf 5167996995) (lf 5167996995)) (node (lf 66527500755045) (lf 6051252710184853962766) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473615) (lf 3408215) (lf 3288473615) (lf 3288473615)) (node (lf 16174686381) (lf 8855274919476792344620) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 124809335013408) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 7010483405318030360596) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738740763) (lf 3441023) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515673) (lf 136351522422836) (lf 1515673) (lf 1515673)) (node (lf 14564384967) (lf 1022424880303865918) (lf 14564384967) (lf 14564384967)) (node (lf 2023651) (lf 120957016735770) (lf 2023651) (lf 2023651))) (node (node (lf 10846892702916925472774) (lf 16107217008) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1515697) (lf 15435874388) (lf 1515697) (lf 1515697)) (node (lf 1144037465621479630) (lf 120955674509324) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 14093884496544902529086) (lf 7674701306558673305632) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384601) (lf 3424565) (lf 990906279982137406) (lf 1384601)) (node (lf 8707709974640019669132) (lf 837768490630152222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 124804502077460) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 6936723447322287325198) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027071633) (lf 3440993) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 102266258800686) (lf 1466531) (lf 1466531)) (node (lf 123709085573321) (lf 124809469263908) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735119) (lf 8560027921910960783380) (lf 8523735119) (lf 8523735119))) (node (node (lf 34636831121435) (lf 136347495153671) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178124557991190806554) (lf 125356808634426) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426865689) (lf 1022435875957178438) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114405) (lf 936852081955274778) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825541159) (lf 139646432690204) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 126458467762266) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321377) (lf 7010501415318493364236) (lf 15101321377) (lf 15101321377)) (node (lf 3162371) (lf 8560262115688654241824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624270987) (lf 3244351) (lf 990910679236673616) (lf 13624270987)) (node (lf 97318524477583) (lf 1080977167783411742) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 138003474448404) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007725) (lf 999902480899211278) (lf 1007725) (lf 1007725))) (node (node (lf 83418980840616371656237060) (lf 3342697) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 8855473078959908634670) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906933904) (lf 1022424879364341808) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129454063665) (lf 999900282278576148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10625756950164884619280) (lf 12483338298) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685058221) (lf 139651667968076) (lf 12685058221) (lf 12685058221)) (node (lf 1558312547387064394) (lf 127558584352872) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2089207) (lf 14899970074) (lf 2089207) (lf 2089207))) (node (node (lf 15637815465) (lf 981896874993221660) (lf 15637815465) (lf 15637815465)) (node (lf 127007486173379) (lf 139653278580836) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892579) (lf 990895281510252556) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 7674692301558441803812) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 7969930278730879074340) (lf 155655)) (node (lf 3959791659) (lf 1117004865827602460) (lf 3959791659) (lf 3959791659)) (node (lf 1035945575462789314) (lf 139653412798566) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 107598678076773038304280644) (lf 999903580276637708) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000833945388945089052676) (lf 3195205) (lf 122060556402776) (lf 81000833945388945089052676)) (node (lf 105015105904783) (lf 123151745450014) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 124805575901210) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 8560145012202737745934) (lf 909387) (lf 909387))) (node (node (lf 1253523) (lf 3539307) (lf 1253523) (lf 1253523)) (node (lf 9002857885867424759972) (lf 139649654702126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933443) (lf 124809335144496) (lf 5704933443) (lf 5704933443)) (node (lf 13577312604388730732592) (lf 990895282047123476) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2885984291) (lf 13691297868) (lf 2885984291) (lf 2885984291)) (node (lf 69823216705567) (lf 117661569302606) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610379350227) (lf 6493893502061884063756) (lf 122610379350227) (lf 122610379350227)) (node (lf 66528440164409) (lf 6789140497428692369440) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1597603) (lf 3178789) (lf 990896383437815856) (lf 1597603)) (node (lf 33538393350181) (lf 688156) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 1022424876948422668) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 990873291411587086) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044590043142) (lf 3211601) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11216124826914795126824) (lf 1117019159478976542) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 131405666967695) (lf 1022408385615937568) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859787) (lf 891794094777647124) (lf 1859787) (lf 1859787))) (node (node (lf 10805780629) (lf 3408249) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 9150548929844295155764) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 936852083230507068) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 1044956069761974292) (lf 974931) (lf 974931))) (node (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819308721) (lf 1026943867054456916) (lf 12819308721) (lf 12819308721)) (node (lf 123710025195727) (lf 999880490532110348) (lf 123710025195727) (lf 123710025195727)) (node (lf 16711884985) (lf 990893083829141536) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 335889) (lf 3457327) (lf 999903583497863228) (lf 335889)) (node (lf 103915728511117) (lf 16107044892) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107521035) (lf 1022420479036063758) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642341) (lf 7010483402019495477262) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604689) (lf 3227993) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1116987273641623596) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 1022408385884373028) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676941) (lf 990879888884105236) (lf 15906676941) (lf 15906676941))) (node (node (lf 15944730714125) (lf 98959536390151) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 8855355991966666555450) (lf 1531963) (lf 1531963)) (node (lf 14967038151) (lf 138003474792510) (lf 14967038151) (lf 14967038151)) (node (lf 1859795) (lf 972867685371379738) (lf 1859795) (lf 1859795))) (node (node (lf 11745435815) (lf 17046683653) (lf 11745435815) (lf 11745435815)) (node (lf 5570617411) (lf 17046683732) (lf 5570617411) (lf 5570617411)) (node (lf 193520556769360) (lf 6789122472035066576908) (lf 193520556769360) (lf 193520556769360)) (node (lf 17114718431) (lf 7674728328156437577760) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1006739467) (lf 3277113) (lf 122060556189758) (lf 1006739467)) (node (lf 26941189316623) (lf 12482723870) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386380) (lf 1022418280415428628) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803301) (lf 6789194530728616263694) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1220755) (lf 3391845) (lf 1220755) (lf 1220755)) (node (lf 31339638579221) (lf 963865983540953134) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556937) (lf 1022420480646676518) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 6936768486617095995412) (lf 16175194319) (lf 16175194319))) (node (node (lf 1288063580369010702) (lf 11543814188) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1126003273486450858) (lf 139650460008506) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709622509769) (lf 124809335406672) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523817079) (lf 936853181466918938) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825606697) (lf 11677319196) (lf 3825606697) (lf 3825606697)) (node (lf 125907840344261) (lf 126458870415456) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 7010555458514021908492) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 6789194542823244169252) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 8560081975002093977638) (lf 286731)) (node (lf 11745468587) (lf 963883575726948380) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 138001326563388) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132901) (lf 999917873928011788) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552868493) (lf 3342661) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 139646433132574) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523139655) (lf 124807186710554) (lf 44535523139655) (lf 44535523139655)) (node (lf 1007659) (lf 8560181040999756775438) (lf 1007659) (lf 1007659))) (node (node (lf 14362542226) (lf 3441009) (lf 14362542226) (lf 14362542226)) (node (lf 9002857885867424645268) (lf 7600977391653600460852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134467) (lf 1022420481854636088) (lf 14430134467) (lf 14430134467)) (node (lf 16175177961) (lf 990896381558767636) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476967587) (lf 123151745449991) (lf 11476967587) (lf 11476967587)) (node (lf 1564859) (lf 125358150811726) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029675210) (lf 666609712409772044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543863466033208) (lf 6494001599448057430048) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 172037) (lf 3309861) (lf 990906279042613296) (lf 172037)) (node (lf 90673421238059478307651620) (lf 1080983764853276700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 124809334849548) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 792711602964217870) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113259362508938) (lf 3375445) (lf 113259362508938) (lf 113259362508938)) (node (lf 97318524526737) (lf 1144046255204073502) (lf 97318524526737) (lf 97318524526737)) (node (lf 131406606491791) (lf 1022420480244023328) (lf 131406606491791) (lf 131406606491791)) (node (lf 1663147) (lf 122055723008020) (lf 1663147) (lf 1663147))) (node (node (lf 14563942553) (lf 3506553) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 8486529193584326639668) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1540295949653041234) (lf 120958896332860) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 679987) (lf 792721498568917018) (lf 679987) (lf 679987))) (node (node (lf 6641602578041397330052) (lf 15301640197) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685090993) (lf 1144037459110920276) (lf 12685090993) (lf 12685090993)) (node (lf 140202833862863) (lf 792710503452590092) (lf 140202833862863) (lf 140202833862863)) (node (lf 1007707) (lf 7305757417884556427296) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187973) (lf 3211569) (lf 999913479102660668) (lf 1187973)) (node (lf 130304812884133) (lf 17046683676) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1022431474152505358) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738601) (lf 990879888481452046) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715087) (lf 3440987) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 125355869110316) (lf 3959840787) (lf 3959840787)) (node (lf 101553310987325458780586000) (lf 1022420480512458788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211047) (lf 6789140490831622602772) (lf 7584211047) (lf 7584211047))) (node (node (lf 33537319477269) (lf 136347495137287) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064422427) (lf 113262180548666) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 1022425980218163268) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 855780690384781338) (lf 2007157) (lf 2007157))) (node (node (lf 127005338427555) (lf 98959536406556) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624729795) (lf 131955757547606) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 7674566187574735667212) (lf 123710025212121) (lf 123710025212121)) (node (lf 2089201) (lf 7674737335355692335136) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1812062219) (lf 3391803) (lf 7969885260326791331908) (lf 1812062219)) (node (lf 91277957880799342247591950) (lf 1035940071326973982) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 1022421578950361108) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 990888684574605326) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1728659) (lf 3359079) (lf 1728659) (lf 1728659)) (node (lf 33538661720085) (lf 8855401021365870575662) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 1022435873809694758) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 999895884231999508) (lf 16040911023) (lf 16040911023))) (node (node (lf 53328528793629) (lf 11678031918) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064504349) (lf 117661435084876) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117015867454570696) (lf 124809335472216) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523800663) (lf 120959567183898) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879653543) (lf 1080962874132037660) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878448541828) (lf 139653010145376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101206689) (lf 6936804511016068513804) (lf 15101206689) (lf 15101206689)) (node (lf 3211529) (lf 999895885305741348) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 990896382766727206) (lf 1204357)) (node (lf 11745452195) (lf 1080977167783411740) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 1022405085738827788) (lf 5436416069) (lf 5436416069)) (node (lf 134705543946405) (lf 5903624714399380570126) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 918828891447050372) (lf 3342663) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 14362001438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758518798) (lf 124808529051674) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941731) (lf 122060555796494) (lf 1941731) (lf 1941731))) (node (node (lf 5972893717) (lf 3539313) (lf 5972893717) (lf 5972893717)) (node (lf 1515687) (lf 8265069185507607035956) (lf 1515687) (lf 1515687)) (node (lf 981902380672499858) (lf 1022431476971077688) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175145137) (lf 990900779605344276) (lf 16175145137) (lf 16175145137))) (node (node (lf 8338730055520019054755) (lf 688135) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 2089151) (lf 136353267253326) (lf 2089151) (lf 2089151)) (node (lf 1126021967331868874) (lf 6493920523659648335884) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712130777) (lf 7010555469509138186272) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1220741) (lf 3309863) (lf 122060556075056) (lf 1220741)) (node (lf 103915728511147) (lf 1035953265466703900) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262142083443769540) (lf 1022398488803180558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870067985174806694) (lf 972855590743392270) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 6641611587432091074604) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 1022425977802244128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 6493974571253223391252) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622761) (lf 9150620987438333214772) (lf 12416622761) (lf 12416622761)) (node (lf 14564384979) (lf 138003608993852) (lf 14564384979) (lf 14564384979)) (node (lf 2007267) (lf 891800691847462938) (lf 2007267) (lf 2007267))) (node (node (lf 8412526040113757855876) (lf 15436128358) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1548465) (lf 15301640276) (lf 1548465) (lf 1548465)) (node (lf 140202699579599) (lf 891789696731136012) (lf 140202699579599) (lf 140202699579599)) (node (lf 2056379) (lf 999902482107170848) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253521) (lf 3326257) (lf 1044957171957956668) (lf 1253521)) (node (lf 8707709976289488486564) (lf 981880382318559262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 124809469083662) (lf 14698504387) (lf 14698504387)) (node (lf 108807751456828358694338600) (lf 7674584203072756809742) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456909) (lf 3318163) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 139649520484396) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 1022431475628900388) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735143) (lf 7674584206371291693076) (lf 8523735143) (lf 8523735143))) (node (node (lf 10478020867438799962132) (lf 5637390343) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 94905178124558541550665754) (lf 119859250413626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332425) (lf 124809469526084) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852564565) (lf 972878680487821338) (lf 7852564565) (lf 7852564565))) (node (node (lf 1384489) (lf 126450682544156) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 8560009903114404757516) (lf 15101321433) (lf 15101321433)) (node (lf 2040033) (lf 999913477223612448) (lf 2040033) (lf 2040033)))) (node (node (node (lf 11476770955) (lf 3522875) (lf 122060556238916) (lf 11476770955)) (node (lf 105015240155307) (lf 963883575726948382) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724033677) (lf 972858890016981012) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 999900281875922958) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 83417800140907063963435012) (lf 3228009) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 8855446057362144362542) (lf 99517816152213) (lf 99517816152213)) (node (lf 8265082710607389065360) (lf 1022418282294476848) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 7674674278363839266836) (lf 1974385) (lf 1974385))) (node (node (lf 53328528777233) (lf 12080685108) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685107381) (lf 126457528238156) (lf 12685107381) (lf 12685107381)) (node (lf 9150593986187843141784) (lf 15235530972) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2040055) (lf 120960775290906) (lf 2040055) (lf 2040055))) (node (node (lf 12416524453) (lf 1144016568389681180) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 131956697071716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 7010609501709550452748) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 990893084097576996) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3211553) (lf 999900284157624368) (lf 1335435)) (node (lf 12550758539) (lf 125351037141020) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 1022418279878557708) (lf 7047094345) (lf 7047094345)) (node (lf 9003056068993060733092) (lf 6936642382528994508814) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 43433863667727) (lf 3490125) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688745) (lf 15033171998) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609573945543) (lf 15235530778) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958115) (lf 828743699054936084) (lf 1958115) (lf 1958115))) (node (node (lf 1253525) (lf 3506547) (lf 1253525) (lf 1253525)) (node (lf 1564839) (lf 1008905279020630068) (lf 1564839) (lf 1564839)) (node (lf 12544308436063486623764) (lf 855787289937690684) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974965) (lf 8560226080294565445652) (lf 974965) (lf 974965))) (node (node (lf 88253503491431971867082756) (lf 14630469637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 1117010363385823316) (lf 17114325167) (lf 17114325167)) (node (lf 123160135155916) (lf 7231790286609372577804) (lf 123160135155916) (lf 123160135155916)) (node (lf 136905641238745) (lf 6936804522011184791584) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 319495) (lf 3457325) (lf 8560136028093227171896) (lf 319495)) (node (lf 103915460059277) (lf 1080990361923141660) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 1022408384407977998) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498665) (lf 6125039686479826386958) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957263) (lf 3424599) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 102266124582956) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 138003474546720) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 7231844334202947633172) (lf 7315497005) (lf 7315497005))) (node (node (lf 85232590831888008332066826) (lf 3473791) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2039993) (lf 9372062981116543303732) (lf 2039993) (lf 2039993)) (node (lf 122609976631495) (lf 1022431477373730878) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 122056528363546) (lf 2023635) (lf 2023635))) (node (node (lf 88859811084653856798556166) (lf 16107044871) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1515681) (lf 1117024657037197396) (lf 1515681) (lf 1515681)) (node (lf 1144037465621446862) (lf 122055186137100) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1720444884832141374) (lf 7969849211738563002400) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1646745) (lf 3473717) (lf 999913479236878398) (lf 1646745)) (node (lf 8707709976289488437388) (lf 927840484519739422) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 1022405086275698708) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 7305658328797149446158) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027202705) (lf 3473761) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 7600977388355065577518) (lf 1466515) (lf 1466515)) (node (lf 132505178595529) (lf 1044959919126413348) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735087) (lf 6789149498030877360148) (lf 8523735087) (lf 8523735087))) (node (node (lf 34636831121423) (lf 245765) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399648939) (lf 126456320278586) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769417) (lf 124809335324742) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114357) (lf 972880879511109658) (lf 16712114357) (lf 16712114357))) (node (node (lf 7046766631) (lf 810742494416699420) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 131956025983066) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 999889286625263628) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195139) (lf 122060555943968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 909820592747806859) (lf 3309887) (lf 8560262142076933308496) (lf 909820592747806859)) (node (lf 131403519221927) (lf 1117005965339246622) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629901) (lf 124809469132820) (lf 130306960629901) (lf 130306960629901)) (node (lf 893003) (lf 7674701296663068655630) (lf 893003) (lf 893003))) (node (node (lf 83572884127876) (lf 3359083) (lf 83572884127876) (lf 83572884127876)) (node (lf 134702591025317) (lf 9150666020136072118318) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609772716176) (lf 936845486160740400) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 8560117993903508357140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10625756950164750401552) (lf 12482723847) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103916332548268) (lf 963883575726997582) (lf 103916332548268) (lf 103916332548268)) (node (lf 1558312547387064346) (lf 639588114645499916) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 16577781975) (lf 127558113624090) (lf 16577781975) (lf 16577781975))) (node (node (lf 15637881001) (lf 1008918473160097820) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 9150666050922397696102) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 999902480764993548) (lf 1859779) (lf 1859779)) (node (lf 3293453) (lf 7969840206738331500580) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 6789194543922755797030) (lf 286727)) (node (lf 3959808043) (lf 13690830876) (lf 3959808043) (lf 3959808043)) (node (lf 1035945575865450695) (lf 136355548954736) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 107598678076773038304280612) (lf 8560145011103226118156) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 1044956074325377112) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 131948912214046) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 124806381305882) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 7305793436785970806798) (lf 909355) (lf 909355))) (node (node (lf 14429659283) (lf 3285391) (lf 14429659283) (lf 14429659283)) (node (lf 9002857885867424759956) (lf 837768492375031860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933395) (lf 138003474677808) (lf 5704933395) (lf 5704933395)) (node (lf 16175194345) (lf 999902481301864468) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422855203) (lf 13825064965) (lf 3422855203) (lf 3422855203)) (node (lf 69823216607263) (lf 119860592590926) (lf 69823216607263) (lf 69823216607263)) (node (lf 122610379350219) (lf 6936615359831718608908) (lf 122610379350219) (lf 122610379350219)) (node (lf 66527500640313) (lf 6936714450018637217824) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 873787397950750852) (lf 3195173) (lf 999903582692556848) (lf 873787397950750852)) (node (lf 26941055082509) (lf 1117010363385823260) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 1022425976460066828) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 999880490666328078) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113809185431691) (lf 3244369) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124826914795094032) (lf 15435874334) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609439695047) (lf 1022413883174158368) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859755) (lf 936830091722440724) (lf 1859755) (lf 1859755))) (node (node (lf 12416393365) (lf 3424633) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119913) (lf 119858847760436) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106587207) (lf 1022431477239513148) (lf 48934106587207) (lf 48934106587207)) (node (lf 974899) (lf 1044957169273602068) (lf 974899) (lf 974899))) (node (node (lf 125906229436579) (lf 15033475168) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564857) (lf 1035951066443415636) (lf 1564857) (lf 1564857)) (node (lf 140202833862875) (lf 8559955859918876213260) (lf 140202833862875) (lf 140202833862875)) (node (lf 136904835801273) (lf 999900283083882528) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335897) (lf 3506479) (lf 7969876248729490063420) (lf 335897)) (node (lf 130304812916909) (lf 1144046255204073500) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893214411) (lf 1022421578547707918) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227529) (lf 7305631307199385174030) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436088337) (lf 3277145) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 9150548925446248644652) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 1022413883442593828) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 999887088138846228) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537051025429) (lf 112155286536199) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638710399027) (lf 112162668904506) (lf 34638710399027) (lf 34638710399027)) (node (lf 16577716439) (lf 124809469476926) (lf 16577716439) (lf 16577716439)) (node (lf 1859763) (lf 828753594659684378) (lf 1859763) (lf 1859763))) (node (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (node (lf 13356277955) (lf 119861129461846) (lf 13356277955) (lf 13356277955)) (node (lf 193520556769312) (lf 6936696424625011425292) (lf 193520556769312) (lf 193520556769312)) (node (lf 17114587327) (lf 7969876233336327274528) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1812045835) (lf 3309881) (lf 1044956072580546622) (lf 1812045835)) (node (lf 34637904994319) (lf 1144016568389681182) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124496039062568972) (lf 846758100450377748) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789388489) (lf 6936768483318561112078) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013707411) (lf 3424613) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 1008901980485746734) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 1022424878693253158) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 7010555462912068419604) (lf 16175194287) (lf 16175194287))) (node (node (lf 1318945) (lf 918829990421299246) (lf 1318945) (lf 1318945)) (node (lf 1126004372998078634) (lf 9150512914241415659596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904298930391) (lf 138003474939984) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147495) (lf 972881979022753818) (lf 8121147495) (lf 8121147495))) (node (node (lf 7046832169) (lf 98961684070428) (lf 7046832169) (lf 7046832169)) (node (lf 918844288368394372) (lf 131956428636256) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101304993) (lf 7674638245168773726220) (lf 15101304993) (lf 15101304993)) (node (lf 3547567) (lf 6936768495413189017636) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3391773) (lf 8560118003799113007142) (lf 548875)) (node (lf 11611234467) (lf 1008919572671741980) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 1022395190134030348) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644037) (lf 8560262104693537964044) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 774698310208405636) (lf 3162439) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 981902372551442462) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 104460248924186) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 990906276760911886) (lf 614443) (lf 614443))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 8265060178308352278580) (lf 1515699) (lf 1515699)) (node (lf 14430134419) (lf 1022421581366280248) (lf 14430134419) (lf 14430134419)) (node (lf 16175177937) (lf 999903580813508628) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013838499) (lf 136347495596039) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 9150621001731984375886) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051474) (lf 5903624713299868942348) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 113643491687329514818043960) (lf 6789149504627947126816) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 303109) (lf 3162407) (lf 999913478297354288) (lf 303109)) (node (lf 90673421238059478307651596) (lf 14630469660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564335817) (lf 124809469067276) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 828740400520052750) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 927837190414786698) (lf 3391829) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 132503030849709) (lf 16643981342) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125297862) (lf 1130506871300915232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023323630321834) (lf 1044916484389945364) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14564139161) (lf 3187075) (lf 14564139161) (lf 14564139161)) (node (lf 1405189058262794264) (lf 8855464075059188760628) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12618104419557713788998) (lf 124809335242812) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 111830139851395718072385586) (lf 828750296124751898) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8412490009117514285188) (lf 15301910628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685090977) (lf 1035953265466703956) (lf 12685090977) (lf 12685090977)) (node (lf 122610245099727) (lf 828739301008424972) (lf 122610245099727) (lf 122610245099727)) (node (lf 1007675) (lf 7674692299359418548256) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253509) (lf 3244337) (lf 990910677894496316) (lf 1253509)) (node (lf 130303739076749) (lf 1080958476085461022) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 1022435872199081998) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642313) (lf 999887087736193038) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456911) (lf 3473755) (lf 11879456911) (lf 11879456911)) (node (lf 11289668610479358230546) (lf 126455380754476) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 101553901283135817486237712) (lf 1022421580024102948) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523751535) (lf 6936714443421567451156) (lf 8523751535) (lf 8523751535))) (node (node (lf 33537319477261) (lf 229381) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638576050203) (lf 1008908577555513402) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 1022431477776384068) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131109) (lf 120958090608666) (lf 8121131109) (lf 8121131109))) (node (node (lf 15503515811) (lf 102258473943068) (lf 15503515811) (lf 15503515811)) (node (lf 14161600707) (lf 136353804124246) (lf 14161600707) (lf 14161600707)) (node (lf 15101321437) (lf 7969714092754625363980) (lf 15101321437) (lf 15101321437)) (node (lf 2089185) (lf 990900780410650656) (lf 2089185) (lf 2089185)))) (node (node (node (lf 2885902347) (lf 3440955) (lf 7969930296323065118788) (lf 2885902347)) (node (lf 91277957943850287122169870) (lf 13690830878) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793849485) (lf 1022424877485293588) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 999895883829346318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9150548926545760272430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 124809335062566) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 8560081965106489327636) (lf 17114718415) (lf 17114718415))) (node (node (lf 53328528793625) (lf 11677319175) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064438813) (lf 119860458373196) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008925627905540248) (lf 122060287008856) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798679) (lf 972891874627551258) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416524455) (lf 12080021532) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649892996) (lf 9150621013826612281444) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8302034753247350751392) (lf 7010591487311040937996) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227913) (lf 8560081973902582349860) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 6936804530807277813808) (lf 1335429)) (node (lf 12550791339) (lf 1117005965339246620) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 1022407284762116108) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229124) (lf 6051198666989325418510) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 918828891648401540) (lf 3375437) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 1144031961552699422) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 124809065988122) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056429) (lf 720657306387431444) (lf 2056429) (lf 2056429))) (node (node (lf 3825475609) (lf 3359091) (lf 3825475609) (lf 3825475609)) (node (lf 2023609) (lf 8855364995867386429492) (lf 2023609) (lf 2023609)) (node (lf 48933972369477) (lf 1022435875017654328) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506789224625) (lf 7969930269934786052116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351717) (lf 14362001413) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 139651802185806) (lf 17114325167) (lf 17114325167)) (node (lf 123709890977997) (lf 6789068428839538032652) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905775456473) (lf 7674638256163890004000) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1351813) (lf 3326247) (lf 7010609525898806263864) (lf 1351813)) (node (lf 97318390292621) (lf 1080989262411497500) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 124804099424270) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 120955808727054) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3539285) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 8855247897879028072492) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 1022431475360464928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194605) (lf 6789122476433113088020) (lf 7584194605) (lf 7584194605))) (node (node (lf 50029859659795) (lf 3383707) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 122610110881991) (lf 1044938474623098940) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 936836688792256538) (lf 2007251) (lf 2007251))) (node (node (lf 1368103) (lf 15435874311) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 1080990361923141716) (lf 1548449) (lf 1548449)) (node (lf 1008928926708973774) (lf 936825693675929612) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 2089087) (lf 8560136014899087638560) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384593) (lf 3227955) (lf 999906882167013438) (lf 1384593)) (node (lf 8707655931444491223180) (lf 1080959575597105182) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504331) (lf 138003608616974) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205487591464) (lf 990882087504740366) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14026940557) (lf 3375457) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 98967723868206) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 1022435873675477028) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449927759) (lf 990882087907393556) (lf 7449927759) (lf 7449927759))) (node (node (lf 10478020867438799962124) (lf 117653515780103) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550600218) (lf 8855446063959214129210) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 1044959921273897028) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852564533) (lf 120958627545114) (lf 7852564533) (lf 7852564533))) (node (node (lf 2751782949) (lf 131948911771676) (lf 2751782949) (lf 2751782949)) (node (lf 55531042021443) (lf 125358956118106) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179297) (lf 6493992581253686394892) (lf 123710025179297) (lf 123710025179297)) (node (lf 1974497) (lf 990910676015448096) (lf 1974497) (lf 1974497)))) (node (node (node (lf 13624254603) (lf 3309885) (lf 1044957172494827588) (lf 13624254603)) (node (lf 97318524510351) (lf 981897974504865822) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301325) (lf 1022435872601735188) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 7010609502809062080526) (lf 909421) (lf 909421))) (node (node (lf 83418980732527781374738436) (lf 3260777) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 123156980039726) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855378520966094717072) (lf 846773493613166640) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856716849) (lf 7969822183543728963604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10625473221738958618640) (lf 1080966172666970119) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685107373) (lf 131955086458956) (lf 12685107373) (lf 12685107373)) (node (lf 1117015867454455960) (lf 16846143708) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783975) (lf 122060286918682) (lf 17114783975) (lf 17114783975))) (node (node (lf 15637749925) (lf 927853678659469340) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 136354743648356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 7674692288364302270476) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 8560118002699601379364) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597579) (lf 3244321) (lf 8560118009296671146032) (lf 1597579)) (node (lf 6862972516324592599178) (lf 126450682986524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047159881) (lf 846753702403866636) (lf 7047159881) (lf 7047159881)) (node (lf 9003074083391570215076) (lf 7010429358823966933006) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81604190059559036492267526) (lf 3359055) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688721) (lf 1035953265466703902) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858267791) (lf 16846143514) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056431) (lf 846758097832853524) (lf 2056431) (lf 2056431))) (node (node (lf 1319065) (lf 3539315) (lf 1319065) (lf 1319065)) (node (lf 2023615) (lf 1116991671688134708) (lf 2023615) (lf 2023615)) (node (lf 102762974708232082422267924) (lf 882808887701962812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958547) (lf 990910675210141716) (lf 958547) (lf 958547))) (node (node (lf 88255274378863047984037892) (lf 14630821978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819341489) (lf 14362001492) (lf 12819341489) (lf 12819341489)) (node (lf 14832845004) (lf 7674512144379207122956) (lf 14832845004) (lf 14832845004)) (node (lf 136905641107641) (lf 7010591498306157215776) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 581639) (lf 3522861) (lf 999903583229427768) (lf 581639)) (node (lf 103915728511141) (lf 1117019159478976540) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996939) (lf 1022413881966198798) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642343) (lf 6493974567954688507918) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 3473751) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 9371783753541599313964) (lf 16174686377) (lf 16174686377)) (node (lf 62127843434573) (lf 124809469231136) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177957) (lf 7305631310497920057364) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143888236565) (lf 3506559) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622825) (lf 139650057355316) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 972881979761164350) (lf 14967038163) (lf 14967038163)) (node (lf 2023603) (lf 1044923081459761178) (lf 2023603) (lf 2023603))) (node (node (lf 10847144904496058220550) (lf 16643981317) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1450145) (lf 16107044948) (lf 1450145) (lf 1450145)) (node (lf 1144036915530088654) (lf 1044912086343434252) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 1720444884832075838) (lf 990896382364074016) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1646761) (lf 3178809) (lf 990910678028714046) (lf 1646761)) (node (lf 1433647) (lf 1080962874132037662) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1022407285298987028) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 7674593210272011567118) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8265060175009817395246) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 1022413883576811558) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 6936723450620822208532) (lf 7449731119) (lf 7449731119))) (node (node (lf 34636696870927) (lf 1089566) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029098) (lf 131953878499386) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103971162662587912732344344) (lf 124809469542470) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547829) (lf 120958896013338) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288670245) (lf 1080958476085461020) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 136354072559706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305049) (lf 7010510422517748121612) (lf 15101305049) (lf 15101305049)) (node (lf 3260675) (lf 1044956070567280672) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1155085) (lf 3350935) (lf 122060556337232) (lf 1155085)) (node (lf 105015240155279) (lf 13825064990) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132676) (lf 1044959918052671508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 7969849201842958352398) (lf 892971) (lf 892971))) (node (node (lf 810731505810817156) (lf 3391851) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 131953073193006) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1022431476434206768) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 7010609506107596963860) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15100813457) (lf 112159112200268) (lf 15100813457) (lf 15100813457)) (node (lf 1564735) (lf 1117005965339295822) (lf 1564735) (lf 1564735)) (node (lf 1558312547386998810) (lf 5903597691702104670220) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2023655) (lf 127558247841818) (lf 2023655) (lf 2023655))) (node (node (lf 8560118009301034123428) (lf 1026932871938015260) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023109831) (lf 131956831289446) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 8560136003903971360780) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 990895283120865316) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548871) (lf 3293461) (lf 6936768496512700645414) (lf 548871)) (node (lf 3959775267) (lf 1144026463994478620) (lf 3959775267) (lf 3959775267)) (node (lf 1035945575865442498) (lf 139654083887216) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 107598678058756990325784612) (lf 999906878811570188) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81000834017453136398098436) (lf 3260741) (lf 1044957173837004888) (lf 81000834017453136398098436)) (node (lf 131404458745999) (lf 136347495596062) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 124806918242330) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 7969885230639977381902) (lf 811083) (lf 811083))) (node (node (lf 1761433) (lf 3375473) (lf 1761433) (lf 1761433)) (node (lf 9002839869819446395028) (lf 8855274923874838855732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107619411) (lf 1044959919931719728) (lf 6107619411) (lf 6107619411)) (node (lf 16175194321) (lf 8560136008302017871892) (lf 16175194321) (lf 16175194321))) (node (node (lf 3422871587) (lf 13825515598) (lf 3422871587) (lf 3422871587)) (node (lf 1432213954964701214) (lf 123159127523406) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 121510733439179) (lf 7010402336126691033100) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872496543863466164312) (lf 7010501426313609642016) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1089541) (lf 3227941) (lf 7969876242132420296752) (lf 1089541)) (node (lf 33538393350157) (lf 14362001436) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 1022431474018287628) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 720654007852548110) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198697611) (lf 3293521) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124826914660876304) (lf 1144040757645852702) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609439694991) (lf 1022418281220735008) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056395) (lf 972858889278275604) (lf 2056395) (lf 2056395))) (node (node (lf 14563877013) (lf 3449251) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119897) (lf 8855446060660679245876) (lf 66524279119897) (lf 66524279119897)) (node (lf 12618104419557713788998) (lf 972880880249536572) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 811091) (lf 738678302235164698) (lf 811091) (lf 811091))) (node (node (lf 99517413531813) (lf 15033171975) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 1080987063388209236) (lf 1564849) (lf 1564849)) (node (lf 123710025162959) (lf 720652908340920332) (lf 123710025162959) (lf 123710025162959)) (node (lf 9187586568371679461560) (lf 7010609512704666730528) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598041) (lf 3522863) (lf 999906882032795708) (lf 598041)) (node (lf 130304007577741) (lf 16643981340) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 1022424877082640398) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227497) (lf 7674566188674247294990) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5436219409) (lf 3359067) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 119858310889516) (lf 3557187619) (lf 3557187619)) (node (lf 62127843418129) (lf 1022418281489170468) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906480301) (lf 8560009907512451268628) (lf 15906480301) (lf 15906480301))) (node (node (lf 33537051025421) (lf 123151744991239) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638710399003) (lf 8265069188806141919290) (lf 34638710399003) (lf 34638710399003)) (node (lf 16577650887) (lf 138003609010238) (lf 16577650887) (lf 16577650887)) (node (lf 1728691) (lf 855775192826560538) (lf 1728691) (lf 1728691))) (node (node (lf 15503532199) (lf 17046683655) (lf 15503532199) (lf 15503532199)) (node (lf 13624713411) (lf 123159664394326) (lf 13624713411) (lf 13624713411)) (node (lf 193520556703776) (lf 7010483400919983849484) (lf 193520556703776) (lf 193520556703776)) (node (lf 9408965512754617893054) (lf 990899680899006496) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2885787659) (lf 3326265) (lf 1044957172092174398) (lf 2885787659)) (node (lf 34637770711055) (lf 927853678659469342) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301387) (lf 1022420479438716948) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835899593) (lf 7010555459613533536270) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161191059) (lf 3457381) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 1116988373153251374) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353741) (lf 1022425978204897318) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 7674638249566820237332) (lf 17114718439) (lf 17114718439))) (node (node (lf 18144022470681) (lf 1008901980485435397) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548349) (lf 113263388508236) (lf 1548349) (lf 1548349)) (node (lf 136903762043081) (lf 124809469624400) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147479) (lf 120959030247450) (lf 8121147479) (lf 8121147479))) (node (node (lf 7046897705) (lf 1026919677798285340) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 136354475212896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272273) (lf 990888684440387596) (lf 15101272273) (lf 15101272273)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 7010609516003201613862) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 1026933971449659420) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 1022398488668962828) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644005) (lf 122060555780108) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 918813498284261508) (lf 3211591) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 1080981565829988382) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551622) (lf 138001460477978) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 109412288176133264657432618) (lf 990910674807488526) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797333) (lf 3482023) (lf 2214797333) (lf 2214797333)) (node (lf 12819308711) (lf 8855355988668131672116) (lf 12819308711) (lf 12819308711)) (node (lf 14698569923) (lf 1022424879901212728) (lf 14698569923) (lf 14698569923)) (node (lf 16175177905) (lf 8560145015501272629268) (lf 16175177905) (lf 16175177905))) (node (node (lf 11476983971) (lf 688133) (lf 11476983971) (lf 11476983971)) (node (lf 17114325179) (lf 126457662455886) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051466) (lf 6051198665889813790732) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 13872496542763149099064) (lf 6789194540624220913696) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 565253) (lf 3211559) (lf 990910677089189936) (lf 565253)) (node (lf 90673421238057828838834188) (lf 1026943867054456860) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638077641) (lf 138003608600588) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 846754799297970190) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113261375783055) (lf 3424597) (lf 113261375783055) (lf 113261375783055)) (node (lf 11879702697) (lf 1144050653250650142) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 1022421579755667488) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 6051252713483388846100) (lf 1941613) (lf 1941613))) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511308765289616048152) (lf 9150611980239078457396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1540295949653041222) (lf 138003474776124) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 2023669) (lf 846764694902669338) (lf 2023669) (lf 2023669))) (node (node (lf 8412526037914533249156) (lf 15301640199) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548473) (lf 1080989262411497556) (lf 1548473) (lf 1548473)) (node (lf 140202699612375) (lf 846753699786342412) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089211) (lf 7969840204539308245024) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384581) (lf 3260721) (lf 999917877149237308) (lf 1384581)) (node (lf 130304812884109) (lf 11543085086) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698537163) (lf 124809334865934) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642281) (lf 6493992582353198022670) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14026940559) (lf 3490139) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 131952938975276) (lf 1482931) (lf 1482931)) (node (lf 101553901350691461298454544) (lf 1022424878559035428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211023) (lf 7010501419716539875348) (lf 7584211023) (lf 7584211023))) (node (node (lf 33537050976269) (lf 1089564) (lf 33537050976269) (lf 33537050976269)) (node (lf 32439015923739) (lf 12482936890) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 1022435875822960708) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131093) (lf 846777889042399258) (lf 8121131093) (lf 8121131093))) (node (node (lf 15503581351) (lf 113254932398108) (lf 15503581351) (lf 15503581351)) (node (lf 14161633475) (lf 9372062999808240975958) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 990879888347234316) (lf 123710025212065) (lf 123710025212065)) (node (lf 16712081633) (lf 7969930276531855818784) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 5033385995) (lf 3473723) (lf 8560226106682844512324) (lf 5033385995)) (node (lf 91277957943849737030778894) (lf 1144026463994478622) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301381) (lf 1022425976996937748) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 7010591488410552565774) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 117659421818926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353681) (lf 124809469280294) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 6936804515414115024916) (lf 17114718383) (lf 17114718383))) (node (node (lf 53328528793617) (lf 98961684070407) (lf 53328528793617) (lf 53328528793617)) (node (lf 33538661785629) (lf 123158993305676) (lf 33538661785629) (lf 33538661785629)) (node (lf 1117015867454570648) (lf 124809469689944) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 120960238354458) (lf 16712130791) (lf 16712130791))) (node (node (lf 15637749927) (lf 1144013269854748700) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 126459138850916) (lf 1630279) (lf 1630279)) (node (lf 827491) (lf 7674674273965792755724) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 7010591500505180471332) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 7010591507102250238000) (lf 1597573)) (node (lf 11745452171) (lf 13825064988) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 1022408384273760268) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229092) (lf 6124985643284297842702) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171471) (lf 3391821) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 14630469662) (lf 26941189365777) (lf 26941189365777)) (node (lf 122609573945547) (lf 15235514394) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941707) (lf 747678904554307604) (lf 1941707) (lf 1941707))) (node (node (lf 5972959257) (lf 3391859) (lf 5972959257) (lf 5972959257)) (node (lf 1564851) (lf 113261777895476) (lf 1564851) (lf 1564851)) (node (lf 48933972254741) (lf 124809335210040) (lf 48933972254741) (lf 48933972254741)) (node (lf 16174948529) (lf 990906277163565076) (lf 16174948529) (lf 16174948529))) (node (node (lf 29140078338083) (lf 14362386518) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325103) (lf 1026938369496236116) (lf 12819325103) (lf 12819325103)) (node (lf 123160135155916) (lf 6936642381429482881036) (lf 123160135155916) (lf 123160135155916)) (node (lf 16712114409) (lf 990888685782564896) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1613957) (lf 3375405) (lf 7674692312553558081592) (lf 1613957)) (node (lf 103915460059301) (lf 1117018059967332380) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 1022405085873045518) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243941) (lf 122055320354830) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731791) (lf 3359063) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 98967589650476) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 1022435873407041568) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693645) (lf 6936696429023057936404) (lf 7315693645) (lf 7315693645))) (node (node (lf 50029859659787) (lf 3408255) (lf 50029859659787) (lf 50029859659787)) (node (lf 1515689) (lf 131953475846196) (lf 1515689) (lf 1515689)) (node (lf 14967054551) (lf 1044959920737026108) (lf 14967054551) (lf 14967054551)) (node (lf 2007219) (lf 972865486348091418) (lf 2007219) (lf 2007219))) (node (node (lf 56628003282983) (lf 16107044869) (lf 56628003282983) (lf 56628003282983)) (node (lf 12416589985) (lf 1117019159478976596) (lf 12416589985) (lf 12416589985)) (node (lf 1144037465621479638) (lf 972854491231764492) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1720444884832141422) (lf 7305766425083811184672) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1646737) (lf 3375413) (lf 7969930293024530235454) (lf 1646737)) (node (lf 8707709976289488486540) (lf 11677319198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8043708269824413548682) (lf 1044959917650018318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751488355205353373736) (lf 999889286759481358) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879587985) (lf 3408225) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 8043618181331607306286) (lf 1532083) (lf 1532083)) (node (lf 114912858316945) (lf 124809335046180) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449927727) (lf 999889287162134548) (lf 7449927727) (lf 7449927727))) (node (node (lf 18144022454287) (lf 131948911771655) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178115550791936065562) (lf 123157785346106) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426865737) (lf 1022431477910601798) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852433461) (lf 855787287454646298) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288670247) (lf 245788) (lf 3288670247) (lf 3288670247)) (node (lf 55531042054213) (lf 9150621008329054142554) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321425) (lf 6936714439023520940044) (lf 15101321425) (lf 15101321425)) (node (lf 139654621692128) (lf 999917875270189088) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 11476787339) (lf 3162431) (lf 990910678565584966) (lf 11476787339)) (node (lf 105015240155303) (lf 1008919572671741982) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 124809334915092) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 990895281644470286) (lf 893027) (lf 893027))) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 125356003328046) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609906966672) (lf 882802290632196144) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722499121) (lf 990893083023835156) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87046200935750735069642768) (lf 12482723845) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399665325) (lf 136353133035596) (lf 103916399665325) (lf 103916399665325)) (node (lf 1794139) (lf 127558584336488) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 1044953867785797658) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416589993) (lf 112155823800348) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 9372063007504822370404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 7969840193544191967244) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 7010609514903689986084) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335443) (lf 3277089) (lf 7010609521500759752752) (lf 1335443)) (node (lf 1417261) (lf 131948912214044) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1022420478901846028) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 7305577264003856629774) (lf 1892455) (lf 1892455))) (node (node (lf 81605370651179753903570950) (lf 3408207) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695672337) (lf 1117018059967332382) (lf 62125695672337) (lf 62125695672337)) (node (lf 131406606508239) (lf 127558583386138) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958091) (lf 855765297221812244) (lf 1958091) (lf 1958091))) (node (node (lf 1515673) (lf 3252619) (lf 1515673) (lf 1515673)) (node (lf 2023591) (lf 12080283700) (lf 2023591) (lf 2023591)) (node (lf 12544308434414017740820) (lf 1022424880169648188) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958515) (lf 8560262109091584475156) (lf 958515) (lf 958515))) (node (node (lf 88255274414891845003001860) (lf 14630469639) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819341473) (lf 1144031961552699476) (lf 12819341473) (lf 12819341473)) (node (lf 15034196172) (lf 7969660049559096819724) (lf 15034196172) (lf 15034196172)) (node (lf 16712016089) (lf 7674674284960909033504) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 204807) (lf 3359023) (lf 122060556140600) (lf 204807)) (node (lf 97318390243469) (lf 15435874332) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 1022418280012775438) (lf 6107553867) (lf 6107553867)) (node (lf 62129454243913) (lf 6789122473134578204686) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473613) (lf 3490135) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 963864884029325356) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412361) (lf 138003608764448) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177933) (lf 7674566191972782178324) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143888236557) (lf 3539327) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 7600977394952135344186) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 1022435875420307518) (lf 14430134471) (lf 14430134471)) (node (lf 2056419) (lf 828752495148040218) (lf 2056419) (lf 2056419))) (node (node (lf 10847144907794660253702) (lf 16644087928) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 855787295642878112) (lf 16643981396) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1843297) (lf 6125039685380314759180) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 999903581618815008) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 900812294652559492) (lf 3211577) (lf 999917877283455038) (lf 900812294652559492)) (node (lf 26941189349391) (lf 12080021534) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 1022408384810631188) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 7969741115451901263886) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 112161863598126) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573265) (lf 1022418281623388198) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 7010510426915794632724) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551816850933027127310) (lf 245767) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1126004373065261234) (lf 9372026955618059157562) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103972048106303450790821912) (lf 1044959921408114758) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136355885383860) (lf 122058407641114) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 3825541157) (lf 11543085084) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 139652607492186) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 6789194529629104635916) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293443) (lf 1044957170078908448) (lf 3293443) (lf 3293443)))) (node (node (node (lf 42334217805837) (lf 3547567) (lf 1044956073788506192) (lf 42334217805837)) (node (lf 131403519221903) (lf 1144027563506122782) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 124805307432986) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 990896381156114446) (lf 909411) (lf 909411))) (node (node (lf 98966046916740) (lf 3457387) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702859460773) (lf 9372026949020989390894) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 936845487771353136) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 7674692292762348781588) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 123156108083344) (lf 1008918475643289676) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576082975) (lf 13825114190) (lf 34638576082975) (lf 34638576082975)) (node (lf 12765696388194831515674) (lf 6051171644292049518604) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2023639) (lf 6125057710773940551712) (lf 2023639) (lf 2023639))) (node (node (lf 1400875) (lf 1035940071326973980) (lf 1400875) (lf 1400875)) (node (lf 963883583378350274) (lf 136354877866086) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1876069) (lf 7674701295563557027852) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 999903581887250468) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p31277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e1e15c820f04a9216e42d883b921e20ea7a2c43f21313ca60a18c7e9e1f3cac75981431b813ac610290aa9b7f3ca46df81431d613b6e7a28edb027a3e32119c2330d5937660198031006a3762450c90f114138167878e0502923f026e2cdaf1b8a050c7974daf827a05246d748c18a2e23026eccecf1f0e05246ec51cb806200d4156820b04a947260a4894ea38f23944938838a37b1d6c8de50e1a1c21cb28dec033006a0b3c8de51c583aa33c28dad1b50091021e02491b5010d470e19d91c187160c828dfc6df0c5d231e463893511aa170a30ac5f70c29198e16b83208c2b1d64331861491cf243c47351bd86760c1a8ddc6d30c451fb648f87ed00912086454817710fa20828dcc4cf234b469402451b7823e017a13bc27703a1245e49889170e5923062b080f51182200e49788028ac310542b051b58fea1faa8d9c81d02f546c608a911a90032144469880089df13bc02f51af8eaa246649389190e5946b640c87fd925a1ff245ec76d0a4e22f431147f5925e1fd28d5c0d900bd46a63d88598a34f22ac28d47ef80921fbc46251a5a34a1fb2461c8c3234b247c45242bb8576017a413c91f104d468e067805ea34304b402f519f855a4676372828e8b030d548c88580a33714241e683fea333047c08551978f621bb422787c70e76162a8cad1750b221ab4288850f04220834012519385be0b748a1519190e621fc468518f8b8e1f863f088c69177249c45d518d81b6017a8c5c87f10e54626154828aa30f0aa414748f1921e23c23dcc7a90f721c941a8518591ae17128c1c6fd052a0a2a8c0c5070af545fe2838578a2fb1eb409c857ca2f7225c49888d6913b24d444e51258be244928bcc7690da61eda8bbc0cd015545d635187430b2145ce10a913aa2e30fc4311516f888a11f28a3c42b00bd424e3d9909106c6424c16e82df228d45b640f916b8fde0122848c7b30d56086410d9090a2d32074430c91f10c123f647e8931113d21964698864a2cf141c29551658d9a1eda47fc8ff0d1d458e3609151889e45428a2c7b30e8e0b7416f91450b2545863d9858d0e8e0d928afc4bd0dfd0d863d98215071a0d828aed1430d59456e49a88c68f7b1ea43de515980ae016c0bf515787fa42328aac6d90f79237604d8e808fc71f8c46e51198092446419750a38a9a14aa2b7c7b3214515ae2b5805b0add454e3d983990cd5454637186ac889b11442268024a29f1ea43b486d30f71189e2f88626a29b17e437483fd0ef618ca8a5c1ef03d2185a84ec5f90bfa074247dd09d0f6d1f9e3f388fb0d1d233e3f188cea29324c4464514788aa45162298024a1731ecc16b90b8a287112c2238024a2831edc27bc4f7119144fe4778938a27b17ec2fe8024a2770e2c89cc7b305ae0d9289bc76b0f6d22664878898a26b4254483483f8d6a44b437e883f126a241a899c6cd22631ea43dc512f8d861ab2423c7e7108d43ee10a828e926717dc36290fa908f24cc3db47e58fca211a477c92711dd44b6100829904d1426e84d868ea24b0fc431348bd91e2243c45e47bf8f7e4494134512b8d1e233448788fea2530ae412950d1a1a21efa12fc67d0d1a1bfc12f84908f6f1ea43db4843921e210a893c7a9040a0e0413787bf224b210c487893aa24702c405791218032014c085511f8ee6447619d87a6a2370cb4024911990c61fbe48287eea22f0b6c0758748a22b0f14200427b8c5209ec0e8430b806a07a40c481ae86030c0439b830a811b00c4121808ca227200c497881aa22314242c6510f81ce03943a4510d85a20d72885c77f02154426019875b020142363be908ca20f1cf43a385489f97103c20c8fcaa20b06240d681ab0eba0c12881c18903594406105820d03a143fe36186bf0cd943f60c7821ca117422c87e84050806126c1e2847ca1fb107c210847ca117129484550fb8f66083c3564f7f83ae07747bf41ed83da017a87cc1e3065143de3d890e7011e43d610586c70a831124356453b8a8214ec3a450f38842126c27c50f18e2213ea877c42500bd43b62fc87af0eea1d22875c24921cd43a6873808f0d8e094a873c031011920964978824911b24b444644e389c6017a435c35902c621ac4988814a1cb0dfc04d815ea1c710bc02f50e19232249c43650df81c603fa85ac7b10b4642d286ec7a90706430c85787bea1b7014c2b6490191361a3c3f18900a1b31bc425b50a18a121ec4850859308a61002434c93510d1435e85d85c28fc324d446a44f78fc224da278c4f100ae13da847d08f0b2543563d9820f06ea0d82869c7a907021b6c10287bd21a342bc1aa50a98bde1d5435c90a8a19f0b4418450cd8a9a170a865c5f70c2943263bf8748a18f1ec42248590a18b1ea436c843f0f6e1c8c2bc50c38f520e0c097836d04060d52860c341060942fe09c8358a17b0b5c3a450bba12a235285cc38b06b942de3d885090b5a42d6227858aa1671ec428485ad089e164a858c7b305ae0d72857c937215b24c443550ab858a0d42854c1990c11429e25d85c2a14b04e4102857b0e560d62851c2d706bd428622785090b25427e3d486db04021ee484ec68f126e426e49888fca1331eac2808578a12f0f1420f875907d1425649a8932a12716443a38362a1231644847c50f0a220092846c5f90dd6073c319508b8796101a335c7790f8d19a6334805d0cd5) (ReplayFast.packedGroup 6 0x15d2935c09b0dba4742851c4ff214543063ad90c0a4d31aac12b5267887e026c36e8490a4cb03442405263966e0dac5ae52618d8606b292fc4450b69497602a805902fd496e59b836f159d49663f1892aa4af014c27d5255825e0d4a929c2d10609092e12586aca4a30e543e3521d89fe4872922c6d922aa12ec92291d0a49f200c3f4524d8d8a1872925c6f10d5949263b5854d0f7642ec2e25247841e0d72922c15b0b8d490e168874885c722bc47289190a360b8c3c551a5a34a1332920c077016148fe107910ca47b01cc87351bb889246ea91dc3fd095944361b9910ca4730f241f252378eae246291ad0af0f7548ce84a85790d061eda918c3d90d6e1d4c27f8519116222ac47388b70c06149c917c63507de18b2916c8cf0af548ae31a854b0f0d48a60c681aaa44f1adc2a6875309fe0f6428c8461113222c2912c6e70eea488e319862d03de19ca910d1490af1487e1ed887d009148762a78526a437249c90cc78711d723ac49043e38d860f8c86552178f520e0c1629131122e24da90ac323060545fe1ec917ea42707ec33652118e9a18e43c4520f90a21faa906c12501f9482e88780fca4131fac42882a4a40f18e4893c6b7224d45fe8bf908ea40b06a4181520383ce076448e51fd82d604c48fe52018eb60c12158c4d3088a12b2157c2b1055e017a8ffc2c506b147f62bd91fb8fc217128fcc60323ef146445988e8a3eb033c05751f3914223328f5c5550b85477e06c817ea3a714d42b951c3887615e28ddc5950b1546560f1911aa30307e4336517f8a3222bc46551718e9e15543c3512d8fd62144153512787b2180a882c5510f0d43de1028358a1d3033405750bf840223e2257c69f095d42961e28402a133153c3c3508f887642627e0c03d23d5021e01480869f0f1ec48ca45818f5a160212fc6dd04bd1efe3d487be90d71eb44354eb186fe42926d7c5f723a522f62f888bc907f0a6441f49358f62423a498c035220924be01890f6925b00c487449278eda45c2492c6db224d247e3d690be923b17c48ef491b829636ba48ac7ad1d61243e2f891ba921b1b047e049058d823e1a481c2d7238523fe3d4918091eb1eac8bf48f38da244b21aac7ad06a9180e2f7860281e700ac07946238be2188a0cec02d0339067e016819e833700b40cd43dd805e0f721edc02f07b50f7e01783de810b00a4042408180520202041c029010503de01580f6813b00e404e40a18072028204fc039013d028e01c80a2837700ec0dd41bd807606f20dcc03b0371070601d81c081f300ac07c41bf807606fa07ac02b01e90fd601e83f487ef00f41fb43f3807a0fca3ddc7a90f7518962f88624901b24c440648979262225a456c9311159238e49888e28fe324d43f848eb926a23aa45bc935116d204e49a8812801f24140074887920a221a414c90510511fe648287f891bf241447a484f920a213a166c91f0599221648f88f290ff247c4424831923e20c241ec87f1079204643f8810917f237c45f48b391be22ca44dc8df1135205e46f8816901f237c40748f9921e23fa47bc90f12192396493892490b3249c42c48af924e22ba445c92711c921f643e888a91a721f447c48a990fa22a2449c87d1125220e46988f690f7234c43d487591a621d2428c8d310a120ce46988329057234c41547db925e1f6a43bc92f11051f6649687d890ab24b443b482d925a20b2396c91d0e591fce48d872c8fe32454396468f92061a3a166c855059901263f980488fd71fc402447e98fd601223eec7e90091003e3ee800e8fbf1f7c00747db8fb6003a868c3810db61ea4099820521a121ce439887f127e44c28f8c38302720d4c39587a906aa1a3439286852262232649b8931119215fa8aac7a922a90d463d6835086b31eb41ac43538f5a0d4a1abc7ad06ad15f63d5857c8af31eac2bc457b8f5615ea2bfc7ab0afd18162f786048c0f17bc30346098bde18228dfc5f9237d3ede26a8fb6a33f082c8cf51978b62465a13dc1eb04f50236069808ca29717dc8a551ef8db244da888c7b1222144363d9910ca20707a488147c78f5e1f1a335c7af0cd506b601a81ac8b1f1ec42c7458d8f6216321b2c7b306c9164e3d885928b171ec42c545918f621642049c0310125023e018808e832717f40c943d18bf60f4207fc03301fd03ee01980fa8c6717e431950df8066437a048c03101210256018809481fb00cc07e41018066040230bc5f70c2d186e2fb861a8c6317e4318462f8bf218ba316c5f90c5906ae01a81aa836700d40d941af806a06ba0d8c03503610f9e01b83e687cb00dc1f243eb806e0faa1f4c03707d10fb601b83ec86bb1ecc1ae435f8f660d7a1b1c7b306c518662fb86188c3b17dc30e46158d7a18528e5c6c1239545d63d89174a12f00dc84b48fd91fa1a3a3ecc7d9001d47b6063911aa3d710348dc51e9815201dc8f3c0790d59479620185fb079a1d228f1c50b0a1a0092460c113005e23028f0c3cf08ae006428951df8da618928eec0cf093209ce03c80aa84e309cc1388320a3b708541cb828ea3b31eac3d68b52a3af1ae40cc822aa3ab1eac3d48bdea3a717f435281af04a9474621b84bb0921473e09e81491b713ede371844509653e267c48ec505d23e92721cfb71c8612347dc51cd9c4e35f40a18e12a15742544704fc18572096a7c6c1112235)) (q (ReplayFast.packedGroup 6 0xc2c14553f583e606ba9f9cca719420ba462d53f180b6016433653ef887e15f29f6c6cd0ec644c23f7c7ef0ab94fae3f5886521f14fa63488699051d219e32988d310ce0cb29f3c30b27b64f9636290caa7c7048429c84230ae126a63c2860113514f861e283e8a7bf113c25953dd8a7e151c3a45323a2164c8a9edc18903554f6606990e6a00f099c80352fd8a0e4bf29ebc2dd04320d729eac61d03ea432a56dc4c509822b6a7a0cf411bae050c76653d38d8e09629bac74d26e94aa63b792a90e91499606c9264a7a31c5c1df536b8aaa1d8c9b585c4a79f11242ca858ea28b1d1c8a253cd8d56086410d8934a7270f649c94847908e24829e5c4490b154f26490878a924f17c449353c7823a042a9e2c7470b0642441b247e18fc247aa9e1c6230f0e0fbc2a58548a78316bc3e353bfa73a1bea90dc6cf0be218f490d53bd8dda19aa9ddc36307420d928a2c59308aa45129dcc5090a914ede1fe877b0a9146ce3f691b2a76b1dcc85e53b38c861e1a9d8c1cd00494ebe1e98602a17b1ecc85e53ad927223943c353ab841e0dd485c41a98eba06a49d4c37906054e9e0e88320a74b113c25653a38b4246ea425c0bf054202043fa884aa6e74dcc3c353a18f0e23ac311539fa2621a141a8539d91ca242a9cdc689069e245a9ccc7850a314e5e9769130a72b239c46653938c0611849c8c89b11d14e3e0fa81b2a71b196c3d3538b87e247bc49d88a1091d4e263d7877926614e1e36686b3098a1bea9c2c20306a14e0e31a82950df94e063be8748a6ff1b343b186430f3644c215bc25304b20adc047537d89a645ba90ac93b1272239c47286050f12065490a537b8e7a0c0a9b7d36f12754de62d08548a6ef238c4845303a60624e29bac6430c054dce4718922a6e320f4489536f91ee1bf29b6c73b0f4d4dae85d87b6a6d344d43db479ba26a1bea3cac79b0f2a1d229b3c26703714d96174819aa6c701c406490e7011e4c54054929b888a1bc494d53618dd60a2a9afc1210a72042a243c6910d3e120223fc4870d2e11fa9aec47b08da1ab2410c0c51042132a9adc0f306524d664328806a6af048c07d4285850a4a6a9aac0c5114a132c2449314a6a709740545351805203043ee534f8d321aac241534d81be04f407a534b85f203f225ac75d0c3912be25784b4a6931b9c3e3534780b215ca9a2c0530ae52b1623a84fa9587035427c4abf958615542a88abe95872b0c2a68ac4a5371b1c94d5343825615ca9a0c05d00aa13e299fc4110fd94cf61679306a6771df437581cf0c5d4ce634b86ab04a54cde23484770d594cd62f384faa6671ba43be862ea6630b3c3a4532f831a06ba996c60f035d4cae3088672a65303cc0048080a64f148c2b65325862a0c343a4532386321d22990c61107d14c7e06f814301e94c760cf931b837a20b441153199056201a98bc2db00494c5603880c901551ee684a88690f714c4e47c886f12761ee2988c7210e524c3e89890af06a14c360f881aea617113496a530983e606b2983c7730641451e01b9146a60b3b8c76682251b2d4c0e4728788a60322fc49552ff8a0e13fc5d052fd8ece154429352fb8fe2248297cc0b9016e3e5297bc0c5017638f297ac02b005e00b476852f38efa18ca978c4191ad149be93780a2a05f20ac3f5502b8fd6220c32b4b3b9f2e40bc2e0902a96432c8459d875717812c863a7875116414bbe3b4914f227e243a136c20504d9429620f90a4a5db239449c52eb8302066a974c23f03594b8663e82eb19b54b7e3de90bb0b8d4afe95f85cd25be4b341b98be5180e290c59b92e117954b7e95f92a30b5a4b341b98c0714862ef459b80f122e62e4457e838501364b7a973c7b305ae4322972c12702014b8e10790b0858f04ac2b6805702fd065e163819705dd4b863b5928517794b7e1c5913b043602c486f8e1ca5bb153407892db89fe146a96cc0cb015d4b5e37481cd0c654b5637486aca5a7032404a52d18db644c295fc5cd0b3216bc95f8be502d6290a95fcbe517961f246028767257e2ef2967c7e30b894a162a684ff21461d5c0789284a57f153495f90a2a59b0b5c1c5835ea5970b5c1cc835ea59315342e252c78d6e18221e6c3cd0a254b1621d84648abf45ac2af52c38ec61eea2afc8c50abd4b062a8854d17754afe2e288b711a94af639186830af14aee1009272a4030cd49004b43969212ec5a152ad91a2233c8c5893d25594ae602980fa8f7f1b6c3df52b78dd21dec1fe862ca56b10c433952b383321d5430252b1a15a247a957c3850f754ab61c187bd0f761a143928358a5570e1436d87bca4030b3c90052a98f2e18b2923c375248d4a9e3b28918a54b0dfc102891ea54717342cc52a18416095a94fc20b051d4a763ae8748a537082c356529982720d5a94bc5770b314a560988b158a0215ea304c3d90c112c3e58784bb16294a4e21f86dd09291f9622686ac8d1f1f9434752058eba4812948c8ad126d229e42888a6a51f1dec3a4528d89a64a2e222923b8dd248ea944c75d21954a1e3438578a50b146c45688b8a4a31bbc9284af98db62be293ac38d24e94a0e0988a42a503153c295527f8a9e146285fc6dd217d49f610d90b0a4f718d4317527982720d64346917ca4ef08043f35275842a4432939c09b0dba09b2938c0c522db45b40ba526f8fda1ffa936c05d00b2) (ReplayFast.packedGroup 6 0x7c40d542fd824a0bf2a97c419018e1f72a96c0d50129531e21594c685fb0bf417d552b80e24c5437880a8aa531e14196528983564a240d65527830206728f3c7590c2d09d606680ad04ea479aa92c6970965548e30881aeaa43079ca8fc1190fd954763608718a94b03ec0808019294a069c873551b805e21fc3f6800707b5546635086ab096d362e0ab8d8aaa2f1a443508252903f213c40f5515819e02b2048c0d50121438e0fc90e2aa27036c0fc871505810b4e1698024aa23033c279550f8dc61114a86c6bf0d5946ae08e91aaa4871ecc921550b819a47a2a84c43708c1541e3918518a7530b3c9d4534588421002148c05726890a2614886a10511541649f87bca23f1d6488f55038b1e164428485baaa030ea4a4544778f6211dc8ba949288ff11fc23e54fb823a53ec08585110b1553fe0d18192a9eb53d40af54fd8bf617dc02d83e8a9f70474a7cd4730b2153de28485af0b1553d640b893ca9e7143c2c854f186d60d4aa77c3bd0e3153b63b6854f243553ae3da87d6a9d30224108807a88ff1b1c873847ea9cf1b7c31654e587761e9aa71c3f10c6e22f2a70c3f10c7222f2a6fc543021502462398090a92b0ffca4a8402a9bb018ca6e479384ce1e4aa6ec0b50105536e11c86aca9b306040dc54d7a66e023aa6ac013024e10b402f54d3807a46caa68c421093a0ffaa67c8930091511606a9444a99b128406780aa8f2718840df45d58f321e4c88b4535884604ac29a85d50ad9532e174832ea9931274055547185d251c212dc5df025615d2128c2510d32096a9c0c48901550b6e00f81d105b64e02a63c6110cdd531600c90e6a987050ca5854c188560fa2a5fc425080552f60d593e5035d52ee23c808e825b04b43d284310ae152e6068808ea22703cc8898174a96f1cbc18a8304a53b0b3c94e54b5878a107c1f254b38182117c04154b180ca020aa57c7770b66522aa56c40d07e552ae88b810aa2d305d48b4832ca9530c5c18e87489037206c0bd54a780e20324047533f807a4cfaa52c01300bd528e008805e85f7443c07d42f185f60bc43a453298fea4ca207cd35901f1528602980570ae9527e88b947ca93b0f1c1f3510981fa4424887549b8ee21dbc2015499807a0f0490f50f1885e1784878549783f619baa4ac6e90c5d4d36087934ca92701cc03a86aca92310b409085370ad94c862159320a7b707a49ed40f5805603d2a47c0c921cd523601880d100bd126624c84a30d594cd62169334911f102c1e083f307b621dc447548b8dda1f1a296c76709fe1d3c3c58921116e14b2a44c0d508d201d4048548781be0ba40794085844a0212a42c05900b618ac338548383b20ca2995c42b265552062e7817ea8ff183c185547d824214dc085547b8fd6219419454798076104431087eb106606f2a3bc023003e0fa402d80fca8eb015c02a83e9004606baa39c53d01d6042aa38c1df065151be09380faa1b7015c86d546d8d7e121213ac07704ea02b2871c0db21c551ae017841522d5362e035809c85fb0bf44e9491b9236362c0a08d96939327644e6838113915166a2c814d02823042a34cc270b8230a269fcd3f0b8234eaa33cc950b82324aa30c6a528c1512e6898d0b8b823452631d44b198e342c1758c62a8cb02dc6255463a12a1eeaa30c259261a095aa2fc6f91969510e19a941c975b316c0898cb6965f18f45d64b2d85ce04440794b2b8bee17e45958b2f0c7a2cb28e2d4431aaa104c6b44cc39986471466d52eb85d64baa389c7130cd131d608b810f18e903d68b5880501e9517606480710151516e17082e721be31f2a24d449035d2a7e3c28a9ea8b3322c09f8c1ea8af00d40188258a8ab006407d5453817a51460328080a61b17dc2fe930ca89f049c2ba544d860a2cd608d80e301f52cce59a8b32a897512c63382e518b9512e17382e91995338e67182e718bd512602c81a702012b162f08ac4a88f34942e08d28a88b11d40474cc383c2076c66154438836105c6a65441a882052c0a08c58a883319c09e8c8aa87f02f40628c26a653200c99449ff93fe18e44fe4b9b88f20faa5cbcb97173550d6a1a8c1f0292319aa1ac14b286950f617c941ca87735a42e08d70a8730cc4a0e543780e202b2a1ac14d181d337666e8d0703ae33c266ec1e503b63372a01c423280550ce63a85c118e150c609e8c9aa85f32c409e8c90a85b32d409e8c92a8571c549095429827a230606f88c0a84f23e44378356a84b098c62b54239ac61be4681537f8d624dfa9fec5f70bf24ff2091c123020150860a9880f10e150565d88637176d4ff69fe9415146718f43218a32966b18dc59a541f8ffa0272a0ec5f70bfa4fd2a0dcd170f0a35aaa0cc86910ad505e6898d0f08be306a5cccc8719060ba462c4a1d818644b250dca1d0c72286a5cbc5f70bf22e6431c8b96a82b17dc2fc8a3b947618e451a5413997250466b185c11ad5503e2fb85fd03ea06ba8fcc6b707b247e2a06ccb10a2e32daa05c4a126295026283857aa80f17dc2fd83e8a80b012c02a80d501b636ba441c8830fd5500e2fc85fb0a6a100aa00c46f084e0f9a9ffccdb18fa0ba468c53fd8bee17e4520ca37148218dc51e49d3824a04024e8c5f70bf2274c31b89d093d317dc2fc89eb13d218dc4f353fba7e627929fcc937215a0d4a562c0d51589483e90782a0a7ef))) (q (q (ReplayFast.packedGroup 6 0x1f847a256078dce18b297dc76725f642621f6c42907d924064809508aae704e4ab948c78976231c84744b5806e00d430e41a5834a12d28fbc74f07b247dcad85605819647a28bfc50122fd580e22a8092a50313fc940560184164a7caac93152bff062412a55fd8892120a9ccd12707b24e62afdc77d06414a9e2f892a6abf3153c84c95e30a3157d622286e30d7e153cab290990a32146c191863507a603b4a8e8481048608fc1804fb7888a1b8c35f84ad1f6e4f84afa8480abef523c25855f58112022c05455f3a926024aaf8c6a30e91562eac58356abdf1ba431655ed85a61d22ac3c4ff2b0d57ae344872906a14e0e227858e8327006c16c81930392062c34f844f2ab1072e0e59382abd31b0c240536d8e6a4db2af3c1431b9d579637884b2abc718d41e990caabc3044428d54798e6e1cf43d351e78d86479a24ad4790929577e36e88f8ab0304ccac045158f0e14549ba55dd90d2456c28081332b65576e09e851aabb318d499d55d78d5609529e6c6cb2799118e21d8462abab06240e855d38d9618f43b28624aba31b1430c51ada35a05daae7c0df01e521fe015802f0a3d0f76452887f07b9573631e87650f11572e3618618aaf30b5cabc50b1873242c2ae4c1392b0120fe0da883eab0f17c4ac355c7a21e03faae2c8330fbd570e22785a30b1d570610b8213004956fe25e9508ab7b03b428d55bb8a2e3f529c8c6b90c054b169c892c4ab73545c38c55b792620c02adac5090e914f5601183e127a942663a79098ab6715fc3468354aacb1d3cab2527f89fe49faaaac74f2aa9569e36795a6ab630f649ba55af839e0c82ad6c81102a542663b39098ab57016c02c8672ab531ac432186faab4f12f437d55a58d9e190c35883d9097a4dd49bbd3770df53d5609e8f54ab4715fc3438918ab0f1db448c527b836a49eaaaac5f10eca5552ab9c5010da208143d686b32ae6561c39087292b3d56860978a46ab3f1eb446588d11232462c3448358ab3b1eb409c95878876561a2d5c5ab2915566e34b86ab04b1566601a803104a1565e377839b0cd5565609781391459185e22d86fe896b12d4ac88616ab270f24ac852818ece4a02ac8c42b07c92dc635986b116e1563e269958d888a120aac5c72911f1150635f8540ab1301fc35d822cab0f44acab955858a9e2f421e3c3c708ad560e0a28f2c86ef083c168837706c55606280843f0afd457e367915ea79b18f437e5145a79a45141b151538dda454aabfcc052afb2fcc31c8bfcaaf7190c5ff557987320d9435091529bcf3ba47a681431bcd55de47b86feaae71404ab955758d62190c3025573887615faab8d493011d55be3fe952eaadb034c04a556b8da21bf20d2c1a5004955a620c9567809222a426555658ece153c3c54f979f2e3ba409e8f4c87f70fec01255638c6e300aab0c1210215557e0e79360aabb015c2004bf18c7a2fc2aadc257294e0a22289c257294e4a7a1e7c3cf0a2545868b086ab0b1d556614591770525452e8a581d0a16342c4350866aaaaf1d94365863d0c4a23ac3c455558f56140448b54ed8e9e53b2aa9d3cd228a0d929eac61d27aa06aaaa8c6bf0dc611147db84ad291e4f842405221a26e141c9108936a6f71cbc9bd554f91ce23dc30282230df955360e79539064200848cc554b839e1df499d83210c6a0c8c3c453838dd60a2c9c1862eaa9318d437e554581c6042a0c9c2130392064a274c1cd0325138e28784530b150a7627484e285374dbc9f6829b053a24ecaa28843007600e41375547a15a0d62aa2d3ed1276239c9ba893911ca4dbc32187632a861e1c08c946b10c643e2347c43f0d1e49caaa1c6432a834c0c9f6553f8e9a2efaa13c7ad284d4dbe36686b127da190c9b751838dd64cec0e78635230554f6372820b055a1b04145830b04a554ee10586c10d59160609c87bd0f761a1434187230b0154e6846933b2a6710941ff54f58db6026ca7a9130a74714249d155298036083415b5523a5da4fb2277c4ed09dd4956162836b24a94e16162836927092cbe3218b2ea61717e4985549988165262a3cc1db28f14aa62fc92a8a6b704449ad521b8eda486a758c7ad1d61548608c9528a7371074a90479383b61e4a16dd09d05b514b62a7852ca7171b649c5468b8d164e6a988c67f262145fe3a9917e9b5f1a4c6d7483f8da220fa498c1e9126153ce3bb9532a7530cc49d454878222521a23bc47508ed021605f8084a53b17dc94e54e988a653ca975c1d525d54d960ef9364a4231d9490854c783ea531aa48c4a123e951860fa9522a65b07d4996444b889653a22e8c5d129214cae0fa932aa80b1a4ca0253758d624dd2a29c69328c14d2e09f9452824b04949a5533d866a4cf2493c6d5124d4b5e3be92d6a5d307c497452f981764be297bc0c725ed480e3b49202923b1da448e490f8ed2243a13bc1eb04ed240e3b98902a83f02e4152941f109154ae064952aa91f01c4a4753e1883e4f82a1bc0c9286d4d262149406a22b1dd49a45103883e445216ac03522050b4e16a82d2aa6f06d419052a1855a4a82330c1330af906a616783310351143604d86dd070a44c449d8843114209bc3468494814b1df437483fd0c66071c96b92b705ae1ecc2fc92a90cc2143429e91e3020e113425b80a5294554d62188574aa671b9c9a485430c6546860fb91a0aa63) (ReplayFast.packedGroup 6 0x8c412086acacf31bf437d952f0f0d4a362d3928ca5770a6495d56778d520a3a487c63d121d57d63a795f4aceb0dbcac4c201053256220d2c75d034954de2229536a51f17e494742ed81e20dac176554f8c86553ab39c6df2c790fee1fd8632ace304c4b0d87b6a30f1bbc8c3566f80a60b02b36c2df06bd59ae094817e96df2dbc9f6528f8a124a3ab31c51527d948be21b86fb245e123a109c5090b26598c88841cb8426072ab34d4a704a9599e4398358accb1f64a9756638892167ab30c64326e64dd269ec4ff0a9e34f448c52078e9e481a47fc8ff09ee44dab25c6cd226d4a1e3d587b712724a1c49b555189aa5542ac5c36d04061ad4ac552fb8e9e13fc97d55f986fe2452af7c77d2bdd57d627f95f8abc70e2cb2955df8d9a568e3b187b6ab3f0e049f655378dc613549cf93e108f95066162820303320d5ca0c82eea9ef0e0c9c253f983320dbc76647f18ece1fc228ec54f09fe1d3c45788e527f21472987c3810db6081498753f9abc64262973c383246a430a94ec50925cd4386097838327f244c23f8c74f09fe153c3f891a697c7246446585788a2b190c2f787630f521d3c49d893911ce239428a891897c30b3c1988320978f04e43d692a52b3e568c4364b87a7821a7ca7b4b6f926e42b49c24527887e577a0a9c15317d61d8c2938b29170e0df41c58b6f16ad2e1e5c38a9a8f071404078874f058a04cc1b587830afe1a3434390e106ad2e1e5c3815317d60e0c1c28b5722e62bd25c3ca9b17c22d5c2938b2902a62fac3b187a90e9e1e04b30893b127224dc421914917c62e1c2b58bc709fe153c69e82e2970f2fac8b98af50db64eac5648af504021dfc16b835f21662e1c04d826f075e54da5f1ca31252a2f4a5f0c5271652054c5f5876316df28c454d9661215e4952293c15317d61d8c3a782e114622dbc1be838b07222d5c57a8a9b0db608140979663226224e449b893d11762394856881721860d64564872b03522f8414d8be5253a2f1c2a790990a4e18d431c83ef17c61df4a73529d94622a6c0978af51f6e592a5b7c15317d6594c5ab8b6f07062a6a5b7ca9b2ca62d5c518833105c2054c5f587630e9e04bcb31929d15ea1b6c1029131127624e449b88e7115e239485690c306b20d54564872b06ce06a45f0829b17ca0ae41df816529ea2e1c7db8bc72aca57d49cc8b6e9f6f42dc2d68fb70b3d4a760a98beb2ca62d5cb318a3106620b3c3b1874f2cc224ec49c893711e22394856954b21862f8c564929d03522f1c5f086392131598eb0e8bd2ac9759745c3529d8f620b3c284877f253a0c84b258be0acc31eec5f5565f8d42095ab2ec09b02c5596e35e90caacb31b0412a565783920c82b2ac747262e114c2c9565385ae591c1b983310e5e51321f0c3e107a159463a78559064e1e2ab27c6c72c9b0aa412a564b836a49eab24c1c92ab158ee36c87b6a4f718e448e522ba56e48ac9db4b278d82095a3f9c2b90d82467c1058b268c4f18e495944958da6189a0cbc38125a1054e3bc87f305ae0e649d587cb15922f9435a81532c522e1c3678197178e58ec3738a9b2a9a58f457a884112160a64100809b24f61bf20cbc5af2af1054e3f987810b324b2c5188b2901e2054c2b58bc70a9e2cd478e41538fe64eac5648a3125962ca41b780f117a614041cc874f295e2e1c7a288cd1196234442188a111ee22bc42c88110a36065c2ac8bd3073252bc5c3843f0f962f9436793ab159228c49658b2906de1ad44d18a9b22e604c457a81530532080404d81690dfa12541355647a7560b5c1b9833106422cd4adb52cb86e64b2ab07c059021549ee93d826a8fe70e4c3bc87810fe658a45ab8a31170e1f2c8ec856b178e58ec2a78a9b2c1e04bc57a837f1ec959160f193eaab03448cb2051d9a7821a7cb1847f3a3b22f4c5ab8a310a0204ccac08b2906d603c458a8783858a1d3c46588d1119e22bc42c918b0a360bb41ab87830d121fcaac0cbd316ae28c409987790f962f942cc8781059e0cc419095810ad62f1c2a78f72ab0306d45e98b57146204cc2cc94af170e2a6cac08f67119a0dfc4788af52ba6073c5f1563d8ece153c27f88bb11ca149c9179098ac1f1d9c2a784ff2676583c31a963d0a4d590e8fa964186fe026c73e563f84160aa4aaf563da6024262b1dcbe5170e2f1ca768be2ac73032c055563783d60b02b1ac7330bee0b54181512b84060dfc14c9272961b44acae44a2f945e2c32b19c5af2b2d4c5e16c9316964f4c5412b4b138d56114c22a9457004928be59384bd162527ee4fd83d9145d069625a81a4ac6314242d78592ac5f04f4780562d806a00cc184562b8dde4f02b14c5b129154f063bb93c0aa8b046caa25141a282423ab13c659256d208e16582c90fb2208c0cd562582724ab42bd52879232452494356238dc6135438c472d8f521cb2ae0d1752b821642b10d09527d957de3be91bea73f1354afb9610a6231ec437290f48e5b4c443968919231624e49cf561fa29e555449b53118d124c42b0ec139255a2c52b0dc4f71629586609c92ad2b9154ee372953aac2f565c2d89538ac2b1ebc37790f4abeb1354afa4fb789aa3edab09c6590e31570628785112b821ab2b08c6bf09aa56328c8d1911629583e1f783f1211a2f8ab06c4d5088a1202b05c1b52ba547ee8fd8f44ac13053c6d347e18982)) (q (ReplayFast.packedGroup 6 0x58c3ad86d30d9a1b6c5fd96c115f51a3e3ad8bbf02c609a42f7875b0e6e30145c986b1112e2d84556927516020dcc36787a9070a0ddc1b18ad103fe0a6434748978eb6586455645ab8d9a1ef20b1c5ab2db209a43ad87350e5e2efc602889717ba5ac45f383932c522e4c36781632c562f3427f854d2d82538c5ff41638eb61cbc5568b0102c621165d98b6082c71d6c39796291726026c1bf820517c206d41378845102e56840b1489784d21ac43ad8aad177e17bc3d5889717261b3c21f96d3160249ac1c78b61040a2c32935c6b10bde55cc367926aada71b3c3e6839517ce49ae26096d2912f1d6c556872f112e489e1c9948a912f1d6c5df87cd17ce14042d98bcd0a9a47f452345abadb209a43ad872f177e30145bb86b10b562c0444b8b930d9e12f421b85ef0f9a0e545f396d3244e2f74b158bcc912f225c21d8bdd072a58a244bcc050f9a0e54b6d45ab8eb63014b6c875b177e09a45bb83d90d622ab42d58b9324d6227c44b95bea4d71d6c556926b2ae71f345f345ab84d21d6c5bb8bbf0e961cbc2c58bdd087655cc2d596dba95e2f9c5e684c5244d55ce1be838f2ae62d822c5c7cd0e6a167c2c556d98eb63022b51c6372d455b4e3d5843f1e8a233445088f9092207fc04b910d16c208141018b01230e2b42889c10f222521a68ad88691d6148ae3a5873524555b06198839123e5582e21281f50ce555462248592a52712042cf5219872644528f9c7370e5e56ba5fad3e321192f2646688a12525125601e803b09291486015802f0a412ece1c5964697171f340a94b598b8a170c08a80c528f52bde1c7910d0d421f1a4d5d6c10b2521062ca90c68fe714dc2b542698eba1d6c3a5872f17662fd43f981530aaa26ac5fc83930f962fcc1348af717c206d40e78bef0eca18f490c95d284d31d74550875d2c162fbc4d58bf90e5e2ecc3ad8bf507261f2c5f986d12aa21f1c3f981530aaa1cdc5c58bc92c7a210446c96d92132559431a83230c5e06d4aa291f316b208141bf82690df25b4c2e451f386e64eacadb4b8b8b664f045c58bd509823d148f99266adb324a449088a1116e4a045e485b327822e2c5ea84c124cd582e3ae875b17ea2ecc3f9815313562fe439783930f962fcc2aa874b0eca18f43c3892917c223c4b0555518eba26ac5fc875b17ea0e4c3e58bf30d421f0c37386ef221a2fbc3348af716b22a8431e837f20cd3ede1c99628935f42dc2cf8fb72aa126ae3ae96d915ee1b6c3ad8bf50ec62ecc3f981530aaa26ac4d782e10e964dac3db8939127a23943f191710f16170c0f38115018a106ca3d56d98eba1d6c5fa876317661fcc0a98555154249d45ac83830f7624e449e88e50fc6205c8b8863526762fbc31e8bf30dca0acc1c896d30b92058425c809727d21c62b69c16b14711fce3ae8aa10eba578c5ac96d317f22ecc3f9961d17a91fce39a968d0fe5419622785928fe71d745c596d915ee1d6c5fa96d317f21d8caf18b5914721b6486e8acb07060e44198963f06f20aa43f983bf17de19a45f985e50c7a4192b6cc75d0eb62fd4b698bf90ec6578c5ac83830db244c449e8817147204bcb2e56d38eba1ed4b6956d794ae0a645275415abc62d82981d2ed21312eee3b193032bbd2ed60639644975f2ebc5dd863917692cbe5979414adab2ef45df864317655b4e3e68bf8910718f431b8bf48cab220c32a56d1abbe131486b56cfa11e4e5496356cd8846100a2c5c44f0b62162ab65c7710f4d1e6e366879b22c92c9e15c8b26ad931f2c2dc52218d9a4882866c4bb21995b1e3b987a6ac631124b18409d80c602728d0c429006e03348d0479d8f3a14cc3a440f78226037c07b56c58c6a1862b61c7092925492e10a924aad8301d404956bf887615f2b5ec13327dd59a6372820b055a59a28dad1b526955aee47b886eacd359a414656b9887623e22c0c3830b01189e35c8626ac6b1d14b1a46098ea61822b0bd6332c2d43d63d890f4a7ab1b0c9ea45418f621502a90c1e72a41584e35e9612ad6f1dac56a528f8f624a3ab1fc3912c7d4b1e3a992c6892b1da424a560d8d7e5832893c753224d54fe3a9953e89d30b6427452b38d724aca90ac74d24290b8e3a882e2ad6b18d431c862d18055ace02a8672ac0f1dd4b0356b18b4a46eab57c36915a55ab62fc86df0e32524c15c93d8a2f745ec2e156a987b25aa232cc6590c315aae02984f284b7456412d56798b42142422790b7276e176c91d47d98fb259e2480c43712015aa625d9508ad4f1ac49cec64327664e74b5253bf8d9618f49df56a58d9e130437d56a38d961bea47ec43711f95a86552863d15514efe9df917086a308141a8515f8d66457aad4c6cf098256a2b4fc3c507cd5a762a88b9cad371b8c258569989821bfab4bc4c50d661bfab4ac6cd0df55a4e3d885f90dd643d2b48c4c116e9584e36f9612a75f1c6423e8635275d1f9637187e4a9e304cca78568f8bde1adcb43568d889e5a2e2d18592ad131a7c24256878f5a1b6c10288f8ad0b1eb410186b511f14ece3a693b29617131458545138416144ab41c74d0d6e181255ad683156a0dac4ee568386d20db44f556818de24a7a2c0d1f1215e1602b3fcb2506f22b1ab3ec20b0dca0ab4145524f897a2dfa07bd24f01ed24bea49892eacf71b8c35f84d507661c6256ac6d9226109061b58ad48463) (q (ReplayFast.packedGroup 6 0x54a1a2c3450706149c304c7d5155114be28f936f2a864dfc2ab85591769149e28a95de8a432a24af18b4f0706058c4c789930ec609a4170874b0a422ef428f936f2a864dfc08c8419176914860db87d51751147e3b195df25da4eca286d06302b63a4a0dbd5e30a42147c293893d102e24e447288bb127623dc45082690eba1d6c5a78609036e2ee428686df0dd22ef4b6a8b7f0d625a92286c1630ec61cbc32a86350c5e18b40da83ef0a1a2dfc95b8b9d0aa214ba32ac2050db60e0c4c7899302c61d8c170874b0f121e1c08c855b0caa06d43df892503c602649f5465582c615445ce872f0c660fbc1fe8b7f0136124c2e08160836f147c293893b1272239449e88170a422d3c3048383131e264c47881630ec609a4170874b0c7249ec90892ef0f0e06dc08c840f0652218c8b5816f01320582304c8f102c609a439b872f15d218245dc927b242206d4191839106411826b608ae88a43147c293893d0fc624e4304816304d223943b191710c9618e4324874b0aaa1e2c45782e10caa14845ac96c112d919560b1855505c22112304c51f0e5e058c293893904d21d8c4728555276645c431a86390c120e0c3a5878b0c96192449e87e31276210c17086db040a195404d826f007606d444a862f101d2256170880f05c21b7c4db8b588cab09a40b1851f0a4e24e4472876322e218e42aa93b30caa225436f86e9172122565fe86e3171d19560b182690a3e149c49c88e50ec645c432586390c921d2c2aa878b127a1f8c1708655108b26d4407c9b116b1195639781630a3e149c49c82690ec623942aa93b322e218d431c86090c9619243a5878b127a1f8c170963d0c5e06d449280390caa26545ac4655a56e26145ac46098ec62d6c5ae86df2c7a18bc316933b16a206d41f78ad9256e14345a5452782c61d8c8bc87bb25560e0c5ad96c115b1147e0b187630a3e24e449e87e311ca058c13482e10e962a244ad895f0aaa45c43c586490c962d6228fc1630ec645e43db86db154a5b0452b44698ed6289221ec54d25b510e61bf835485ff0ff491d92d702121132156c2050a4d058e3ad82ad18121f2c0b142ad8eb61cbc17f8b01055a0df41c0964716c10ab63ad94150eb60bfc5808aad087a2f343b592af127a205cad082ad2cba2e4a156c75b05fe2c04556843d179a1dac9578439055a2f7449c88af177e11a42ca8a4717ce05ac924446982c6135422486bf0eb62efc3a58735216a11f45f383d308d10ab63ad82ff16022ab45df82ad0a3e291a21ec75b0eba058c15682ff08722ab45808bbf148e04bc28f8bdd274610f45f38b9302d653d487287252a8e205228fc12f162a2344467918b127a247c39292ae887b4e8c2d689ae88731d6c55682ff16021b6c1568bbf138226f413485ef05c21d2c5bb86b72b3a2f7428f8b93148e10e48598bcc88731b6c3d485ef0ed613fc95790dd127624e4473968f12324b1c893843d08720784411446989fe11a228fc4372d1e119649d92aa86ef037c16590f685ff1d6c556875b06ee2e4c93a8b610706058c17f8bbf0e6658645ee931115a2291c861918b127e45521bbc75b24ea2d845df837717ba587455643778eb61cc439982ff25362b4493a8b61155a0ddc8618a4686ef1d6c0b182ff09aa2ab413487310e664a6c56886b9088a1afc93a8b610e9621bc43888e7101e0ddc31a860307a6583423e807d0b2a2f9c523816b025e0db40aa4377a31624fc1c1933b229e2ffa17fc75b04d22efc1568b7706ee2ab42328b9324ea2d840b189c1137a1bcc3a587330e620bfc5ee844f2a762b44b608bff0ed21b4c86e8a4688d3153428c44658d6e1ea42f786d9086e1f9c47c88e11276449c89886350ed24cec5ff44618f521b6421b931286ef1d6c93a8b6107062ab217fc43b0a021adc1ec87a90bde5b3c847917f119a232c473889911f222bc893846508c21b4c28f81e1083603040898654855b1d6c1568ad104062d84100927516010ab61bc81630eb60ddc58082ad0e621ccca9d86e50d822efc17f8bdd0a021a3433e81ff04d21d2c1298257032a01f43048b7708d2547431a8579272a1812304c3d9258a4b1a1bbc75b040a0ddc5b042ff8eb61cbc42287310e66058c3ad82051602080c568953b08aa0ab498886c10dca07fc3ae860905fe59a412a808f0386073c02b80d50cde5472304c75b02c607fc1028b0104062b4439986c10e6254ec5df826926222ddc1ec82ad0d1a19f499c8257032a01f430488e911361192347c82910c5058e3ad8163177d097e2a68bcc82c71d6c57d868f0eb62f740b18b0d112e1d6c134825f16ee1cd4420425f8d9a1ac43d485ef07b212f421b95bf1202225444d9095113a24448bc848f04be2ffc1f7908d1601225e36682690eba1d6c3a587350e5e2fec49d893911ce22bc75885a3216a46ec5bb8a4707b2449c31a8637112e2ffc5e686e909fe18b428f93e10bca17847e493df0292529c7034eb18eb62e4a5fdc75b0f6e1dac5c9875b17f659e45e64bfba2f21d6c5ff4b0d8eb6301257dd4eb02c51a3e0b1875b0d1e53aa44bc6350c6e4adc5ff468f82c61d6c44b8bbf2bc62d843478bff0ed22ab409c83832c3644c2347c75b0d1e578c5b0889702c65b042b18b01179a1dac5568381226224dc85691491d61158e374875d0eb61cd439785a7276e0ff42b19222912f) (ReplayFast.packedGroup 6 0x9b62ac95e10f1d01f603781630e9609a4290807d16f2055429341618eba4f841f6826c82ab449c47389290aaa45c439191f880fb01bc0b0862d06b20f4c273807d09aa2e540378ab102c6054c25c81850a421d2c2e188db11b2235c46a88e7115e2394856881322e21e3c39187250646146c076865502a918960c5821c82ab01bc525806f156207fc29082690e961cbc0aa8ad30d7218140ca830106ce18245d98b628c1304bc1ab4155841e082c5b18b03025e439203ec06f1562058c316835907a6139c0c2815302c21aac35f852104d21d2c2408a4b02d601f43c392cf125501f60a98a4b02d6061439185c511b6236446b88e7115e2394406851b0f1e03b4191807d0602065411c86050d722b4a03ec07d06ce0554097837316c50d660b187d5030a054c0b0852100de09a43a5835915a64e4447488e7116624a4a83917086b32ac40ff820f04162d8c5818a4b06fe05ac0979185215a22b41ac872b0a310a6e3b293c282c301bc30487330e62543c03781630a821b2436f86e50536054c5ca8c0316060cc40b0429b80de058c13493a3172a300c14d8bd082c301bc558809b02c61d9429087370e5e45c4494892111e2204c31281b506420df40b0865582d6292a273c6bf09ce158a316c06f0c132ac40b18bdf0faa14040a9818523fa292a2cbcf4517bd158e224859508f914be355847c8a43058c0378bc30ac606140a9872f04d214bc1f78643180e18e460189c3138e192c32482e10a422f443b39673243a236445b892116b25592290c73500de09a40b1863918061cbc2978bc30ac6054c31a8643180e1d749f081850b2e2f7c3048b950c5a14842a195508c5b01bc5e182690d6e5aa425d917a8c13058c0378bc3030a1b7c13487310e5e4adc5e887670c5a48c45bc45978e5e1b7c0378bc302c609a43988609172a4adc5e885970a4218b635f84d52d5a5832304c5010e5e46fc36f874b0e6e3d1446388cb22b6148445788d50d7e146c2e180ed09721c641dc83b3057256da2cbc54f0ece48c22b1c16304d2190c03787d5180d14be31c8643180e300c36f96b48a4301bc5bc851582c62da439795e3168a1f340c286e70eb65b041c98adf222a1fcc28a8b6d2c524f04536958116cd14562bb859720ba0dfc53644f7870644c2230c76308c106de0db914e892b0e0452b4461aa464eca1a4c63927410d168ad9232859b3d1427b963a836f42ac90341858aaa054a070d24f16d1026635c90be80df18b429083450a0202640b1876304d21d2c0db897b12ee2d74aef86b10d9a190c28f8515177624ec49c89370ab2239c47b88e522924dd43028b150af20f540ef818500de03843ec41b782c61d8c1a48521068a02640b181b704d21d2c49b9149162a14042bc86830cf617bc3b187a9127224640708f45211e24ec47b88e705c20b349418aa8859b190c28f86fb0dfa18142ab80c70996061416688a48693577c3dd8aa9070a49d457e43458e9609a40b18521036e054c04c862d2bc62d745a995df0c86147c28a8bbb127624e42a7872b11ce22bc5a8939927462d1214dc54f09fe5382136c7350e5e4de20afc5a7245502660b181b70a42054c3b182690e5e057c04c8a5707225b045f08aa5036a18e4369862511de24e4aef860881330e0c04c92c302c502660b1815f070609b40978099036e14840a9893b126e239c47890ad06aa47c4861835303fe19f4104829b04d2058c32183450faa2bf21a2c16304d2190c3ae96c10faa55f214dc16304d20b843a591270c06181401783d5032a0a6c24a927b03aa208a14dc73505362bc44208ade85375b045668b7305521b1c1bc825284db058c3b182690e5e278c1c896c117c228fc0da86390da6189489f913082bf02640b181b70a42054c3b182690bde1cd436d8205070244c449d8937215a0d540af812f2b2a210450286b72d1e118421a968b142d057e134816301321d8c1c086db226224ec47381b70a42054c39a89d721a22a5c4208a6d2b62182204cc163036e14840a987d504d2058c29080990ab2147c0b18521013215642978269036e054c1a2826c813314bc13481630a4206dc0a9834505c21d2c0af8099053609b62b1893911760d242b1893911ca058c3b1875d0e9655f43c3409982be14bc13481630a4206dc0a983450ec61d743ad874b0e5e4dbc4db8563127624e4473884311e222ec47286550cd22ff4abe927b240e1b4c311878d036a2dd40ec8be107222bf4940820504da2f2c939809917223f042d384d32101195613481630a4206dc0a983450a5e4dbc2b1893911760d261a492811795057e297826902c614840db8153068a1d8c3ae87350e5e152c2a7815f26de2f2c2b1893b0692239c4788bfd2afa449c369862316ea0fbc9d1854917b6169cb0c8b908ac7058c3b19131255e1b4c57e96c117f9057e0b185210a9e1d2c1708269036e054c1a2829b179614bc3b187bb127624e447888e506922ff4908920302bd0d2649b9149127609a4b60856315fa2e44ae48bdb27462dd421b968e82bf24f440b893b11ce153c5e589bb136e155c3c290f9224e218c5ba916b2746030c05c8bdb0272057a14dc7632bbe1ac436696632a864dfc49d834903c643e4063954f0536218c42782a08a5f09a40b18521036e054c1a2876305c21d2c4ad895f0c5a14bc554462d82c606dc29085278faa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec435184552bd9162e3d895f10b25156627f876b0e59155e0e692f281df143c288869701dd14b628092368873081421c452781aa43c228dc5f90bee19ba28cc7b1125d1456319862f079654ca1acc20b06b10b760fa81ac84330b7410c836489cf524c04644bf835a0c0a1f6c6d522490f563ab80f105dd0d66377918886931ec4ada42698e561c8c1c0887321ed088684681cf09520a220d2c18517d215345e7419b80de00d4019830682c701bc18182fd061103be22a844903490266319960b0c5d01be0cd8163013203bc2a787670e9601bc1ac878680df01bc3e580ef02c609a432586490c8602642a7806f0eba1cbc170957d069226dc4dd86e72c7a0fbc3e688d902a62d64296419b83360fb4037872f1f6e1cbc03782210dce058c04c8735097e5ac40a983d501dd0886077806f0e6a12fcb5881630132054c134872f1f6e088225fc4bf02c60264077854f0ece01bc134874b0b162e3c5b3863926e6481a25fc163013203bc2a7876700de09a439786e7246214521eaca7d2c7a23641ea422194fa2e3c31c8221142d0f561ea8a1687db058c04c80ef0a9e1d9c037826907da22dc49093b30a310fb60778163013201bc3e681530ece428a0cdc06f0f96058c04c806f17161d2c1348163013203bc2a784890ece01bc39796a71552066c373963d11b2290c1eac16b25910d2631a86432c0e55f20cdcbfd00fa2e420aac005033503be0b1809901de05540a940ef80de1f2c077834907da12fc04c806f02c609a4170874b0e5e2f144cc8995179658a41ea8b82897f058c04c855500de09a4a57851b097e58cc3e584e6897f146c03794af02c602642aa82690eba1d6c170874b0e5e12fc33484e70b5e2f8457b81b50a4e2e3c5c887652ba623ac9d945278aaa149c4da89b107aa2ff2293c7650c725a9c8338afd06fe2d72273cb8517b2139c5ed451b80de52bc0b1809904d20b843a586e72782267c4cd8b8507aa14663e58bda87db0d2407781630132155403782690e5e0fb454b8a9327821b843738aa9154a139e3b296a687db0fb454694af14e90fb6b148a7c87ab155432183ec81df01bc1c9809902c6155429391fb1e8a456c46a91eb018a130446688430a021d2c2ac88af0a36043c134851907aa0f5c273876510fe2394445806f05c2155c36e856301de026c01e83f71122223443287dd0c961e3c0ef90f92906181433e826a8ac71f2c554455780de1f2c1988bfd23e62bf2293c16301321554280855702c602642aa85010a4e01ba2acc0990a02058c2aa806f11963d14293855794fa14868fe8a1689cf0264280857702c61554037826905c21d2c45788e50a3221fc8b8878b07ae18d431c864b0a4212247a2915b11aa16fc2739607222a150c2da452182c602642aa88e504d245c431c86350a0201bc2908527a95e2a4c8fe8a268a432e0c5c796070a864452273c9b516b1130e31c8926897f1f2c0374349872601ba156c3a5060105563e6806e813301bc3e682ad00de1cbc04c922716fd026654482ad2bc62d3c037816304d21d6c04c959715d102665d484890f5a263c4c9825d040a026c36e815516d20d245ce80992c622e821a4c5230aa215ac8918e90855b2ea4037816304d20d245d085b10b5e2dfc5ce87670aa25a9c3e58bbc82ab17bc35b88fd23a102661bf8139087e060c04c886f119a055204cc16d01361b7421f837f040a1eb42f7884311420ab404c927304de499c35881d7097e28721a4cba92bc62d3c03782690eba1d6c3e58bbd2daa1ac42618b9d0b662dfcb52890922920d22261c75b0eba01bc3e596d502c61d2c3b3855102a20d6649088b722cd0d26b5e8a22830704e421f90e5102a452485681558afe1cac87b407d8ece0fc436a834880df01f40378bc282a31d9c88240ef81362f247a240998bde0262042c6c1254101f6290806f02c609a42f782e10e9601f460389c713861ac40aa91d517be02142ab855901de1b3c21f8597119a239c47b88f90c0a1bf437d818303ba130a077c06f02c602142a78bd10ab2155c2a583590b7e09a403e8c070d62270c4e385210e961cd43978b950b4e4edc2a48c0307de1d94365862311da23bc47888e3121624a4ad886050dfa1bec90881df018e559a042c3590b7e01bc0aa8bdf0a02475455889c3138e01f4603852102c609a4170874b149604c48fb8b7909ce2e540778085125242649d98bd10eca4a3460140858d6217bc47386030c0a0f5c04240ef8a021a0c365857f1806232c94688e521322f42042c8f70262140437e86fb03ba031c26588a51146209c3f687f50306059c07788f90a36110c45a808510220542273cbdf0a02475435889c3138e17bc17086cf087e3d1427388cd11961e3c47388f711f222bc30186050dfa1bec0c1826d07ae077c261c4c3205d139e49191490b2d0fb635896a50982242c488888b11ca1f8c30186050f1e17241eb81df02da05bca3d415582aa0d6603e875b0fad08860b5909924b24b220aac15504d201f40378c070d6214840b1874b0e6a16549d190b517a22e542a7876729da42643679661180624a449083d311ee22dc37e86fb243a12e41f78563211a1b1c0b0cb0305322b4a0aac26900fa01bc603852102c61d743ad874b16f2449c1ec81552b4a239c0a98b951252168c84c8bd102c259e433490748307077411081830335) (ReplayFast.packedGroup 6 0x1e861898ce5037e20943c981f7199e308c3d083ab1a3d07de0fb81bf0fea17dc2fe941d035a4ba417a821f1846347c0a7945119211e8611492ea8f2735342fb85fd018e02ec0608cf9188e308c04692e9187a347c667821f25d514d62048534837f0c4c0df471383f61e9444d45358bee17e46a68419238a353c3d29496857717dc2fc86f30df235543d08668837f33946a983111a7220bc2fb85f90576011408781131962353c29a947d1a9600640df8d550f4a10c4a4b41bf8f26188462381bf01964d4a15dc3111a7220bc01585f70bfa0aec3898ccb1aaa33146868e010302333ca0e81f3035a0bd491f8d1f1d02311c05c80b51a7d3a062fc85fb19220d1c5ad86211a9612a42a184069c034d9c0de81b9188e188412e80af0952352a665c2bb062234e408f803b105e07ec7008ccf03024d9c0dc8c4704ba09840548cf9002201c4a518c230812332c3f44e0183f617dc2fe80352886017c44d84091a9a1fa406080c71a7f308c9748cf88e27075c0ed8cf90e26355215dc11f0bee17e402b8d3f03aa075c0ed8ccf19f2355415d92129a7f02cc02b83111a7200ec41785f70bf21fa46628d55292e510c3d28ccf1a9e060420c93671a9a033c6234d0d8076076c3f44ccd80760c4c67247138bee17e43d08712999703048718d4c998b10245b98411157b2af46a54caf8e8a1ccc11e83052619320e42e832898d717dc2fc871298b30924a474c3d80e24f62046c0710119300611e887f1a3e087c0a680809333346466d82e51a6d24a634d86a5125226625fdc0b7018630f25fbc6390c6e30125f8c13d22d92fa62fb85f90fa61f543344bcf9a7e32ba5e4c14918292cf659e8bb594960dac5b14a7596c65abc59e49e194ea27825c7cb8f19652ece5d9841d083635825d9d2f11ae12eae2fb85fb28012e3e651862119812dce20b841d1a9d2db66118c290a2e303a5b4d40d18b50bde17b89d296cf17dc2fc842f285529d65b1836d149525ee53a88b5829204fc62c487f8bee17f44bd447388e60ebc2398331167a507445a86a50bee2d4485c887e96b350741294b518d4a1a4c8944b0d982632941128ca095f7098c6514af783de074256fcc83190a08946084a759e52316a4ecc4310a3527060f5909c936b055c4ec48d780ae015428d447388e60ed446b487f93822d8a239c4730e8a1ccc4da887e937b077c0f18cc490ff21fc10f88d7136f1a9489d837a90ff11cc399887f167a4ea4569487f91ae11cc170887f136d2256159889490ff1d1439c837d06420b842398a75116a437c9ff93f303de1f443ea87110a3610c443f943328ce04f40ac89d8936f437c1d089af999a34341748c6a91af1d1439c88b5135e1a9485c873308e61d14181869304a62b4c59e85f716c626dc4de447394ea22d437987390e8a17dc2fe88d7261a06bc0d8830b281e074c10f83211a32341c1d083a91a6e33042398115109a2184a2d832891af235c3a287332899235e39c87450bee0de416a88d6959b1ce439987110f4d11ce0f180c3054d0f9e23983e6857717dc2fe803503e20aec0d64abd8bf217ec29c8402951b427419049af857a0acc84e89ae94eb22d42fb8bf90bf2300c31c87d1181126eea238caa916b17dc2fc8c07116a2616ab18bf8916b26144dd88b505c21ce43a285f714ea0c8418590df27fd29d61c58b63074226ec45a8d3706d6292a4ddc8b505c2261439c8745281e26ec19083a121be318a4e0c9b715a626f61b48cca93770b84a0789850bf217dc33481ef0f3e1f4c3368beb085e437c63183b527e6225ca1948b5916a2cf44c287450e6651343a285f70bfa1ccc1bc82dd136922d645a8c070d361a942fb8b3d06f22b4c4dd8d0705322c0c1c8828b051e0b54a478cdb044a30c24ddc9850e8a1ccc11e89b5966a0c1a45ac9850e721d142fc85fd0e662cf41828303136a069c45a82a903a226ba45ac6a521722d8c4e28d370d2617e42fe8d0704ae327c1a38d490722074458188b501c601c489e49b58e6626143a28303180e1ce42fb85fd15a658d40d6832103e20e446838299160526161d785f90bee0cec3348c07130a0cc4a0e8cdb0d4a42e469b89b5074a0ee46a48d07193e088c1a38abc936f2fe40cc8ad2936b34dc352869304a62d8c1d18d49068e327a4d8c2e926b526be1d38320933f0ba466a4173822a05cc88d499b86f206b24ccc1ef2139265602b80550cd926162fc89850c8618dc60049858bee17e45f88bf6847b17dc2fe823d12f707c40d64977a84635da497ccc128be3292494c31b051d240612b81ac91fb335c3008d5091db1a8c2fb86930bf6109c475c48307d523a66588c23192202f408791b491c7078c8f648d787420c8246ac0cb051d231e62b8d4904ca341a45ad42519e122b617382e91ff92296a5088a3885a13e243fc87f17cd226e217851a912f2cf452580f1178505d605e810f029205d244ac6e523b521fe0a98baa90e710b48d1484582a62f9a411c6912a49205e4a7836f12e520563b1874f030a0d149e44813a62e4322408c4d3095d203e28493ca901b10dc9c547d98db2568a3c7c6c5034654a23c6c08f012a1b04a49475da08238040a78f0a8eb70e4c3354731858a53c2396c76b25a11b868a493ee8cab05246f9464982ae3a02316c4452bc9180e8a7913f123917263b5913087db1db41f6459780de)) (q (ReplayFast.packedGroup 6 0x88c618814f13b50ec62fc8b2b07622fdc3218b3085ef23b40fb82f70006313c9a48c570bee17ec5d58b9b181a30d45058147076a310a4eec7d10cd923b65b9800283ef0bdc00185f70bf630dca608c01166a330465a841b18b623b460980c113ba07dc0888113194e468465b41f783ee32841d18ca3007633040f0802d0bee17ec3f487f518fe2824a6149dd91da07dc34d86a50d2624bc38c8b0d04aa2772504c45907d52776609897b13b923b6a538479197107de66081f7194e079c6008cb508361ce42fb85fd0bf61ccc9a48cb70f4e04643c288ed25d208f443f8c131956087c1f593e118fe030422c8cb3028e00f404348ed8d361a4c4978719180907de6608c01196a17dc2fe81f3283a50f40d682e105ea316c9a48cb7022632e40fb8479294d07de0158cab043e106c35286931826095c060814f265234340fb8ca2876317e45998b2a85ef000c17b83b111da000ca0384270bf2122488185fb0bee5304504934914171ce43998c6d29ca4ff2504cd69091a357a476c5f90912440c659848d11d90ec617b83b10006300400185f70bf6530404b869b0d4632c42588d5f0bee17e45088a0f0c6e18e450987d114290ec617b809700061a6c35185f70bf20fbc1d888ed16e630042588d691422283c31b8c6d14251c562fb85f90e2927d6207951e91db300465a47158e2a46021d8c3ef05ee025c34d86a3097212c41d8800326920fbc2fb85fb298217e450885f7141e1ce43998cc1171e18e450a83130f4d0ec635183ef0d36025c25c84b105ee000c1d888ed1ae653f406885d902fd23b623c8b7313ea179425c8a0d18da131450943b185ee0ec229ac483188d0ec600183ef0d461a6c04b84b909621ce43a1811d280e4d24504805711da52042a48a0b1ade15342f28a0c873f1f142dc42f780060e7c17b8cb9075b17dc2fd8b9a85ef31fc01c80970e721a6c35185f70bf61ccc609802912f602d40a39349197232ac65b8bab19620bdc7e58cb5096232cc1f594c1194e1e9c2468459198204643c28b66873f2e2459a8003187a32441d685cf073d0eb663d814318590e7e66283b10e721d1492e83ad073e14d2662ccc5028a050c60f4cc5981e051c6334cb18bee4f82648c003187a501c02b805b2902326a636c69b0d2653ba5c4cc6d1712000a636c0030bee17ec5cd8d72988f17dc2fd83ea87cf17dc2fd842707cd30f647694069847359c2468d5c9803109ca034b8d825605fa5c4d4070bb245625b9c5f70bf653025b3c5f70bf22e345c486370c76469255ec5cd0b3527fe2fd80030bee0faa491c37921cd23a6351869325252356132941e913711d42cf47ff885a513a001c003166a31b23d2c0e322791e862fb85f913fd1e4ea2a90e68e270b8486f430f8e2219a204fc4752a59018e065817e8007027c001942f00c617946a84063861e018c39c87450752497429ac321076f1a6c352909d07560e4446a43ab823a05fa187c3bd013e50bc001409f80c6343c07681e303be33e46578cce8007027c6a683ab0006201418780631a1e044401585f70bfa14d467c83b7199e324406f80f305c20b9c185940f0362347c6728d55043e09246868c230fea02021dbc003100a018c1db8d0e8a6b018c68780ed195e333c1dbd48719210eae06380c519f20ef46584003813e35344148003018e02ec3c98cf9188e33941d1c1eb03ef09e484e40038056027c6a6830f00c6343c088916b0076339400180631a1e17dc0fb830b199e0ba44a1430f881210642068abd1a9d07de170935a813f324406f80631a1e027c17081f68577048429b857283ef07dc9ad409f9922037c0318d0f0222027c079880710ca07dc194408180ca02fc040409f9922018c68781f7022203b401585f70bfa0ba41738ccf1a3e32bca0781b10616092467c8d55043e339461180bf0076514404f87f683ef17dc2fc81d303ce078c6aa8cf90e2a10bc33641bf92461e1a0bbc11128e104a62fb85fd05ba0de4a07409f998a1fb2031c129196206fc3fa8c9100c6308c0a1809f076e33e204fc0bf013e5142094cc9100c6308c0df87f5021e4d2c187809f0576347a031cc9101be333403181bf100604a4658942f021e03cc170941d199e05dc0fb81dd03c233e45b38d5482ef018c0bb8713198a35520bbc0d50062353c5b9840f1aaa047c6a581fb21dd04a61db8cf9025205dc187c0df037e200c0a280f305c20baca0e8cce825304a403180d5006206fc41281131a9e10b40f691ab19ca07cc66783ad1a3e088c97541f79922037c0df8803196250bc08780f305c2507466782eb1a3e07dc15dc3ab19f107de658810f192200ac06187ed0ffe07dc6238d8b04c60994672830f1a7107de031940b1aa5018e0df882500560c4c672803b0f26018c67c81d7077632c408781f704ba098c623945d07760c4c672806319f2075c01d85350056308c04f88e883ef353415d8535241105de1d68d1e813f17dc2fe821f044a4c2466740638f4207dc62387a51846018c0df8825062633943c9803b0a6a35343fa802b021e30040a48ccf29ba07543f6881d0ffe027c0ad83a31a71027e04f84bb02ed1e961d585fd0bee4ba466781bf1006347c1758c9101be0514079810f0f430edc65841f7837e20941898ce50f26200c0fb8ccf076e32c408787a1006201c489e80dd011a347c175814b01e5) (ReplayFast.packedGroup 6 0x106c90443e7a5ca01bc17d439d846a48f2187c6b7272509f62cf95510b3109de68180b9189d021e24d83e680c3021c05e8061016e30341d18c17287e07dc61883eb184a188435287450bf2304413e8c1f06c62d6c1a3827684fb021c05e8061016e30341d18c17287e07dc61883eb184a1884001823d182a18041ce8c110bee17e46108159153909de610827d292230b2043c061018a02cc35287450bee17f4399803125d2021c410808d19a601c46928c9306c61e94187830918e234ec175834702b22962043c5fd00c217dc97480b700061ce42fc873303ee021c62b8c390c0214d462684d104ee31141898c350f4e30fc0ac8a9e89a302dc043853509a23124001806103ee315c2fe85f725d230e43008c3b0c420ee46268c570e7217dc2fc87330f4e30fc3c28bec8a6b02dc04385d118a5134605b808707ce126c62943eb893a0f9a043c07100c2021c8bb43e78bf217ec9a2408780e201840fb85fd0bee4ba4250849d010d0c3e13e80a8810f01841d180b3000617dc2fc8cef19b2326c6ae8d79010e18043108a9c83ef10bc38a408782b202a413e8d4480c3030c0628bfb161a33f403894451a0500262fb85f9061d000e0019349000617dc2fd94c103ee17dc2fc85fd001201840e98535010e35c41f581e503c2076c6808ceb25d21fd426881d0810f000c1f385f70bf62e6c04342f58bee17f466e92e91985021e030808703b614d4004800307ce2eac0fb881b19d2170417a481b862600223fad435047a2f2462e44d18bee17f40d6823d288602149fe42f5808a010c0e985f70bfa0c4c62f8c17198650740d682e1043e05243fa40878a6a0184022804303a6002400183e7175607dc2fb85fd287631f4268941d035a0b8417a821f1a6e052c0438c310feb4ca440d453580c20024a1e84d18626330a1f5cd7103c23352030c0030bee4f840048323010e23ac0308c2903ee000c1f38bab1ac203145d988ed13fe116464a894b0fee1fb459a8c7480c3000c1f38bab03ee14d40fb80610b82002400183e717562ecc5b988ed022e0c8c2fb85fb17360fac64988eb184e11641d6c7e90fea252a030c0030bee17ec504800307ce2eac0fb853507ce000c5d58bb3001201845b988ed03ee045c19183ad11d6267c3f480490fea22a44a58bab1926134437c83b91909267e47681f7022e0c8c47580491152267a1d6c3ad0005267e0018bab184e134437c83b91831252e09f94b091d700ac016802911d6303a476c313142503d609e80f48a6b02cc410943f00e252ea030c0030bee4f840fb800307ce2eac6b480c52876045c5d985f70bf6357c01e8087186200a429a87e900921fd4454940707d6015c22c808329ba132c030938118ad021e00183ad07cd002600183e70bee17ec043800911da2e6c61840f581be03d2476c00307ce021c00487390e661e9c0fb8a0d17562ecc2fb85fb07d64f8422c8479184a30a46138c1b007a1e142e080c5166a303c015894a810f23b40f281e703c233cc0438cc691db34640f181df1a0e336c043cb35195d002604381f7141a000c1f38bab1766002429a81f7017a00a400185f727c2534c6af453583ee04fc64f400983ee002429a813f190d14d600183e71756002404381f7017a00a45068bb31962534c6884009810e07dc05e80290e721ccc3d38a0d00060f9c5d58bb30bee17ec004853507d64f8422c8d59267e32543fb813f11d914d60fb80bd0052000c2fb87850a6a04fc9f08bab0bee17ec1f584591926252c01e8b3518dd252e2fb85f9009222a4268888317fd14d63c2853503ed002604381f7017a00a439c87330f4e283400183e717562ecc0a48cb100121e1429ac94b236500260048d58810f07dc506800307ce2eac5d985f7287614d4a198b671a2a00249f08d588013079c0fb8149017a00a4001803d267e1fdc01487e9100617dc2fe85fb280e0fac02e84590106021c004821f01e606b44cf4b6783ee000c1f38bab287614d4a198a0d0b82344c0f38b6696e732c40014b6783ee052400183e7175602f4a338b671962355a5b3c065005217dc2fd933f0fee2824041453583ee02f40148a0d00060f9c5d585f70bf60fac9f0845928ce019409f80830fee14d499f8d590b82355a29ac53503ce342a1f3c00318020f9a598c5f70bf22cc428d4b3383f6451a598cacd0cd923b60418065192923ae60a943d18350f9e00185f70bf61a4c1f386a311d514d60f381e11a2650f466943e783ee000c1f38535018a358a29ac8ed1aee325c2fb8003166a4f846ad803d18ee00ac6b583e71ac62cc4623845903ee31d44768bb3282214d46279355267e4e6c0ed8d17062633b229ac1570a692cc659a81f71657325c09e8c769187325c0a08d2c8abb106426588c30ab92c6e0bd881f903e0a82586c0c3017a3062509c03d0076339a506c1171417045468a4821818a519229ac48d104112fe5d2863917450bde0a98b1a83ef000c0fb82f7097e14d22f5c4a12d9213e229ad4fd01961a6c35185f702fe17ac2ec853527c212b229ac6a30d264c5429a44bf83ee0bdc476800314160ed425f4a0b975631b225fc5e507760ef439c93490e661e9c35287450bee1a4c2fe85fb14162e6ca03812304ae017425f4a0b8e8a1ccc1828a0d18c60ec45058c7c941b17dc2fe925d035d282e69b8d070d4a1a4c1298cdb291e))) (q (q (ReplayFast.packedGroup 6 0x1d4432589ad0d8a1864a2b8635041e25e41c0845d05ca5502325d36f096b0e049d5897888b700544dc8b8b0db600c401b87d3104226944d686590d62241c37f84b9098a260c3638480804f00544dc8b8b004e0a644b1959906f20d9c1ba897312f20e04156c91502bf462c49f85aa804f009c00a8b8b0f6a0ab44df87d70ec6057c325890682bf12d43b1801513722e2c36d87a9006a00dc37e86ff0c6a2e2440d861902be260c362845f08b6258c67b9276896b00544dc86b30d6a260c4b195990cda2e6c4bc415f896a26443a5892111561bf437f86350c7a206c4d9898308be457c4c3927f02be265a156c01513722e2c36d87d30cb2241c15689ad0eb212d601a8037096a186c35795488cb32e2c84a92ab12b90ab63588991134a013401b80510dfa1bfc31a86370c0213044d98987256e265c2b6854d204d009e4a7801513722e2c0198031006a009c15683b307720c044b9862785d60ba46f542ad80620ab414c89632b320dd41bc83af074225e44b9838105d237b2156c033006200d415682511bc2258c1b6881712f2185603790ce855b00c41d78ddf05d2066c4b94027802a26e45c580330062009c6cb82ad12f219644b9881705ca258c6ca83b92b310ab601880331b2e00d41c0836b1b320ab44b94027806600c41d983a11b26366414c838112c60dd44bc40159716005c0198031002a013c4828027033625cc30a894f0fce08940cc89ad0c4e26440e880f11b2209841d08d988fcf18545c5894f07420ed43f38dd88feb03c44c846158fa218540138905009a00c402889bf0fea08943ea89910aea06146fb47f5971618540cd8973137e1d8c22e8979006a0e2c7fb87e7870a257230ac90506ce18543fa4027804e0d9c3f387f58fea25ca3f3c027120a18561708816804f2e2c3798017002a00d401b804f033625cc0138615135a26fc35e86270c321d8c3a8861d03a218d4397873708ba25e41c5832106461e24490864ba12a4abc4ae445d858a4c3a013c19b12e62e2c48282010db61ea435c819923ae1f9c41c888b21524acc20b845d128200cc0188027006a1f441d783a1076a0ecc4df8fe31fce3e047648dd50c960c9c1c280bd029245b222ec435006200d401b8fe51bae1c5c387845d0902260a482c905006200d44868962920b258c48287d1137d24160188035173624144bc4b9b8ec60d9c5c5930f058a0de44b94b8b802e25aa40dc035006e572a336c031006a083c1ba93d28c4f1af43134659806600d40378373219d189e01a80370cb1005e8b9801680ff1f4c2cf40179322005c0198031006a00dc0278051237a189c4b9894f01e201fc4b1820b23962084b1f964d137226b433686c71036260c1ec8f1080ff253c4b98033006200d410f837b27f2365c4d6807f0eb22e2c4c14b8f927623dcb4a4b8b806a00dc361861c933f1b3437e48ed842a0e5caaf4821806a00dc4cf481b8c6a18dc4764627802e46f44b9836706c225e41b4881b12c5185601b89ad0c2a26e200bc017171600c401a898312c6082cb274017937e2e2c4c180170c4e24e45c74627932226fc5c58983174625e41c6819b12e6005c3b1874f006a00dc0278051111623945d282c32a9626cc31389ad10421b0c30c87d517352e964c889bf033625cc5c58983174625e44728ba5129e03c41b38859071a085400b87630e9e013c02882ef03320b5c4d68b8f2a9617dc410893713661b942a0955513392e964df8b8b13062e8c1b089789747066c4b98017171e24dc8569385070625725cdc63522e226925c7c031006e577c3ec89b92c1a261a5c5cba5137e26445c5854f132e2e6c3bf854b174626749dc8b8f00a2253c03f89632c7e42825d5c51720e52e8e4df8991171e005c84788cf127a577c5d14b8b971e26444df874f1716005c3b18035006e472c4dc95df0a3e24e44d688e50d8a5b143c34ba5971e005c4df8991108a0614b688ba39372472c5c5cb8b12c52e3e0268051137e264422c8031171e15d40c2859f1c112e3e4df8991006600c401b8b8f0a9e265c5cd8da30a2e381a5cdc017137e1d8c4c885a70b42261c4ce86d922812e3e5c7804d006201447078e090a6e15c25c7c0310bba17347054b8b80fe253a5c4c9ad0c8626e25b9d0a721761f625b3c72322c923ae4758484961b17bc8d74a9f8aa21d9c3c54a599d8237340a18f36941b3e0c1758f9a802f005c3e489c494133b0caf38f3893ff3f1cadd8ec2933f1d6492648eb888a13e200bc01713891fee6cb8eb7027e3a723b2c1151de9005e4df87cb137226445c58991009600c400b8037009e01442df88eb11961d9433886732b2e4234b0b90f3133a14048478579130610d4af44765932223ac46c804d00a216fc2ba85550eca190c7bb80311c1a01940198f1f028600dc838825d073641842e285c302b252cc3fd887b07111d9601a803726761d94357861913591d960278051136626b43b293bf104213144c148eb93222394475894b8eca18f48b848eb8e9e23ac31a88eda67626ca475d59702a226cc8468543132d1f9e2f787e7106e475a410c035006e1b0c25a86190eb219c240fc77f00de0b3c1a4481b855256620cdc2cf0662066a3fac06f059e58b21f9c3c10092224c99383f28f4b0334b1b4179903e05e238ac41f2d3d1ade03b86ac8a6b4d9498c948689a3098c15043eb8df2) (ReplayFast.packedGroup 6 0x1a1643188df0cad0e5e49e87bb127a1ef462e86d90d0a1c9449e85ab188616fc3da8c3b10e215dc61e8a790b72247c8318397169130f662e893d229e16ac6218bfd0ed630f262ec93d0b56310c36d8afc98af108424e951098871f4449e92c31885311e70182291ffd3116395835298871eec3b5914f22aa1ef436d8c30987b455c5e54c3b8b7e4a5a618cbff179a2c048ab8b9297db0464a3d465f83d257520e3c1c70cbe57da228c42f09f50736374914d07fa4adc0e681ef05fe2fb4228923b096e10bc067810700bd0bfe95b914d03de07341fe877d0dd20bfc2a481090242113400884b6985b00ecae289be98530a64ab54c278f565ae2612c44707a13086049809500324ae2493c029005a00bc0158ed51b1e11e47684873924e44fc8f7485b836a240a177c2ef10b608ba008c01110e5165e0088596902700444094c1f8022554a17fc01105fd1f9600887e487f700441fd4c1b8022451260cc011262d305e0089654982b0044ae0429d80220a72277c01109dd303600891aa814b00440524c0180224ec2169c01105a52fee00890e297ef00449e24bf180224c2a5f6c01123c50abe00882ae97af00446d74bc98022464a5e3c01121212ece0088f86974b0044849444d802211325d1c011228524d6008893483db00440f64b9b802243ba012c0110049017e008805e87db0fb489f96b697171b643b587b7217643325c4c6ef0dce07425a3c011085a463240ac5bf10291e763b8879c930301bc4c0452d8f5614b232cc12b0cb1134605c84d093eb00f44fa418386fe060a03ec74d00f925f6371897c96631d041154b2d8f66492a589c42f16612a1e08e94808a2b1a7c28a42698db609a2540c74f24fd0bb63ab82ec92d70da44b5481781be205a4e2c0cf29910136228804c8f4b09e43d249bf83aa53621acc39506b1027605a809c801b0e5400649b980de494a4d9c06f248526b603793a8860701bc181430980de0c22182c06f06091d7e037875e934b01bc99649a18d7e4eba4cec06f2429265e1bf8bc693231eb4ac54987803658024c1c20b2ab52606167944c92ff1dac295497d888a4e7a4bcc6bf2a6d25ce3be954c91bb0e1446e42ed858a0bb24b5c75528311e0e3d5878292cb1a5c58949638ed64b9a3fbc7632a81020e017949880271accadf400d8416461a000c45f2a361fdc0418001001a004a4b0c94f12bb18ac8f2494f80de51fa1cdc39b0dde4a7a4a0c32101d6466248ac75725b9242e0978438921304e4956917c920b0e2c831488b822e04543c548578ec64eb4b1d4821a7b2584a40dc1810a6912ae25584a70d59205e0a28b2c860f01bc18347f58056030c0ac8bf08fcf1f9c0c28be70a9a2a423f3ca8315021544543474b823e51cc99242278022445c8ae4081844e051c04044f3a3ba02bc05584f909e601dc372950c8cb345642b943ad80520eb2325c1f30e920bc4996860f0ce6525c36f8556867b0cf4983457580ae015433844f58ec61da45eb43e7805600a46c6422b824e0f9a0cdc6b10ece15449ce40ad8d9e23dc45084bd245d01ee1328263202501467358e6104c239fa027c6b504020a64115404d842e029c03d404b898a12f45a34037842a0a2a01ac25104ae062c0d74033874a491a018c011236d005e05d848d0145004e017845f0826487a008c19b0cb226e432587c9137e02b402580510026196432587cd09f21f240088017009a00d401b804f006600c431a864309ea25944bf8981098218642ba897d0d8a06141608961053240a227ac64b0f9a1f2405680330062190c31a881b135900ce02580510026196427c8017009a00d435a896b134a258c2608033132215d40c29002806300444c189730ea202b402580510026196432587cd09f2005c0188037090e25ac4d284c12d4a242c48388e5113a05444cb839312ba4f04933899c815b004c4c340118026261c5c580ad0c96196400884bd09761f344d0401180220a643a540118d7608040258659002e013c00882c10dba10dc028801308b213d467f8cfb2136242437f89b8815b258c008c6591372012c02886590026116427a8011002e02b401a84bd0066394c04d895c806700440258017002602b44b98033006200d43f38e210fea094477f83b905ca3bca3fac3a107663c241328ee68fcf25cc17582e90fce40dc0188def076a253c0a48f9e8fcf00c401a83af0772094200ac6ab0901004e00a801313891d2e32c89b8802701340098393295e042a38dc2e91f0119b63bc83990cc519663e5864b802a271225ac149027a36aa22dc06f27110ab637184dd0b464e92013cee51bc605247c94015833625cc32c8027002a005c0258035009e0ab44b182c10cda205c7f242ad855a26fc32c801513722e2c36d8031006a00dc25a864b27da26b449d86c511ee186431a86fd0e021acc25c93ab130625e42408b9b2b350ab632c8015002e012c0188035009e1c6c160845b1716012c00a8017009e1c6c16084b513724eac156897888b70d9cacd845a8e3719640138033006a3b243368fe505ce0cec7f1466d806200d46ea80331d920ed48e48f808cb3009c00a89b917161b6c14a829912c656641b38375129e25e41c08205058a11743dc871b10ae1fd41774027802a26e45c58017009600cc0188035006e013c013829505820ecc1dc959b060225cc22d89bf0ec6)) (q (ReplayFast.packedGroup 6 0x112492f4dff8d8e08ec35644b5896a3c3a534ca691dc20b947644afb95f630da6bec0c31af937560a181451bf136be3638256985b1a44b4447038e0636ba0c0c1811859373e25e8a16932f141c4cb414d829a373c7d84dbd83e648a2504c141027a3c1a48dc91b141131c67b78f17027a3f4203dd42d18e1014603d80511baa408a07ec0fd221200648738eb09b2737fc0a48f08802b1a6400a414d829a37e409f8f5c829b05040a64c1199862f824bdc97b1b7a3ab225acc11096a04fc6c94dbd829236f26fecf611e0e050c6fe4db5827a05246da4ed18d261a8c23e4eb18d261a8c2424e9d9f2e1be4520429386320a4a6eac2672011369616783049aa34f6c91483209713051479c4a778f921f342b54a699c2e0bac1738fe294cf299c53484bd14ed09160c48b88846709141194a9d9baa37647f181e1203918fe31f86451539246e8e78ea9027e36823fdc91b0ff63544b048e94982312d474c4c0f9b5a052474d405d80ba4d1a4bdc13d027e369245ac97b182622d4607813d182133ae0fc8cea829b05346dc4dcf9b9e051c79c407b80f60142748d4031a493a063f6884d054209841328e3a9cff045488c4e6b803606ba11ac235048e1ab2734c6930d4a095a730ceff027a3d626e9c69724d1245e348965e837f1d4448b81be880b1bcc2024a419fba3dec09e8f2294673b1c6e981431e7910165198a408497108c2024237846e092a6e5c1431b95396e10592409ca71b1c2414e21859e0c1a226c44d0961385e7f2901505d23b8a706c24d29b5382e34b95d696cb2d945f34db1821e36c2704cb9902b226ba4d8ccdb18fa327c4d88d189b6304546d84e01821e04547794a0d941a3abc75a82e51d6d2fbe5f78e011dfe0ba47fc471b9d661c6c7c74bef9c020b9c1728ed29107220cabd8bee9c0f04548b44e019fe23bcc17590369bdb00f401d80391cb5366e015802f0052366a6e6d4bd265e373256ecadd1bd937be0f181dd1d9529a65338a6896171bcc51784c1161537566ec8dd495bb030c56e4ded95ba031c05f8dca9b1f00ac01680291b1d379637c8fd29bc7108c8e9452f8d3214ba6efc3ff2c0d1c0e06187029b5f36bc3814b1b81862c6a6edc1dd03c63e0a6d7c0c71b5d37660f281dd03c637147fa4dd59b8a37026e6c5fd0e9137160e993e71aa537060ef81e71fd936c677086f91df503e60ef82e901f1360e412819e941b283417382e91f092b865708efb03c23b2a570c1df03ce3b623b2cd390ec92b7656e80bd018a379256ecdc101823e52380c44d21b102d63808e3d016a3702533c4c50982299a475d47308b51c0e97c92f71cd1024621380908e0302f405b8d828ae710c42b946758e0619d4380409181aa024227dc8eb09f503e608880f9065d2b6e3798adb15c22b726d7c0b91c8d107e20f805e9afb02e405f8d7c86830d043eb4091a94602426d5c5d50215363613082651c2d362e06a84fa910f1de4167832087b71b1407ac7592195001e087934d01ea2014003888707b535be09085729ad316fc6b3c7b10b3235d26aec7af0f6216da6acc6930d4612026abc03b007238ea6aacd55203207747f94d5583be078c7f44d539aa635540f281d7201935566a9900503b640726a9c1d903ce078c805487585ce0bac7f7480783be532a1b8c1452b9e0d1c403887506e120562808814969314045a4491b8ff6053448d4b65980a13142608b649aa305140a38d8c8ff737143fd4001882600026a7cbe3250d353631e829a921310ec4844d4b80de17e43be93309a8b082c69fc5f70d8a1ab269dc18b035534e6089811702323ad2692c6a30d3612c268fc01901510f7620983dd09952e8e0c4827b0856184416a823117465272687d117278d3436095856c9a170164b374d0190864aea67fd64b252210f267dd255215e172267cce9f1e6205246d84cf79f7a3c2c09e8f6699df050c09f8eb899d7033402f4ce99b4637c41748dda99cf111437484b0992b04e48c89298988f07bc02f4c4382d64a5409895ad11a118260b5812f284218225aac89922921f8c6214601829e053476244df9e1a410c701814f0c01136626f84d900bd180678690431ffe311c30046558caa371c7d3814f1d71195632a814b19292b8657984bd15c12d0e3a98604968337ec78281491f652b2e8238f050a2e413a300c2eb13b508a6114860115952cfe0258b4316a9012e0258b4109822cfa672c1331691337602e80590ad93366300841720550a0e14191dd0d59333e1cb88cf238533361b5845c998b2cd46624ccb9fee40d41748efc8cab195477e4cc5a67a0b544774c4388761acc2628c430af9330e16a8306917b486c31e871d11790d56102838106a9165e22985969967058c037805903e60bec18248ef859e0cd418346238c6e4aca292c76711de239495386230a4a1e1a658c43b098a328e098816b231e15f264aceb9029a3662649d577127515663ab82c50ab1324602d9256990f07d40fd8306961b0b145864af98da61b3457c4c6d841a53fa62fc225269526c606f89b098bb524ca6b46178d6623dc30b88f89887171c09f846285ff14242d682fe97c71a0c33f8be2987b1a5c34f846d292652e261dc5f70eb21d225a4d22d072d29e63b48aa4923f0e5c3dd87bd119e4af2438c2cf06051c96015810f01861f721f5c1e507d5027605a91ad0139) (q (ReplayFast.packedGroup 6 0x19c47c44db80de4cc20dbce8f02b63f52044c0890aaa1534576408995ce1544571407d974a1ec40db8e9109b61afcafe807d011216ea410d6c327b1022635f86e312f225f4a498821211501f626d90c70a1e144439d874708921afc0db847d2bfa1f443d882b91f1e2ecc04486df2a2e00940d181a128ee2e2451c8a47144e285c03e8a3e89b706dc26d8b89139230840a649c99d223e3c2dd44db836e136c3e889c913c30cc44c049c99dbe2e7c4f044db9f1e2e2a19fcad913920e144f141b7836e13542249502836f1ec40db8cd909b6163439a873b05f60cfa26dc1b70b750cfe5c48b8a836f1ec422784db27061644a7483e50a221cec3a387d109c2136c0db8cb300be0cfc7cacb35060906de39a849b01fe2e243a587112bde4f44b2d81b693df2ed44f74b8b9496289c50b8a23171628120dbc37d144628145258a39148e06dc51f459786064dec3a385970b21189635694930c493e3e371844f0d822eca5e0c339066e017a5cfc9d713e2291c4ef8e4f13d92b6682e90590b823ef224ac49514c6211e1c28ad8892b0e0c24a47898ec6211c3c4424193c6090456c407d8aa201f2586c7ad16192dce36688fe932b15545b94451932a11420d2c1a5173e15442a68bc09edf16442c6844f0b753d1e24d85ba9dbf41347d885c120913a467488fda9daf13ac272805e99b3016cb5541e183c23362748d07d0b82420a731c7b122c506860d08162919310fc4648ad497532f9c0a98ba89c533c3481e82e91ffd37163838dc49937326c65e815718a537a677581491bd137766dd8ec51ba2050c79d4d879c5236066c3826104ca36026c3cddd1b0d38a66c681431c3b387413082651c51387671882631e8d36366c68edf04c638726ddcdbb1d5604fc6d14dbb829204f46dd4e4f87064e1485792c29a9f14046a744f3819e13ca6e2c70d0d593706218842d0e31357e00184170816357a11ec69b0bee1a4c2fe823d05ba1c626a9c7510e9e2c7a673c5370426339c2cc85371ae51f968c5950486b70b7c1ad87e49a8f3a4c0ab8f789a831afcb114ce78f921f441da877100222f945de8a4319ce1ecc1b9822b166e03c46a34ce780222ef45218c0707422d746a992e5166e3504078859f19cd354e1b3881f155216045ed4d4180222d745de8a43180e0d9c2a5837b25ca2cdc162875701e235046a9969321ea2ff4364876921c22aa26a9cb5d15fa2d7c36d8205261e1ee439191a69a8f2aa40b58ec3257e3b126a0cbbd148603c42cc8ce79e162d7463cc38315512d7e5ae838115f92bfe5af8aab06fe2bfa13fc27f21d100461d9801098ab1cdc19043fd87fa339a627c59308aa305a61eccbf193a055c62a4c298426166260ad6a115592cc60f081e71aa60c2c7f14ac385c206c225bc4b7197d004600885990a6e084a541c0d11719201e28490c6802300445418011100e1fcc7274845908a2862541c1212a6925065f381531505228e1d094ae901f1bcc3eb480780221bcc45283a1295e1f5a008c0110f3e14dc7274001818200023bdc74712811d9608787648e030444403463f8d6a30a2031c11d00c513460eb84d0850301dc14045eb9d2237122eac1e31b8114363538c3c888f0754a9343e1888e0f821fdc73b166109160f4824487e7082cb26426d8e9e09b207bc02b01ed0eb605e83ac87d7031c1f542778f6230520fec77b07f500463798567002207f42b487a310020e841da8489000600bc6bb8cb91a06345c6a081e5022a105c13b8061093a0fcc6ad42779a060794001802f0bee17e413b8c4f04ca056c01c863f24dd07f62788ac31f1d014676b82251b45004640790b70ee215a42b3805123ba033c25180110bd614cc0fe44b79a8e056464e41fd900235d43cc93b50f321e8c2ea874926460b3c0fe823706f5064663c87011975014629b8051076a0e8428640518a6e203c1d087990ad21dc42998539096e1d242ea93230322014452b480f8de6228c29b880e82bf0e0c0af48a38de6398c2b38ac311461f247b785b91ae93dbe3cc83a10ad21dc411585330baa4c8c7b7450d8a1a3f6a7b7c28900a2246c4f14353a9263dba0afc15f06a5203e85b880f09e13a2601e80391d1112de34e86a7096d0fce01e83f29f1f4d247584e63885a036606c84f89c9f41f481986f9211120063cf9534814702e405188010541228e06788a29b8b1a8c34d84b2953b371454e4ddd84c6377270cce191cc60ba47274f6f9bfe439a700d3770c0936c66d88e009bb7376c7c081df1f1d0a0614090fc933f44cc89a899e9e233c447b74f8d8d221a641454de59fbe37947cc4f87983257ea791cf23018a030c8164f239f32031c7e94701827a32620c8c6f12a321c040c8828c9dd33ba437c8f229f0b41447bc81411fb52e267c28b891d8605047544b899f0a052c5c44f859e063ec409e8f5c9f073bac79286f91e313dee81090530df2412a7bbcf791e4204f47ed4f4da1aa48f41b24f299a5e050464c4f119e9a1be47bd4ed59e063bdc1728ed49e1f043c77b4e9d9d3a31c2779c02b1f19385e9b486fe9b970db45274d899c4636240a18e349b6b2d5c1b58b289afb1acc50240b59afa02d2607cc0f027e04f46ca4d9d9b3a3a946da8f349b3b372c6da813f1b39372e6e58ebe8097012c1028ada94d329a470b4ee79a761ab2770c6c51cd5364e6c98fb89da7) (ReplayFast.packedGroup 6 0x8947a04e53828a3aca724c1f5035538de5648e36996732cc0a0814b1d4932ce79a81451d7d28266598a0885ef0bdc5f34df19f4a05246f84e45807a00e473847ef88321fba71fcf4f1dde04f47cd4b0b9c3604f471741058202041407f4a2f961628ba27cc42109f138de78082e91ff537ee8038e64961f3d7c78281431bf52c2e2df8b0b161d0e76069839d26b938ce0a18f029bc33b8c6f081431e9100d636380349c034e3c0fa86c31dcd31b66368024960f15345834df38aa2486a0b9c55302e50d461c087e506a137ae26084909bd312ecb484dd7920e336684a95de96ab33645b04abba0363fac1748eea956f2aec55b8b0895770dbc1b58aba8ccf24ec49b8b5512790f8e3ac866707c50f6e3ac866707b610a43d34dd1827a388a6e3c6b11c01370e7d18f551ded1b5e2f886d7184d23be59a88ee9b6b22acaed4da3919e24f43ec422d8d6a0a64100822c9b3317c43f844afa97e12ba441c8832afd2ade1b5836d156d217e3ed885e9b2f09541bd47f1858a1fc20dfc2c5037d360614a93cc99b32ce46668b0091bf237c32947f181e21fc2662c33b19b23312572cbe702a62b92622cc452b650d561c083548ea711542298024861f1d4c1874d598ede1bac056c6b301591b7e25e880c8cbb1b7c3be865d2a3a1084a734cf9966a0c1a677c27d0b1933661bc8980981f1dbc3ac938c97df303c5f74cb3996605040a28ec699673ab40a58f3c94133d845048fb496572cac65c4c91a88232aa0e2c1c526c130860cb90af01cd2fc667c8cef1b8e04f46cc4bef9d6a370c0a18f2c968337a47cc46018c022d021aad2d1215e0d52300c6011ba2052c6d14ba58b322e225cfcd8d029236025c7cf571dfa050c6f94b8b96fa1642591cdeb1dde050c7a745d58baa2c8c7fa81dd20392e061b2837a96fb1ec434b869f089255c25bdcb7b0aaa2e025b8c18b13492d0e4fe8eb896631094a428c46964707945984b1d80060f4c6ac4b1997ee164212fcb190aaa097a58cd69d177d00a601580291b2d2c1e5be855116f52b9e0f181e520752b2650685c117dd2ae602d805309f1189e6cb86271bad29d653a85550a9a2c8a53acb190aa22c724fece1302ba3a524fbcd4504164fda4e6c7330e721e9a275c4eb1c7d11fe23f89cd1f7527be2139238939b11fc79b815d1c912356035815d11a907b60f694949397056c0ae8f38839301c4a2e81c9004901a69ed80689393107420c907e836f06dc82e49b5938a0074a68499da04239e41319010902f0984324c1d7241d18ce6b4935c8b2f165c0ac86488b2f3da40ad8e368b13245ca8e45578d321a8438c44eb9e5a05747ce449b807a00e4722447f88fe3d940ab8e7c88ff05640ad8e3288fb293c1b48a6280fb01f423e85b71ae511f68ba807c88ef190c4ce433f87062dba03ec07d2a8a2e2451842fd9b6a28c217dcd0b077d0bce55c83be85ab0cec1df427796522b241b48b568103035413b952c80fb01f404083a70772418c82895451f0a3de47ed903f1e420d1c0ac82e7139a594c4e5408180fa3e148288081074a418c9668f79068e27c2040cf852a8a41448198f791fb635d4790903f0186037c40b82e7100a444c3fc815701023a4c9b18e0e834306847474277a47a4cda126c4eb178101f603e85b683433a342e08e4a82c71c54b0990a481cf0e0487b407d81ce01f43d881a10fae09345c4814d1842112486387350e8e1cec28782fd2b8e0bec3d38cb302c6014c990847f08fa006c930424d80fa06843eb8edf01ce2e940fc8f6f0e8e2cd486041f993e227b41b489de8343039c03e87b115fe16442c787350e7606845c482fb00b6014c64884f9093e09340a641a180fa039c0d0833115fe164439d87470f62058c659850f0e6a163c18282fb00b6014c64890f309f2127c12687d70f4e4c8424290ff0d860b5431941a180fa039c55c8aff2a062bfc2c8873b0e6a2e943eb87a70c6a06842c784b9093e128426b824d14862d7c0fc83bf06fa29d44e48f5d1cee26d47d841f98b1e127c24d842f0b22143c288951303f209dc02690ff0aae0092126c47721cd068657f858f160e1642073c07d049a2e24073834113a5039e03e824d17120cfc3eb87b101ce112486386c708fa1cd439d850f26da571c990859681cf093403e8b89067e05343eb8e9101ce165c1798f6f0b761cec28881a126d9039e3d880ff0202008400f801901ce039402d805900a6164457183e5011e566c1ed81ae867f1ec457f85910b1e1cd439d82fb00b6014c64884f90d8e127c5d9424d80fa1f5c19d8ae71d2201f43eb8edf174a1ec47b785bb0e8e1624288936d0c6a09347298b8b0b2e4304902819501f6290c9f88b710dd208c41df837d14961b343de89c91276131447389f7168627f2126d36d0a223a442c4873b0e8e2e94a748edf0f6206844f7824d0d8e11f494d8bb32642545c1d3833e849b18d45c541a18f62165c86081a1240a08e412680fb17e24fc25c5cad913de1b345c5837d077e0aa424a4b8b8f7a24ec47b938714092b9e03e8aff0b22163c5738bb30d8e2c1e648947295730cec3eb4ab5956a2ae41b78b0696bf1ad44ef4b4b8706275a53aca7513922b6257fc449089e13c2576c36b16952b9e24f85ba95c71e5c3c8874895b3498c52149c9971e16aa4bcc0572d650a365af8afe80d334ec146406780d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6de2dd8537036d22163828e868caf27fc729814102963a620dbc6f30b76437c00b87b1036e0dec10f86c1111e4c5472d891b116a296425a8bef15ba367412a85850b3e4c4420c81e3046e120405782a70e0a51d4426897b0bfe22143c28656911f150c1bd821f0eca1bcc3818ba9111e296425a8bef1b3a10642e081e31145223e1bd8ba90e06150c10f87650de61424124888f0fde2ecc2cf94e922ea16446388b7d00ae0f9497a840d881a2af25d9c2490d82087c3b286f30f621124403847901164bd45d98abd854e44b4426882715792ece5cf840d0e0a3bc46b08352957b00f401c80051c8a3bac70f440d881a34e2447c37b04922ea42a186c10a121ec459d84a50b0a167c6ff84790896309438286190ebe204a3f7cddb03c637bc0ee813d1e7d06de86f8765002e16ec2848523077e36cc3fd8b891d824c542cf92f708b211e42a18c25036e2adc75689ff03c61fbc2e08e411f563ea475b848d0a2e223a4ffcf911dc604f47a441b7889627fc34d81b693ff14243d894a90e6e1d7c084831b18d9228e1f3849b22591d762fc87b1089e4b522dac59f176500460088a76894f050c75e449781a259aa051c39128b9005e00b85b70b6a35743e187c5092e0ed492e83bd13fe437c05180cb094e228ca29825113ee02a477091e88147125c1da83bb13fe005c2da85b70f8a0ef486f84570146228a32ccd3b225e06ca051c6590912087c00685990eba36244e48de704ca0bf40f18089014605747b949ff878e125e24b83b313fe16640a649ff892e0ecc00b85b70f86357486f8b89174a399211ac24701a63574ab88ed30469125e00b856b092d12966308ca5027a321224bc49721be166448d4497802e357424b936321be2e9224bc0170b6e27fc1bd8249043e0ebc3e287c30f821f2c6ae85b5001a437c3b28ba517562c8c769849700ae015402980b3157a03a425292252956370c7cb8c7119ee355474496070c1a36dc774920f22d609944318e2302ee39525d2c599165503a6085801f01d24e9a591c24f1aba2eac769957093ff005c2db87c51d4a2e921e5d4a11719005e00b83a9077a0ed41e587af0f9616cc1e390df023a14f42a189ff0bf253ccb0381092646253c12888a3956e228a4ffd0df22b2036492e86710b3227fc4e448a38b32272222bcd9516450f2e2dc8017077a456492e83b50fae0f2c86f83ab0a863034065969b088a374c2cd8ab713910f2e00b83c781a20eaa0dbd51d281e2d4200bc599002e020e86f891a802f166476f83a1075e0ecc1bd823b043e092412780170fae1ebc45187c321be2caca498bab0a6e0f1c7748cf71d863e5c98a8d55010613c422b8c710e060f2c59f8e891b6e44b4907837f14cd020e5958ec31f2e35542918459266e31c43818543010639444a087ef036d005e2cc8edf07660ebc1bd82491aaa08ec1d087cb0b721b8c86f8f971d862cac0c88cf726c62eaca8784a5092e1e345d494a10342272c00b4edf8b323a8e86f8b889ccb0e742cd4dfb9cca37ea3c5c763272e1e2a73ace75021e045c78f4e759fb2044c7634e3f9e1a05247df4db39cea38fa107c20f2479367e2608aec95f736cc75181491e6529666cf8a5894672bec652497b92f628ca74dcee5202e0ba47f34dad81a63b7a6cacd95028e053c74d4d959b2a05146d64ee9805e00b48004edf873a55c276dc18f2bfd18ae3158af688d7040407f805329890f1e23583c69c1f3c840a78e0e9d873b0c08a8f0e9d873e8c0888ec298bb035462e4bc9a69e120c5e483649d4f1c1c0404ea18d8256e2746cfa11ea604f477a4e759d1a052cac14df19be23be2486cd39082605040a58ea0802b243459394c7002939961308e648d6f350423386b72a29098e807901f04c639d274bc2892cfa523a745c11902223c02743d40f1c193a060f18eda97030e845c04e33807236fa206c5c1082610348354df99efe3e2c0ea8f809b7f09949044b178d462df2576caed162d36466c88dbe975708ec12786ac974f355c74049ffa4c63c440a28ee91e2d27266fc8e331eb9262e7908bab210502e64e4841b2109020e7258fcd1f8e27fc05c80829313054c5d347ef97ce054c4c4898b0fdd005e6388e890342099400b8e518b823c7409e8f72802f3f347618fd5002e00acab74db78832103483b4da99e2604f47b544f9819e13e25cfcb9f1dbe41ec20b906c935300f401c8e451d0e394474289a91d15184e309875e96632cc431585749b3f36a46cf813f1d4d36a60a4813d1b6d36466d48d91027e3a5a6d4c149027a36a276dc1d71db53aee015802f1d75394e7298f2a9d8332cc7304d399a723f3c20a8fc29a7310642098fc48997132c5cfc4191ded05e65cf81788ecb1d9469c8ec09d5b3ab47d74eff805600b476644f9893a13e2767cecf1ef53b067d08111022a3b0277bc413083641c2778c40f082a41a2775d3651ca13b9e81881e5210d3b7e20a841d20dd3b3e7c1814b1bc915a62b4856700bd03d632d80f49d7f3e9c7ab813d1df937de7ad8df702863c02759ceb31d6e044c7d74eb58832104c8224e59807600e472c4eb3822e043c7804e619cc23eb2756d62f1eb53a964e983be9d2b51646554e8d9d36050475a4e7d9e5e17047ad4e779c3a05146c6487590ea3b3c1728ef09ce3483c40b8e6584ca39626facf591dfe050c6fa46278c4e) (ReplayFast.packedGroup 6 0x5c005804b0ff61f5c3d882b92ada1afc55b8c911041012e1d9800a801b15ac52c81430fcd002e005804b092e274c025800b002e0cdc042805d0b5e16c43e59315001a0ebc3e18b890cae2adc04f8ebf192239840c7803904ca15ac759808b00d24fa414485191dfe073c2ba83eb14110036025801700ba16c498a87cb0b5e0214005800d075e2e2432b81b91d82096c045c08b01d23afc0c78ead04ca022457240e99b3e0bf2045cc0524c63afc0c78ead04ca2bcc2a88aea80bb1f5c025805d291e02140058339066e005c1d78b89156e161404f808b01d2062a0c7cb0b1c81062e759948f1712027c2ab919d1412398475f8657062639640c583eb14ae00ac4b3816b168503a66f1969b1145022ea478b89013e2adc7308c911d7e195c37987b10e0a1c2caf986ad29261964a9a8ead01160c4c74b408b843a2ea40c78e7d0b8237e446a8e4080e7027ca44950280bb1f5c042800b002e1ec40748585075e01743728d452a79017600583af002e1ec402580e90b0a01cc02e808b1d425474a0e86e30b76042414882410c261d2a120c3391782537c219408b802e002c025808501d21ec42c2807300ba0ebc32b86c1043e0ce419b8705110a2d44129949301164404148945d1d822e6ca5d969b054e0904576818b034a390a045c0170f62012c00580e90b0a2214382808500e60174a2e83af1d82195c10f96130cba2f04045831325e61c541538e7704810a9e97a80c71d7e3acc75a8e591ce2205c0ee8fe080bb0ce402e88a28523022c2cf41a59c3a04f46c640738d82511403983af16b237120c5ce1d1b1a0984132813d1c7503a61d78b88810b0e94005405d8b5a1b8c2b9951c8097002c4e983af07761fea00ac4951679002e02583c7002e002c2d8804b034a16bc3d8805d0b0a0ed41d487c10f8603a455b90df22b203649a1925d08ae37dc6f08df51d16106406380150ce237845c78d5105220214b1c92d9042e557a00ac18b00290a4622b81e3005200e413296450c4e483a074c25113ee03a2125c18b1be903a68ac80d924ba03a49e380830042377a074c2510ce6182c995929281070474074405d802e002c02585af076a017455b90df139101766e994fa8097005c00585b10b5e1ec40d2804b0b0a020c98a81b904960efc3e087c306f6087c5d58249001a17ec2fc840721be17dc2fc86691abe000c1e98733153a00bc38184a500ba1d944d4920f05ca0ec4463405d8e8a0174546424b8726002a0dcc47509e1020e86f8017001616bc2d881a500961f0c3e283bf06f606e456e821f0b0a1ed43d88d9d116a12d45f78bf1046e078c6c7808304ba58541ac820b1a8a0a845b28b3f145e2134424832710aa0e24097824b14b21e144fa897b16622bea125c4b503c6017495a897b2abe4cfc1258afa81071f145f885af0106096e2d7856a83734d0455c84f10ad62f5c87a810117e2020e52c87e704be2f9c0a98ae506fe2d32025c1a5002e002c2d885af0f6253a48ba87c30f8a0efc1b3837b043e020c98a81b917562c8c124800d086a3b4c02b829107fe437c3818f9718e20f943f78b65167e28bc162825b14ce2b6c02586f50dee0dfc0978c8d284d096e97a8765081a26220dcc7b115fe2eac04041b78f8a0efa0d2c7cb0015062e6f086f91bf9058e16d9322802b301455a8df70f0a37f2005c7d700160f1c00a4143834a0e1404440158016437c0b18015036e018c55b8de11bea031c22b81e300521bcc042814300723a2c6fb84191b7e0ea45c74143956e096c4e440859c3636140a18e2e802b058c005925d002e374c360891704a22c9c0c581af010a1624b0980150b690216005925d02c60944593818b035e17fc04286f302ca437c25c91df02561c440dc8b3d05fa090436d849525bd06e622b8de11bee37f457387852a42107434241b78016456492e8c0c82c70ed400540a18ad601f2005c7d721be058c3fd8017036e0dec3718bef123622d43fd844f0b5a1ec411b953b1cc60844106800b09aa167a005cd8f043e1b8c37984b503c61fec2448add1b3a547415383a1109a212442988310ffa22a400584a901520a4452c841913ea133c57d85c1094e3722005c1e309125a6c3158d911b0e06e44df800b014247346bf81491c29058e3eb8017036e1ec4371816309aa13843c68743111d058e0db86e3002e113c86f81630f622e248ba8bab06f5058e0db86e30de6005c22785ad0912437c3d88163291e0dec55b8703077e36cc32b8ec11922078c151845908f23504700856b1dfe1d9475a91a506363962151c093224202520b1c1b70dc61bcc00b844f0b5a437c3d8821f0d8254747438163077e08ec5d5875d0bf61294a5f87ef2d36517412e87f305461d94426886105ca0bdc1948a751d190b964d78b9927e6056409e94331281058e371951d089e1ec4743821f0de612241d08db30cae3b045a881e3018e4d8c153969b109a214c43088a902c6116423c84cd0ad6243475a41638cae3b040638db303c61bcc3c6816305221d9419482e505fa3ad426742e5941a36cc71b8ac902820b947a14239847234fc18541b78fae005c2dd850921be1ec437981b70e1a1c4438389ff06f6087c447891b116a12d45f7897b0b3e4c440f186b7016a0a9c42688612a4214dc52c488f81aa226c44749ff8ff6226c5c448a38a6e16ea447d1751715)) (q (ReplayFast.packedGroup 6 0xf4c15391c50fa61d1439987c90b7612242f5945d0192523ca538071011a0974875821f08b2129418380c71bb209041508853115213346d8892e854f1e7c0c542a5a94e17aa14bc24905b9062e59a818a850311d4293418b83160eec4e6825b8fa617dc2fc915924ba277211ec00307a623a20c5c18b0fa61ce43a187450e66162c5d2418b96561f4c0c5889b1169062e3e98003116a01ec0c784130b32096c2d6931504c202ec11e83b30eca27341308039031e000c01786a50e8a12944948e810fd621441d08129060e2e0410f82a1031628ca130cc35186e04f4619425b8fa617e42fd823d139a52fc3e48765000601ec209818f116a16ec692945d291e023412e821f0492129406387ef0483000c01782a1241e213401e8005104e3444668936518dd08f61d7818e846b046408b8ca6841f26f467941a59846314a0c7cc91288231fc0a28c5a8317000c0178c75034a483a0b1d4591d2a304c0a38c7e81d30034074800d001601bc59a874b1b49054e5f38153097d03a63d8859901273ca465d408f866221c2006c3b50019021659a8b2a80e71a6c3498084801b002c03987d7075e0e84006808f0b5e03a2039c00d075e002c1bc874500e608f467c4073801a1f2c04985b900160de40398b351169024e049800d0b5a03a659a8ba4812700341d783a10016023eaa283790e721d142fb8c1081171dfc29e84da801b0ed40064075807600e46ab8e5d0b82397a02ec39123e9003659a800c80973c247dc813d1ec50036025800b001a116c0839472801b0e840b1808b0096002c3d7800d0f860ebc76986ad0d860b3c6618886801b012c045800d0016025402988ea809700340b1804b0b3e11ec2cc87d700161ec402e404b8fae058c02580e90322543a025c08b001a523c3eb8095012654b403a804b0b6e16e42a1969a8097014ca7c400d8016246c025800d0fad012e48d91a90f96246c0b1808f0096166a047c00b1236058c2c184db0a8a023c35f859e82c72cd40458163247a014c35086a90d32523c273800b06e601bc1d0874b28e61aac35086a90d320b3c26d831f060e0a243124163966a058c48d800b001b003422d4163966a002c1b986a10d32022c17087d70de60e845f883af07662fbc25a81e302c601dc1408d9104c2062c152884d10c2520c3b280858a6e02120c5c0b315ba128405541638172166400580b907420ecc05a84b5075e2fbc0f187d70de61a84354869905c2160c26d8545010a1d9418f90f91b0e218c42782a481732cd448d408b86f2002a044cb0716f5017640f808e801b160c2cc400b80ba063c006800b06ea11ac1d9800b001a1ecc9b1808b071e1f0c87d87cb075e086405c8375013e44ec16b866d0d32083c9ed95f300aa014c23c81d128e643b404481630316014c1da85991002050c4a085af0482096c2608a5b14f629c411a8a7284b73f3c7b6813d1e2909066028a5d150a2a3c11ac7672509058e0b1808a8113022c00583af001a0e3c33683b30f664d8c3e190fb01720dd49ed87cb076a4afc008808908fd062e30c875e8113002c95f85990b5e2ea40b58abf011229d414c871a82c7062c05c408b801600343eb80b902c611d423687b326c622541d0821907660ebc89d821b041e155c02b8053046a5a6c04542358a86537c31580211f0e100a05cc0b9031f4b3400540b9801a002c3d9936306ea063c1c78219076a1f2c1d787c30f820ecc040816321be08d402a8053035651cc02a80571b8644ec85e852f29421d9405c860d0ce502e67cb81e318e21c0c67b89271d3a02e45208e33180a1e147474235801600341ba923d2275058e005800d06ea058a0c7c00b06ea00343d993630fae0e84753821902c61afc074916f0dc659ec4be950f088a0d6c1a9842b178e01542db83fd0a76183433741638126086c89d40e98b72201c2dd400d801a01763a2800b0d4a4eea006c00b259a0ed4005805d21aa00343d980e906c21fec1af87370e7a0b7c905920d05f503a686f80e882871f9c2d7859881d30ebc5f783b3096a078c02e8bf11236003400587d70f6a050c86a87b3068645cc336838727b621e443d8d8f10c208d40088a590eca5484196897b166207bc120947302c6063c07480b50ab627d43f58afb0072126c09e8e1e8483041c3f3423583c6050c0068c0512ae2a645268a5d14aa0a5c19387ed0812156c15d8a588287437c00581432599087648b82511ba624cc0d74143876a003400587fb0fae0ecc1d781430969063e39b8365031649020a1cbef071e2fc43fd8375123645cc89d866d04364f6c0a180b1031716c42cc41438286056c0ac8d7b029238420a1c9fd239a05741328da71e4e08941748ab281d32f9c0a98ae505322b02006c7cb00160034966408f8b6e45442dd400da1be002c1da891b001a022e2dc85bb0b060e8410c913b253a042410d80250a861d7c1f0859e801b0ed448d8599001644ec34c91730dc612241da83b3075e2fbc1d08bf104320dd4859808514b21d9400684b503c61bcc5f3878512f61c447248d9d1b1e106456e89a7237102166e08d6e80d350d46098cab029e316a02ec38b0015012ea8785b8804f009c37c8e04802f15d4334808f0c3a0074ac8400ba1be002c1de80170f62002c025805d0ff62e242d785b10f961f0c0dc8ec100d2324411a839d2ad901a6074926280bb) (ReplayFast.packedGroup 6 0x7745c0821f00e200e40028261187e30cc61c8535186901c614882a7000600bc3f6881d011a05ec1db40018002090419d89cd04b6000603f833b0e8a03240f08303000206cc09381f1168e17dc2fe92e901fa1e7c038800307a647143518693090a32e46bb8d171ac630ac64b811503ce117c4a283ac83c3437c0d940fd800206cc07e833b00fe03240f0420f841e079c0ed8cde841f34640ec8cf083c3049c3a285f70bfa4b9418192e903e22d1c11e41b3867601fc65780c918c61d14183807113d903f600085dd017f174c6b9407f8192000400183d30e8a01fc05f8ed11d6210b406a81e101fa0c141818127294903f62fb85fd036603f4a2481b081fb02fc00183d300fe3ac40d98001024e3b4406a80c90d261ce4352873f04a603f20d9c0bf197202fc000800307a60784399879f153a032403087d1036608a205fc0c900021d1410781e1017e0c142ed842d024e15b4084946e817f000497287d103c217f406486a50d2601fc107847504ae17dc0d88c6300060f4c39980010f3e2a7405f822980e2000c2fb822913ce0f5c4f2420f8472083c3a280c91f2908e619a820f80fe2c7417d800100e2000c1e9869b0d461cfc2fb86930bfa1ccc0f0879f0e32471454e8281036208e497282291486000c1e980010f3e471406482fb0f0200bc497820f19c600ec8d8428180060f4c0f0873300021e7c54e91c50d261a6c38c80c905f601fc35282530502318c114428188d62c72114c0710f02000c01789e91286346473f8cc083c31e8c000418b800600bc114407f819201fc00087a30fa61d140f0818b25ca0c0c3e8842d0d4a17dc34985fd266a362c02a890083170324000879f0f461d1418287d1031506ce6968d1705ce31da0c5c42d0bee4cd46c58055280a06cc0c58d2c845332e473f8d1683c31a4c34d80010f3e1c6403f80710501062e00185f71aee335c1148c2a81930ecc0008277052e062c21680c8834b0c1c6cb418b8316000c1e991c505f606942fc85fb000209dcb668781005e17dc2fe8cb91ab6340c4bb8d77007a07943d18d17022a45ac0f08a1d10c6335c10f8ac3065d0a5e00081a500e2000c1e9879f0bce1f3c768828192ee000c2fb8a1f146a0f6450041a58002069413bc56519cd06960d2800125ca049c07d80190bba436c66e94d50b3e248c58e41a5876600043cf81a50bb6339c13b8cdd03ed09de00081a5085a0cec35287450d260c1c3e88ac504aa2e020d2c3b30349083e6898cf30df234620d2c1a503161d141d081f703d20cf20fbc00307a61ce43a1873f0bee17f4399899b1b99069619d818b00e20e843498745060e17dc2ea869b0e3226c44f493f31c120b6a0c5c79f000103e60d289ce800301c43e9833b139a00040c58b1303de07d456681f700060f4c3498055085e13ec02c8793067627340c58b1303ea00040388781000635ac68b8cd718ee145c07c41f7843e345c64b8cd719da2cd440d8c76831700043e9807100060f4c1ad40f785760e8c50940f38606437a000cb35067608d44e687d300e2000c1e986a50e8a17dc34985f9052e0c14a078c6300022c4c56681f70502074c228825308b20edc4ed89e713ca250c56f83d7075a2db2000c33b139a1d14182940f01e603dc00040f3867627343a28305281e318c35283630fa601c43c080f3074e09dc5e789bb02aa31fc0c5834716090556030943328ce037c0ac911281e70cec4e68745060a503c63182350fa601c43c0821f165203cc62d818b194e03e465040f3854e000c01780612866519c1ce80df01e62014401882902aa077ca25415582aa1fa207bc2a7067627343a28305281e318c3e986a50d260bec12981dd01ee0b944b8820e81ef32dc62d8c7f031603da172c2fb067601c41d8943328ce116406f911325a6055c1a942778d4a1d141b1827705c90a5e19d89cd0d4a1a4c14b8b1303ee0a040fa825505ed03de4b780f685ef0cec4e68745190e26da14bc7d300060f4c3518693052e4a4a000c33b046a01c400182fb03ba0bdc1c383e5196a062c00043e580e2000c1e983b12866519c1ce941708be521c67e88050ff2317a17bc2fb054e0bda1f0c517000d0a5e19d87d3139a17dc2fe859f08b20ecc14b807106760edc03082a703ba0ec417b43b78e8a0c1c0c593fa8763077415380710f02000ca199467073a001c28b8d15290e4d6438042f7867608d43e98071000600bc17b894723650d6e768941306b50e7666a85c119a502fe0308ca5017e304a17bc0710f020bdc0014387a8d2304a1adc0030bee27ec50c4353986e312c2e08c4c8673000c1e986930bfa07cc94442fb80c232d40638ca485ef32dc62d88c118fd0b960018cab1a52319ca148c8a841f0a440388781000600bc8b591b3118a32dc0c5856083bb083c4de81dd198d0b6e4e889d4846b08d45058cb6857700f401c8c48854f000c20984151ac10a4663a8bac8317000c1e98b6880e3062c0388241877a1e8c3e9874524ba0ea41db930680e30a440b1829100e21f4c44d82408523062c3e98071085a339c064c1210ad901c60c587d30192339c120818b0fa60324673807102c6049c0808567054e000c1e987450d2617f43d18303294a015414892888483230c65c40c9aa8a01c6038808d997a50c463d407183161f4c45a807119ce063a038c07b031e062c3d194030006))) (q (q (ReplayFast.packedGroup 6 0x6d43018a6a82870e44093cab1155a1d8c5318a57199a297a00bc59d075e0ecc1d08c1f06f6005c22781268257078c90740178b3a307c1bd812708aa161c60b8017025209cc058963f0ae904a609485971e76057472641298b2e3efa00bc37b043e1d9400b8d9b14b236745f784b515ba2fc420c81e31c1604a4095857504e504ae34f86ab051e197c0bc8ba682531df428a894f0b15049e00087b10b261cd439d851100e2583ca55805b2b5619c49268629046d005e1bd8367294e08ec00b869f051e2ac424a8a6314be2a4c2ac8a88802f0004124824f0f62164c5d5873500e218a400b41178662369207ecc092b0a2f0a07ccbcb16ba001c59b40f780021ec42c986970d56114c22a8b7d056e30644bc860f0e9103ce00094a8819338fc70140bf94fa12f4536408d884a466a043ca0514861acc49d88f71b9e1bea03fc0010f6257cca49807f2a5224d2042c75d095d01fe0008e0d2be501ee36d835080e72c648b040718e761dea034d2870d022f8a030c42512c100267c68982800f0e0c67d4003805a0602000c00300e2002400083ca8007018459a80071aee35ac0018c770a2e000400483bb28362efa030c07100d20eac004c007001201c4000800307a6528493680610242017c2168ed100e200042fc85f7000e49b405f8d7702a635cc6b1800300f601cc3d083d90976117c50782a5185501ee00380850002000c2fb807b140501ce0388007010e32e2030c00900c201c4000800724da02fc6bb8cb9011a021c6b94061800e0024038800124da02fc6bb85f90bee000c20b83d30e721d0c39f8733176e2ec447e863b1b9a0b84000898d000e32e40308a2100fe01ca05fc00113b102362fb85f91435021e0038001001a230a03dc3d9146d00260038d6b0006002428b8b3518ed0026001800700e200042fc85f70012054ca098cb91ad635cc0438d5b078200f408b8061082e00bc03d87171a060794024889310fa0f7c04685230abe18e41fb408d8012001c03880010bf217dc0a98d6b172e15440428a2080ff50f40c540098012001c6bb400980020024003941300e200045d44071800e02fc3ea807080e7001c5954071966a00042fc85f70cd2001c0018d6b1aee31dc28b807a80d3000446b4007800e01c43a1827c800f001c03480d7150d01a607c800701e601a4038807f00e60234064887f00021ffc04380f701924c3417082351abe000c017871727fa0aa46608d1913820184107947a81931c5c06440f9800e0004038807f0e8a17dc2fe800b011a0c0c974816281e701a403f800700e217dc2fe808d01e64ba411e40f38e8a03ca064c745060600049fe899913d902361dc800680d301c4003807f00d20ee4657406980d21d1407c406980021d142fb85fd001601a4974830880ff0ecc0034073800e00046354007966a001c039812b00e21a6c349807f1b8202348ef8718811b000492e851a80ff0234003807300e200042fb85f90cd2049c03f8a831cd102361da807280ff1d142fb85fd011a06c2039c00701fa01c400080c900e601fa064c071000e03f4064800100e650e4093c0010d4a1d14349830904a6002c9fe8d071a6e336c970822313b503f6038800701920ebca018d5f0002003407e807300021f5c9fe83a103ee004463e8d071982346464f8d4903a6252408887f481fb01c4000800d000e1a6c35287450d260c1c5c0825501fa226c38c40fd8e8a0c1c00087d727fa00449ff89ea8193000400380710bf217dc039866880ff06dc3eb4007800e01c400183d30d461a4c2cf9265150d001e03f800700e2000434d86a50e8a17dc34985fd031e03241df83050f8a1f5c4f6871918c6226c12b81b0819301c4003807f031e167c34d8693074a032438c84e50499032600087d727fa35c46608c9f1a9205640a1407f800e01c403f80010e8a0eec182800b019101fe0008009000e01c43a2859f163a063c03f83050193503c064407f800200240c7884501fa26ec14885f90bee19a431a85fd0646525c02b84250f960e942398bcf00fe0b74a0e821f05c20dc40aa8c7e80ff000434d86a50bee1a4c2fc85fd04a624b451c8a47291e0064a9f8789089a1b4c36c8a10800f001c038812711361ce43528745075e0e841b2807f0d4a1d1434981a4824f000400688450d361a4c38c93fd076a50ec660400780e2167c1da8459000200344228009054e000c17d80fd075e04a41d081dd076e2f3ca338155073a001c17485171a2903f6a198c5a80e317842ee807080f700042fb85f9165e01ea046c339060901c62f28b350b9a0234038800100d22fa46bc87d527f9023659a80710e721d0c3a285f70bfa1ccc0c785cd0b16167422c808d25d203e618483b90193318c4f6408d831e0a9c000800307a61a6c3a286930e660bec046830517d21c6454e80c8811b0bec153800100061a6c3498313011a1c6417a80c9a7fa35c46608c7d07c2327a046c31300021a6c35186a50bee17e4a4b8425062212b41459437193603e203dc0010bee17e45d7407180e22c742e686a30e86164c2ce4071966a0ecc2e685bf0e721d0c3a28733075e162c2ce845917d21f540388c59291e087c0ee829100024c54a2e848904ba01ec9fe83b71636341a03dc2fb00060f4c03d84a50996229c150407187421ce43a2807100ff07dc0f4832080e30bec3528745060e) (ReplayFast.packedGroup 6 0x1f4c60480090b2a2f7c00b85cd0faa301c07e8b63026603e45ef8b6302662f0c3a780e1172a10fc7a288cd11a2462c07b40e195622d8c5e1928d180618f405f8b0301c205561b389e081c30dfc3a781552bba2b4c47080e0817f0004167806f0de20e4405f415592165aec31f40fd8b9a16545ef8ab10262578c07cc105112e3aaa07bc8e70d9e264456980e1835226b45fc81952ae902fe25b93dd0561005e00487d30b9a16548ea87d501ee005c5d08bc517ba2f6c27f854f0ed6577c28f8d6d01c224e200bc0bf155a2a2400b8a93155214042a7874f16e60d146da8fd6817f04c405f8c05179603e434188fe817f04c436680bf16e61d8cb388b9c81ef03f45ef8ab102623dd2070cbd5115e239417186c32bea01bc5924033919e24f4468918b180a4afc0708b5c804f1b343698bfc80274afc554400980121674a5a80330012009ca5a83d30fa61f545028a27148e288c5218a81116222cc44c892b0026426450b86350c7a57bc51f40338b4205ea013c7cd001252d42ce87d30b9a00cc1e98027151203dc0bd8a9281ef2ab454088ab1166425449591ef213229f422782ad095a1ba460a40338faa00ca042c01d0046114c49a40338b9a021400494b50b3a1f4c0bd94b50b3a0f4c0c080f7180a2ef45ae8bcb0ec600cc54040f78b3a2cd46ee94a7054604a41d0831d02aa564c07b41818302113c6038b6316f203f45ca812f097a3db20c0cc0716f230245e18bd1150222c445988991256004c84c8b950c7a12b43748c0282f71dfc9dc41798d1e05da0b1c373137104ae098959516a500263ea8008824f2d841b68ad081f32aa409887630afa2344467918b127a4abc57e80e122e62d72070caa90ec64abc57e83832186453c567963f17f903268b98b00817f2f345b98c08812b0e5437782a9012e4a7a046c7cd149500ce1c194631155009e3e68ab080132cd40138a430002009c04687d30b3a0024019881f148e16fc5cf811706620ecc3b28a23144e25444a6854f1e46379477391b2806716742c18032811b009c52180270f9a292c2ce80090fa6009c2e68a47010a0234284877f277204241f789d713da27c41c193ed16de24ec4ef88f1024e243c51f93b7012902363b18d530d9a275c5118a2713da27c427f854f1ada485a042c59d0b9a021a019c0010b4a1ec426d8d4b0ec2292c2d285a10b4600cc042863d147d00ce5018a49144a285436f8a3c804f00242ce80270f9a02fc2e6800100660b845cf881f022e0cc41d083b306f21d941518add1b362aa40468c0707060322046c975011902fe3e687d3004e00242e680bf155203e40b180bf180e03241c18b5c817f30141d0838b15b23ab450483110f0a36ca013c0270b3a00242e687d30f9a02fc3bf93b90212000428490b302a6164c2298b7d02f2557205fcb9f02c6038405f82e1022e0cc41d987650546366c4e38add0119038605f8379022d02fe0708155017d03865578a61152a2a2c53280f10a9e1eb463987f0817f03e40a9403386e60b4430a830503e60e94019910d27ae1a64944402780021f4c2ce80090b9a02fc284881f01c204ac1c88087004e05ec1c182a916122d3c0788f82825716742848109010e1254013812702f5009e07c8026824f00043d883a129521d7cae881a312ca164a070c001017e1674284881f173e049c12e933b010e05ec10f82a914be03844af8a8914da256c60a83af01e239d478d8eed1df6131c095417b9356054a093c001103e1ed4043812682f31a7c22a8c010c5d02fe05f811706f20a8c0a940bf8f5202fc0b18495267605e41c18b6116122d3c5ad80f10c7a3c920bccaad1526297c5448a631b322a920a9c7fb1b3a25ec1d9815282c7021c2ce40bf8b3a055401394a7010e04a43da80bf024e113caf240278caa364c1d9802682ab0e9c1d08ece812b025482f41538df212d205fca8914be02fc0788f1880132cd40044087810e306a0a1c00104ae0aa413a40098b3a00242d087d30b3a0004284859308aa114c35590b30f621dfc0848c4f10264ee401281430c1e1094274840082871d7c947866881f3529c09440e194c6297c544836b1595025682d8f0d20aa145c07040878742307a042c6cd0b46021c3db40098c6a1f4c00487cd1486292c366807f0f6e24e44728a4714464264513407f8ec611a2004c7d30b7e17343e68009022e002403f859d075e0ecc1bc8084811b37c4b228b40810b00043d8808502524d8c6ee40858eca0b841518d9b14b236745f784b515ba1064b22895512b2153c4a9407f874a0e846d240178ec61dac54840098b3a005c3fd94a70012113c83284b31046143c350808480131feca53859d18363b040048129074a0e9c1c8831b063a1d9432b87031d0201fc2c980f72c0501fe00086570ff6529c094831d06360df431a87b10e6a0234a558ded00b601640298671012a4bcc10f86c900fe2cf475a89c3133a483a03fc0f901c201fc3b585c926062d5203fcb6b097a2e0a004c0010b3a306c3fd87b102860024ab6824701a608fc6d68b7d2a5209ec03885928013000460d81430ff6529c31a83bf064600240a993e900fe0a240e7857516f901fe2c9874700e206d44b9807f0d9205545908aaf1556555c5534155817e30146a9878882a70a3424a8a6f097a29fa004c1431d7e049c55b9263167a2bb4004963f097a)) (q (ReplayFast.packedGroup 6 0xfac7df44359e62051475c442d870616aa12cd1010cbe0962199c2cf00de5514a5b8274834f0ccc0d3887088271dfc140440dac4a1cac1c1927882a305449769178880f1de45f0408d811a1f54206876314461d3c2a58a43080e169c0e68a3f0c7a1e1c66c8920880f288c20687630e9e101c2a58a172c7624e447287870c7a28fc1c584132276275c4f192410a6e2372203c42d0faa1594203854b2c7e278c0468a43148e27c43b18205070244cc2308937147242b40d489ed08ba47fc1b38109086616849d185090b261e3c4b24433ab2a275a216c7cd1496101c21587d50aca2fd44f18a43148e27c44ef8a1707024fb449d88432576275a215c5a70399104e99d863510ad101e3ea8407081b15945234407948628fc51189f10e9e152c31e808d16960dda201c5431e8d10063508699019e04da136c277024209b20c5c10503150ffe59a920087fb17342f085e50bba0b921fdc7cd15350fae82f85c120b50f963bc922714f90f865f0865f19f10f663e4800a86830dcc1a083be87af08ac18240fb81f61fea1e5c6cd1c2d0f0635896a2876f324c9f643b1a1ae1eda1d2cd0112750e8e10086d6873b0e0c8aa43958d9e5a621c3c5090f621dc461d43778ec64eb49f643078e8e1d04198822b060d0dc6b6b8aa885a701bc169803286db1b1c10680e0861f18dc187435b8eae561a17ac6d901360bd21a9c94f006503e604d86dd24e603e41374351919a24ec5b38578836704bc0af404d83660132123c077048d0d267c98e6702ae3d2a19ec8cd12764312164cb35059107f679d8f5f02962cd475541cb8efe460c0e786eb0396085c08481fc8673106408c87ea866b128411f432f84a2245c6e989f686530c541154023a642008ca30432783f62e6a192c13319ca0e5c391872b119e198434686832ccd0c268e390a8860709dcb6542fba336163217bd2c117c907e655b81f88577173c15d41a398761d6430d93e528f2068c6de42f58922228423242f18d66569a168c54d05a10b9600485ec855b490415680b085c7080c162836919290b761bf838513e50b6e3b192c325da45c2168c8bf22cd0b2e99e818911dd01fe03f8a290ece2922164cec51c4a055c755429381e60a4a15dc5cb00110ade0ee91dd233d0ac61bb935a855b01e407042a78da208149528729184d00262f08008854b5884483401789ba13b43bf93b90802041c00b4287a3ea0a1c130408b826204cc53140018002022a151c00118b90a860008658852f0004b0240e9800203a2148c0010c650a360008820850b0004571408180020202141c0011cc50a0600084da84eb0004a554233800208ca139c0012be509b60008daa84c30004141425b8002343a129c00117450936000850c848f0004255424180022cb2113c001044d08c60008230847f0004279423d8002192a11cc00107f508de000881e84570004115423580020d22114c0010f39088e0009310841f0004a8541f780024a6a0f0c0010a810776000953a838f0004a8741b7800226ca0d9c001292506c60008498834b0004a4f41a380020bc20c7c00127b9062e0009322830f00049b1418180020a120bdc00108b505a6000935c82cf00043ca4137800247a209ac001221d0416000911681c30004356403380021d2200bc1c709dd00260048595002e00cc51640bf840a47fa019c7cd002e00242e687d30faa292c5118a471486275c3a787630a0225344a895df068a01a449d8939126e22ac483892111e222ec8a48f450af615e450b8137026a19ec2208033144e4a2c51f95d30c7a4f340c3826d2d2a1e1c0eb96648067153c4bf40178f9a00242ca8033152e03843e980090b2a00cc5ee8763002e02fc5c286d92c7624dc856810516a60e0c86e9255164a59fc4f0410580121654019801717421734af1838b164a04140788ec51e1a056475540bf8b2a2f745d0874f251a169c5ec87d517b618f40b38b5307061dfc05f92ef0c061fdc49b83ef036a0c8c85688110562441c19090c32a561a841d383a11b5e2b1a0b3cbdb17b22f743a78167127624e447888e52ba657340da832305ae05a20b3d17917b100ce01987d301c2005c004859503021f540b3893b127224dc478914903164754946817b11ca22bc5568a8912be256c5318aa9154a3054280874f02661e0c953826d2b9a15fc16482cb24060ca4220844310bd059e3ea816683031f4c070801700121f540b3893b127224dc47888e52292062c9468aa5155a2a2455495552ba61d3c16181b52b9a0c8c0b4c77f2381059e55695df15510326556818b1b4629f2019c0e102621f4c00b8523001211642df80c900663cec7ba8f710faa059c0b48181126e45249f78b150ab906060c78181255a2d84aef8b5c831f148c244928d031d00ce09885a70302233c49e87d50066577c9568b608193038409887d3002e00243ea81a30302233c49e92ab0192577c3ec8b90834704c429184590b7e122494695e3031e24ec49c893711ee23948a4857b162a15f438e87231326263c5df8bb9163e2ef433d95cd0c7a4f34b4a8325064e1e1c0639568831f4aac8bc8c312bbe2ff20c5ca891e8a29f20c0d3ef162a2dfa0bdc7630ed22a8a05fc0010b2a4a3427a817b072202fc31684b7020a4d8c94d837b0ff505ee9578af909ee2b5a07ec1b50efe198a07cc1d7143903de098857a81c3) (q (ReplayFast.packedGroup 6 0x1e140f3841d0ca500b61898d09007e349c00c85f10bde00b469a878503ce1074433402f8be617bc28b83de805b0c4c684831f0632302c2fa85ef0082018418f831918161cd40228047008633d402081ef0626342401f8d27003200f420780571a46031c0178d1d07924c844388cc921be00b463282e92c89015e2178c0d1952030c0178d1d2b2611bc6954045808633d402081ef0626342401f8d27003217cc2f885230a7e348401e840f07ee2244446886521f20b8486f8c6500561c94a978ca91a4610bc6064043808a04240838bfb1a46015c29f850b1a42010c05d80c11882072460e4057808a01041898d09063e0c6460585f50bde104c02b8032808b01041898d09063e0c6460585f50bde0114030c0330502015e4a790df199231941748179033d011618f831918161cd407580450086011e690842512b9011618f8c0b008a348c062825b195101160f7842f181a32a405e80b7183a310413c945c808700fc693840f007a01041898d090032302c2fa85ef005e347412988711992437c0168c650fd20ba46c1402f807e349c207803d003217cc2f885ef005e51ac0248863112621f41fb83df0a9e145c195871318c901060f783131a120c7c18d8319007e349c60580430156077c0f1873501d6332467a818904a609ec68e804700c2011469089311aa206b408d860b17f6010402b866505821e94138844d044e038407791e080cb4d5c00440478a7a34c2022c23112ca0f3a020c5f30bde2fec675805f1a46310406b80d3091a32a460e85c108be0f7201fcc0b024200fc020804519c20c4c6848da50156079c0ef81e30e6a03ac2998d35199233d42188c4706164f6c0c482530ae20aac30580f5229501160208c0b03b207540ed80451a12332469a877f0a6614e41868229086208f2022c1d903b634240968d34808317d42f8804519c206f4417803b007e31940158c0b0be6322406f8040808b0c4c18c831f1a12037465480451816011c39a825a808f011c00c8c0b0be217bc2b58d0d0f02059c204832d1a6a237c431404581ba32a41898d09063200fc632802b003217cc2f885230a72348401e80451a3a102c1fb888d0fba02cc03240458a6604846058429008a34d40b385e92a6901160158121008a043444880b310ca017c0bb81e91991043629c8d21007a00640228411299d037618d8d1b06263424090810f0226043468e84290222048408a80dd0ae104360908113021e0c4c684831b1a3600fc632802b02220454703810d0f0200f49f18d20822b0564644410d82260064086916d082e34d2089c0c50186348c67a81eb168d044629b8d30821f00fc632813d191104362188c470ae202cc06ec7811c0d02ae60581d903ce077c6708d3519920c6418f835280d70ee467a4065971a011e2ef8d2a808b17cc2f885230a72348420883f6807f011401f8d09181607640234045a1be302c2fa85f1008a20b40de804799c20c7c1154045807e0b846848019190500fe6058328803317d42f88045003232a4087811518ca342418990df19c24c6c2fa85ef007d006602285f50be217bc00c8d27022604646328d09062633840de882f104a437c01fc2e105f200fa020c7db00d601946208187183900fe0cf8cc88033010401f80450bea17cc2f880191882011c06e80e31912319403581110fb634244178313037a3382023c047008a043460585f50be617c49e3935f2216148c2998d2105020fdc4488833037a02aa00cc047008a043460585f30be2032c00c93c726be442c29185331a420a041fb88911066052c055cce10626342486f811118c900660238045021a17d42f985f1004200640848d1f01c602ac12e8c65091204446848313062a33840dd883511260fd46908423064e07b20a5c5f50be206f20a0c4350282052c74f43cb89d605640ad8e2c876f00344f0800a861f18d441f4309809e4dc431f41a3942e12140d183090d9e292c5238a2d0ec6450451143099446121452581a3148e1acc6e78a17086e0c244ef8763061e0f2c19fd17313c50c3e2428a4b0346291c3598dcf142e10dc18489df13e20c3c11b89ed067e275a187c6b31b9e068c5238a170d9e12145258437132a0c244ef89f1076e278c5188a2729da0ff451f94e92a710c265258a470ec658ec5258a470d9e24ec47b86fb0c7a28fcb1f89e305ea275a0d1ca230fa60c2450b84371b9e068c51c830f147d068e22c859f090a1bcc2788309142e125c24887710d9e373c3598a31147e11943b4917920fa359431a83b1127616e42a588990a1254241e981a28613125c248877113ae285c6e787d3086e1b3c35982f513c61bac056893b0f7a28c41be83090395125e2428a4a8923121452589d7142e373c513843723de203417a893b147e35644f14485890a11641fe859e890b12143e48a46890b285c3c0848514461f3442287e11459121651187811b9e116437987cd09e2061483c856b0b5e444223dc1850b850ede1c08299076d0f2e14c83ca84831b0c1204477836a4cca23ac511004911ce35884768613241c4889095113a1f8c92242ef8bc60022117c1990d721d54177822f0a2e0c22236c37506c10906222824088d7383c8284469a9ee0e0c3f2446589821da43cd445b826250220e6c5b3039906ce16281b288a305147d9444381e23aa2220cb351eed091e123844a87d7) (ReplayFast.packedGroup 6 0x4dc10789350086014c1df825106760c4c1868a47028627c45b882c52666288c516961f147d00fe59e81f9096e04a40c38b350ff6006c5938ad90132033415482b50152347c088807901ae1a4437484a304b20ee401f818f0fae28c43b983eb0ad2075a0c7c2e5011a558206bc29503f227b469f8231147201049b7833b148d02660fc8b2715b22cf44f683bf01ba095c128891706460cec18a831302221b1404c8a4701ae1d443fb41438d321a84355820b0116083c25683bf031e0c5413a401b82524c54966801b02860efc198822503f2396c5934225844e410a0a1c2b321d1006e0a18225055204a48bb801b259a4c5459a81172a6207e459a84df044f3d7c0ac8fb282874b3409484b702860efc179833107fa07e4828422582524c548fa912321d20bcc1fe82e5029a02320a1d3151cb608940a186c5044e0aa41458313077d089e98a80b121d2006c1df825106624fd2112d31504fe245a10ec37902e9086e18895451b49020e3e683930ef24454041948b224604a2041d25d0776020a0fdcaef0d9a1dac0fd8b010fa62bd43db89391176428c57441fbabbe24e445d928115d107ce00589ec81b7036c76a41eb87fa3de209ec13d03d6175c2ec85a7057600bc7258fd10a8607cc7e641f1966a2e2209ec2bb005e07ac2eb85d90b4e07c42a18b351b5204f40f98e34827b04f471181f3891a29f20f8cb3518e107ae15d802f0bb20aec0f68b3503d507b67258e35166a37420f5c9cb19ee0e845c441df886e0bd200bc2e509c6005a0edd0970f4d075e082956083ab002cabc41d3917222ec8a4893911ea1a0c89b41c98d760e8a01dc03b050d0706355869f08aa114cb248c190ea614440194115843204541b241bfa29a0c3c95b41bd840220ec30b822c828f1da431190ab22c904c6098814683771b3415286fa83730e141d2872c83630cc4167877d072256ba0d6c751058a265a0d1c1f11aa1067e3bf823483370b143a88918831304e45d041839bf6098a0abc4eb07963d440ab8e6e82f3056c0ac8e2a82ef4094736815b1f3105d6aa2811682cf01840dc414f8ede18c20a5c5330825011e3a78763008e140440a82c3068a0c8c18288ab2b7901a6393872900d1051e0b58f3a82830b4449e412d93f2068c515412b8256099455d412b9ce638941748e56824b1a74b3b411f8ea6164a026c6f10099046e35d909e822b086c012411389de136414e8a450346281a088c9d713c642e416e410f81e2310a086c00b13ad03d62d193ce81df36944f640e385b2595a070d3d70439037e144952b0515037610582570d2a0cba06dc8ad1fe60bac81c40d7880a28ec60240d387fa1f5a062c7d10faa2ea41de87d10faa03a415c80c5076635a4049814c818b034c06d83bd0fa2031406b40d3857e0ae491e956d01a60ef43e880c50faa1c241488a9a81b755143e883bd018a0ff461440d787661802069c3bd0fa2031406983a7025103560fe82c9027a1142069c3fd05660afc05490e900ee1b8c2cf81e10b31031615d80e88187285c523819b1485030648f8937215a0e5c467840c817b28140d18a42816f1cb4059c939117614aa055c6c7048d02760a08ebe81271c3c1464091a7060bea045c6a9080101ae1c9840680c3176c17740578f5a06fa023c7ab1a9d01165ed8b5d03062e42021c383108d010643a8cca807f1cbc62a403d805e326401e809318a200f465d81570f621aa434e87b307420ecc6a1828f1a0a0994528813314a500f63d98c510d521a741d483bd076a350c682828f1a5e0574132834714a100be0178187291e00f41bc83b521be064201ec02f007a32640c3403d805e523c01e92e3030e1ec4018c12b006100f6051802e8077128c1308401036100be59a802e8063022c54b402f923600bc1da89c91baa051c6d0402f9d5236e40a789c9076a246a016c0d1150d00ae21784d700bd008e37993408033006401f8d27005a3384011811f0622346c0178d1d007a319401581d303b6075c69a8cf5228e2fec06b80cd01a6348c6548c41183a17040a4815b04ce0272015c03d18ca00ac0178d1d0046047c0168ce1007600fc69380190bea17cc2f881bd106a20b44198893008207cc0218cf50062348c20c93510fd6307405980bb083e3104690931509120fd2018c42701b600c2021c023008207cc2fa85f1005a33840de882d103200f4632802b005e34741888d1b007600fc69380192a5e348c2138c0d006232a406a80cf183a31040ad8174808317d42f8802d19c206f44178825005e3474011811f007e349c2f78cc9088e087c0208419083a348c69a8bfb03f633d40488225183901062fa85f1005a33840de882f104a17bc6648447004600f441a88d310663194015802f1a3a047c01d80190fd602cc5998d350ca20a7c035403d804600b467085f50be217bc07190df024a0b8466481d5263900be0178b3518c900be01f8d27082a008c1888d1b023e00b467080190bea17cc2f88517005e2224440887d1066223440481bd0382076c0eb825d04ce34d467a8c4119d610946908c8907ea4c7c24494371839008e0168ce1007e349c2fa85f11a1207640de882f10ee2cd463280231a3a105401740239a1200b467081d90bea17c40de882f007e349c41a88d3007a34d459a8c651b4a20940208023199101062fa85ef05d2067a01ec5f10bde))))) (q (q (q (ReplayFast.packedGroup 6 0x8662df88db0b861f245568185151108463e689d7041f1bbc106c7c9037b0edc3ad41bb8062275a0dcc6f30ac5064e09e89d6831f578c3e489d700160f92063c13313ad005e00480168033006451340c39a8e3f6a044c7c91496006451389d713e202242c08237145902261b383fe80ff0de41ff40198112292c4f8801900fe1f4452186cd13ae0e0c2e4893913da0cec3b588bb058a1eb451184ff06b62c342958a3f1472152c60740198032148c10e40b784364cf203fc019018602dc3b589f100fe278c4f6845d148e01243ea8a4281870de44f040b794621dac4f8807f13c60e045238551144613fc05b407f803227c4154820b01860e44b1f807f147e59f40da83ed0c06285c31a82831a82275c51689091409030e5a589f080ff00dc521401980fe1f4c0c9818f01861dac4f887ad0032278c36d838125a224ec49b90ad1486277c5238299140a031caf581bc8033063c52180c3003206c401bc037148d006606189f113da07e41bd8019148e0b143d68a23006e576497d4193831e030c3b589f11486288c27f8193148e00dc2a781b913c606c499d89ed03f20dec31a801900ad06e62a7874f01861b344ef89f10702567c5b7878b08c20ddc49c893713da28e432790ad00de1b0c158851c83271f4c03f418f8faa01fe5188089149601fc521964b127222ec0b4c76b02a3428c51141278e9a18e40a8407f9446030c3e88523011201fc4f889d714620e0c3dd80fd927222ec85140c3949602263e4808913e2030c4eb85bf0a4629dc52395950aa216647b940c38b7e148c0938a770de6275c4f88a4707261de42a89629142e02f406180fd020a28e451f89e312e6585cb1f81b10e6e4f52093c7cb14850416244825d2b0103f652183f10daa28c45238551117903d699d8a3e81bb166482040c7809205544f640898f9a28c2024c04905c207e451f80c701120e4c5da408986fa27c416286f327da58fc3be8939126e275c4f190ad254a28b404480bd05fe1ba4513963d1445022616293ed126e42b44eb92a5145a24e45118089142e0bfc374963d144d022616293ed126e42b49528a2d144624f43f18939117602249408a26818f27c41628049147e0b840fc87510de6031c525963f13c6567c49b893d215a1f8c07380dd01ea02f450b8a2313ae5654044d3a3011228c207ac2ff086503764f882e103f2012451f8751058a031cb1f89e31496567c49c83810ec61eb451388e50ea20b8451184ff2aca34f448c82e725ca31a2063d63f13e2031c51687cd1462278c06e94af13ae285caca837f013638c426091f51ec503765138767132e275a063c7cd14621dd437391150f5e1bccb1485af017a285c5138a7713ae5a4c363855113c60ab4b20404985c207e43a883670c3e00dc5da804905ce0e4c3e68a31018e037407a8b87232e289c6f98a1681bb0e4c3d782a901ba061c1cd40c787261f343d789f1058a0b84063859b01ea082c15486ef02d2037207ac2e113c6437c4f889d706fe565474f40c787261de44f887ad0c7a17c43799629017a288c97d9631144d0126170861f006e2ed44f881f90ea2555cae681b5124224ac1ac87e313c60e4c3bc87cd146201245169629142e288c044c4c108f5012643489d6806f28fc31e8763011201244f889d7018e278c1c68037142e58ec439893b144e2eec478832301fa574a063d2af127623dc0634037809227c431e87630d9a1edc49d88f111ee574c0da803713c6031e31f93ab13bd00de1c686f108da00dc5af8d8081131d3c511404980921e043da880e809318f42f88951129a1d8c36687a90112275c1c1899f22664bbc3fb81bb06ee078c49d8939126e103c0638119215a2fb402494f7058a224c90792a70a4a5a1c1e1848b2959022631e87630d9a1ea433e86b116be35f451c81a913da0b144eb8383226624e449b8525215a289c8ff93a32b29013e393872311f5000656880011812291c5808001043e1bcc02781270112063c41b958916ee1f5c55689630b022f349d18bdc81132d84027c0010de61f5c5808001148e578c59c836f155a0e141c5804f179a0a6409e90250766410a027c6f3155a0e1459c82010da20a6435a81b90ed617243eb899f0f7e24ec49c8b930c6a06d441d88bb266659d45ff8b770c4203d497f853080032c0410f8001009e578c0938a46809f2ce41b4821880030e4c3e6820d00022ce43bc8219177e08445564001a22a2f9c3d78001179a1de488a87af0662000403781051a96013c0ca8192809f13f414c86b50612013c31a8839107a581c45d891307de0f341ca85292c520222106c20d041e08663e68b6103aa291a107c20f177d08363bc83930419083e100877907261f341078be684230dfc171938517ba21bcb14884322562e4a107ca47041a2ce416280f10c122ab2106c331059e0f820c9cb351c41063e10283810db61ee20bcca890fc22a5a0a1c34902f23cac1a4817902ba38f209bc00d076a3f5a08fc551155904461b280d7842a4902066c7b108ea0b4a04cc7b104161d4c119828a80e72f1c10c807306ca114c22a82df0049006e59a8225022e006a03cc1090a12164c0c9811e803712dc094818700361de433590b1291609fc48b81f880374b3400d403f86c207e4154832e80372cf40fc84b70252061c59a87fb003627b401f86990d421aac108820b041a) (ReplayFast.packedGroup 6 0x43e37990f2820b1f4400340f78dca001a077c6e3000d0386360800681b71af400340c589aa001a060c7cb000d02de3ea800681431c64003408f8f96004203cc341002345cc3e4838f0f9a00444f1965303a9004600883b3259900461cc877900221f1c35091388023001c00882990f9a4b343e48375001a277a02cc7010d1e4d92008c05700f200441cc82d722a604440bb40118f921de402b80b700b251cc0db82d70f8a1f0c03c8b350f9a097400381bd259a0cdc4f680110cda023c0f480a0816f1f2416b87c50f86015c03c8b350f9a09743bc8007037a4eacaf189ed259a0ebc008808f1aa2028674d871b02b63862047ca310ef20444b14859929222cea03ccb350f9a45641da925d023a0e3c3e483bb291a4f5c03c8163035642c453481f2808f155402340698e4201a203cd23f01c101961c180c080c3018444d404588761b6c3de8937229215e439387230235009e39b8292802718d448e40079486009c5f28013000e019403c8c07295e2aa40b5808f008a083c57e408f948601e4603802725961f240ea407994862aa403c8b5d004e2f940098bdb2756578c92d8b37021e2ef203cc02717ca004c5ed8c7906490196521837d004e2f940098bdb07160e4c5ae8325180d009e0098bdb000e1f341fe8c07004e2d74521813d02662aa41c18f6907521102013c7cd180e009c554838522e62bf2013c007148604f41fe89048027001c03c85ad172216845f280651552009c009880716ea37a4603917303be2bf2013c007046e2cdc5548065180e2d741c180790b5a2e440478937215a009a047c39d180d01e603c808716b901e6554808f172201e457e809b000e08dc59b8065180e0b140508205070a21aa03cc007072201e2047d0b3000d020e25c92de80cb001c1c991d8804f495452140079796001c57e8027036a020c603876b0db62aa41c291311276210c0328b91013624941378b5d03fe44ea032ca43000e2bf40418c070db62f2c554876b070a44c449b90ad229202dc5f28027018a2cdc16783312bc62d74097826901b63694047865f0efa019407b8bda80cb01bc3d895c307ae04d403240c59486001c57e8083180e1b6c5e58aa90ed60e148988937229202dc5f28ccd16ba03142d18086818b290c22d8bda816f290c554800715fa020c6038bcb0ed602dc5ae8ccd166e0cc40cb8937215a24e445780db025e369407380ed0e3e10f45de40b78106301c5e5876b000e2bf4af18b3715524abc49c88af122a2ef2041c7cd17ca2f2c3bc87c905ee009c5548a43037a05ac122808313c204dc183817a81071f343e480070016020a013c027180e0e4c3e68bcb0f920bdc602806b166e1de40038afd016e2f6cb1480c50642448c1d783b906be2b640c140c585ae2d7439b83930f9a2f2c3bc962917221f2417b87af000e2bf455481d7020902de3a88bcb0ece1f345f28779016e0b5c5ae81ad155102de283876706420c8c2959301153d009e5e5876b000e2bf45218027166e2aa466692af16ba24e445d8903180a2f2c9408bbc804f290c013861f000e2bf436d8bcb0ed62aa4af192af16ba24ec49b812f21ba308447388f1215a2b3c38f80db135a06a405b819517e6220c3348c050c0a5a0c09384c30c0e3df43578b7517ca2e441e982bb26f9009e5fe877d17961dac0038afd15524abc49b90ad004e2d740628be101b6086a062cbfd0efa009c5ae800715fa2f2c3b58b37199a290a013c38b05ae0c841d7856e800f2f2c5548027166e0314603876b22e62d741c1800717fa58fc567923529ed001e5548b370da6001a062c0272b2e1f243e680c4804f009c60395970f921f340ba800d1485009e5e581b117fa1db4af18b5d15520e0c0139131126e42b40ba80db94860de48618ace800f001c52140c58016290a050c12f148501063ea8b35014201042cc40a18fa20ecc15c80c5074e0ef41dc87cb01de3694050877f0346036a020cb35076603144eb82b313c60ae415e83a70b3e1f2c1dc870903c24b3416e8041130234ea020c041060227b2065d15924ba0ed408e8b3502fe523406583a9044a418c2358e931ef205744eb4227a0823c2c0a28f66844b30a413e87350e821cec12d421d84fa1d040c38c292a8a37720ebc77903ad0866416883110ba21e419683890f0253aa069c6f301a504fe65f8c9d027e30ba108cddd003106e62f482c6831f015c558417984be2ea208fcccd13ad015e0dc8aa90f9a2a6c3e48aad023e29f40bc821911ee084452b81b91552063c31f8a4f2756298c02b8aa10352297c162811f14fa1f3454d96a50cf219dc3e48aad07262a2497d91d91525063e0dc8aa90f9a2a6c08f8a7d0982015c55087c90726086447b88a10422295c3688635182a581c88a83ef091e19ec1ca821d06e1047e3e48aad07261de43e68a9b03722aa44ad895f09121bb4a57962915262a5c3b3811f044a18d460a864f0c9a57bc1f78a8925fa58f43a788b7119623644908b150b8617144459271031e00c2112c7c903722aa43e683930ef2522c02b8aa1043223dc1088a570c7e293c10ec1a90219015e3e48aad07261de43e68a9b043223dc47381b91552084452b86d10bde1ac432195a90e9a1bf43028a7d06e20654a579629275626b45498a9714c6297c2838767023e015a10cc3fb03722aa410c84c114fa1bb42df820d13ad)) (q (ReplayFast.packedGroup 6 0x298c49d88f700f6015c009818f14ae4eac52796d70d6a18fc37f863503064adc53e84bd098229b454d93a30191003e03f8003926e42b449d88f7031e004c55687630686003c0018a97009e01a452b849501ce0d5405f872b05860d9c52f88c908e629f4550806d0352293a036c057002618fc0df818280d3000c007893700d2026454d804f1272239449d88f700262ab41be806d154a252c5444099809e000c007893911ca24ec47b88f1126e01ec02b877f031e004c55687630f5201a41be806d154a060c2f895d3036a2f8452f8751033613f40c9829a80db01ec02b963f03961ad45274069a15a2a5c4eb873114be45240aa8c44809f000c54b800f0686063c03484951512063c5a4804e80d302640208003152e003c1a18937215a452449d88f100ae1dfc0098aad031e03dc1c8806d00d2297c0d88be1154a041c0da81c324f62474550863501b602840d181e880db0e440018a97127623c449c818f00262ab43b1963f026e2a940da85f100d902660018a97127623c449c818f00262ab43b18689040a080c52b8a4f072258fc09b8aa5036a01b693d8aa10352297c162852d1511005e10580168007275c49b90ad031e003c02b823714be0b140738a5700262ab43b183910ea224e43d4836b06ae1a2410182091232293cb1f8aa500062a2200bc7b1023a03dc0d681ab01c207740509315130e07044d281de80070dac162893910b224ec478877f05da0f5428285030646000c08495d3002d003e02b8013001e031c54b80b70a1208dc0868cee801f02940098aad15121d3c49c8859127623dc49b8057031e1d8c4af895b01321a24036868b069e080c1a682070696140428285032cc61f7c0078a971056202c11b90b30276297c06f8a7d05da0f5453682f103ce0672052c3431272015c34380a500ae10dc21d8a7d21662a5a04cca89127623dc03d818f00262ab43b180fd0be22a9404c80b322822a5a059c057031e004c5568763046e42cc52f8a7d05e218d499d811f14ad026602b801314da02642848237016503f649d818f0f5201ec1a1893900ae23e435980a594da029406fca8900ae063c0098aad0ec61ea452f82c5033614b427e8a97016721044eb800b0425029611b81ba81330d0c0dd407b80ae063c36d86d90da6295c53e91571549015e544818f00f61b4c55286db14ae4cec31a917314c619fc5498013155a1ea484c92fb1242425402b407fa756298a03dca9300262ab4544854f09fe063c3b180b3226d01a6162847d06ad019eaf18a5e80af0b1452f818f00262ab43b1819714ae45e40d88aa4809f02dc54d40178f62038c3a9811c8027063c3b98013009e0cec3e9801700ae2a2454d8a5f0eae275c08280f119fe2a4c1b5806714ae58fc5528069076a09dc1c8810901fe0aa4071820b0f6201ec19080df01320a247c694790de200bc12a81f528c2167c0d7848707b608fa03dca5f009e0dac0c787d315361d5c08280f119fe2a4c0338a5707221dcc19d80e3002614243d8878112be256c0e18319070e0a1455081af15c218dc7638efb02e63c7a034c39105521ec41df83c7065d019e02782c500f6063a02bc07f002f2a243e98a9b020a004c0c78017046e2a4c3b580fd2c95005e0c78a890fa62a6c4eb8a5f01e204143ab8cff1526013c1a1837b1b96293c19d877321be041c781859f08b2005c75b83bd22b20ea492e948d1aa24c1200bc33b14be03c40278dcb1dde063c3e98a9b020a1d5c67f8a93149e015c0b2817100ce0b6418b8319032a3bf476e9531070207647668017137d019e0098509009e0b1410181050f62257c0cf8387050a1e645508f071e0225ac3238645075a08ba027c0130f02257c4ad818f14c60b5c54493ab149e1f4c54d81050676240caf189d721be4f6c52f875701e233fc549819f070e1e5c5508ae127f206641d983b51db23b2c7648eaf0c8a0a7c8d84013952e004c54487d31536063c082804f15261dac0a0964a809f298c3e98a9b031e0414366804f154a019c53e833d09823d1421f88a1119e123c1cb83ef211a1252033ca630fa62a6c0c79157092a0c944eb404f831e45e449b9149018e2c52009c04f14da063c3e98a9b020a2a5c48193ab2bc606d49ed8a4f14be019c21f8a7d151201a454980a5154a45e40a3893b154223c400991e680d31dac2a681d322cd019e08293ab149e1ad4af18a5f07160b5c0c786cd0f520d4454487570a0201a42bc88f9119e07fc100893d06ba295c3db83b300cd013e0c787d3153604143668a9708760d4491088f715265a5c14a804f14c64eac54496d72282019e4768a78809f063c47b93870d9a5a5c0f286b3098a2264231843b0f52013c52b839103962a942f891792d0a019c333884a809f10ec3d48381040a013c66740c981922a5a0f4d6bf14d9076e1e2949b03b5078606284d3101d01e6379807880231bcc00840178de60862003c017000d04b6379812c817b1bcc05e41dfacb2001a020c041000d077615b800682cf1bcc0b341d78de613e206cc6f301b107562ab8006838f1bcc57f40938126001a0ded46d000d06b68ce800683570a0c00341a39dae001a0cac6f305e5060e3798c1482ff1bcc685417b8de61e920bbc6f31149058eb13800682b726840034137acfa001a09ac97d000d04ce1118006824f5844003411d83ba001a08dc1c7000d) (ReplayFast.packedGroup 6 0x494003800b001e014c068802d0f221e5c018d473031500b600a800721be092a010c5370371003e0078006802b001c00a8021005a1764007402d802a02dc0658021800e005405b800f06ce001c027803103f9007608280b701d10056003836700420074018801503fa00d401683d8806b16e409e85bc802b001c010801d00b6000c00a87cd05fa0f640984015800e008400e805b00622cf400a837d0b5624dc8a48b15005a0bf41928b4e805b001c010801d00620d9c02b81fc802b0d9c003800300420074018805b03fa07e400a82fd05763a8a00ac16b19623204798806703ee0052010c0610f62008417e8165000e032c1ec8b3d0d9a00b46cf92df078e017a016c0070752008417e806101960f6459e86cd0f620ef40b281f9006a0054041802c806b0d9cb408187007d00b60038061216606e422783a90042456406583d90016048c3d8925d077a0eec0fc8367002a089c2cf86c7005a094448b803509020a5c258861103b500b6010800702460d9c1d480cb07b20054016822680c3008417e8003000e016c0188061167a01945848007024616642218b4e80c31f24003800b019500860be83bd03f20d9c2ec806100d22c5c01040699ba60082030c007006207aa02dcb2506d62d4a010c3fd0b1d0076003804f003a1f341ec401d809e07e41b387b1000e000c59e86cd003a1fec0a692e50576160c2c2800b05fa05ac02f92df0972131403386c7090203fc080802101ca016c1f48285223d017e1b3837d007e005200ec04f06ce001c00e8057857607c200ec05f003a2cf4366800700060bf40b580571b3e057496f405f8f62061c027800700be0bf415d81ec80bf00743d88187000e000c0b58d9f1c8e059c0f6401d8f62061c02780070006168c00582fd02d6041400e8e27028a437c709401d809e001c1b385a3089e42cc02f8061009e168c01c800706ce113c859805f00060bf40b5800b0f022cf40fc87b121be32cc05d84c509920cec6d9806708f207dc75d8015013a16ac1d3893d0cae1f8c00e919480cf2d141b58b1080bf16445c4823900f9015e0278007000605ac2df85bb1b3e142479a8167038e1642027c007166a013a028c049030e087448d404f8f62000c6ee818701aa01261d08128803b04642e240178f920032003c017000e007408289f113da0b140019595148e292c1c187631842278c1c88f69191e013c5258763000656541628a2d1842278c2df89091c9e16e450281f713bd005e00e80c0800f27b400e80490032005c2d0808d000d005e00b82130031005e0208105148e27c400c80030b5a16bc5258e4f0efe277c02889e30722005a028ca4b0006285c1ce893911ca24ec42187631462393c1c186d912a225341028a2326d606148b8965101f2106c1d84049803a04144f889ed0032000c0b28a47016e28c402485ad0b5e285c52586d926d6288a024c50901820ef45238a4b0706393c96189df126e42b402489e32bf20d9c2c9858d049a374a024c3bd026603dc07083b50752144a00ec0190092142400e93a32d1a02f200ec049003a0064028806d149501462d787772a0258c405e4049803a27b44f8801900060144aca8a2d148e01242c08a4b0f9a28c48ac806700ae16cc50b80d909823d62028c7c9145a000c4f887d300d228c200ec0510fa601c402889ed0032000c00e85a9149627c41629595148e01240af401d80a2006404682e50f9a01ec02f877f0039017e8fa842b006e292a00ec01900a2023403887cd003a1524285874109fa041c883810905ca01ec8ee89f100060e4400d837b075e038c19080250302070c05381132c4a04b200ec019011a0b94210810700f6033c24e89c5015e017c00e807707220abc0e2934480f7006404680090186000a038c051003216843bf808d05ca4ee400484210121014600c80510a1227b44f8800300da292c2d787770f92494452389e30ea2012436895f910de21b447888e51a9a486451f406d93da006485980030d9a27c423480191462285c26080bd085a24f43f1893b11ee23c445088430d9a0e0c51185c70b86154c0b6816f0a960614523877100da278c10282f5013619ec13784932d4a06d41f786210c6a053c51f406d93be25444a6825d2d2628fc1e08a390eb2447431a891d0c9219d2028c05100cf000c4f88a3113da5654516806700d30194525406793e200643bb87c924a2291c4f1804906fe3d7c1d08f6880a328c44f889ed0006015c0288049145a291c3e48065167901464f88019000601442d9839f01ba16647d881591eb9015e51889f113da0064001836706f601442d99595142e28b402b86e1113d015e21f84c10d9e499c6f5809513c501460018a4b058a56540af404f816e28c2013c2370031004e1c994af277a1bb43bc87af211a08840e784a907f20ee40388321004e085c7c3400f820a002a001c18f00262ab43b1807b0f6e000c5318067009e02dc036804f002601a452b800f149e01040018a6307160b8416b893b108601ec02b877f153601fc31a81d521720ed41d789d701d20c8486f81b527b608047c48e290256025ca47826b19d20524028407f927223940c78013155a1d8c8b88a8880db013c05b89d70026003c0018a6307160b8416b893d0fc6002c59a8a9b13ae12e43d983650d4202046dd85c680d3000c8b98a62809f000c53191730006))) (q (q (ReplayFast.packedGroup 6 0x140088a4b0fa628c45af80430c6a5a949c38a1704822812021c759000a00b401d803f86c20ebc181402d800a004452589e3007e24ec421802c807f4aac001403b800a004452587d31462289cb258939117605a4513402d93be278c0168385000500b642d88f280531684007402786c2001200fc5d9001d006e013800480271f34001801b0026007c5d480130fc210fc2608ca31445007e5d48b7f0a020614290401b80062e8400987cd030a0e4c00d86ef041a28b200dcb8517a61304578837f0136006cb219056803752840bb80af1cf5004e3e680131726000c5ee802917cd004e0088b6117ba000c09c801b002600b43d787cd03ee07345808a7706fe05e47b287c51ee9004e016800100262e4c5ee87cd17ce130421f801f000500b63e6802d0dde0834523402d97ce2f74001801116c204e400d87af00022c04102837f00522e4c376844506da2efc58a88d1231610e48ff83671672069c0e8806a805310fc260801f9946291a00dc00316ee1acc5ee801116c204e400d8bff0eea1b9cb5f88cd11a202b48c58b9300260a9c580401b96ee2f740088b612ae61b2c2f881390d6610ec26296bf1962233444c88f7184e5a1423196970df6081410486411095003e007801b000a00241da856e80372cd408b8017876a0022007c3a90013000c004801f001e30f425b8695002e1a9c051958f00ba120a00bc7b10b3a35d2004c00300120b24076812907420e2c08b800480132cd40c38029002e003c00280030296001411b800912361f344f88a4b022e0d9c2c08a2c802f006c01482d72756005c29f8547138a06dc03b8b8106c5006e014800f05ca0b5c29c80178036005c1d08362805300b40148005001e0b941c591390fa64f8c00b402d805200144da8017227500a600f81871236578c00c401f87fa003e00f8599001e359c0658b350006246c0c380c2801f00a46b3802d001e032c59a801f000628c44f880190b323a44061803b18ae15244f78f791316062201dd1dd030e00640028b35007630b40de81d7220e00f43e3831107420c1201ec0050112203a01dc005084e11c411f803b291602240f0402d863a032c6b380030252061c01480cb166a1dfc108400f8052001403780cb1ace2cd400181210296006413a831d001e04a2014d2cd0196007c00185991fb63de40ac83a120c500862cd803c803f007c06585930a121ec40018b35010e001400c805102e9007e00f80870009007e01080eb02061ec4084801f089e115434f86ab010a000c03780cd066603cc18f955901620ed40944021966a11240438005046e042c00c93c700a62c5c2cf891a80370b5c1b280178d421aac06b8215011612b200ac37906ea0012007c1871bb9001e3e68016800b000c0078021000a006c1d084b7030e04a2002c007000a0aec01e8021030e001c00282bb001e005486f802599ee008e00189cb03d900561d0801a800b437c00d8007001a00841bd824f0476003c00a8003074204143e48023000a00d42db82770052166401780248053127c15185990321001600d8007001a1f24082802106f6093c11d87b1000a071c151849f02ce540a002c00f0006006c1d080210f62061c0038015020a1f24011826d000a00960d089cb19ed001600d837b0042090c00787b1030e1c0c00183a1000e005408287c9004605ac0a183af02ae078c1368781043e09242cf84790009008e003800316ae2ca40d98bea800b2d0c69c8ef30072001402c8e388043003c00a80070006437c3fd891b06f6087c010802d0576008c01283b3001a1c0c6ce84b50f0204143e4826d075e054c52c876517de16643c887970832078c2c18033065a00a418c886502d601d41f38338805b0084003800f21be1fec0248002804b001c007891b0b3e1744003800f14b2006c1d984b5123600343c08021016a0dec10f86c70896119c2378d9b0b32160c016854307a20cec0848bef0eca00940f18edb065a36446f688632236213ca35840f09a23a12016c007001e246c00d8023001a11bc2cc858306f60084225803f0ee600b201fc01b000e00343ac8737001e246c01185990b060dec00183a1050a04143e48bf112f6100c2dd849f03ee4aa40218984805b09d40198053183204140878c2480470084007800700061ec461e92a300790086007800700421ec401e92a3027d008600780070042437c6ee402180360dec007800700420034082802f0b3e1664011802d015607dc2d680a900a604040a987910f2e09d2016c021000e00bc2cf837b0d8e1664224800d020a008c24085830766003c72d825521be054c142818d28c1008e36384a129220cd4a66802307e60f8c7354029800e000c5ab812f1346269c5f590d3241d00860078007057602e200dd0df001e0054003800317120ff400d816b1e5e3adc001812f161203c45a7401b80360df4007800700062d5c594812f24aa07f48c587c5001624fc5f585ab0209006e0078015000e000c00d90df17121fec04e83fd00161f24010816b16ae0e0c5f5402180063cbc656815d030e3902007c3a9001e00541da8f5f1a66001c001904302ba437c73c8187161d003e2ec925d22b2303400a800700160ed41dd800f00421f241d48781077a0f1c86f80031bea37dc6f0802908ae2e3c20c81190086271c471400f876a456492e8c0d0752018c1d583bd0512) (ReplayFast.packedGroup 5 0x517401180018002166200cc00f2756175c1fe85d900221ecc89d86990d42006413980b8803344ec34c801122e60df45e4945d004500060008013876a4b32000c08f2756004c0008903166a1f4c16b837d0022006ca2e811102f612d4859801902c1006e047837d0026000400d82d505ae00a43d88b3500220cec1368285004e02d43b2837d08fe2fbc4bd8143083a05841c2896d12d24652013c37d0036009c03c87b106fa00a40098001050a027c38182d504da2cd419d8765011e003c1b2814302ae3d342c286990d42058402a827305420e1423c892712da2e7c8ca40298e8e14442878114804f0df4039401b80220ecc0bf927d2cda4f6407d401380221e04007801306fa0ff40394019870a07ea009d5e30015004601d8a4b000600640138011016e004c01b803b0b76003a009c011003600a4009803b1462292c5238763006e285c36c9131127a1f8c00c804114460b6c0c285c30c6a12e40164037803600dc8598a26806f00ec5258011016e28c40098a47258624e445d876302a100b60ea913a8037006c0098a46803700ec5258a2d0ec6006c50b82cd1445006e00c803b1496000c00d8027870a0cfa00dc0110076292c51680190f6600dc4ef800f004e16dc2cc92c31276006c08d8a05008a278c8b980188037239c00880ef00321ecc01d8a4b006e277c0ff86ab042a278c36d801b147217bc35c874d184e281409380c50059006e00c821513c60044007803713be058c51f81c9140a150c09a4019800600ec525803713be004408289f10032006c523820307065654516800f0ec600f450b85a714622d24511403d87062b5446489370e564ac201dc011018100de00880c1002202dc9d580050022041400d8015149628b45238a31008e288a016c09302b5009e00880b680270414008c011004e27c400c80130fa61f3411b8a47149628b43b18037000606c421583832b2a278c50b82691191004e0168a4b0726009c00c802d149652bc3e489f10026476451640138aee004a016c0270f6a00f2013d5e3002300149d5802d148e00140088a4b006e00ec01f8215071a009c1d9955e807f18d400280111496277c4f18dd70c7d00ee0028011149600b4523803713be00ecaef89e3000a0044525893b1086000c1c292bb11e611dc50b403b805a00140088a4b267600da016c00513be1f4c01d802d0086012451c8759007e0044525865b22f228fa024ca31000a004452586cd13da1d540cc80490c6a371c2608a1722f2455c51f4049800a004452589ed028e03d2021c0050022292c016838d00761b344ef8b5f13da24ec47388f7008628e431181cb147d010e49d88f7005a)) (q (ReplayFast.packedGroup 3 0xed41d083af000600040038009000a0b3c5f0800b001a01bc3d88237006200cc0d28b350b7623bc66282cb00a6160cb63891b181e43ac305804d15ed002e15d813d2a8a246c67b948f004500263b980d3005e2cd401240018002023c3d993ab05ae0e2caf192cd2276003c00886a10032002c1d9878112060cec082826d076a2cd400493db00262fc43b282850b3e061c0408479124e050c0ab804b173e238c37c80391d05006600782bb0716000400f801380222cd467b400180024b32004cbf70a7a16da000c003002200641b9801322e6002400581050036000405c401b8006004400c917306e6004c004800b020a) (q (ReplayFast.packedGroup 1 0xc000800500de0ebc1da801500122f84005800d001e00d42db853d0826041c2a183030d2a1a74353802103de00ac258948f0b325632007c017002a) (ReplayFast.packedGroup 0 0x22001c001800113c20012003c3b5002e00741d08017000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31277 : (runProg 6 (evenMask 217) (s31277,get4 s31277 0) p31277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h75 h77 h78 h79 h91 h96 h106 h126 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s31277 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3388,(R Z7542 u46 46),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),(R Z4845 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1814 u67 67),Z5867,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2576,(R Z6852 u46 46),Z2576,Z2576⟩⟩,⟨⟨Z249,Z3632,(R Z7840 u47 47),Z249⟩,⟨Z1167,(R (R Z5012 u79 79) u106 106),Z1167,Z1167⟩,⟨Z1973,(R Z6236 u77 77),Z1973,Z1973⟩,⟨(R u53 Z2727 53),(R Z7006 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3808,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1335,(R (R Z5310 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u57 Z2089 57),Z6474,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2884 u64 64),Z7132,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4490,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5722,Z1568,Z1568⟩,⟨(R Z2321 u47 47),Z6718,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3052,Z7399,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,(R Z7649 u47 47),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z4865 u78 78) u106 106),Z1077,Z1077⟩,⟨(R u68 Z1851 68),Z5994,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,Z6895,Z2623,Z2623⟩⟩,⟨⟨Z304,Z3684,Z304,Z304⟩,⟨(R Z1203 u32 32),(R (R (R Z5045 u62 62) u79 79) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2012,Z6294,Z2012,Z2012⟩,⟨(R u117 Z2745 117),(R Z7060 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u75 (R u68 Z581 68) 75),Z3858,(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨(R u91 Z1389 91),(R Z5381 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2162 u46 46),Z6541,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2920 57),(R (R Z7167 u46 46) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z895,Z4658,Z895,Z895⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2428,(R Z6744 u46 46),Z2428,Z2428⟩,⟨(R u128 Z3096 128),Z7439,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3539,(R Z7737 u46 46),(R u4 Z149 4)⟩,⟨Z1115,(R Z4898 u78 78),Z1115,Z1115⟩,⟨(R u53 Z1888 53),Z6061,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2673,Z6936,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z347 4),Z3726,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,(R Z5150 u106 106),Z1231,Z1231⟩,⟨Z2038,Z6342,Z2038,Z2038⟩,⟨(R u117 Z2783 117),Z7077,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z655,(R (R Z3967 u62 62) u126 126),Z655,Z655⟩,⟨(R u96 Z1433 96),Z5525,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2232,(R Z6586 u46 46),Z2232,Z2232⟩,⟨(R u121 Z2940 121),(R Z7310 u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4723 u62 62) u126 126),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u1 Z1663 1),(R Z5787 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6781,Z2472,Z2472⟩,⟨(R u128 Z3243 128),Z7459,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨Z175,Z3583,Z7789,Z175⟩,⟨Z1134,(R Z4951 u79 79),Z1134,Z1134⟩,⟨(R Z1945 u46 46),Z6122,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2700,(R Z6967 u46 46),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z404 1),Z3775,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1288,Z5261,Z1288,Z1288⟩,⟨Z2066,Z6409,Z2066,Z2066⟩,⟨(R u117 Z2834 117),Z7107,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z730 u11 11) u47 47),Z4142,(R (R Z730 u11 11) u47 47),(R (R Z730 u11 11) u47 47)⟩,⟨(R Z1497 u77 77),(R (R Z5584 u62 62) u126 126),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2268,Z6654,Z2268,Z2268⟩,⟨Z2999,(R Z7360 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z986 4),(R Z4767 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1744,(R (R Z5841 u62 62) u126 126),Z1744,Z1744⟩,⟨(R u128 Z2494 128),Z6819,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3331,Z7491,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R Z7574 u46 46),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R (R Z4849 u78 78) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1818,(R (R Z5872 u62 62) u126 126),Z1818,Z1818⟩,⟨Z2585,(R Z6874 u46 46),Z2585,Z2585⟩⟩,⟨⟨Z264,Z3639,(R (R Z7849 u46 46) u47 47),Z264⟩,⟨Z1176,(R (R (R (R Z5019 u62 62) u79 79) u106 106) u126 126),Z1176,Z1176⟩,⟨Z1977,(R Z6253 u77 77),Z1977,Z1977⟩,⟨(R u53 Z2732 53),(R Z7018 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u91 (R u75 Z535 75) 91),Z3827,(R u91 (R u75 Z535 75) 91),(R u91 (R u75 Z535 75) 91)⟩,⟨Z1339,(R (R Z5338 u62 62) u126 126),Z1339,Z1339⟩,⟨(R u121 Z2121 121),Z6493,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2894 128),Z7139,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4561 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5740,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2332,(R Z6727 u46 46),Z2332,Z2332⟩,⟨(R Z3074 u64 64),(R Z7408 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3493,Z7673,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R Z4875 u78 78),Z1093,Z1093⟩,⟨(R u68 Z1859 68),Z6010,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2646,(R Z6919 u77 77),Z2646,Z2646⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),Z3696,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R u96 Z1210 96),(R (R (R Z5052 u62 62) u79 79) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2021,Z6309,Z2021,Z2021⟩,⟨(R u117 Z2750 117),(R (R Z7064 u46 46) u77 77),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3862,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5401 u62 62) u126 126),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2211 u11 11) u47 47),Z6550,(R (R Z2211 u11 11) u47 47),(R (R Z2211 u11 11) u47 47)⟩,⟨(R u57 Z2927 57),(R Z7294 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z908,Z4683,Z908,Z908⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2433,(R Z6766 u77 77),Z2433,Z2433⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7445,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3545,(R Z7755 u46 46),(R u4 Z158 4)⟩,⟨Z1119,(R Z4902 u78 78),Z1119,Z1119⟩,⟨(R u117 Z1905 117),Z6074,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2680,Z6941,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z361 68),Z3735,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R (R Z5176 u62 62) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2047,Z6361,Z2047,Z2047⟩,⟨Z2806,Z7083,Z2806,Z2806⟩⟩,⟨⟨Z663,(R Z4035 u78 78),Z663,Z663⟩,⟨Z1452,Z5538,Z1452,Z1452⟩,⟨Z2236,Z6594,Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z7333 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4734 u78 78) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1694 65),(R (R Z5805 u62 62) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6786,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7465 u47 47),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3589,Z7797,(R u1 Z182 1)⟩,⟨Z1151,(R Z4995 u79 79),Z1151,Z1151⟩,⟨Z1954,Z6133,Z1954,Z1954⟩,⟨Z2713,Z6976,Z2713,Z2713⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z3782,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1302,(R (R (R Z5275 u62 62) u106 106) u126 126),Z1302,Z1302⟩,⟨Z2071,Z6426,Z2071,Z2071⟩,⟨(R u117 Z2844 117),(R Z7114 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z760,(R (R Z4245 u62 62) u126 126),Z760,Z760⟩,⟨Z1505,(R (R (R Z5670 u62 62) u106 106) u126 126),Z1505,Z1505⟩,⟨Z2278,Z6666,Z2278,Z2278⟩,⟨(R u57 Z3010 57),(R (R Z7367 u47 47) u77 77),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4794 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1762 u106 106),Z5851,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u128 Z2499 128),(R Z6826 u47 47),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3351,(R Z7508 u46 46),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z7594 u47 47),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),(R Z4854 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),(R Z5966 u77 77),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2602,(R Z6885 u77 77),Z2602,Z2602⟩⟩,⟨⟨Z277,Z3649,Z277,Z277⟩,⟨Z1180,(R Z5026 u79 79),Z1180,Z1180⟩,⟨(R Z2001 u47 47),(R Z6262 u77 77),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2737 117),(R Z7028 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3831,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 (R u75 Z1373 75) 91),(R (R Z5361 u62 62) u126 126),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨(R u121 Z2128 121),Z6506,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2902 128),Z7150,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5748 u62 62) u126 126),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2346 u77 77),Z6735,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u128 Z3083 128),Z7424,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3501,(R Z7679 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,(R (R (R Z4887 u62 62) u78 78) u126 126),Z1103,Z1103⟩,⟨(R u68 Z1864 68),Z6022,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,(R Z6923 u77 77),Z2663,Z2663⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),Z3712,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R u96 Z1216 96),(R (R (R Z5056 u62 62) u79 79) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2026,Z6318,Z2026,Z2026⟩,⟨(R u53 Z2754 53),Z7069,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z603,Z3875,Z603,Z603⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5408,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R Z2215 u11 11) u47 47),(R Z6557 u47 47),(R (R Z2215 u11 11) u47 47),(R (R Z2215 u11 11) u47 47)⟩,⟨(R u121 Z2931 121),(R Z7298 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z915,(R (R Z4701 u62 62) u126 126),Z915,Z915⟩,⟨(R u96 Z1646 96),(R Z5776 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2441,(R Z6770 u77 77),Z2441,Z2441⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7449 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3550,(R (R Z7763 u46 46) u47 47),(R u68 Z167 68)⟩,⟨Z1123,(R Z4923 u79 79),Z1123,Z1123⟩,⟨(R u117 Z1913 117),(R Z6088 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2689,Z6952,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z371 68),Z3741,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R (R Z5190 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2056,Z6374,Z2056,Z2056⟩,⟨(R u53 Z2810 53),Z7087,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4043 u62 62) u78 78) u126 126),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1469,(R (R Z5557 u62 62) u126 126),Z1469,Z1469⟩,⟨Z2248,(R Z6614 u46 46),Z2248,Z2248⟩,⟨(R u57 Z2950 57),(R Z7344 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z966 u67 67),(R (R Z4745 u78 78) u79 79),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1706,(R (R Z5816 u62 62) u126 126),Z1706,Z1706⟩,⟨Z2485,(R Z6790 u47 47),Z2485,Z2485⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7475 u46 46),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3595,Z7810,(R u65 Z202 65)⟩,⟨Z1156,(R (R Z5002 u79 79) u106 106),Z1156,Z1156⟩,⟨Z1962,Z6146,Z1962,Z1962⟩,⟨Z2717,Z6985,Z2717,Z2717⟩⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,⟨Z1316,(R (R Z5290 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2077,Z6442,Z2077,Z2077⟩,⟨(R u117 Z2848 117),Z7119,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z771,Z4287,Z771,Z771⟩,⟨(R Z1521 u32 32),(R (R Z5696 u62 62) u126 126),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2292 u106 106),Z6682,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3028 121),(R (R Z7385 u47 47) u77 77),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4824 u62 62) u78 78) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,Z5856,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6836 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7516,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3469,(R Z7639 u46 46),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z4861 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),Z5982,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2609,Z6889,Z2609,Z2609⟩⟩,⟨⟨Z289,Z3675,Z289,Z289⟩,⟨Z1186,(R Z5038 u79 79),Z1186,Z1186⟩,⟨Z2007,(R (R Z6280 u46 46) u77 77),Z2007,Z2007⟩,⟨(R u117 Z2741 117),(R Z7056 u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3837,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R Z5373 u106 106),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R Z2157 u46 46),Z6526,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2908,(R Z7160 u47 47),Z2908,Z2908⟩⟩,⟨⟨Z882,(R (R Z4615 u62 62) u126 126),Z882,Z882⟩,⟨(R u91 Z1592 91),(R Z5756 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6739,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u128 Z3090 128),(R Z7431 u47 47),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3530,(R Z7693 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,(R (R (R Z4892 u62 62) u78 78) u126 126),Z1108,Z1108⟩,⟨(R u53 Z1877 53),Z6046,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2668,Z6932,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z340 4),Z3718,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1223 96),Z5111,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2030,(R Z6334 u46 46),Z2030,Z2030⟩,⟨(R u53 Z2760 53),Z7073,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z615,Z3883,Z615,Z615⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5415 u62 62) u126 126),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u75 Z2224 75),Z6570,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z2936 121),(R (R Z7303 u46 46) u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4714 u62 62) u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R Z2451 u79 79),(R (R Z6775 u46 46) u77 77),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R Z3233 u64 64),Z7455,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3566,(R Z7783 u46 46),(R u68 Z171 68)⟩,⟨Z1127,(R Z4938 u79 79),Z1127,Z1127⟩,⟨Z1924,(R Z6106 u77 77),Z1924,Z1924⟩,⟨Z2693,Z6961,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z378 68),Z3760,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5233 u62 62) u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2061,(R Z6390 u47 47),Z2061,Z2061⟩,⟨(R u53 Z2820 53),Z7093,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z708,(R Z4111 u79 79),Z708,Z708⟩,⟨Z1473,(R (R Z5575 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2258,Z6634,Z2258,Z2258⟩,⟨(R u121 Z2974 121),(R Z7356 u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4750 u78 78) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R (R Z5830 u62 62) u126 126),Z1729,Z1729⟩,⟨(R u128 Z2490 128),Z6797,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3317,Z7481,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3609,(R Z7833 u46 46),(R u65 Z214 65)⟩,⟨Z1161,(R Z5008 u79 79),Z1161,Z1161⟩,⟨Z1968,(R Z6156 u46 46),Z1968,Z1968⟩,⟨(R u53 Z2723 53),(R Z6998 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z466,Z3800,Z466,Z466⟩,⟨Z1328,Z5303,Z1328,Z1328⟩,⟨Z2081,Z6462,Z2081,Z2081⟩,⟨Z2878,(R Z7125 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4414 u62 62) u126 126),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1537 96),(R (R Z5707 u62 62) u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6702 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7392 u46 46) u47 47) u77 77),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4841 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1803,(R (R Z5862 u62 62) u126 126),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6844 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,Z7525,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7552,(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R Z4846 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1815 u67 67),(R (R Z5868 u62 62) u126 126),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2581,(R Z6853 u47 47),Z2581,Z2581⟩⟩,⟨⟨Z250,Z3633,(R (R Z7843 u46 46) u47 47),Z250⟩,⟨Z1169,(R (R Z5014 u79 79) u106 106),Z1169,Z1169⟩,⟨Z1974,(R Z6238 u77 77),Z1974,Z1974⟩,⟨(R u53 Z2728 53),Z7007,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u91 (R u75 Z522 75) 91),Z3809,(R u91 (R u75 Z522 75) 91),(R u91 (R u75 Z522 75) 91)⟩,⟨Z1336,(R (R Z5312 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u57 Z2091 57),(R Z6478 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2885 u64 64),(R Z7133 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4506 u62 62) u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1569,(R (R Z5723 u62 62) u126 126),Z1569,Z1569⟩,⟨Z2322,Z6719,Z2322,Z2322⟩,⟨Z3062,Z7400,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,(R Z7656 u46 46),(R u65 Z33 65)⟩,⟨Z1087,(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),Z1087,Z1087⟩,⟨(R u68 Z1853 68),Z5998,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,(R Z6897 u46 46),Z2634,Z2634⟩⟩,⟨⟨Z306,Z3690,Z306,Z306⟩,⟨(R Z1204 u32 32),(R Z5048 u79 79),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2013,Z6298,Z2013,Z2013⟩,⟨(R u117 Z2747 117),(R Z7061 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3859,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,Z5387,Z1394,Z1394⟩,⟨Z2189,Z6545,Z2189,Z2189⟩,⟨(R u57 Z2921 57),(R Z7168 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z897,(R (R Z4665 u62 62) u126 126),Z897,Z897⟩,⟨(R u96 Z1637 96),(R Z5768 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2429,(R Z6745 u47 47),Z2429,Z2429⟩,⟨(R u128 Z3097 128),(R Z7440 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3540,(R Z7738 u47 47),(R u4 Z153 4)⟩,⟨Z1116,(R (R (R Z4899 u62 62) u78 78) u126 126),Z1116,Z1116⟩,⟨(R u53 Z1891 53),Z6062,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2677,Z6937,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z351 4),Z3727,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R Z5154 u106 106),Z1235,Z1235⟩,⟨Z2040,Z6350,Z2040,Z2040⟩,⟨(R u117 Z2785 117),(R Z7078 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z657,(R Z3987 u78 78),Z657,Z657⟩,⟨Z1447,Z5528,Z1447,Z1447⟩,⟨(R u75 Z2233 75),(R Z6588 u46 46),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u121 Z2942 121),(R Z7315 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4729 u62 62) u126 126),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u1 Z1674 1),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6782,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u128 Z3245 128),Z7462,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3585,(R (R Z7791 u46 46) u47 47),(R u1 Z176 1)⟩,⟨Z1135,(R (R (R Z4977 u62 62) u79 79) u126 126),Z1135,Z1135⟩,⟨(R Z1948 u46 46),Z6126,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2703,Z6971,Z2703,Z2703⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z3776,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1291,(R Z5268 u106 106),Z1291,Z1291⟩,⟨Z2067,Z6410,Z2067,Z2067⟩,⟨(R u117 Z2835 117),Z7108,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z731 u11 11) u47 47),(R (R Z4182 u62 62) u126 126),(R (R Z731 u11 11) u47 47),(R (R Z731 u11 11) u47 47)⟩,⟨(R Z1498 u77 77),(R (R Z5586 u62 62) u126 126),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2273,(R Z6658 u46 46),Z2273,Z2273⟩,⟨(R u57 Z3000 57),(R Z7364 u77 77),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4782 u62 62) u78 78) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1750,(R (R Z5845 u62 62) u126 126),Z1750,Z1750⟩,⟨Z2495,Z6820,Z2495,Z2495⟩,⟨Z3337,Z7501,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,Z7576,(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R Z4850 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1822 4),Z5914,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2599,(R Z6875 u47 47),Z2599,Z2599⟩⟩,⟨⟨Z270,Z3641,Z270,Z270⟩,⟨Z1177,(R (R Z5020 u79 79) u106 106),Z1177,Z1177⟩,⟨Z1978,(R Z6254 u77 77),Z1978,Z1978⟩,⟨(R u53 Z2734 53),Z7020,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),Z3828,(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨Z1340,Z5352,Z1340,Z1340⟩,⟨(R u121 Z2123 121),Z6494,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2896 128),(R Z7141 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4563 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5741 u62 62) u126 126),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2342,(R Z6732 u77 77),Z2342,Z2342⟩,⟨(R Z3075 u64 64),Z7411,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3495,(R Z7674 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R Z4879 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1860 68),(R Z6014 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,(R Z6920 u77 77),Z2649,Z2649⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),Z3707,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1211,(R Z5053 u79 79),Z1211,Z1211⟩,⟨Z2023,Z6310,Z2023,Z2023⟩,⟨(R u117 Z2751 117),(R (R Z7065 u47 47) u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3863,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1418 u27 27),Z5403,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2212 u11 11) u47 47),(R Z6553 u46 46),(R (R Z2212 u11 11) u47 47),(R (R Z2212 u11 11) u47 47)⟩,⟨(R u57 Z2928 57),(R Z7295 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z911,(R (R Z4685 u62 62) u126 126),Z911,Z911⟩,⟨(R u96 Z1643 96),(R Z5773 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2435,(R Z6767 u77 77),Z2435,Z2435⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7446,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3546,(R Z7756 u47 47),(R u68 Z164 68)⟩,⟨Z1120,(R (R (R Z4903 u62 62) u78 78) u126 126),Z1120,Z1120⟩,⟨(R u117 Z1907 117),Z6078,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2681,(R Z6942 u46 46),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z365 68),Z3737,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R (R Z5181 u62 62) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2052,Z6362,Z2052,Z2052⟩,⟨(R u53 Z2807 53),Z7084,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z664,(R Z4039 u78 78),Z664,Z664⟩,⟨Z1455,(R (R Z5540 u62 62) u126 126),Z1455,Z1455⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨Z2946,(R Z7334 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z956,(R (R Z4735 u78 78) u79 79),Z956,Z956⟩,⟨(R u65 Z1698 65),(R (R Z5812 u62 62) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,Z6787,Z2481,Z2481⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7468,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3591,Z7798,(R u1 Z186 1)⟩,⟨Z1152,(R Z4997 u79 79),Z1152,Z1152⟩,⟨Z1957,Z6134,Z1957,Z1957⟩,⟨Z2714,(R Z6978 u46 46),Z2714,Z2714⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z3784,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1305,Z5281,Z1305,Z1305⟩,⟨Z2072,Z6430,Z2072,Z2072⟩,⟨(R u117 Z2845 117),(R Z7115 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z762,(R (R Z4246 u62 62) u126 126),Z762,Z762⟩,⟨Z1506,(R (R Z5678 u62 62) u126 126),Z1506,Z1506⟩,⟨(R Z2289 u106 106),(R Z6674 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3011 57),(R (R Z7379 u46 46) u77 77),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4795 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1763 u106 106),(R (R Z5852 u62 62) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u128 Z2500 128),Z6829,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3352,(R Z7509 u47 47),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7601 u46 46),(R u65 Z21 65)⟩,⟨(R u117 Z1062 117),(R Z4855 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),Z5970,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2606,Z6886,Z2606,Z2606⟩⟩,⟨⟨(R Z279 u78 78),Z3651,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,(R (R (R Z5027 u62 62) u79 79) u126 126),Z1181,Z1181⟩,⟨(R Z2002 u47 47),(R Z6270 u77 77),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2738 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3832,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z5366,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R Z2131 u106 106),Z6510,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z2903 128),(R Z7154 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z859,(R (R (R Z4583 u62 62) u106 106) u126 126),Z859,Z859⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5750 u62 62) u126 126),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R Z2347 u77 77),Z6736,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u128 Z3084 128),Z7425,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3505,(R (R Z7682 u46 46) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1104,(R Z4889 u78 78),Z1104,Z1104⟩,⟨Z1865,Z6030,Z1865,Z1865⟩,⟨Z2665,(R Z6927 u77 77),Z2665,Z2665⟩⟩,⟨⟨Z334,Z3713,Z334,Z334⟩,⟨(R u96 Z1217 96),Z5057,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2027,Z6322,Z2027,Z2027⟩,⟨(R u53 Z2756 53),Z7070,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z609,Z3880,Z609,Z609⟩,⟨(R u91 Z1422 91),Z5409,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u75 Z2219 75),(R Z6560 u47 47),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u121 Z2932 121),(R Z7300 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z916,(R (R Z4702 u62 62) u126 126),Z916,Z916⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2444,(R Z6772 u77 77),Z2444,Z2444⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7450 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3551,(R Z7766 u47 47),(R u68 Z168 68)⟩,⟨Z1124,(R Z4929 u79 79),Z1124,Z1124⟩,⟨(R u117 Z1914 117),(R Z6090 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2690,Z6953,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z372 68),Z3756,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R Z5192 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,Z6378,Z2058,Z2058⟩,⟨(R u53 Z2817 53),Z7089,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4083 u79 79) u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1470,(R (R Z5564 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2253,(R Z6618 u47 47),Z2253,Z2253⟩,⟨(R u57 Z2954 57),(R Z7348 u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z970,(R (R Z4746 u78 78) u79 79),Z970,Z970⟩,⟨Z1712,(R (R Z5821 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u128 Z2486 128),Z6791,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7476 u47 47),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3596,(R (R Z7812 u46 46) u47 47),(R u65 Z207 65)⟩,⟨Z1157,(R Z5003 u79 79),Z1157,Z1157⟩,⟨Z1963,Z6149,Z1963,Z1963⟩,⟨Z2718,(R Z6989 u47 47),Z2718,Z2718⟩⟩,⟨⟨Z461,Z3795,Z461,Z461⟩,⟨Z1322,Z5294,Z1322,Z1322⟩,⟨Z2078,Z6450,Z2078,Z2078⟩,⟨Z2859,Z7122,Z2859,Z2859⟩⟩,⟨⟨Z773,(R (R Z4306 u62 62) u126 126),Z773,Z773⟩,⟨(R u96 Z1527 96),(R (R Z5700 u62 62) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2293,(R (R Z6690 u46 46) u47 47),Z2293,Z2293⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7388 u46 46) u77 77),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4825 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,(R (R Z5858 u62 62) u126 126),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6839,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,(R Z7518 u46 46),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3470,(R Z7640 u47 47),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z4862 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),Z5986,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2610,Z6891,Z2610,Z2610⟩⟩,⟨⟨Z301,Z3677,Z301,Z301⟩,⟨Z1189,(R (R (R Z5040 u62 62) u79 79) u126 126),Z1189,Z1189⟩,⟨Z2008,(R (R Z6282 u47 47) u77 77),Z2008,Z2008⟩,⟨(R u117 Z2742 117),(R Z7057 u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u75 (R u68 Z574 68) 75),Z3840,(R u75 (R u68 Z574 68) 75),(R u75 (R u68 Z574 68) 75)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z5375 u106 106),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R Z2159 u46 46),Z6533,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2914 57),Z7161,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z885,(R (R Z4641 u62 62) u126 126),Z885,Z885⟩,⟨(R u91 Z1597 91),(R Z5758 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6740,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3092,Z7434,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3531,Z7695,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1110,(R Z4894 u78 78),Z1110,Z1110⟩,⟨(R u53 Z1879 53),Z6050,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2670,Z6933,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z341 4),Z3719,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,(R (R Z5113 u62 62) u126 126),Z1224,Z1224⟩,⟨Z2032,(R Z6336 u46 46),Z2032,Z2032⟩,⟨(R u53 Z2763 53),Z7074,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z621,Z3884,Z621,Z621⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5416,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2226,Z6578,Z2226,Z2226⟩,⟨(R u121 Z2937 121),(R (R Z7304 u47 47) u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z940,(R (R Z4715 u62 62) u126 126),Z940,Z940⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5783 u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2452 u79 79),(R (R Z6776 u47 47) u77 77),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7456,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3568,(R Z7784 u47 47),(R u68 Z172 68)⟩,⟨Z1128,(R Z4941 u79 79),Z1128,Z1128⟩,⟨Z1928,Z6110,Z1928,Z1928⟩,⟨Z2694,Z6964,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z379 68),Z3761,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5247,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2062,Z6394,Z2062,Z2062⟩,⟨(R u53 Z2821 53),Z7096,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z713,(R (R (R Z4113 u62 62) u79 79) u126 126),Z713,Z713⟩,⟨Z1478,(R (R Z5579 u62 62) u126 126),Z1478,Z1478⟩,⟨Z2259,(R Z6638 u46 46),Z2259,Z2259⟩,⟨(R u121 Z2976 121),(R Z7357 u77 77),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4752 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,(R (R Z5833 u62 62) u126 126),Z1734,Z1734⟩,⟨Z2491,(R Z6803 u47 47),Z2491,Z2491⟩,⟨Z3319,(R (R Z7483 u46 46) u47 47),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z225 u77 77),Z3611,Z7835,(R Z225 u77 77)⟩,⟨Z1162,(R Z5009 u79 79),Z1162,Z1162⟩,⟨Z1970,(R Z6158 u47 47),Z1970,Z1970⟩,⟨(R u53 Z2724 53),Z7003,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3801,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1329,Z5307,Z1329,Z1329⟩,⟨Z2082,Z6469,Z2082,Z2082⟩,⟨(R Z2880 u64 64),Z7126,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4415 u62 62) u126 126),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5708 u106 106),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6715 u77 77),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z7393 u46 46) u77 77),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4842 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,Z5863,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6845 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3378,Z7526,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,Z7567,(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4847 u62 62) u78 78) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1816 u67 67),(R (R Z5869 u62 62) u126 126),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2582,Z6854,Z2582,Z2582⟩⟩,⟨⟨Z251,Z3635,(R Z7844 u46 46),Z251⟩,⟨Z1174,(R (R Z5017 u79 79) u106 106),Z1174,Z1174⟩,⟨Z1975,(R Z6246 u77 77),Z1975,Z1975⟩,⟨(R u53 Z2729 53),Z7009,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u75 Z523 75),Z3823,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1337,(R Z5330 u106 106),Z1337,Z1337⟩,⟨(R u57 Z2093 57),(R Z6480 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2890 128),(R Z7134 u47 47),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4545 u62 62) u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1573,(R (R Z5730 u62 62) u126 126),Z1573,Z1573⟩,⟨Z2323,Z6721,Z2323,Z2323⟩,⟨Z3072,Z7401,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3489,(R Z7657 u47 47),(R (R u65 Z34 65) u67 67)⟩,⟨Z1088,(R Z4873 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1854 68),Z6002,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,(R Z6898 u47 47),Z2635,Z2635⟩⟩,⟨⟨Z311,Z3691,Z311,Z311⟩,⟨(R Z1207 u32 32),(R (R (R Z5049 u62 62) u79 79) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2014,Z6302,Z2014,Z2014⟩,⟨(R u117 Z2748 117),(R Z7062 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3860,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1409,(R (R Z5395 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2191,Z6546,Z2191,Z2191⟩,⟨(R u57 Z2922 57),(R Z7170 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z899,(R (R Z4666 u62 62) u126 126),Z899,Z899⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5769 u106 106),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2430,Z6746,Z2430,Z2430⟩,⟨Z3098,(R Z7441 u47 47),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3542,Z7743,(R u4 Z155 4)⟩,⟨Z1117,(R Z4900 u78 78),Z1117,Z1117⟩,⟨(R u117 Z1900 117),Z6066,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2678,Z6939,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z352 4),Z3729,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5162,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,Z6354,Z2044,Z2044⟩,⟨(R u117 Z2786 117),(R Z7079 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z658,(R Z4003 u78 78),Z658,Z658⟩,⟨Z1448,(R (R Z5530 u62 62) u126 126),Z1448,Z1448⟩,⟨(R u75 Z2234 75),(R Z6590 u47 47),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u121 Z2943 121),(R Z7321 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z950,(R (R Z4730 u62 62) u126 126),Z950,Z950⟩,⟨(R u65 Z1689 65),(R (R Z5794 u62 62) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6783,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u128 Z3247 128),Z7463,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3586,(R Z7792 u46 46),(R u1 Z180 1)⟩,⟨Z1137,(R Z4978 u79 79),Z1137,Z1137⟩,⟨(R Z1949 u46 46),Z6129,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2704,Z6972,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z421 65),Z3778,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,(R Z5270 u106 106),Z1299,Z1299⟩,⟨Z2068,Z6418,Z2068,Z2068⟩,⟨(R u117 Z2836 117),Z7109,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z758,Z4206,Z758,Z758⟩,⟨(R Z1499 u77 77),Z5660,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2274,(R Z6660 u46 46),Z2274,Z2274⟩,⟨(R u57 Z3001 57),(R Z7365 u77 77),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4789 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1760 u106 106),(R (R Z5848 u62 62) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2496 128),Z6823,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3339,Z7502,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3452,Z7586,(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z4852 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),Z5954,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2600,Z6876,Z2600,Z2600⟩⟩,⟨⟨(R Z275 u78 78),Z3642,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,(R Z5021 u79 79),Z1178,Z1178⟩,⟨Z1984,(R Z6257 u77 77),Z1984,Z1984⟩,⟨(R u53 Z2735 53),(R Z7023 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z546,Z3829,Z546,Z546⟩,⟨(R u91 (R u75 Z1370 75) 91),Z5356,(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨(R u121 Z2125 121),Z6498,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2899 128),(R Z7142 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4579 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1581 96),Z5744,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2344 u77 77),Z6733,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3076,Z7412,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,(R Z7675 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,(R (R (R Z4881 u62 62) u78 78) u126 126),Z1100,Z1100⟩,⟨(R u68 Z1862 68),(R Z6018 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,(R Z6921 u77 77),Z2660,Z2660⟩⟩,⟨⟨(R Z330 u67 67),Z3708,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1212,(R (R (R Z5054 u62 62) u79 79) u126 126),Z1212,Z1212⟩,⟨Z2024,Z6312,Z2024,Z2024⟩,⟨(R u117 Z2752 117),(R Z7066 u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3866,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5404,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2213 u11 11),(R Z6554 u46 46),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u57 Z2929 57),(R Z7296 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z913,(R (R Z4686 u62 62) u126 126),Z913,Z913⟩,⟨(R u96 Z1644 96),(R Z5774 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2438,(R Z6768 u77 77),Z2438,Z2438⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7447,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3547,(R Z7759 u46 46),(R u68 Z165 68)⟩,⟨Z1121,(R Z4917 u79 79),Z1121,Z1121⟩,⟨(R u117 Z1909 117),Z6082,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2683,(R Z6943 u47 47),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z366 68),Z3738,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1256 u27 27),(R (R Z5185 u62 62) u126 126),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2053,Z6366,Z2053,Z2053⟩,⟨(R u53 Z2808 53),Z7085,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z666,(R (R (R Z4041 u62 62) u78 78) u126 126),Z666,Z666⟩,⟨Z1461,(R Z5544 u106 106),Z1461,Z1461⟩,⟨Z2243,Z6606,Z2243,Z2243⟩,⟨(R u57 Z2948 57),(R (R Z7339 u46 46) u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4737 u78 78) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1700 65),(R (R Z5814 u62 62) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2483 128),Z6788,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7470 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3593,Z7803,(R u1 Z192 1)⟩,⟨Z1153,(R (R (R Z5000 u62 62) u79 79) u126 126),Z1153,Z1153⟩,⟨Z1959,Z6138,Z1959,Z1959⟩,⟨Z2715,(R Z6979 u47 47),Z2715,Z2715⟩⟩,⟨⟨Z440,Z3786,Z440,Z440⟩,⟨Z1311,Z5282,Z1311,Z1311⟩,⟨Z2073,(R Z6434 u46 46),Z2073,Z2073⟩,⟨(R u117 Z2846 117),Z7116,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z765,(R (R Z4247 u62 62) u126 126),Z765,Z765⟩,⟨Z1508,(R (R Z5685 u62 62) u126 126),Z1508,Z1508⟩,⟨(R Z2290 u106 106),(R Z6677 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3013 57),(R Z7383 u77 77),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4797 u62 62) u78 78) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1764 u106 106),Z5854,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2502,Z6830,Z2502,Z2502⟩,⟨Z3353,Z7510,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7633,(R u65 Z22 65)⟩,⟨(R u117 Z1064 117),(R Z4856 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),Z5974,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2607,Z6887,Z2607,Z2607⟩⟩,⟨⟨(R Z280 u78 78),Z3671,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,(R Z5028 u79 79),Z1182,Z1182⟩,⟨(R Z2003 u47 47),(R Z6274 u77 77),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2739 117),(R Z7053 u77 77),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3833,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 (R u75 Z1377 75) 91),Z5369,(R u91 (R u75 Z1377 75) 91),(R u91 (R u75 Z1377 75) 91)⟩,⟨Z2138,Z6514,Z2138,Z2138⟩,⟨Z2904,Z7158,Z2904,Z2904⟩⟩,⟨⟨Z864,(R (R Z4613 u62 62) u126 126),Z864,Z864⟩,⟨(R u96 Z1588 96),(R (R Z5752 u62 62) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2376,Z6737,Z2376,Z2376⟩,⟨Z3086,Z7428,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3506,Z7688,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z4890 u78 78),Z1105,Z1105⟩,⟨Z1871,(R Z6038 u77 77),Z1871,Z1871⟩,⟨Z2666,(R (R Z6928 u46 46) u77 77),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z335 4),Z3715,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),Z5084,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2028,Z6326,Z2028,Z2028⟩,⟨(R u53 Z2757 53),Z7071,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,⟨(R u91 Z1424 91),Z5412,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2220,Z6561,Z2220,Z2220⟩,⟨(R u121 Z2933 121),(R Z7301 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z917,(R (R Z4703 u62 62) u126 126),Z917,Z917⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5779 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2449 u79 79),(R Z6773 u77 77),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3211,Z7451,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3557,(R Z7773 u47 47),(R u68 Z169 68)⟩,⟨Z1125,(R Z4933 u79 79),Z1125,Z1125⟩,⟨(R u117 Z1917 117),(R Z6092 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2691,(R Z6955 u46 46),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z373 68),Z3758,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R (R Z5206 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,Z6382,Z2059,Z2059⟩,⟨(R u53 Z2818 53),(R Z7091 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4087 u79 79),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1471,Z5568,Z1471,Z1471⟩,⟨Z2254,Z6622,Z2254,Z2254⟩,⟨(R u57 Z2955 57),(R (R Z7349 u46 46) u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4747 u78 78) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1720,(R (R Z5826 u62 62) u126 126),Z1720,Z1720⟩,⟨Z2487,Z6794,Z2487,Z2487⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7479 u46 46),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3603,(R Z7815 u47 47),(R u65 Z208 65)⟩,⟨Z1158,(R Z5004 u79 79),Z1158,Z1158⟩,⟨Z1965,Z6150,Z1965,Z1965⟩,⟨(R u53 Z2721 53),Z6992,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z462,Z3797,Z462,Z462⟩,⟨Z1325,(R (R Z5296 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2079,Z6453,Z2079,Z2079⟩,⟨Z2869,Z7123,Z2869,Z2869⟩⟩,⟨⟨(R Z779 u32 32),Z4407,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1528 96),(R (R Z5703 u62 62) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2294 u106 106),(R (R Z6692 u46 46) u47 47),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3036 121),(R (R Z7389 u47 47) u77 77),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4838 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,(R (R Z5860 u62 62) u126 126),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6842,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,Z7520,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3471,Z7641,(R u65 Z30 65)⟩,⟨Z1070,(R (R Z4863 u78 78) u106 106),Z1070,Z1070⟩,⟨(R u4 Z1838 4),Z5989,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2611,Z6892,Z2611,Z2611⟩⟩,⟨⟨Z302,Z3680,Z302,Z302⟩,⟨Z1192,(R Z5042 u79 79),Z1192,Z1192⟩,⟨Z2010,(R (R Z6284 u47 47) u77 77),Z2010,Z2010⟩,⟨(R u117 Z2743 117),(R Z7058 u77 77),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u75 (R u68 Z577 68) 75),Z3841,(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨(R u91 (R u75 Z1386 75) 91),(R Z5379 u106 106),(R u91 (R u75 Z1386 75) 91),(R u91 (R u75 Z1386 75) 91)⟩,⟨Z2160,Z6537,Z2160,Z2160⟩,⟨(R u57 Z2917 57),(R Z7163 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z887,(R (R Z4642 u62 62) u126 126),Z887,Z887⟩,⟨(R u96 Z1634 96),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6742,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3094,Z7435,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3534,(R Z7702 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,(R Z4895 u78 78),Z1113,Z1113⟩,⟨(R u53 Z1881 53),Z6054,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2671,Z6934,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z345 4),Z3721,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1226 96),Z5114,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2033,(R Z6338 u47 47),Z2033,Z2033⟩,⟨(R u117 Z2780 117),Z7075,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z653,Z3885,Z653,Z653⟩,⟨(R u91 Z1429 91),(R (R Z5417 u62 62) u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u75 Z2228 75),Z6581,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u121 Z2938 121),(R Z7305 u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4721 u62 62) u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2453 u79 79),(R Z6777 u77 77),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7457 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3581,(R Z7787 u46 46),(R u68 Z173 68)⟩,⟨Z1129,(R Z4948 u79 79),Z1129,Z1129⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨Z2698,Z6965,Z2698,Z2698⟩⟩,⟨⟨Z387,Z3762,Z387,Z387⟩,⟨(R u121 Z1279 121),Z5251,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,Z6402,Z2064,Z2064⟩,⟨(R u53 Z2822 53),Z7097,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z719,(R (R (R Z4114 u62 62) u79 79) u126 126),Z719,Z719⟩,⟨Z1495,(R (R Z5582 u62 62) u126 126),Z1495,Z1495⟩,⟨Z2264,(R Z6642 u47 47),Z2264,Z2264⟩,⟨(R u121 Z2981 121),(R (R Z7358 u46 46) u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4764 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,(R (R Z5835 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u128 Z2492 128),Z6809,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3323,(R Z7484 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z228,Z3613,(R (R Z7837 u46 46) u47 47),Z228⟩,⟨Z1163,(R (R (R Z5010 u62 62) u79 79) u126 126),Z1163,Z1163⟩,⟨Z1971,Z6162,Z1971,Z1971⟩,⟨(R u53 Z2725 53),Z7004,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3803,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1330,(R (R Z5308 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨(R Z2881 u64 64),Z7128,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4474 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1553,(R Z5714 u106 106),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u47 47),Z6716,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7395 u47 47) u77 77),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z1018,(R Z4843 u78 78),Z1018,Z1018⟩,⟨Z1808,(R (R Z5864 u62 62) u126 126),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6846,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R Z7527 u46 46),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3418,Z7568,(R u1 Z11 1)⟩,⟨(R u53 Z1041 53),(R Z4848 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1817 u67 67),(R (R Z5871 u62 62) u126 126),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2584,(R Z6860 u47 47),Z2584,Z2584⟩⟩,⟨⟨Z254,Z3637,(R Z7846 u47 47),Z254⟩,⟨Z1175,(R (R Z5018 u79 79) u106 106),Z1175,Z1175⟩,⟨Z1976,(R Z6250 u77 77),Z1976,Z1976⟩,⟨(R u53 Z2731 53),Z7017,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),Z3826,(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1338,Z5336,Z1338,Z1338⟩,⟨(R u57 Z2095 57),Z6486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2893 128),Z7135,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4546 u62 62) u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1576 u27 27) u32 32),(R (R Z5736 u62 62) u126 126),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2326,Z6722,Z2326,Z2326⟩,⟨(R Z3073 u64 64),Z7402,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7662,Z35⟩,⟨Z1090,(R (R (R Z4874 u62 62) u78 78) u126 126),Z1090,Z1090⟩,⟨(R u68 Z1857 68),Z6006,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,(R Z6917 u77 77),Z2639,Z2639⟩⟩,⟨⟨Z323,Z3694,Z323,Z323⟩,⟨(R Z1208 u32 32),(R Z5050 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2018,Z6306,Z2018,Z2018⟩,⟨(R u117 Z2749 117),(R Z7063 u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3861,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1410,Z5399,Z1410,Z1410⟩,⟨(R Z2210 u47 47),Z6549,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2926 57),(R Z7293 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z901,(R (R Z4667 u62 62) u126 126),Z901,Z901⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5770 u106 106),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2432,(R Z6764 u77 77),Z2432,Z2432⟩,⟨Z3102,Z7444,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3543,(R Z7745 u47 47),(R u4 Z156 4)⟩,⟨Z1118,(R (R (R Z4901 u62 62) u78 78) u126 126),Z1118,Z1118⟩,⟨(R u117 Z1903 117),Z6070,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2679,Z6940,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z353 4),Z3733,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),(R (R Z5170 u62 62) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2046,Z6358,Z2046,Z2046⟩,⟨(R u117 Z2789 117),Z7080,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z660,(R Z4023 u78 78),Z660,Z660⟩,⟨Z1450,Z5535,Z1450,Z1450⟩,⟨(R u75 Z2235 75),(R Z6592 u47 47),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u121 Z2944 121),(R Z7323 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4731 u62 62) u126 126),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1692 65),(R (R Z5800 u62 62) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6784,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3263,(R Z7464 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3587,(R Z7794 u47 47),(R u1 Z181 1)⟩,⟨Z1146,(R Z4991 u79 79),Z1146,Z1146⟩,⟨Z1952,Z6130,Z1952,Z1952⟩,⟨Z2706,Z6973,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z422 65),Z3780,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,(R Z5274 u106 106),Z1300,Z1300⟩,⟨Z2070,Z6422,Z2070,Z2070⟩,⟨(R u117 Z2843 117),Z7112,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z759,Z4225,Z759,Z759⟩,⟨Z1500,(R (R Z5661 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2276,(R Z6662 u47 47),Z2276,Z2276⟩,⟨(R u57 Z3002 57),(R (R Z7366 u46 46) u77 77),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4793 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1761,(R (R Z5850 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u128 Z2497 128),(R Z6825 u46 46),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3341,Z7503,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7588,(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R Z4853 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),Z5958,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2601,(R (R Z6878 u46 46) u47 47),Z2601,Z2601⟩⟩,⟨⟨(R Z276 u78 78),Z3644,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,(R Z5025 u79 79),Z1179,Z1179⟩,⟨(R Z1998 u47 47),(R Z6260 u77 77),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2736 53),(R Z7027 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3830,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1372 91),Z5359,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2126 121),Z6502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2900 128),Z7143,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1583 96),(R (R Z5745 u62 62) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2345 u77 77),Z6734,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3078 u64 64),Z7423,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3500,(R Z7678 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R Z4883 u78 78),Z1101,Z1101⟩,⟨(R u68 Z1863 68),(R Z6020 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,(R Z6922 u77 77),Z2661,Z2661⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),Z3710,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R u96 Z1213 96),(R Z5055 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2025,Z6314,Z2025,Z2025⟩,⟨Z2753,Z7068,Z2753,Z2753⟩⟩,⟨⟨Z602,Z3868,Z602,Z602⟩,⟨(R Z1420 u32 32),Z5405,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2214 u11 11) u47 47),(R Z6556 u46 46),(R (R Z2214 u11 11) u47 47),(R (R Z2214 u11 11) u47 47)⟩,⟨(R u121 Z2930 121),(R Z7297 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z914,(R (R Z4687 u62 62) u126 126),Z914,Z914⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5775 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2439,(R Z6769 u77 77),Z2439,Z2439⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7448,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3548,(R Z7760 u47 47),(R u68 Z166 68)⟩,⟨Z1122,(R (R (R Z4919 u62 62) u79 79) u126 126),Z1122,Z1122⟩,⟨(R u117 Z1911 117),(R Z6086 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2684,Z6947,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z367 68),Z3739,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5188 u62 62) u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2055,Z6370,Z2055,Z2055⟩,⟨(R u53 Z2809 53),Z7086,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z669,(R (R (R Z4042 u62 62) u78 78) u126 126),Z669,Z669⟩,⟨Z1464,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1464,Z1464⟩,⟨Z2245,Z6610,Z2245,Z2245⟩,⟨(R u57 Z2949 57),(R Z7343 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4740 u78 78) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1703 65),Z5815,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,(R Z6789 u46 46),Z2484,Z2484⟩,⟨(R u128 Z3307 128),Z7474,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3594,Z7806,(R u1 Z193 1)⟩,⟨Z1155,(R Z5001 u79 79),Z1155,Z1155⟩,⟨Z1961,Z6142,Z1961,Z1961⟩,⟨Z2716,Z6983,Z2716,Z2716⟩⟩,⟨⟨Z453,Z3787,Z453,Z453⟩,⟨Z1313,(R (R Z5283 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2076,(R Z6438 u47 47),Z2076,Z2076⟩,⟨(R u117 Z2847 117),Z7118,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z767,(R Z4275 u106 106),Z767,Z767⟩,⟨Z1517,(R (R Z5691 u62 62) u126 126),Z1517,Z1517⟩,⟨(R Z2291 u106 106),(R Z6678 u47 47),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3027 121),(R (R Z7384 u46 46) u77 77),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4798 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,(R (R Z5855 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6833,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,Z7513,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z7634,(R u65 Z23 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4857 u62 62) u78 78) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1834 4),Z5978,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2608,Z6888,Z2608,Z2608⟩⟩,⟨⟨Z281,Z3672,Z281,Z281⟩,⟨Z1185,(R (R (R Z5034 u62 62) u79 79) u126 126),Z1185,Z1185⟩,⟨Z2005,(R (R Z6278 u46 46) u77 77),Z2005,Z2005⟩,⟨(R u117 Z2740 117),(R Z7055 u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3835,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R (R Z5371 u62 62) u126 126),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨Z2151,(R Z6518 u46 46),Z2151,Z2151⟩,⟨(R u128 Z2905 128),(R Z7159 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z869,(R (R Z4614 u62 62) u126 126),Z869,Z869⟩,⟨(R u91 Z1590 91),(R Z5755 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6738,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u128 Z3089 128),(R Z7430 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3527,Z7691,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1107,(R Z4891 u78 78),Z1107,Z1107⟩,⟨(R u53 Z1874 53),Z6042,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2667,(R (R Z6929 u47 47) u77 77),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z339 4),Z3716,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R (R Z5086 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2029,Z6330,Z2029,Z2029⟩,⟨(R u53 Z2759 53),Z7072,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z614,Z3882,Z614,Z614⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5413 u62 62) u126 126),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u75 Z2222 75),Z6562,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u121 Z2934 121),(R Z7302 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z924,(R (R Z4713 u62 62) u126 126),Z924,Z924⟩,⟨(R u96 Z1649 96),(R Z5780 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2450 u79 79),(R Z6774 u77 77),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7454,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3563,Z7782,(R u68 Z170 68)⟩,⟨Z1126,(R (R (R Z4935 u62 62) u79 79) u126 126),Z1126,Z1126⟩,⟨Z1919,Z6094,Z1919,Z1919⟩,⟨Z2692,(R Z6956 u47 47),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z377 68),Z3759,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5227,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2060,(R Z6386 u46 46),Z2060,Z2060⟩,⟨(R u53 Z2819 53),(R Z7092 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z707,(R Z4107 u79 79),Z707,Z707⟩,⟨Z1472,(R (R Z5570 u62 62) u126 126),Z1472,Z1472⟩,⟨Z2256,Z6630,Z2256,Z2256⟩,⟨(R u57 Z2956 57),(R Z7353 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R (R Z4749 u62 62) u78 78) u79 79) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1726,Z5829,Z1726,Z1726⟩,⟨(R u128 Z2488 128),Z6796,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7480 u47 47),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3606,(R Z7823 u46 46),(R u65 Z213 65)⟩,⟨Z1160,(R Z5005 u79 79),Z1160,Z1160⟩,⟨Z1966,(R Z6154 u46 46),Z1966,Z1966⟩,⟨(R u53 Z2722 53),(R Z6997 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z464,Z3799,Z464,Z464⟩,⟨Z1326,(R (R Z5301 u62 62) u126 126),Z1326,Z1326⟩,⟨Z2080,Z6461,Z2080,Z2080⟩,⟨Z2875,(R Z7124 u46 46),Z2875,Z2875⟩⟩,⟨⟨Z780,(R (R Z4413 u62 62) u126 126),Z780,Z780⟩,⟨Z1531,(R (R Z5705 u62 62) u126 126),Z1531,Z1531⟩,⟨Z2295,(R Z6694 u46 46),Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R Z7390 u77 77),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,Z5861,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6843,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,Z7522,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3472,Z7643,(R u65 Z31 65)⟩,⟨Z1076,(R (R Z4864 u78 78) u106 106),Z1076,Z1076⟩,⟨(R u68 Z1848 68),Z5990,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩⟩,⟨⟨Z303,Z3682,Z303,Z303⟩,⟨Z1198,(R Z5044 u79 79),Z1198,Z1198⟩,⟨Z2011,(R Z6286 u77 77),Z2011,Z2011⟩,⟨(R u117 Z2744 117),(R Z7059 u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u75 (R u68 Z580 68) 75),Z3854,(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨(R u91 (R u75 Z1387 75) 91),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u91 (R u75 Z1387 75) 91),(R u91 (R u75 Z1387 75) 91)⟩,⟨(R Z2161 u46 46),Z6538,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2918 57),Z7165,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z888,(R (R Z4643 u62 62) u126 126),Z888,Z888⟩,⟨(R u96 Z1635 96),(R Z5760 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6743,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u128 Z3095 128),Z7438,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3536,(R (R Z7727 u46 46) u47 47),(R u4 Z145 4)⟩,⟨Z1114,(R (R (R Z4896 u62 62) u78 78) u126 126),Z1114,Z1114⟩,⟨(R u53 Z1885 53),Z6058,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2672,Z6935,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z346 4),Z3722,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1228 96),(R Z5148 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2035,(R Z6340 u47 47),Z2035,Z2035⟩,⟨(R u117 Z2782 117),Z7076,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z654,Z3886,Z654,Z654⟩,⟨(R u96 Z1432 96),Z5521,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u75 Z2230 75),Z6582,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u121 Z2939 121),(R Z7309 u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4722 u62 62) u126 126),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u96 Z1653 96),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2454,Z6780,Z2454,Z2454⟩,⟨(R Z3237 u47 47),(R Z7458 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),Z3582,(R Z7788 u47 47),(R u68 (R Z174 u67 67) 68)⟩,⟨Z1132,(R (R (R Z4950 u62 62) u79 79) u126 126),Z1132,Z1132⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,⟨Z2699,Z6966,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z392 1),Z3763,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5256 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2065,Z6406,Z2065,Z2065⟩,⟨(R u117 Z2833 117),Z7098,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4115 u62 62) u79 79) u126 126),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1496 u77 77),Z5583,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2266,Z6646,Z2266,Z2266⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7359 u47 47) u77 77),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1736,(R (R Z5837 u62 62) u126 126),Z1736,Z1736⟩,⟨Z2493,Z6818,Z2493,Z2493⟩,⟨Z3325,(R Z7486 u47 47),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z248,Z3620,(R Z7838 u46 46),Z248⟩,⟨Z1165,(R Z5011 u79 79),Z1165,Z1165⟩,⟨Z1972,(R Z6234 u77 77),Z1972,Z1972⟩,⟨(R u53 Z2726 53),(R Z7005 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3806,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1332,Z5309,Z1332,Z1332⟩,⟨(R u57 Z2086 57),Z6471,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2883 u64 64),Z7131,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4486,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1567,(R (R (R Z5715 u62 62) u106 106) u126 126),Z1567,Z1567⟩,⟨(R Z2320 u46 46),Z6717,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7398,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z1023,(R Z4844 u78 78),Z1023,Z1023⟩,⟨(R Z1813 u67 67),(R (R Z5866 u62 62) u126 126),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2560,Z6850,Z2560,Z2560⟩,⟨Z3385,(R Z7536 u47 47),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31277 ok31277)
