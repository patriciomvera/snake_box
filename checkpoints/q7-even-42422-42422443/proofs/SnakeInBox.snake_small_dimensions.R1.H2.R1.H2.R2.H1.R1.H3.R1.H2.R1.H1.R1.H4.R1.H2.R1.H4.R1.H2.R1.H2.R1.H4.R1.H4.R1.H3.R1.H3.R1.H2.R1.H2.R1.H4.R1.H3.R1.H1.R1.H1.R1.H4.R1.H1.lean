import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s37072 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359055) (lf 103366441795640) (lf 90119)) (node (lf 122606218076303) (lf 7527109338470707314718) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228325425) (lf 720654013959503886) (lf 4228325425) (lf 4228325425)) (node (lf 15638257833) (lf 936853185627668494) (lf 15638257833) (lf 15638257833))) (node (node (lf 1646737) (lf 3539325) (lf 122059078991942) (lf 1646737)) (node (lf 7046766631) (lf 8043699246124900122670) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 124805307924512) (lf 15638077641) (lf 15638077641)) (node (lf 16175194287) (lf 846764700942467094) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 963869285364187188) (lf 14026940557) (lf 14026940557)) (node (lf 91277957943850287122169870) (lf 8412634134196832010298) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569923) (lf 124808530001988) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 7010501426313609642016) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 1080981565829988357) (lf 1269787) (lf 1269787)) (node (lf 12819308711) (lf 1144034160575987790) (lf 12819308711) (lf 12819308711)) (node (lf 122610245099679) (lf 7231952416195958210572) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 140750106165284) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3473755) (lf 1044957171689521208) (lf 1335431)) (node (lf 270367) (lf 963857187447881758) (lf 270367) (lf 270367)) (node (lf 14161600707) (lf 140754333843470) (lf 14161600707) (lf 14161600707)) (node (lf 811051) (lf 1153049057485979662) (lf 811051) (lf 811051))) (node (node (lf 11476770955) (lf 837756401169678366) (lf 11476770955) (lf 11476770955)) (node (lf 15637881001) (lf 9371927869829187059758) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688525) (lf 140754334023716) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303419347153) (lf 8560081966206000955414) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161207443) (lf 963872583899070522) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 8412697184591615311930) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 15235530960) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105000063164) (lf 792721501521838112) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 102815008776339) (lf 1135026961187028999) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515701) (lf 9298194958719975735382) (lf 1515701) (lf 1515701)) (node (lf 1892579) (lf 140746884349964) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 855787294433984550) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3424615) (lf 127557309005928) (lf 1351813)) (node (lf 55528894308389) (lf 9298140884738121613342) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840344261) (lf 1022401787874983958) (lf 125907840344261) (lf 125907840344261)) (node (lf 1663147) (lf 6789194534027151147028) (lf 1663147) (lf 1663147))) (node (node (lf 13758472331) (lf 1134993975837704199) (lf 13758472331) (lf 13758472331)) (node (lf 12550758563) (lf 9297996781644673400884) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 124806381666352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 936857584211116054) (lf 974947) (lf 974947))) (node (node (lf 10256524826167014998022) (lf 963882476215304197) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187619) (lf 981896874993238092) (lf 3557187619) (lf 3557187619)) (node (lf 972895731106496662) (lf 17181728990) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304359002353) (lf 1044938478381236256) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 103364831690900) (lf 1135033558995271782) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227824150619963546) (lf 9298194966416557129828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1044961022799544484) (lf 7010456380421731205134) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244337) (lf 8560118009296671146032) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3539313) (lf 1153040264614051902) (lf 598033)) (node (lf 10847144904496058220550) (lf 8043591159733843034158) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035945575395639430) (lf 124808529657882) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484301) (lf 122059750539284) (lf 16980484301) (lf 16980484301))) (node (node (lf 783705509597364358) (lf 981880385204600878) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1062952877965000868) (lf 8412697181293080428596) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1080978823225868432) (lf 138001461510206) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564533) (lf 8560009910810986151962) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 119855827861582) (lf 2214797333) (lf 2214797333)) (node (lf 11363716797751741530132) (lf 8855464088253328293964) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696388745191309338) (lf 846764700271378444) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3260681) (lf 972891879459455008) (lf 3260681) (lf 3260681))) (node (node (lf 10551816850933027127310) (lf 8043564129339985739806) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8523341871) (lf 1022413881831981068) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1153009475066789902) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 936856486444302384) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 936853188446240824) (lf 155659)) (node (lf 122608365592727) (lf 8412553054010376405022) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441185969377509408) (lf 1022418280012775438) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 16175145161) (lf 936856484162600974) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454317793767374980) (lf 3441023) (lf 122060287901784) (lf 7379454317793767374980)) (node (lf 3825606697) (lf 963865983540903982) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 140754333990944) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 936836693489877014) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 1026919680013271092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524477583) (lf 9371864826031473524794) (lf 97318524477583) (lf 97318524477583)) (node (lf 14161584277) (lf 140752723673156) (lf 14161584277) (lf 14161584277)) (node (lf 2056411) (lf 6789149504627947126816) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707979) (lf 1135024762768031830) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819259543) (lf 1080990361923141710) (lf 12819259543) (lf 12819259543)) (node (lf 122610177982622) (lf 855787292689154060) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162391) (lf 1153029267752779812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3375457) (lf 972881985733853246) (lf 1597579)) (node (lf 10805829777) (lf 1080950779504345118) (lf 10805829777) (lf 10805829777)) (node (lf 55530236715075) (lf 1022408384810631188) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941731) (lf 936831195797438484) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 86870478929950) (lf 13624270987) (lf 13624270987)) (node (lf 3959808043) (lf 8855473078959908634670) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601153092) (lf 1022424878693253158) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 141303419117745) (lf 828744800982728726) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220629) (lf 1035930177802911802) (lf 1220629) (lf 1220629)) (node (lf 7583703057) (lf 9371927876426256826426) (lf 7583703057) (lf 7583703057)) (node (lf 122610110882003) (lf 17181573243) (lf 122610110882003) (lf 122610110882003)) (node (lf 1720444884832141374) (lf 7010591498306157215776) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805797013) (lf 1144034160575987719) (lf 10805797013) (lf 10805797013)) (node (lf 34638576050203) (lf 9372081014206750490710) (lf 34638576050203) (lf 34638576050203)) (node (lf 64328477483045) (lf 5682272792713718054926) (lf 64328477483045) (lf 64328477483045)) (node (lf 3309861) (lf 7231979452087373643814) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3309929) (lf 14899707996) (lf 319495)) (node (lf 10773348927598900822020) (lf 9298185920734395400222) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 1022418280549646358) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 792714904452071444) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 810743599364210734) (lf 1171471) (lf 1171471)) (node (lf 11879669901) (lf 8043699249423435006004) (lf 11879669901) (lf 11879669901)) (node (lf 43435743043599) (lf 140752723509296) (lf 43435743043599) (lf 43435743043599)) (node (lf 811059) (lf 1044949472826425366) (lf 811059) (lf 811059))) (node (node (lf 10256777031044682629126) (lf 981896877879017548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170915) (lf 1144026463994495052) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 936826797213990924) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 936853186835628064) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 1135039056553410672) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 9372081021903331885156) (lf 12685107381) (lf 12685107381)) (node (lf 65427854647335) (lf 1153006176531857422) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473717) (lf 114361827196976) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014184452) (lf 3473779) (lf 1153049060707205182) (lf 79791760605869320014184452)) (node (lf 11745435815) (lf 9371756733043346669614) (lf 11745435815) (lf 11745435815)) (node (lf 7047028807) (lf 1022407286104293408) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 140752387735572) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 1035923580867362862) (lf 1140973581) (lf 1140973581)) (node (lf 1062952877964951692) (lf 9371927873127721943092) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1728595) (lf 15235252316) (lf 1728595) (lf 1728595)) (node (lf 17248887001) (lf 1153018271965249562) (lf 17248887001) (lf 17248887001))) (node (node (lf 5972959257) (lf 131950455947342) (lf 5972959257) (lf 5972959257)) (node (lf 99517816152213) (lf 9298194953222417596492) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 936836692818788364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 140751448309792) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282395) (lf 9297942726354516951070) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705567) (lf 1022425976460066828) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243913) (lf 1153012773601722382) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195205) (lf 8560181059691454447664) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 7305793459875714990136) (lf 548883)) (node (lf 8191210140627843104918) (lf 9371783745845017919518) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441185969377509408) (lf 1022425976594284558) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 893027) (lf 114358739501070) (lf 893027) (lf 893027))) (node (node (lf 2885787659) (lf 138547391594503) (lf 17181573212) (lf 2885787659)) (node (lf 11879653543) (lf 1135002771931119662) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 1022421580024102948) (lf 14698520779) (lf 14698520779)) (node (lf 1657386792662138928) (lf 1153009475603660822) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1812127763) (lf 1135006071070359604) (lf 1812127763) (lf 1812127763)) (node (lf 105015105904783) (lf 1080966172667134010) (lf 105015105904783) (lf 105015105904783)) (node (lf 118761350267028) (lf 124807858061382) (lf 118761350267028) (lf 118761350267028)) (node (lf 14020088513050675347548) (lf 936839992695898144) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579275) (lf 1026940570868416602) (lf 10671579275) (lf 10671579275)) (node (lf 101167016493206) (lf 1144052852273938510) (lf 101167016493206) (lf 101167016493206)) (node (lf 6241853473) (lf 936856484028383244) (lf 6241853473) (lf 6241853473)) (node (lf 3293463) (lf 1044949473765949476) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 140750240579646) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 8412679154799943008286) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 1022424877485293588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 7010483405318030360596) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 981871589245796382) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 9372080992216517935150) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082829) (lf 1044959919260631078) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464107209818288) (lf 114361826983958) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1243022086067363844) (lf 1135009369000722437) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16174686383) (lf 9371972912422530613306) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881943) (lf 140754334449752) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358887615) (lf 8560118000500578123808) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684845205) (lf 1080989263820882020) (lf 12684845205) (lf 12684845205)) (node (lf 11585104749883086422042) (lf 9371972930014716657754) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280644) (lf 7231799294908138962958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 122059750686758) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3506539) (lf 140753059151976) (lf 1368199)) (node (lf 15369281699) (lf 9371981904228622581790) (lf 15369281699) (lf 15369281699)) (node (lf 56630687948871) (lf 124808529625110) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501005) (lf 114361826967572) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370651179753903570950) (lf 918829990421299246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879620749) (lf 9371864822732938641460) (lf 11879620749) (lf 11879620749)) (node (lf 12322920480632667160590) (lf 114361558130744) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056403) (lf 140747555438614) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 1080976069681348684) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 8855401037858544992332) (lf 1466515) (lf 1466515)) (node (lf 1777879) (lf 936830095748923404) (lf 1777879) (lf 1777879)) (node (lf 3293443) (lf 8560145022098342395936) (lf 3293443) (lf 3293443))) (node (node (lf 18144022421519) (lf 1144046255808168048) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091061) (lf 9372081028500401651824) (lf 16980091061) (lf 16980091061)) (node (lf 131407277777095) (lf 6789122473134578204686) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 140750106263600) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 3187075) (lf 140751448604740) (lf 1384583)) (node (lf 127005338427555) (lf 8043618181331607306286) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 124807187529760) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 7305604289999667413014) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 1135002772669693998) (lf 3288473613) (lf 3288473613)) (node (lf 26941189349391) (lf 8855473082258443518004) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586579) (lf 17181925564) (lf 6107586579) (lf 6107586579)) (node (lf 17181769944) (lf 999903581216161818) (lf 17181769944) (lf 17181769944))) (node (node (lf 12416393367) (lf 138547525812302) (lf 12416393367) (lf 12416393367)) (node (lf 103915996881045) (lf 981902372551442510) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331803290) (lf 1153011673955860492) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326221) (lf 140752387833888) (lf 3326221) (lf 3326221))) (node (node (lf 122606352326807) (lf 810734799580200990) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325179) (lf 124809469067276) (lf 17114325179) (lf 17114325179)) (node (lf 13282128667113555558440) (lf 7231952417295469838350) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 1044949474571255856) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 114361558073400) (lf 1335429)) (node (lf 1318945) (lf 8412634118803669221406) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 124804099964942) (lf 5570617411) (lf 5570617411)) (node (lf 909411) (lf 1153040261392826382) (lf 909411) (lf 909411))) (node (node (lf 2885902347) (lf 783713205641134110) (lf 140752388292696) (lf 2885902347)) (node (lf 12416524453) (lf 9298122879135705120814) (lf 12416524453) (lf 12416524453)) (node (lf 981896882577490058) (lf 1022435873675477028) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192074417) (lf 1153012774138593302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 918836583665713157) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 8486466146488078221370) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587207) (lf 140754334302278) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050675347548) (lf 846773497706709024) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698111123) (lf 1080983764853276679) (lf 14698111123) (lf 14698111123)) (node (lf 3825639465) (lf 8855464093750886432854) (lf 3825639465) (lf 3825639465)) (node (lf 23623041056) (lf 114358605283340) (lf 23623041056) (lf 23623041056)) (node (lf 3244315) (lf 936845490656772134) (lf 3244315) (lf 3244315)))) (node (node (node (lf 303109) (lf 3424613) (lf 140750777450566) (lf 303109)) (node (lf 12013854883) (lf 9371909846634584522782) (lf 12013854883) (lf 12013854883)) (node (lf 13490495683) (lf 124804502618132) (lf 13490495683) (lf 13490495683)) (node (lf 1859787) (lf 7231862348601457147924) (lf 1859787) (lf 1859787))) (node (node (lf 1207006482650996740) (lf 1080950780913909790) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1400971) (lf 8043618184630142189620) (lf 1400971) (lf 1400971)) (node (lf 130306155323533) (lf 124807187660848) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007733) (lf 855766398747000854) (lf 1007733) (lf 1007733))) (node (node (lf 1253525) (lf 1144016568860000314) (lf 1253525) (lf 1253525)) (node (lf 16174686353) (lf 9298239979323086733370) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 17181728860) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118554302) (lf 114361827065888) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12684894349) (lf 1144039658738401380) (lf 12684894349) (lf 12684894349)) (node (lf 105015911276715) (lf 9298239996915272777818) (lf 105015911276715) (lf 105015911276715)) (node (lf 130307766132933) (lf 999881590177972238) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440943) (lf 846777896827027504) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598023) (lf 3441009) (lf 114361960726590) (lf 598023)) (node (lf 8412526037914533249156) (lf 6862999539014284247086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963880284776317062) (lf 140752723296278) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1974509) (lf 936856484565254164) (lf 1974509) (lf 1974509))) (node (node (lf 96217938927759) (lf 963865983540641797) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684927117) (lf 1135006070466002996) (lf 12684927117) (lf 12684927117)) (node (lf 132505178579145) (lf 1044959920468590648) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 7010483408616565243930) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1144026464464650316) (lf 1677910037) (lf 1677910037)) (node (lf 29140480991253) (lf 8486484170782192386124) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 936831195260567564) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 8560172043696106668064) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870935) (lf 6862972508620426952734) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341807) (lf 1022401787203895308) (lf 4228341807) (lf 4228341807)) (node (lf 1071984270166999206) (lf 936836692953006094) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3522875) (lf 855780692398161968) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384581) (lf 3416479) (lf 122059750948934) (lf 1384581)) (node (lf 1384489) (lf 9297996778346138517550) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1022424878290599968) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 6051252714582900473878) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 837768495797583924) (lf 11879456911) (lf 11879456911)) (node (lf 25841409253391) (lf 9372080995515052818484) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 138003609010238) (lf 1728659) (lf 1728659)) (node (lf 140753059381432) (lf 140751448260634) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 14563877013) (lf 981902375571374166) (lf 14563877013) (lf 14563877013)) (node (lf 846776247694688404) (lf 1144031961552699470) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369947) (lf 7231916387398939181068) (lf 8389369947) (lf 8389369947)) (node (lf 3260687) (lf 1153018272636338212) (lf 3260687) (lf 3260687))) (node (node (lf 87421577519247) (lf 8486313008707584557086) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 1022398488803180558) (lf 17114325167) (lf 17114325167)) (node (lf 15638257893) (lf 855787292823371790) (lf 15638257893) (lf 15638257893)) (node (lf 3375437) (lf 140752387964976) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 122058408656952) (lf 155655)) (node (lf 122608365592731) (lf 837756397344473118) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228325409) (lf 1022407284896333838) (lf 4228325409) (lf 4228325409)) (node (lf 16175145189) (lf 855762000700489742) (lf 16175145189) (lf 16175145189))) (node (node (lf 1384601) (lf 3359103) (lf 140750776664134) (lf 1384601)) (node (lf 3288670245) (lf 8855355985369596788782) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 124809469231136) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 7010483406417541988374) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 981883683739484212) (lf 11879587985) (lf 11879587985)) (node (lf 91277957943849737030778894) (lf 8486421110491804434490) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 124807723843652) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 936838893184253984) (lf 1007675) (lf 1007675))) (node (node (lf 32437673615379) (lf 1080981567239487574) (lf 32437673615379) (lf 32437673615379)) (node (lf 12819308695) (lf 1080989262411497550) (lf 12819308695) (lf 12819308695)) (node (lf 140202699612319) (lf 7305739392490930634764) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277077) (lf 936853187104063524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3490139) (lf 140752388030520) (lf 1597575)) (node (lf 270361) (lf 981871586225799198) (lf 270361) (lf 270361)) (node (lf 14161633475) (lf 1022399588717477908) (lf 14161633475) (lf 14161633475)) (node (lf 614443) (lf 5903633724897170210836) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 918821194462494750) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009301034123428) (lf 8486529190285791756334) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59929625468997) (lf 1022413883576811558) (lf 59929625468997) (lf 59929625468997)) (node (lf 141303419314385) (lf 1153018271696814102) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013756563) (lf 981886982408585274) (lf 12013756563) (lf 12013756563)) (node (lf 3288719377) (lf 8486484160886587736122) (lf 3288719377) (lf 3288719377)) (node (lf 12618104419557713788998) (lf 127558584238184) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089087) (lf 8560081971703559094304) (lf 2089087) (lf 2089087))) (node (node (lf 102815008776331) (lf 1135026961925505114) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515689) (lf 9371981935014948159574) (lf 1515689) (lf 1515689)) (node (lf 1859779) (lf 140752387670028) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 114361827115046) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3457383) (lf 17181573308) (lf 1613957)) (node (lf 10773132748219717271556) (lf 9371927861033094037534) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369576645) (lf 1022405086409916438) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023323630321834) (lf 7010555462912068419604) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187981) (lf 1134993976576671774) (lf 1187981) (lf 1187981)) (node (lf 12550758539) (lf 9371783757939645825076) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697804) (lf 124809469362224) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974931) (lf 1153030366324899862) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 963882479369502796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 1035940071326990412) (lf 3557187603) (lf 3557187603)) (node (lf 999917878962077846) (lf 17181925598) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17249067249) (lf 140750106132512) (lf 17249067249) (lf 17249067249))) (node (node (lf 103364831690892) (lf 1144040758115811430) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224218816401005428890) (lf 9371981942711529554020) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1062975421309026468) (lf 7305604285601620901902) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309873) (lf 1153022671488221232) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335897) (lf 3359091) (lf 122058542121022) (lf 335897)) (node (lf 10847144907794660253702) (lf 8412526041208705155118) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 124809469181978) (lf 1646665) (lf 1646665)) (node (lf 2072813) (lf 1044949472692207636) (lf 2072813) (lf 2072813))) (node (node (lf 783713206245908614) (lf 981880385338818606) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1062946280492531852) (lf 8486484157588052852788) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131955422757008) (lf 124807724630084) (lf 131955422757008) (lf 131955422757008)) (node (lf 8523800679) (lf 1153009475872096282) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 125353386082382) (lf 3825410069) (lf 3825410069)) (node (lf 11363716796102272647188) (lf 9298185946023162839116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584816600607743361050) (lf 7010483400919983849484) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 114359947460640) (lf 3293449) (lf 3293449))) (node (node (lf 10551816850933027094542) (lf 8412499010814847860766) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8523341855) (lf 124807187365900) (lf 8523341855) (lf 8523341855)) (node (lf 62129454243941) (lf 936838891976294414) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473729) (lf 8560172052492199690288) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3539279) (lf 855785090444673080) (lf 286731)) (node (lf 122608365592719) (lf 8486340030305348829214) (lf 122608365592719) (lf 122608365592719)) (node (lf 175926021652528) (lf 124807187382286) (lf 175926021652528) (lf 175926021652528)) (node (lf 16175145129) (lf 1153029266276384782) (lf 16175145129) (lf 16175145129))) (node (node (lf 1138699) (lf 3473791) (lf 140751985573976) (lf 1138699)) (node (lf 7046832169) (lf 981880382318821422) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 1022408385884373028) (lf 6107537483) (lf 6107537483)) (node (lf 1657386792662171752) (lf 720658409925640214) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1204243) (lf 1026919677798285319) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 963872580610670650) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564237461) (lf 140754334285892) (lf 14564237461) (lf 14564237461)) (node (lf 2056379) (lf 846768000148488224) (lf 2056379) (lf 2056379))) (node (node (lf 10404224882845061103626) (lf 1135024762902249558) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12013854871) (lf 1135033558256894030) (lf 12013854871) (lf 12013854871)) (node (lf 1144036915530088606) (lf 114361826902028) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211543) (lf 936857585150640164) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3408225) (lf 104466221858878) (lf 1335443)) (node (lf 88521290481808) (lf 1134993975838097438) (lf 88521290481808) (lf 88521290481808)) (node (lf 55530505150531) (lf 1022413882368851988) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056429) (lf 6493974571253223391252) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 963857190602063902) (lf 11476885643) (lf 11476885643)) (node (lf 3154468875) (lf 9298194936729743179822) (lf 3154468875) (lf 3154468875)) (node (lf 12249124496039062568972) (lf 1022425978204897318) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9445818464107210014928) (lf 8560117995003019984918) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182836929063844724740) (lf 1035930177937129530) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11216124826914795094032) (lf 8486529196882861523002) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 17181925584) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884832075838) (lf 7231952427191074488352) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805797005) (lf 1144034161180262490) (lf 10805797005) (lf 10805797005)) (node (lf 11585104751532957909034) (lf 8486529214475047567450) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731139018789) (lf 5903633721598635327502) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 1153025969352065062) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3359083) (lf 127555966140508) (lf 581639)) (node (lf 10773348927599102173188) (lf 9371972897029367824414) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 47834058006599) (lf 1022421579084578838) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194637) (lf 8560081965106489327636) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789811215) (lf 810743599498428462) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684976293) (lf 8412634130898297126964) (lf 12684976293) (lf 12684976293)) (node (lf 61028197523471) (lf 140754334122032) (lf 61028197523471) (lf 61028197523471)) (node (lf 679987) (lf 140751448227862) (lf 679987) (lf 679987))) (node (node (lf 10268893331) (lf 981896878013235276) (lf 10268893331) (lf 10268893331)) (node (lf 12148170899) (lf 8043744298613848326220) (lf 12148170899) (lf 12148170899)) (node (lf 5973401625) (lf 1152999579327774732) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 7969849211738563002400) (lf 3195139) (lf 3195139))) (node (node (lf 18144022454295) (lf 1144046255204073477) (lf 18144022454295) (lf 18144022454295)) (node (lf 1548475) (lf 9298240003512342544486) (lf 1548475) (lf 1548475)) (node (lf 108203214782563847118798918) (lf 6051252710184853962766) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 972880885416919088) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1106053) (lf 3539315) (lf 936857587298123844) (lf 1106053)) (node (lf 127005338443943) (lf 7527109347266800336942) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 1022408385615937568) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 1153049057888632852) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 1080959577006932014) (lf 2214731791) (lf 2214731791)) (node (lf 1433647) (lf 8855464075059188760628) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 15235530940) (lf 6107619411) (lf 6107619411)) (node (lf 17248886969) (lf 855787293628678170) (lf 17248886969) (lf 17248886969))) (node (node (lf 5973155865) (lf 138546787237893) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447589) (lf 9298239989218691383372) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245001371) (lf 1153009474932572172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 1153040262600785952) (lf 3244301) (lf 3244301))) (node (node (lf 122606352326811) (lf 9371729702649489375262) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216607263) (lf 124808529543180) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243881) (lf 6789194530728616263694) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227973) (lf 1153030368069730352) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 936856486981173304) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 918821190637289502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175925618933792) (lf 114358739558414) (lf 175925618933792) (lf 175925618933792)) (node (lf 1007725) (lf 122059750490126) (lf 1007725) (lf 1007725))) (node (node (lf 5033271307) (lf 783713199668314117) (lf 17181688016) (lf 5033271307)) (node (lf 12416524455) (lf 1144009971320078382) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 114360215953444) (lf 13758980235) (lf 13758980235)) (node (lf 1657386792527921200) (lf 6789140491931134230550) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 5570256915) (lf 1135006071204577332) (lf 5570256915) (lf 5570256915)) (node (lf 105015105872015) (lf 1135009369000886330) (lf 105015105872015) (lf 105015105872015)) (node (lf 14094467220) (lf 124809469542470) (lf 14094467220) (lf 14094467220)) (node (lf 1711436586065756268) (lf 8560036935707285307424) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550660251) (lf 1035947770123173978) (lf 12550660251) (lf 12550660251)) (node (lf 104465954029718) (lf 8855419057754612645974) (lf 104465954029718) (lf 104465954029718)) (node (lf 23623073880) (lf 936857583540027404) (lf 23623073880) (lf 23623073880)) (node (lf 3326231) (lf 140751448342564) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3514795) (lf 114362364166212) (lf 1089541)) (node (lf 11208532131) (lf 8486466131094915432478) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 1022425976996937748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056431) (lf 936836693355659284) (lf 2056431) (lf 2056431))) (node (node (lf 1206973497100812292) (lf 1026907585385365534) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1433771) (lf 7527109350565335220276) (lf 1433771) (lf 1433771)) (node (lf 112713566560397) (lf 140752723427366) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464106941382832) (lf 122058408378390) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12147925139) (lf 1135009369605242938) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 8855473085556978401338) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441649815) (lf 16846143580) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358756543) (lf 1153022670414479392) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684845197) (lf 1135032459349426276) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124557991190806554) (lf 8855473103149164445786) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280612) (lf 7305586271203111387150) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244331) (lf 140751448358950) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3285391) (lf 1153029269497610302) (lf 1630343)) (node (lf 12148088997) (lf 9298239963929923944478) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821732469624815622) (lf 1022435872735952918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 140750106034196) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044522893318) (lf 918829990555516974) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685025421) (lf 981883680853704756) (lf 12685025421) (lf 12685025421)) (node (lf 1504262753983479822) (lf 124808529903672) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 2056371) (lf 140752387751958) (lf 2056371) (lf 2056371))) (node (node (lf 14429708439) (lf 1080976069815566412) (lf 14429708439) (lf 14429708439)) (node (lf 12550824099) (lf 9298122895628379537484) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 5903633720499123699724) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 1153025968949411872) (lf 3416479) (lf 3416479))) (node (node (lf 34636831121431) (lf 1144052852743716988) (lf 34636831121431) (lf 34636831121431)) (node (lf 16980091061) (lf 1022395190134030348) (lf 16980091061) (lf 16980091061)) (node (lf 128108608413863) (lf 846764700405596174) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440955) (lf 7231979457584931782704) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646727) (lf 3219847) (lf 140752388128836) (lf 1646727)) (node (lf 15503515811) (lf 8412553062806469427246) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 138001327063072) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 936833394954944534) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 1144009971790233646) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994343) (lf 9298194940028278063156) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761491) (lf 1022424880303865918) (lf 1761491) (lf 1761491)) (node (lf 17181769912) (lf 1153025968546758682) (lf 17181769912) (lf 17181769912))) (node (node (lf 14563877015) (lf 139646903238734) (lf 14563877015) (lf 14563877015)) (node (lf 846777897163571364) (lf 1035945568885194830) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1126020317460381850) (lf 936839991353720844) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162383) (lf 936839992964333604) (lf 3162383) (lf 3162383))) (node (node (lf 105014166282383) (lf 7896017198347805163550) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866543) (lf 1044959917515800588) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282160193960348811304) (lf 936849887092736014) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3162439) (lf 140751448440880) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 122059750834232) (lf 1597573)) (node (lf 2214846489) (lf 8855355976573503766558) (lf 2214846489) (lf 2214846489)) (node (lf 13356277955) (lf 124809469083662) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 122055320895502) (lf 909387) (lf 909387))) (node (node (lf 5033385995) (lf 810734797835190277) (lf 17181687900) (lf 5033385995)) (node (lf 15637749925) (lf 9371909855430677545006) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 124805576359972) (lf 1679437) (lf 1679437)) (node (lf 141303419363537) (lf 6789194535126662774806) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161191059) (lf 918836583665713159) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 8855401027962940342330) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106587159) (lf 124809066971224) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754468946156) (lf 7010555469509138186272) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12550627467) (lf 1080983766396960858) (lf 12550627467) (lf 12550627467)) (node (lf 3825639449) (lf 9298185951520720978006) (lf 3825639449) (lf 3825639449)) (node (lf 827491) (lf 122059750473740) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 8560081975002093977638) (lf 3277083) (lf 3277083)))) (node (node (node (lf 565253) (lf 3457381) (lf 118761215983704) (lf 565253)) (node (lf 8338730055520019054755) (lf 8412697169198452523038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931139) (lf 124809469132820) (lf 13758931139) (lf 13758931139)) (node (lf 1859755) (lf 936838892378947604) (lf 1859755) (lf 1859755))) (node (node (lf 9731940491) (lf 1080950781048127518) (lf 9731940491) (lf 9731940491)) (node (lf 11745452195) (lf 8412553066105004310580) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 1022425978875985968) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 999903580947726358) (lf 958563) (lf 958563))) (node (node (lf 12147957909) (lf 1144016568994218042) (lf 12147957909) (lf 12147957909)) (node (lf 1080961229026295952) (lf 9372026955618059157562) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976533143) (lf 17181925468) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061709118423230) (lf 972880884343177248) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12684796045) (lf 1080990363332509798) (lf 12684796045) (lf 12684796045)) (node (lf 105015911276699) (lf 9372026973210245202010) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474179749) (lf 1153003977508569102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 7231952435987167510576) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598021) (lf 3457393) (lf 122059750883390) (lf 598021)) (node (lf 1368103) (lf 7527082325669036064814) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 1022405086678351898) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484325) (lf 1153029266679037972) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938911371) (lf 963865986695086126) (lf 96217938911371) (lf 96217938911371)) (node (lf 15906349221) (lf 1144013269854961716) (lf 15906349221) (lf 15906349221)) (node (lf 132505178579089) (lf 140752723574840) (lf 132505178579089) (lf 132505178579089)) (node (lf 137454121795762) (lf 7305631313796454940698) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 2214797335) (lf 1144026464598868044) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 8855419052257054507084) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278171) (lf 936833394283855884) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178761) (lf 936857584882204704) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870927) (lf 7527055295275178770462) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 1022405085738827788) (lf 4228341791) (lf 4228341791)) (node (lf 8781695141208057757862) (lf 720654011879129102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 999903582692556848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646725) (lf 3441021) (lf 1044949476047650886) (lf 1646725)) (node (lf 2751782949) (lf 9371783754641110941742) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1022425977802244128) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 6125039690877872898070) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 918833289090400308) (lf 14026940559) (lf 14026940559)) (node (lf 34637770743823) (lf 918836583800078394) (lf 34637770743823) (lf 34637770743823)) (node (lf 14698602707) (lf 140752723623998) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 140752387784730) (lf 2056315) (lf 2056315))) (node (node (lf 12416458905) (lf 1026938371845161046) (lf 12416458905) (lf 12416458905)) (node (lf 12819308723) (lf 1035947767908483150) (lf 12819308723) (lf 12819308723)) (node (lf 68725718605901) (lf 7305703363693911605260) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293455) (lf 936849888569131044) (lf 3293455) (lf 3293455))) (node (node (lf 105014032031895) (lf 8855247890182446678046) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 1022399588314824718) (lf 17114325151) (lf 17114325151)) (node (lf 16175145191) (lf 114361826918414) (lf 16175145191) (lf 16175145191)) (node (lf 3391821) (lf 1153049059767681072) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286727) (lf 3440975) (lf 140750106329144) (lf 286727)) (node (lf 105014031999119) (lf 7896044219945569435678) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228259873) (lf 1022408384407977998) (lf 4228259873) (lf 4228259873)) (node (lf 15638241481) (lf 999903580410855438) (lf 15638241481) (lf 15638241481))) (node (node (lf 1646745) (lf 3383707) (lf 140752388145222) (lf 1646745)) (node (lf 3825541157) (lf 9298077843139431333934) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 1044959918857977888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911023) (lf 7231844335302459260950) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 981883683873701940) (lf 14027071633) (lf 14027071633)) (node (lf 97318524510351) (lf 8855355991966666555450) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352197) (lf 124809469526084) (lf 14564352197) (lf 14564352197)) (node (lf 2072827) (lf 8560027928508030550048) (lf 2072827) (lf 2072827))) (node (node (lf 50031738740763) (lf 1080981565829988359) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416508055) (lf 1135032458745249870) (lf 12416508055) (lf 12416508055)) (node (lf 140202699579551) (lf 936849886958518284) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293461) (lf 1153025969217847332) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3539291) (lf 882809993186279486) (lf 1204363)) (node (lf 270353) (lf 1026907583170592798) (lf 270353) (lf 270353)) (node (lf 8338874188302428700867) (lf 1022405086275698708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 6493929535256949604372) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 86866653331461) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 9298185929530488422446) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 1022418281623388198) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419314353) (lf 7231952421693516349462) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161240211) (lf 1026922978548154426) (lf 14161240211) (lf 14161240211)) (node (lf 7583703087) (lf 8855419042361449857082) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419557713788950) (lf 17181573219) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832141422) (lf 1153018272367902752) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 120409073901723) (lf 1144034160575987717) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515673) (lf 9298239994716249522262) (lf 1515673) (lf 1515673)) (node (lf 1859747) (lf 5903624714399380570126) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 103365233836070) (lf 3227941) (lf 3227941)))) (node (node (node (lf 122887) (lf 3211625) (lf 122060287737944) (lf 122887)) (node (lf 10773348921001831055364) (lf 8486529181489698734110) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15369609413) (lf 1022407285433204758) (lf 15369609413) (lf 15369609413)) (node (lf 1941613) (lf 7231916391796985692180) (lf 1941613) (lf 1941613))) (node (node (lf 13758505101) (lf 1144001175697211422) (lf 13758505101) (lf 13758505101)) (node (lf 11879669925) (lf 918833285265195060) (lf 11879669925) (lf 11879669925)) (node (lf 1062962225558880396) (lf 1044959919931719728) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 114359276371990) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 963882476215304199) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482931) (lf 1080976068271784012) (lf 1482931) (lf 1482931)) (node (lf 999917328870719638) (lf 140753059471464) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050865) (lf 7231979448788838760480) (lf 17249050865) (lf 17249050865))) (node (node (lf 103364428988556) (lf 1144040758250029158) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227823600260169882) (lf 9298240002412830916708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 936833394418073614) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 855787295105073200) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598041) (lf 3391859) (lf 140750239793214) (lf 598041)) (node (lf 10847144907794593103878) (lf 8486313017503677579310) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 1044959918455324698) (lf 4899528773) (lf 4899528773)) (node (lf 1941709) (lf 140751448211476) (lf 1941709) (lf 1941709))) (node (node (lf 783713206178758790) (lf 1026916381478387758) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877965000844) (lf 8855419039062914973748) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131955422724240) (lf 13960183907) (lf 131955422724240) (lf 131955422724240)) (node (lf 8523800663) (lf 7231916395095520575514) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 126452897726542) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740197) (lf 9371972922318135263308) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696388194831515674) (lf 7231844329804901122060) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 122059750637600) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615255) (lf 8486285987109820284958) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576082975) (lf 1022421578413490188) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273498697) (lf 1153011674090078222) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522881) (lf 1153029268558086192) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 8560145035292481929272) (lf 548875)) (node (lf 7010483411371519295630) (lf 8855274911780210950174) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 175926021652512) (lf 1022421578547707918) (lf 175926021652512) (lf 175926021652512)) (node (lf 8855486620552901755048) (lf 1153030365788028942) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 3506559) (lf 14899871836) (lf 1006739467)) (node (lf 7046897705) (lf 1035923578652573742) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1022413883442593828) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992432) (lf 999887088273063958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 1035926879402246196) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 981886979388588090) (lf 131403519221903) (lf 131403519221903)) (node (lf 14497235140) (lf 124808530018374) (lf 14497235140) (lf 14497235140)) (node (lf 2072701) (lf 7010510433512864399392) (lf 2072701) (lf 2072701))) (node (node (lf 10404368998033136959498) (lf 1144031962022789206) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104465954128038) (lf 1144040757645852750) (lf 104465954128038) (lf 104465954128038)) (node (lf 139652943790238) (lf 140750105968652) (lf 139652943790238) (lf 139652943790238)) (node (lf 3227927) (lf 114360215896100) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3440993) (lf 122058542907454) (lf 1597587)) (node (lf 1335331) (lf 1144001175227056158) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1022418280415428628) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941707) (lf 6789122476433113088020) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 963857190736281630) (lf 13624369291) (lf 13624369291)) (node (lf 3959775267) (lf 9298239972726016966702) (lf 3959775267) (lf 3959775267)) (node (lf 12249124504285601153036) (lf 114360350171174) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9445818464107210014896) (lf 1153022669743390742) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1243006692703223812) (lf 1080966174076698682) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11879702697) (lf 8855464078357723643962) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 1044959922616074328) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902529086) (lf 936849888300695584) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684894363) (lf 1035953267547095140) (lf 12684894363) (lf 12684894363)) (node (lf 11585104751532957909018) (lf 8855464095949909688410) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162274341) (lf 846759202847375374) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211559) (lf 936856485773213734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3391851) (lf 17181409372) (lf 1171591)) (node (lf 11342749859) (lf 8855473070163815612446) (lf 11342749859) (lf 11342749859)) (node (lf 56630151028807) (lf 1022424877619511318) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389501029) (lf 1153018271562596372) (lf 8389501029) (lf 8389501029))) (node (node (lf 43433863667727) (lf 837765197128482862) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684976269) (lf 8855355988668131672116) (lf 12684976269) (lf 12684976269)) (node (lf 1504262753983479878) (lf 124807187726392) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 111830139851395718072385586) (lf 1153040261929697302) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671562903) (lf 1026932874152804428) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 8412679180088710447180) (lf 1532083) (lf 1532083)) (node (lf 1549287205854838808) (lf 6493920523659648335884) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3227907) (lf 855771896305139744) (lf 3227907) (lf 3227907))) (node (node (lf 18144022454287) (lf 1144046255673950320) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980091067) (lf 9372026979807314968678) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798886) (lf 6125039686479826386958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309881) (lf 103365904924720) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187975) (lf 3252619) (lf 122059750932548) (lf 1187975)) (node (lf 15503532199) (lf 837765193437495342) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 1022413883174158368) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 5903651740395191353366) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 1135002771930857477) (lf 3288473615) (lf 3288473615)) (node (lf 26941189349415) (lf 9298185932829023305780) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839151171) (lf 127558584074344) (lf 5839151171) (lf 5839151171)) (node (lf 17248755897) (lf 140750106083354) (lf 17248755897) (lf 17248755897))) (node (node (lf 10268893333) (lf 138547391594574) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 9372026965513663807564) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126021967331868874) (lf 7231862344203410636812) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260685) (lf 122056528855072) (lf 3260685) (lf 3260685))) (node (node (lf 88521357582479) (lf 6862999530218191224862) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325103) (lf 1022435872064864268) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227529) (lf 936845489046159374) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260741) (lf 114361021202480) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 8560172056890246201400) (lf 1138821)) (node (lf 8191210140627843072142) (lf 7896125284738862252062) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 124808529559566) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 1044949472289554446) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 783713205506916382) (lf 140753059315816) (lf 1812062219)) (node (lf 15637749927) (lf 8043744282121173909550) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 124808529739812) (lf 14698504387) (lf 14698504387)) (node (lf 141303419363561) (lf 936838892513165334) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 1144013270325116980) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 1144016568389845050) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14497120404) (lf 1044959921408114758) (lf 14497120404) (lf 14497120404)) (node (lf 1711436586065756252) (lf 1153012774809681952) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14698143899) (lf 1080983764853276677) (lf 14698143899) (lf 14698143899)) (node (lf 104465551376534) (lf 9298140915524447191126) (lf 104465551376534) (lf 104465551376534)) (node (lf 193520221224992) (lf 999907978323214348) (lf 193520221224992) (lf 193520221224992)) (node (lf 3162395) (lf 140752387866660) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3375461) (lf 140750643232836) (lf 106501)) (node (lf 11476967587) (lf 8855401012569777553438) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 114359142211604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1958091) (lf 999887088138846228) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 1026907585519583262) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1400995) (lf 837768491972378676) (lf 1400995) (lf 1400995)) (node (lf 130306155323589) (lf 140754334040102) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818463007429755056) (lf 140750106050582) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220755) (lf 1135009369000722439) (lf 1220755) (lf 1220755)) (node (lf 132503030849681) (lf 9298194943326812946490) (lf 132503030849681) (lf 132503030849681)) (node (lf 122609976631495) (lf 127558583386204) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773386943) (lf 855787294031331360) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805747853) (lf 1135032459483644004) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559963) (lf 9298194960918998990938) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598382910851810972958756) (lf 936831195394785294) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3359023) (lf 140748629180454) (lf 3359023) (lf 3359023)))) (node (node (node (lf 139271) (lf 3375473) (lf 1153030369009254462) (lf 139271)) (node (lf 15369314469) (lf 9372026940224896368670) (lf 15369314469) (lf 15369314469)) (node (lf 127007083520195) (lf 124809469149206) (lf 127007083520195) (lf 127007083520195)) (node (lf 16980517101) (lf 7231979442191768993812) (lf 16980517101) (lf 16980517101))) (node (node (lf 87420906365067) (lf 95666437734446) (lf 87420906365067) (lf 87420906365067)) (node (lf 15906349233) (lf 1026919677798498356) (lf 15906349233) (lf 15906349233)) (node (lf 1504262753983447054) (lf 1022435875017654328) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1859795) (lf 6125039693076896153626) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 1135019265209892940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 9371909871923351961676) (lf 12550824083) (lf 12550824083)) (node (lf 1777865) (lf 6493929530858903093260) (lf 1777865) (lf 1777865)) (node (lf 3514795) (lf 7305793446681575456800) (lf 3514795) (lf 3514795))) (node (node (lf 34636831121423) (lf 1144052852877934716) (lf 34636831121423) (lf 34636831121423)) (node (lf 2072765) (lf 1022398488668962828) (lf 2072765) (lf 2072765)) (node (lf 131407143297191) (lf 7010483402019495477262) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473723) (lf 7305766433879904206896) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187973) (lf 3375485) (lf 972891882009591878) (lf 1187973)) (node (lf 15503581351) (lf 8486340039101441851438) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 1022421579755667488) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 999883789738131478) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 1144009971924451374) (lf 9731956877) (lf 9731956877)) (node (lf 26941189316623) (lf 9298239976024551850036) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794259) (lf 114361960783934) (lf 1794259) (lf 1794259)) (node (lf 17181638840) (lf 122059750588442) (lf 17181638840) (lf 17181638840))) (node (node (lf 10805780629) (lf 139647037456462) (lf 10805780629) (lf 10805780629)) (node (lf 846777897163571348) (lf 1080981565829988430) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9224371956382669815962) (lf 6789194529629104635916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 6789194542823244169252) (lf 3211535) (lf 3211535))) (node (node (lf 122606352326799) (lf 8043591150937750011934) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866527) (lf 140752723214348) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282160193960214593576) (lf 8560117990604973473806) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3260743) (lf 1153040263674527792) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1044949475108126776) (lf 1138823)) (node (lf 2214846489) (lf 9298077834343338311710) (lf 2214846489) (lf 2214846489)) (node (lf 13624713411) (lf 1044959917650018318) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 140747018567694) (lf 909355) (lf 909355))) (node (node (lf 9597722763) (lf 810734803271188510) (lf 140753058463836) (lf 9597722763)) (node (lf 12416589993) (lf 8855419035764380090414) (lf 12416589993) (lf 12416589993)) (node (lf 51132458688581) (lf 1044959919126413348) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507191877809) (lf 7231916392896497319958) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 918836587625283642) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 9298122885732774887482) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 15235416156) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606910140) (lf 7231916398394055458848) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698111115) (lf 1135026961187028997) (lf 14698111115) (lf 14698111115)) (node (lf 1405154423310975000) (lf 9371972927815693402198) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 843875) (lf 1044949472155336716) (lf 843875) (lf 843875)) (node (lf 3408159) (lf 1153018272770555942) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155205) (lf 3359079) (lf 13960183900) (lf 1155205)) (node (lf 1351717) (lf 8486484145493424947230) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 1044959918052671508) (lf 15369543875) (lf 15369543875)) (node (lf 2056395) (lf 1153011674492731412) (lf 2056395) (lf 2056395))) (node (node (lf 1155211) (lf 1134993975837704197) (lf 1155211) (lf 1155211)) (node (lf 12550791339) (lf 8486340042399976734772) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697860) (lf 114361021259824) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958547) (lf 1153025968278323222) (lf 958547) (lf 958547))) (node (node (lf 1482901) (lf 112159112151116) (lf 1482901) (lf 1482901)) (node (lf 1466419) (lf 9372080998813587701818) (lf 1466419) (lf 1466419)) (node (lf 999917878962176198) (lf 127558584352872) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1148555359906676926) (lf 103364831182880) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 846764701211852940) (lf 1080990363466727526) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029098) (lf 9372081016405773746266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1062977070778040516) (lf 5903651735997144842254) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3506479) (lf 936849889374437424) (lf 3506479) (lf 3506479)))) (node (node (node (lf 204817) (lf 3482023) (lf 140751448555582) (lf 204817)) (node (lf 10846892702916925472774) (lf 810743595673223214) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 1022424877887946778) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 936857584076898324) (lf 15906676941) (lf 15906676941))) (node (node (lf 6420178585566483398790) (lf 963865983540641799) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 15906349197) (lf 8855401024664405458996) (lf 15906349197) (lf 15906349197)) (node (lf 131955422757064) (lf 140754334187576) (lf 131955422757064) (lf 131955422757064)) (node (lf 8389566565) (lf 936836693758312474) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 117656804573262) (lf 3825410071) (lf 3825410071)) (node (lf 11363446580124630417428) (lf 9298140910026889052236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12765696388745191374922) (lf 6493974566855176880140) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3211529) (lf 8560181050895361425440) (lf 3211529) (lf 3211529))) (node (node (lf 34636696838159) (lf 783713201815928862) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341883) (lf 1022407284762116108) (lf 8523341883) (lf 8523341883)) (node (lf 1044962122311188646) (lf 999887087736193038) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3375425) (lf 1153025970023153712) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1253521) (lf 3473789) (lf 140751448621126) (lf 1253521)) (node (lf 3288670247) (lf 918829986730311726) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 124808529707040) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 6493974572352735019030) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 98964972617780) (lf 10805715085) (lf 10805715085)) (node (lf 34637770711055) (lf 7896125300132025040954) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 140754334236734) (lf 14430134467) (lf 14430134467)) (node (lf 1024123) (lf 6789140497428692369440) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 1035945570965700694) (lf 14563942553) (lf 14563942553)) (node (lf 12416606375) (lf 1080983764853276750) (lf 12416606375) (lf 12416606375)) (node (lf 8389369933) (lf 936845488911941644) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 8560118002699601379364) (lf 3178773) (lf 3178773))) (node (node (lf 122606218076311) (lf 9297969747952281223198) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551768223) (lf 1022401787338113038) (lf 140200551768223) (lf 140200551768223)) (node (lf 132506789404841) (lf 122058408312846) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457357) (lf 855787295641944120) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548871) (lf 3457359) (lf 7231979461982978293816) (lf 548871)) (node (lf 122606218043535) (lf 8043618172535514284062) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825606689) (lf 1022413881966198798) (lf 3825606689) (lf 3825606689)) (node (lf 15638241449) (lf 1153025967741452302) (lf 15638241449) (lf 15638241449))) (node (node (lf 1646761) (lf 3408255) (lf 118761215197272) (lf 1646761)) (node (lf 7046766629) (lf 9371864819434403758126) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 140752723378208) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7305631311597431685142) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 1026919677798285317) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155303) (lf 9298077849736501100602) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352149) (lf 1044959921273897028) (lf 14564352149) (lf 14564352149)) (node (lf 2089211) (lf 1153011675298037792) (lf 2089211) (lf 2089211))) (node (node (lf 50031738707987) (lf 1080981567373705302) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819259559) (lf 1144039658134208590) (lf 12819259559) (lf 12819259559)) (node (lf 139652943790294) (lf 8560117989505461846028) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326229) (lf 936856485638996004) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3318163) (lf 114361961513022) (lf 1335435)) (node (lf 10805829785) (lf 1035914782559551518) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 1022407285298987028) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 6789077440436839301140) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 86866653331463) (lf 11476787339) (lf 11476787339)) (node (lf 3154468899) (lf 9371972905825460846638) (lf 3154468899) (lf 3154468899)) (node (lf 59929625468941) (lf 124807187578918) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789224625) (lf 936849887629606934) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 1026922978682372154) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 9298140900131284402234) (lf 7583703081) (lf 7583703081)) (node (lf 12618104419007622332438) (lf 17181728976) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544902529086) (lf 846777895753285664) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8043618172539877081226) (lf 1144034161046044762) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 9372026971011221946454) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1153002877996924942) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 140750106181670) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3228009) (lf 140751985410136) (lf 188423)) (node (lf 88255274414891845003001860) (lf 8855464062964560855070) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 1022408384944848918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584194661) (lf 936845489448812564) (lf 7584194661) (lf 7584194661))) (node (node (lf 1679501) (lf 1144001175831429150) (lf 1679501) (lf 1679501)) (node (lf 12685025451) (lf 7896125296833490157620) (lf 12685025451) (lf 12685025451)) (node (lf 1062963875027648652) (lf 140749300326448) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811091) (lf 122059750555670) (lf 811091) (lf 811091))) (node (node (lf 10256777031044749778950) (lf 963882479503720524) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12550840499) (lf 1135019264605536332) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 140754334580840) (lf 1777753) (lf 1777753)) (node (lf 141304291885296) (lf 7305766425083811184672) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 103364831641740) (lf 1135039056419192944) (lf 103364831641740) (lf 103364831641740)) (node (lf 12685107381) (lf 9372026978707803340900) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 999883789201260558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 882808892869345328) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598057) (lf 3424627) (lf 140752388079678) (lf 598057)) (node (lf 11342766243) (lf 9297969756748374245422) (lf 11342766243) (lf 11342766243)) (node (lf 5973286983) (lf 140752723329050) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 122055723548692) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1035923580733145134) (lf 1187857) (lf 1187857)) (node (lf 1062952877562298508) (lf 9298140896832749518900) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1080978823225868432) (lf 15235416252) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7986798679) (lf 936845489851465754) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 131950321729614) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995749) (lf 8855473095452583051340) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245066955) (lf 7305631306099873546252) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 1044949473497514016) (lf 3178765) (lf 3178765))) (node (node (lf 88521357615247) (lf 8855220868584682405918) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 1022424876948422668) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498665) (lf 936839991487938574) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 936857585955946544) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 1153025970560024632) (lf 286739)) (node (lf 8191075032088930599054) (lf 9297996769550045495326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926021586976) (lf 1022424877082640398) (lf 175926021586976) (lf 175926021586976)) (node (lf 909421) (lf 972891878251495438) (lf 909421) (lf 909421))) (node (node (lf 1812045835) (lf 3539327) (lf 127557308317788) (lf 1812045835)) (node (lf 11342766245) (lf 1080959575597367342) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 124807187562532) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792662171696) (lf 8560009908611962896406) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812111379) (lf 1080962875541815348) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904807) (lf 1035930175722340410) (lf 105015105904807) (lf 105015105904807)) (node (lf 14497235092) (lf 1022435875957178438) (lf 14497235092) (lf 14497235092)) (node (lf 68727329366109) (lf 7305658338692754096160) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10671579283) (lf 1144031962157006934) (lf 10671579283) (lf 10671579283)) (node (lf 104465954128022) (lf 1135039055815114830) (lf 104465954128022) (lf 104465954128022)) (node (lf 139652943757470) (lf 936853185493450764) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277079) (lf 122059750670372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3473761) (lf 1044939579771912254) (lf 1597603)) (node (lf 2617548835) (lf 8043744273325080887326) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 124807187431444) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941675) (lf 846764700808249364) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 981871589111578654) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959775243) (lf 9372026949020989390894) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 1022435873809694758) (lf 114912724082885) (lf 114912724082885)) (node (lf 8892402629997261095088) (lf 855787293360242710) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182836929063844724740) (lf 1080966174210916410) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702673) (lf 9298185936127558189114) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 140751984681048) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358887647) (lf 828750298540867616) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10403094669) (lf 1035953267681312868) (lf 10403094669) (lf 10403094669)) (node (lf 11585104751532957843482) (lf 9298185953719744233562) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 64328208785445) (lf 7010438366023221690382) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227943) (lf 1153030367398641702) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3457387) (lf 17181687996) (lf 1237127)) (node (lf 12148056227) (lf 9298194927933650157598) (lf 12148056227) (lf 12148056227)) (node (lf 47834057990211) (lf 1022425977131155478) (lf 47834057990211) (lf 47834057990211)) (node (lf 7315693645) (lf 936849887495389204) (lf 7315693645) (lf 7315693645))) (node (node (lf 81604190059559036492267526) (lf 837765197262700590) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685025445) (lf 9298077846437966217268) (lf 12685025445) (lf 12685025445)) (node (lf 1504245711217672206) (lf 1022425979412856888) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 2056419) (lf 122055857766422) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 1035940073541779532) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 8486466156383682871372) (lf 1466531) (lf 1466531)) (node (lf 14564384969) (lf 7231790286609372577804) (lf 14564384969) (lf 14564384969)) (node (lf 3260675) (lf 999903581618815008) (lf 3260675) (lf 3260675))) (node (node (lf 34636831121435) (lf 1144046255204073479) (lf 34636831121435) (lf 34636831121435)) (node (lf 1548469) (lf 9372081023002843512934) (lf 1548469) (lf 1548469)) (node (lf 108203214782563297027211302) (lf 6493974567954688507918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359035) (lf 122058408591408) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253511) (lf 3449251) (lf 1044949475913433156) (lf 1253511)) (node (lf 11745419427) (lf 7896044228741662457902) (lf 11745419427) (lf 11745419427)) (node (lf 7047159881) (lf 1022418281220735008) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 7010456384819777716246) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 1135002772535476270) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994347) (lf 9371972909123995729972) (lf 34637904994347) (lf 34637904994347)) (node (lf 6107586627) (lf 17181728956) (lf 6107586627) (lf 6107586627)) (node (lf 15638143161) (lf 936853186432974874) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805780631) (lf 138546787237895) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 9372081008709192351820) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868826) (lf 936838891842076684) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293453) (lf 140748226527264) (lf 3293453) (lf 3293453))) (node (node (lf 105014166282391) (lf 7527082316872943042590) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325087) (lf 124803965747212) (lf 12819325087) (lf 12819325087)) (node (lf 108807456308923179341512744) (lf 1153018271159943182) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 122059750768688) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 936857586492817464) (lf 1204357)) (node (lf 8191210140077751713934) (lf 8043699237328807100446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4765294659) (lf 1022435872199081998) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 140751448162318) (lf 892971) (lf 892971))) (node (node (lf 2885804043) (lf 783713199668314119) (lf 140751984623704) (lf 2885804043)) (node (lf 11879653541) (lf 8855401021365870575662) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 114360216150052) (lf 14698504331) (lf 14698504331)) (node (lf 132507192074449) (lf 936839992024809494) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 1144013270459334708) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 8043744288718243676218) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 140752723689542) (lf 1761367) (lf 1761367)) (node (lf 1711436586065690716) (lf 6789194540624220913696) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12550627475) (lf 1080983766262743130) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 9371927891819419615318) (lf 1515577) (lf 1515577)) (node (lf 23623073824) (lf 972891878117277708) (lf 23623073824) (lf 23623073824)) (node (lf 3195163) (lf 6789194543922755797030) (lf 3195163) (lf 3195163)))) (node (node (node (lf 172037) (lf 3391845) (lf 108864268369990) (lf 172037)) (node (lf 12013838499) (lf 9298122870339612098590) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512800755716) (lf 124808529608724) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958059) (lf 1153009475469443092) (lf 1958059) (lf 1958059))) (node (node (lf 1207006482449645572) (lf 1035914784774340638) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1532075) (lf 7896044232040197341236) (lf 1532075) (lf 1532075)) (node (lf 114912724033677) (lf 1022418282294476848) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 936853186164539414) (lf 974965) (lf 974965))) (node (node (lf 12147957909) (lf 1135009369739460666) (lf 12147957909) (lf 12147957909)) (node (lf 16174686377) (lf 9371981919621785370682) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 17180680284) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153061709118554334) (lf 891816091050360864) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 12684894357) (lf 1144039658604183652) (lf 12684894357) (lf 12684894357)) (node (lf 103916399648923) (lf 9371981937213971415130) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076771388835266596) (lf 675618015605342222) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 140752387883046) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204807) (lf 3408241) (lf 972891881472720958) (lf 204807)) (node (lf 15369412773) (lf 9372080983420424912926) (lf 15369412773) (lf 15369412773)) (node (lf 127008023044291) (lf 1044959918186889238) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177933) (lf 936853186030321684) (lf 16175177933) (lf 16175177933))) (node (node (lf 96216999387275) (lf 95666571952174) (lf 96216999387275) (lf 96216999387275)) (node (lf 15906250893) (lf 1080962874132250676) (lf 15906250893) (lf 15906250893)) (node (lf 12322920480632667160590) (lf 124806918537272) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859763) (lf 846764701210902554) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1135019265344110668) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 8412697194487219961932) (lf 1482805) (lf 1482805)) (node (lf 1777817) (lf 6789077436038792790028) (lf 1777817) (lf 1777817)) (node (lf 3547567) (lf 936856485370560544) (lf 3547567) (lf 3547567))) (node (node (lf 17044242358287) (lf 6641611579735509680158) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 1022399588180606988) (lf 1564735) (lf 1564735)) (node (lf 1071984270166999238) (lf 7305631307199385174030) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3506491) (lf 936853187909369904) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253509) (lf 3391869) (lf 114362497597510) (lf 1253509)) (node (lf 8486285992611741450374) (lf 8855274920576303972398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 1130507970812559392) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 1153006177068728342) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 837768495663366196) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994319) (lf 9372026952319524274228) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 124809469476926) (lf 1728707) (lf 1728707)) (node (lf 15571026104) (lf 1044949473094860826) (lf 15571026104) (lf 15571026104))) (node (node (lf 12416393365) (lf 981902375437156438) (lf 12416393365) (lf 12416393365)) (node (lf 828761849185206420) (lf 1135024762163740750) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241869901) (lf 846773496364531724) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 8560081973902582349860) (lf 3244303) (lf 3244303))) (node (node (lf 122608365609119) (lf 8412526032412612132894) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 140754333827084) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404901) (lf 1153022669206519822) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 140749300269104) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 140751448506424) (lf 1204359)) (node (lf 2214846481) (lf 9371864810638310735902) (lf 2214846481) (lf 2214846481)) (node (lf 13624729795) (lf 140752723230734) (lf 13624729795) (lf 13624729795)) (node (lf 811083) (lf 140752387686414) (lf 811083) (lf 811083))) (node (node (lf 10403029131) (lf 810734803405406238) (lf 140753059430504) (lf 10403029131)) (node (lf 15637815465) (lf 9298140893534214635566) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 140752723410980) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419347177) (lf 936845489583030294) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 102263641718842) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 9371909862027747311674) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 14899871843) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754468946108) (lf 936845490254118944) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14698373275) (lf 1135026961791287386) (lf 14698373275) (lf 14698373275)) (node (lf 12416622745) (lf 8855473100950141190230) (lf 12416622745) (lf 12416622745)) (node (lf 1876195) (lf 140751448145932) (lf 1876195) (lf 1876195)) (node (lf 3490079) (lf 8560118003799113007142) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3408231) (lf 14899871932) (lf 1220741)) (node (lf 55528894275619) (lf 8855419026968287068190) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758963909) (lf 140752723279892) (lf 13758963909) (lf 13758963909)) (node (lf 2056363) (lf 936839991890591764) (lf 2056363) (lf 2056363))) (node (node (lf 13758472331) (lf 1134993976442454046) (lf 13758472331) (lf 13758472331)) (node (lf 11745452171) (lf 8855274923874838855732) (lf 11745452171) (lf 11745452171)) (node (lf 936861435992506508) (lf 124808529838128) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958515) (lf 936856484699471894) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 112159246368844) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 963882476215320652) (lf 3959857203) (lf 3959857203)) (node (lf 999917878962176150) (lf 17181687907) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17249067261) (lf 122058408460320) (lf 17249067261) (lf 17249067261))) (node (node (lf 87971266199692) (lf 1135033558861054054) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227824150620029082) (lf 8855473108646722584676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1062977070778040484) (lf 6493947546356924235790) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522863) (lf 828759094633889840) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335889) (lf 3506545) (lf 999917877283455038) (lf 335889)) (node (lf 88859811084653856798556166) (lf 7896017207143898185774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575462789254) (lf 1022425977399590938) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941733) (lf 114359142154260) (lf 1941733) (lf 1941733))) (node (node (lf 711647915559436422) (lf 963865986829303854) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 846773498378748044) (lf 9298122882434240004148) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 114912656949392) (lf 124807321976894) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566517) (lf 999887088541499418) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 119855693643854) (lf 5972893719) (lf 5972893719)) (node (lf 11363716797751741530148) (lf 9371927886321861476428) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12765696388745191374874) (lf 6789122472035066576908) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3227913) (lf 1153030366995988512) (lf 3227913) (lf 3227913))) (node (node (lf 10551816850933027127318) (lf 7895990176750040891422) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228243487) (lf 1022408384273760268) (lf 4228243487) (lf 4228243487)) (node (lf 1071983720075411622) (lf 8560009904213916385294) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408193) (lf 7305793455477668479024) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384593) (lf 3506557) (lf 1153040265150922822) (lf 1384593)) (node (lf 3825541159) (lf 7896125293534955274286) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1022435873407041568) (lf 14564335817) (lf 14564335817)) (node (lf 17114734831) (lf 6789122477532624715798) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 98965106835508) (lf 11879456909) (lf 11879456909)) (node (lf 91277957943850287122169894) (lf 8043699252721969889338) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1022425980218163268) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 846766900636844064) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 1035945571099918422) (lf 14564139161) (lf 14564139161)) (node (lf 12416606359) (lf 1135026961187029070) (lf 12416606359) (lf 12416606359)) (node (lf 140202699612375) (lf 1153018271025725452) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 114361827098660) (lf 3195157) (lf 3195157))) (node (node (lf 105014032031887) (lf 9371756724247253647390) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196232862) (lf 1022405085873045518) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638257865) (lf 140750105985038) (lf 15638257865) (lf 15638257865)) (node (lf 3490125) (lf 114361827262520) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p37072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ae8958068a14f1c2c32082c10586429a426c84d10f2200a3e6c8270f9946fe32b86aaa1f319ac87c51bd8cd61c928ddc84f0c4946e633f8736a36f13d42b651b58dfa1b9439451b38e1615bc36c83c48ea71d4c43b50b58e1642d23acc75910ea1c4a8d8c2bd0c8546be8bc8642a2e3111425e50f98e0220c487c9170a35319948d451ad8fba103a8d5c2b7079646a606382e4a1f3206c39287590d6e43e28d3c885103545c638085610abe186c8b851a58dfe1caa8d1c2210b2d468633b872aa33f21dc43c87dea1eb033470248318dfa220c44387590ea621d440e90f48eab1d54418519d89e614fa8cdc2c3034645ca8ccc19322e70fbc3859172a32f13dc27c8030a32b054c1ca519390aa1a3a388c6ff0e2246468a9918f8dfe1b8c33887268b9f16742e7518d87e61ce28c5c3f90e7146262d085a504ed212e3ac884b0c49461e3128875110a212a411c75510454616328857b23071bfc8bf8711230321d43ac881b110643728bfc48d0cee1bfc35b86bd0e4a138c2ae517d90f220728bdc497092a00c28bcc493091e00c2271c4e3103945de2f185cca2eb45444445173869a0f128b8c6c30e4945be2d185a5006145b63728724a2d721f43fec85d0ff945a643b887910ad459e8578854a2cb13cc2a0516389161bfc4438753103a220c3ac88750af61c4435e855ca2c319ac8afc6ff0e4d44d61a6870b07de0af489a515d87de45628adc3cb05c1456615b834d0e1644d28abc59f0cbe444a8aac0c705c5454e89888828f7f1b642a247578eae1efa8a8c86f1081453e1e583bca16742cc312514d88a2173a8a5c0ff067545263128821228f21744275145818e0b9a8a1c6170c461a3c17884d2a283188c269513f89f616040a985448e4b1bfc392513d8376143a89dc55d095a206c44287f8a2730d3489a513785520c9417f513583260f12899c81b2263221443a512f90ba1eea896c0e501c6009403e8154a257214c3b0512986a21b6c090838ea24f106c22d512580820a3c1198258823713ec2b741198236046436d5123868a0e3a890d1211e2e0a34791512185120a2c798511f807e05dc044511d8b421754321511780a6445a88dc59f0b46111a88ccf4708d23d4288ad1130c861c240d34f5d85220a3c1704f59a22a3d9a7aacf551eba11947ac4f5588d211b47aa5117883e116288ac46d1ead428e851845f08e211cc25e51138e160adc321510585664412888c05105260222887c1af036638ba886c2b30cca442e2488642a21314d436d510788e61392882c6850631440e0298477011138d671b87331c69440643987a2a1ff05ec11550fd81fe040478f47f390e21fca87dc7d110f21e7287cc8750e3143de37e87cf0fae1d643aa8875104643d62af85610d7a185438c50f387ca03340f050f189020222877c6110e3221d43ac87cf10c60eac31086cc8c23184430b90ed8d9a0eac433886f0fa543ae27d87090aea125422d50e9910a1f3a873d0bb0b2542f6442882889c71d4c44344dd89ba02042714b9f891212b2578c6ff07ce19e4154872b218a0eba1dcc3b9149a2f348728bcb15e221d43ac881b11062e7c5d9857921ba2e225cfc709173d2bc68728bcb179a1bfc8738af1217a1b745df859f0cbe095c2e1844516ce19442be8716a1cf1b7c85e47218e0a1c82872c66321971c141ea8720973f065437f90cb0ade13ec5cf50e38b3e16f2870c78d10da1dda86fc709092215ca86ec6ff0cee123439286c30ab9432e37f8581173f2e7c5c486e50cee1c921dccbcd21960ee48558bcaa1b71d5c3f250d988f61bc286bc185076542ee8578828a1571c14331872087731bfc1dc8b3307d242ec3ac88752156221c3a987d1217a1afc36f8af1218243240c0857d027a07140638b66a1931c5c30b83aaa17b1c542bc90c91765094e1298088a1571bfc85550bb87d21bfc44190aa87731bfc85e90cf077221d43ac88830e5619e41f68aa88773433c37f83b92175435612b90d18b3e11142e150bb8dfe434c85d818121a21adc35e8729110e067c3a98bb3103a157a869c70b056e0f0a868c6ff030242ec388860f0c2a1cac443819f0ea62ecc40e856087730d1c1dd83b915e21b7c38a870b0af215f45d98b67092242b2867c2b7219b1c2c1a683bca17715e485d50bd8e1642f2865cbcd07c62f3486587050e121c2c5e58bb31666061486050cb979a1bfc8658b33219a1d6443a83cd1796433c2bc857d17662d9c248819f2151433e38a86df078e2bc2866c88310362f348658b330dfe1ca4395834d0d86186c33c8aa9057a0fb41e281810aca42ea865c6ff07aa2f2c86081851766432c43a87590f9e220c394872b0d8a18741d550cb8dfe432436f83cf15e1432638a87130afa19143268b67177e031c22284910989431e37f90c6a1831bfc860875910ea42e43e88753110e431e394872b0d6e183c38950b9875a1afc85c50c5910e430e43c87d0a1831bfc3e78883075a1b1439450bf867e0eaa85ec3d707d62aa41a682bd077942ee0cf8bb2a1730ebc30b8712a16f1bfc40d881d0eb21d4c43a88870e22183c39243c1856e0f0285ac2b707960d341e150b390f22132858c701030a0eba857c885110542b62b986d9078542ae3958677171142a627a8572a14f15cc2808503006142962d0868504ea177a851c41f08c1428624484510999) (ReplayFast.packedGroup 6 0xadc4998703067e0eac3e78885106a16c4327895512da1cac06689d307f622fa92ac03f0082495291dd23b0d6149561a292548f6b22143da5257807e00f402082e3054a0adc499870307560cf419f891124ab0e841bb5253808601d400a806b01c2382a928c27b196148969128068a49f0c1418583c4a49b01a491280b8a49700f402082a505524914173524986b61022923c04100863e22922c3cb126544e615b9138a4870f5c1f089d3248319fc39c523f87960d8449987c50e060aa444287cf075548f601e80410d5a48ee31b82e2a47346e48f9852f07021be291bc67d0bb1220e37d888313a619fc37986ad0e720c841fd88bf044248d61eb839707e20fe41d0893311de244438182a9067e10241d59233a1d21f72441c88312d948c601f80430a253e1627a85129037206c44288290b25220e44186811f0a1aaa441c8ef0dfe1bcc1cb83e12342220c44287dd1f0a1ad4190840a9f0b01d403d872b09bd34ae2cf8f848e5b1bfc15282b712660f9c396833f110e430c1d54809908221bc402472b92da19dc39180431942121c32086350c72124439589bf239e220c4458887110a217443c87dd100e1f4426684d308a203244c48d2b101226cc7c2c6030b792026035801900f21bec40488ef04ee3e14499803d008244e61e582e69f0b0f8437f803d00820aa4171832108160eac1cb833d1a3120261fb804100860c6c353880920d2414c2d58f849a5701dc03a88bf045616341108f7090130f5c1f183dd117e44e4499472b8cee1bfc2fd85d70bb2112426688091066223439583e104ea23ba650c03d0086131237dcd2b0df600f40208ca10c7e1a9c171522f8aa214f2916c85d107548ae33885ca8ebf21b43af80688df71bec695520da41a16ca914c83910de21ea910c30704ed33f61d280888f1321c43c44cb582f632d2432c87910ca1b3266ec57923051d863b080688f470bd428e88de8eff21cc3bf46fba4421e8c6508cfd19ba178437d522780d202cc912c7690eb91bee36e864d0b361bec368850d084e16c4906c83910de21ec3894cdd8d4e1bbc906810519ba4894665520d8dde1a9c3058cdd19964834044817d244b101c644520d80a2013c3698390a33f04340a14cfda41a18cc8cf86b11942182c910863f19fa0f5c91283a5011203ec18d87070e16486c59e83e114f1486e1ee921aa44b0f5c3699223809e01441ca4cfd99421bbc319919f0d6217ec30587a30b4e488431f83a5244604041728cfd05c5488e377859b0e121c1c37d86d10e160224881804f1346275449b89c10a8219c4371898b09d60e84396891311120cfc903c6e11a8721bc43386cc99fb1c2438386d106d60964017802119fa116c1c185411a85205643688148ee721c43b9519f99421e8c910919f0dea0e9490352118dc619c42a084490e5a45d42e552078c1617ec37a92230bc2166c37d86d1244a0cd4908808922060f5c02789c10a8219c437192071315489630585fb0dea488c1d085e10b361bec368870b06720224881804f126e270447889130a8219c437183e105520cfc4c589710756471c42187d4a4471c1c4ea83a52411486e1ec8ab0a40f1cb490389708ed321cc3b4519f99421bbc9064d4784120e4268cc1530721342e0be8cb582060222650c7a324421b3c31986ad0d561bcc90d829d020e342c65080892222014c2ec8cb51381342e68c8ca18082010c6a38ca10b56342a68cc1070de60a74190921b0112444431986cf0bb2014c36e864d0de60e5c38386fb0e1632d449589c507ba102c8cf8712996b351c65a85c71a31488631986090d56487e23f86f0a43b030c17247a38f4633c290dc6f102fe1bca3d1c7a3241948662288962a41b1bd438487072419484e2ab86f4a41b15446a1c5871a852fde034824522021d723d1c7a30dde1824150920d17ee484a90bc6d10a1d1d863b0812d10a61e0a909c6330d621b4431f850d0a1e0db40bb804303760b8c12c802f0042111c26d808897ef1e8c3538d2a8f47483438386330d121ab435586f1053a041c23f817f241e351c19882d3059e2fdc6508035050e484c2fa884510e61e8c122822f196a0e048888cfd242b0f84472521388d211b468c8d0b00a6010c04452118c7e18cc8888089009a0c7a3d2c86d0f49483e4db89b90111483636786330c061ab416785bea41703ec044520986720222903c88b1086471a902c17f0111480e19892018d020c6a8fac3af23ea15928ffd1c90ae6190c281850105720ad401851fd8842106c28651fb820a08ac04284e4a3f3064c1e0c3cb078147de1aa835322f146363838687231947d63ec87e7104947ce38386830e7147c62cb90bda17a206a38dc7090e3547be1568242a3db1c1438d51eb820608aa406c86f101941ce41988089f2b41cc2d58f94a3d305fc14e91e7820e02228f2c7e70fb1478e23f85429087217442151478c4a451c3ea51e191061f3c393c6ff0e4e1b141d551df8dfe1b941ee8726a3bb43a443a51db8d1a0c8418b51d98c56189c1fd873ca3af13ac2ae51d58e0606142b051d390f220aa8e8c87510032214400514d8b3a45328e7c6e30ce21c928e6c2750631472e07c80dea39318e436a8572a38f11442e551c5887600c28e1c5e30d19470606381c2a2f711f404450a9892242a2856c70b214e0f0c856835306aa45ea3cac8710f29)) (q (ReplayFast.packedGroup 6 0x209c3b5876301660004034449f8df610242608697093e4904479893907b21f1224fc3d70df6102426086970f8a46e41fd864d0b361b7c37e849f0bc2483224fc49f0cfe00fc01e923d058e220a3e2c64d0b361b7c37e88f312720aa419f83ab0f9e221441a87c50b660d7c2f083970de5130620486fb10ce13023f2c4eb0abd1306920864d0dbe1bf42608c010fca17ec4e188e712520f8472dc67905523956389913123c11f9637e80430fca369472a47e5a47a0c8492088f312720f643f24e55a0d216ac829480790ba201a260d2410c9a1b7c6008dcb11e624e426083d9247a178424e4dcb8e5636961f083dd11991306326859b0dfa010c479893907b2130424e82c70b564092600c34d056e453a433c4090c9a1b7c37e83d710ce17ec6d288e70d2e30044944da590ce17841eb84090c9a1b7c37d872b0d2e12748dc867f07f6127c6d28641058e1ac403a803d008601ec26284de9b4b19fc01f803d1107190c0df8017002a15ac0d3449f807e00f40e3449d8c9a166c36f86fd007a010c49c849f11e60aa419f83ab090e1f3c442883510ea16c438c849d098a2562433c409110616ac91e832107ae193401f86df0dfa219c7354c0185520cfc448c3ab0eb31d643e74883a47a0c841eb864d007e010c36f86fd1cb6219e389835b109f220486d840a8fcb24e44e188f305520cfc1d592370faa096c42e89730f7619ec17f472b8dfa464438944c1807a010c24f84870c861a744b984c10e551cb629586da8e5712244ac449f927223cc154833f075619d48a344098b92102444185fb137e010c69589b30df623bc9219255122223bc33a86390c76178401e804100860b8c17386a709822554922864f0dc2166c38182a9067e0eac3e787d5110a217441a884f0b62189424f8bea881317242044535867e0d7a204c409008634ac4d988830bc223bc2cd86fb2486495448886e1007a010434b89330e060aa419f83ab0f9e221441a85b30c9e255429a869985c616b632084c48a6b010c441803d0d4e131a204d255008634ac4d989110df623bc92188830bf626fc33a859b007e00f4020869712661c0c154833f07561f5442e884f08120b8c32084c512aa193c312848b1f0a267a204c6fb11de490c49987030552244419f83ab0faa217442787cf110a1f740218d2b13661b8444185fb137e19d403c806b003209dc29a82190bc2166c01e83210d321a9c20483971caa16b43964697807a010489c45358a6a172601e804106620acc17145358a6a16be92a89108a6b010c69589b311de14d437086fb248601042d785c91ef2101c78345c9807a01041719257056e1f3c4998885067e1f141af45af808634ac4d986e10df623bc921853500f201ac44185fb003209dc4df803d06421a9c2d7924724ba1a5a2d7c6e111de19d42cd804111223ea42d788671f0516be03a801500d6010445f80dd0442372a29ac535008634ac4d9872b0b5e16b401e80410b921a5c91d47b98c6e1ac234bc5c90df623bc92188830bf626fc33a807900d6006413b80431a5626cc2cd803d0d321a5c7d4833d069a24cc38182a907561f5442e884f0e5b189424384c10c862554163849f1b151a5e92a8911137e166c34b873913a623bc3dc89bf0dc61bfc47786750e5a190c24391f912660aa419f914707551a5e92a891111de166c3f245c9a4aa244437d88ef2486220c2fd89bf0cea010c69589b30b3600f402086970d4e0b8c60088ef0b921ee2600c73913a61b8c39647e590ce1ee645f80cd12d914d601e80410a6a48ec0218d2b13661cac2d786fb11de490c44185fb137e19d403c806b003209dc2cd83210d3222447d487b91ea623bc33a92551222224436d84e900ea00fc00a806b10ce48d406e89d31b4a3004371924906b21f9436687e710d53ea692a89110dea496c1c64891867a0d3449988418e060aa41d58301225e1f523dcd255122223bc4df85e10b361bbc11088bf10ce1ce44e986ff10821b641bf834d242224cc4c482a90f71210639c89d300f201ac00c827711de26fc8ca898924961ee6371867506021ee44378841238e25b2433c37b21da13a436d4535808634ac4d9872b24aa244412085af0b5a1bec4779243110617ec4df86750b3601d401f803d002a01ac02086970d4e495c17182e90faa1f4c3ec82a5056e217443787e712661eec4278867111e1c0c18083030c4a0c8c803853501c237441ad8da48b930a9433a83fb1f52274c361872c8a6b49544888933067e23bc92185fb137e224401e8033072e1bbc91f85351ac63d2c24f816508d6493229ac933067e1c0c4778075002a01ac1bd86db09d243b436680dd07fe1b9c2e491b9131214d46eb5007a31e274c39c83fb044222fa395c6fb11de490c03c806b110617ec00c8277137e010c69589b324a61cac4779255200e1b8448850078bc2496472ad255122200fc02186f524be39541ad9006a4bf24442cd803d0086496c19e834d12661c0c15483ab0f9e221441a85b124bb193c2638954a4b701dc00b806b0db60e44274852d21da055292cc03f00861bbc28a50ed87de3ea415489329f530fbc1fd893313a61c0c19f86e321d91cae0218d2b1366495448886e1008623bc03c806b110617ec00c82770df6490c353872b1fa60bd47d4472b8df6490c44185e1008634ac4d9859b007a010435382e3054a) (q (ReplayFast.packedGroup 6 0x172e2ce85ca849300e4124424580720912123c039048d090e01c8242886b00ec21a4431807610c2217c03b085d10ce01d8432816f00d405b40b3806a02ca05ac035016902e601a80b8828b011c0a24143808e050a0a4c0470291051e02381468283011c0a0412f806e04ba067c045019d034602280d081a70114069425f8092097a130c04904c10976024825c84cb01241324131806e04c221bc03b086d092e01c824a84c70124131412d806e04b2229c04b08a51ca637f87288ff721e43fd483390f220da3b1c8850ec51fd6442883c8027214c00947ed90a61fb23d3c8530f4d1db6429876c8ef3214c3bc47eb90a61fd23a6c86d0e991f9e43687ea8f5f21b43d7478d90da1e323c0c86d0f011f2e3f387ca8fff20cc3ff479f90661e7a41cc85d2375209e42e885a8f8f21bc3e347f190de20e23edc7db0fe120663ed88188fef1f6c3fb47e9904e21223e1c8270f851ec641387b08f53209c3d4474b90e61d2a3d9c8730fd11e5e43987968e9321c43a447ab90e21eaa366c86b0d991d9643486cc8ec7218c366462590a21892158c7b3056101a63b280688ebb1d8c034475b8eba01a23a7c75b00d1004e3a780128ea31d44009474d8e9a004a3a5c74b00251f663ec87e7111e457a8bbc6690b3a45da8e4c3e9030a0eb436586ff075e188c362861d22be20764438879103a15928d0c6ff23410eae38183aa87671c0c1d943ad8e060eb21d8c70307611c6637e87188e2f1bf438b45618e0215822b2c7010ac91576380855c8abf1c042af45638e02158a2d9c59b0b6516d62cd85b48b6f166c2db5007809a401a8dcc707248146de02691caa357168491b51918cca46aa37dc7050df50f0638583c0a3130acc901514f8e0e46e2893c053224d451e33b916c82371c2408d50fd81fa43f213bc05104ed1176029845c88c3014c230445b80a6116a22cc05308b1117e029845e8e771c1c39d47398e0e1ce239bc7070e6d1cf6383873c8ae31c242b8456f8e1215ba1e2c70b078915d638485748adb1c242b645738e1215ca89cc709236d1c7e382871e8477169411d44258b461092070c04d01c1039602680e48bbf16842ef4155809e0552071c04d01c5037602680dc81bf013406f45bf8b3e16fa2e0c59f0b8117762d085dc8bb716842ed45d98b4217622ebc5a10bad09660208258888f010c22343bd8e160ef21dfc70b077d0f0e38583c28b87167c2e1471d8e0a1c72811c04d20453ea637e8fa89e2b1bf478a50a98e1242a244ac041112934ae3298d2a8b9319642e451318e12472288dc051231143b6021911a909b213431247498e92004a86cc0a90c8504ae034812b0efe1d7285fc45d0b46108436d50698db6049c81b50538c760b0c16086db09fb13f427f8030a06f18ec31c80af22dd351e6a3838ca04b3d0c80284071fa13e9681b85c71f49173633885cca04703ec803c0a901bd3eae026805106311eee2d082750f753ea63808703164d3e2630186f09e2b1c0437f8bbc9cd7169431d825905c5396e2cd859d1781395624484d29c7b408c2038f709c6b1b8c3728ba09b97381c17a8faa91ef0e9447b45bda1b216f26b8c5510de933ee15b83cb19e706ac1724c918aa2150a600c17302e21bd2492c4f50db523de1d18088913b182c1d186f2912b01c401082589107155437847598dfa1d6243bd1d310ed20d637e8e548fa314b437a47cf8dba1934389c6fd0e2512762d087ba8067172401944099f02394c1ad9004806710240218d2b0df600cc441849d0b4201dc03a92551212232447b88350c9a1b741ec891524820fec11587ce893b102436f8883006616840218d2b00ee01d437d849d11ca239c3268dcb11e649041fd889504560884643449d8812220c01985a1008634ac02086fb0fa2490444e89c312720f646488cf3136e16ac24e489d87c233ea3e8c0330c76010401e888308120b8c19086df0dfa010c695803f07ae30fc64f835b08161f7c43c88770fa21c4c3e2864d1249220e01983cb110522462288d12910718ec035c03d00820b9a019c409008634ac37d803300d61a5c92a88359b4a1bf448488c911ee193436e8e5a80d7010c69592551212245432686dd24820f5c1fd806b11061f3a035c67f00d6006c03d85fb0bb2175c91c84588f9f005403a806b01ba227446486fd003201e413b82210e26378443b88790fbe3c5417a840e8e2b1bf438a47c5855242fa3ddc5fb246d00ce20486fd008634ac01988350d2e1f1447289251b4a1eea3e2c2190812193436f86fd007a01046d28dcb0e2621d443b888510f21f3c3ef840f06420b8c3e282a5217e24a241ac6fb0066220c0218d2b136e1bec0198835110701dc03a91b9248207dc1154867858e190a41ac4090d2e193436f86fd11e624e4154833f07b22242019c4090dfa010c69586fb0066239441a89b707c21eec423c69712491eee33c80431a560aa419f83ab0faa1f6442e87e70f76223c8c789ad0bf648dc3e2883b84b60c8417f48358dfa00fc0209241093e0f5c1fd892511660aa419f83ab0f9e22143ee82211c6a10341ad8f068f8b17ec260c67d0d59127e1f89240806710242608697093e3694326859b0dbe1bf401f803d0066010402186891b963c1c7c48e3d1ae21c4c0b080ef10fa21dc42e887910761f7c2d985e108da48f4190840b073217cc423884910da) (ReplayFast.packedGroup 6 0x4340598e830ed61e04098835b1e524d6e1bf86daa6b3018403385f7001e09149a8c7a5269b1dac05945f7828e3d2c03280610a1638c42e8c0b325f604b20a3cf49028e03ec6ea85f71e92051c0808d6301f6375404681071e364d64741846b1e8a010c2338f470836014c2378f5100ca01842318c7518ee126c25784b508b2116c28b85c50ba2174c3218f0d26be02d4116800f0ed61e340a182b903ae13cc01886db02463b620a3d3591d0611ac7a284671e8e106c0298f4908de3d449a2806500ce118c63a8c7722f60a5414d829f1e1a3c0478d822f269a126c25b84af096a358c9a88dd508b2116c28b85c50ba2098432187b1014e1e4406f81c9028d4d46030806705ea02349ad825ca69b106c9a845f788de3d442358f4508ce3d1c20d8463088e16ec78085a71e92019c22d85f70b8a174c0838f0d1e3608bc17a934ca6c708bc1225361821e04b29a6c25f269a09129afc06100ce0bd4046935d84be4d6e05a87690f594d662338f4708c611ac7a2841b1e9e14ec22c534588c6155c7a58f4900fa11bc9a253579c620d6c123535590d61e2c9a9c77f02594d4622385f788b617dc270424780ca019c123934b02614d3e130934d8f561e829a5c7a90f094d263b48774a68f38c40328061093612dc6b1808d025a4bec05a5345a6823d429a1c34b00614d0627286a31ea54cfe088818d02861e343cc533d8a5e3d3a99dc08f016606343ca8766a673027407a80de8e4f42bc8748726a66f1b5c1c853358d821b24999d15f266343141d5532f852e0962996c10321fd4cae0e8815b01a204443bb878d028545ee021917aa65348a42d853278d8a0eaa992c1110281034604a80d0a6471e340a04e39806e00ec01c8e38a6430acc18c531f845e098298ecd0f195e171c696531b8f521d7298cc75d0fd217d298bc6e3231e45d44345315824e00c2180c2a9060144ee238913aa62708bc121441184421042988c6df15c143ee1f282a921e643ec1d7530f84424c368d290bba176165a985c4490a4d4b7638592dca5ef0d3497b530981ee038a983c12f260b1dfc3c553038cf2457a980c1d71ba94bfe3e38360a5fb0e5c20652e1850e44aa96fc34d07e24b7c97043bf869a0fc41df52fb8eda1e0a97cc07d06754bde1f682bd07894bd689588170a99414e82983bca5e709d41ca52f18ca21c5a977c11d02a94bb6361861b0ab94bae1a692e8a5ab0e8496a52e9856e0f2c1de52e7911a21fc972d1a50e52183c35b8718a5c706141ed90a2a5c30fc439c52df8c6e0f1296ec34d0db54b6e2a3927ca5b30fac96bc67923494b561a2837490df1a1c43752d3869e09da43cc3e5055221e2968c3a10de94aee95d83b0a59f0d141d08372a59b0acc17252cb85660c6a964c2b30c854b1e07780b886f3095c1bc52c5827a0dd2961c29706754b06246867b09ad475624591d4a57f1b7c910461f8c3e157295ec2570b7d4aee3118560a57304f428852b781920c6a95ac6df0e294ace066867b06011d8e3b18874a563033433d8e54a55f190417252ad891a033433d84d2a55743dc1d652a9827a143a953c6230ac94a96279850ea1033b3c28e9080a54710ec28652a1827a071a94fc07d09cd4a761f191a0a1a70f2c86942db85b6190a949c67723424a4c72a529b8efe1d6a94cc257252f197c2e150ad833e42b294ac49124fd4a4e0ea8596a52321dc2ca528f8cca031c263528d90462234394528b8c9a1b7438c5289814e0392161c2c10586465a943c6e9027a145289cc49122714a162fc918aa50744e4316871aa5031a0c39b527f8cca031c26150b7a16e157430a861b0e32454c392527d8bc21bc293dc5e10892175a93cc8230abd49de27a850ca4eb454c389527381f60c6a938c41b08b149be2be922123c3478443f526d8afa42428e2c13d06924714289526b8e2649a68ee83aca4cf1a0c23a84830bad4996279850ca4c7072c75e40d7857e035c18d5261a2fa157292fc42f0fb601a27b5cf6b1ebe147474845bd8c0a16f2220c65d0882438a92ec865110d037605280dca4b7155437a52598542183292bc523101a207a929c2bd0779493e1f487d92391493619f83aca4970294072524984ae0dca923cebd0a3a4182921c7b3085d490627a923f888a143291ec7890e9d45c632e9170a477029406f5239892215b291bc5770916214a91ac6870e6d48ae2bb91d2a44315f4908c6510e31462e32e918aa41b19848f65203a2661c528ffc65b23d9475e328857b23ae44cc38c51f981f6038a8fac807104147be0e68596a3c31d542c951d789d615ec8e9c48b0ab9472e6f081d31b75471e1108594a3770a7c306519f891a15728c5c44521c51c46328857d0e21458e15483b2a28b20144068522a28703e4071513b88361172896c6ff2421443e01a924ca1df1c248ff50eb8e0647d286bc67b22854326380913aa1731bf48774e6b8dfa4322309c59f1cd518463098610a1471bf485c45bd8b3e16f2850c6e7238d32d63249162924b014c851488580a643aa43cc70321ad21ce33990a08b9b16742e648718e12249224fc707093d21be383918a90db1c2c92747c58e061f12435c047233d21a62ce922a90c70144910485d853a32d23f2c6ff0fc9216e01c91ee90a71c048eb4851809e44b2424c665228920f623f84de906f06ac88743af8e060eba2d8c59b0b61)))) (q (q (ReplayFast.packedGroup 6 0x222c9e1c80709994f062bc919f277f208c43f8716a77b061492653bba466102a9dcc707276f0d1436d53b58cd6192c34553b3888a34aa9d8c5e12315435633290d4a75f124424a8446a75b10ec21253ab9066215a9d4c17d274f04141154cb58cd632d43924367869604cc1ba424f85d20b941278366a74b13d495453a3818e07129d0c5e30b614e7e1d09122a73b459c392539b833e42a284ec5c721394e662be8592a72f1114289539589f6437a95ec65f25794e4e8b3868aa7234e0c0b981550a5a4e3e1c486daa71b0fec0aa538b8c1600cc044538989ca17ec22f538785fa09729c2c6ef070a17629c1c121023e1b6a9c0c685062d4dfe0b9853302a94df6086812e898f177c30644bf898e18b425f537b86a60b041e1535988ca105c0969359085d097e2e3825ea6f3197c2df537783924ce29bac00101694d060778035008e04343b052358c5e190426151e38fee1e4a833c6830e7938f69408e3d23c63dc4110923526823fe4192840520ce21bc1fd89df13ca2774228909308e642129a0d235010e0204344886f06751eae08384e4848b012401c822f17ee097c3d587a10e9e17b41225235a3c63dc411282210d1248d484984e509ba3d1c7fc832526814dce3ed8770a6e3041c273536f8202139297cc08325f14db6083936b88fe13929b4c0fb09c91dd63ba876901654d9e19d829d053e1be29b2c4f5032a15ba8f1d1e321254d7e23b845ea6bb189c31a84c2a593199496453598fb61e1a9abc16526c1478e39d868907f647ea71ec6890e7638f484991fb020a07bc272847323c54d4687487dd08194d2e170934783720b8a5fbc0390bd2178c5fb4e3da12638f47b85345810e4cf603f84e49c7b4cf4110868909ba0ca4192873b26821394239847f0a860e0c71e534182024d149a0808d1b454d1607d8e1ea683040424d80cf0eea1da405c8da2a67b48d434490931e8e3fe288cc4690ebd3d1e08384e51e8b021c19d4f298c923c0636f871298eb0d141c647bf82a61efc8ca47c18d0a09d42ec476f904e1f8a2fbc05102da09a404445d1850a00e4023815d225514ae0b2810d0a3a0512123c05d00be1f341ce40658a0a1b6a007c00f1e3601940838f4880cb003c78d846300ca3d142368f511e921a9c27241478cca1312032cf490086003c78d81471e964d142318065053e1a9c044804f009a3a0c6ea850b1c6204349a384e680cb44642e8849b001e3c6c2318043268a014c04482971e020a44786822f053a3ca42958d631ea2051c7a5806500c2019c2858e3106b6091c09885e50efa1e0c3d5876d04be02d4175808b011a03846ea45d1801e3c6c2318043268a014c04482971e020a44786822f053a3ca420d81471e96111c28585a726ad003e7a4800f1ac614ac0808463268114ae2318f5108da3d247a28101086b12dc26f401182461b6a007c00f002110a6086812c802344647a8846d1e8a118c008927086cf0ae40184011828e4cf47a5400f801e3c0414d81471e9631d463b80111e8e11947a285050b761b6c11b836704b100460a38f4b08c631d463b8011086a10a436d4435884214ac22c4429801e3c041b3c3671e69016e3c087c08023003c780829b028e3d2c63a8c7700223d1428285bb0db6016611b82588023003c780829b268a010488180591c623d2407d8dd500b609642d3808d00ca0184059876b0f021f9c0968011086a12947a6405b811a003c78081471e960184033846318ea31dc017822d046608dc78686db05ea14ac7a6845d094a17149ae4059801e3c0402081471e964d14030806708c6142c7a28f4d08da11942528f511e8e3d2414d910301f6375404680b50ed61ebc9b485c50ba63c3417a8262801f17dc7a284651e8e4d649a8800f1c62174414a8f0d045e051c7a5806100b6016403384631e9a129405c876b0f4a1ebc12284291e6a06c476c808f0e9a0444741853304c2171422f45f7801e38c40a3850b1e95174601f81471e964d148818f4708ca142c7a2424380ca018403382430f521e143b7812f001202ca007d35926a24d149a5800f26be3d1c2328f4522f6013c0268e831baa043404685f6801f0194030800b001e17429afd35126b24d14029934b22f63d142318089002e006c0a38f4b00ca018403393650f0604b40988009021a043c1ad80b31d063b64794876b0a661e940aa845d070a09140fc85c51e1a10b49af8dd4a6cb0184033876d0f4e02e42168244a6970194033829505423c34794822f06b604c49a58242a6b34d440a38f4b00ca018403384631ea244642368f450836142c71893590ed602cc05c80090016126c09684470f06169c3d38244a6b3051c7a5846d1e8a142c7188043268a019403384630f021ebc09681310012003c1ad93591e52179488882611e194d469a88f51223211b47a48f4501f6375404681471e96118c28585f71c620434741853324e14d467a480fb1baa0234030935100fe4d947a28f4901f637549b3800f08ca3d1c0a38f4b00ce118c122842d26d217142e9935f1e194d9e04684651e8e051c7a5806100ce118c059876b0ede1d9c3d287c326ce09141178f0d0ba64da62a8845ea6cf11947a3806100b6016403384630b4e10a43a4822d045e3c342e982770c1a0bac344832aa6cb4d940468dd501f63d229b2c1471e9601940308c7518ee142c28285f71c62) (ReplayFast.packedGroup 6 0x3d466255258cc21c8237dc62b0df5449e2389126815b004405681a6a3ef0c949dd50cd87e243321a4c34b0691065e8bc91f7032e0f0a9ddc3d9277651da966c33125991d061ea8740aa4747944408714844f08a411380888e3b43a41d543d187a21c72a90c60f0c2e4cca29dc68320ce14ec2ef5205853a481240bc15f082e147421988170a99547e3d98844aa3b11cc22f551b886e4dce9b980b8aa33142436d55178a3a04440a251f9840e47e2a8ac04702be1d7aa2dc2810b564d8a86cc0f901c2516c86c406780ce017c05c93730861544e07d923b840248eaa88c5bb04b1543e32c86aeaa1b00ec3f3875f000e10baa85c35b02614e262979388aa13126c26f5507839a5152a82c6270c6e0b82a81c043020212dc04495018046111aa7fc0fb01c143c614f90f0a9fb02b4055864286930d2401854fb81f6137aa7cc6570c8553de328848b0af612a2a7ac743229d53ce34383fd0e71066e86991130336065c8b754f1891212a28b4d1690d1d53be192868ca9db11cc22d431d8caa47b218ac31d0c6e0c52a75c59d0cd2212aa74c5f90f81539e44791a4a9cb15c42b984fb0b1d53860b794e102aa140c2b65253869a494a9d0c6472741538e07b923aa9c305bca3394730ae5537e27d857f0ad9537606082b9015d536e2b981eb0ad9536641490af228d535e2c1873aa9ab1e543be543f821a50faa69c15908515346a3386daa99f1da4a5a54cd810601fc11541258eee5152008c1250021532e04694caa1a3197486854cb81d202d2a64c351024d531e117825ca98b16447e654c3882e119421754c188ea0222a5fc207267152e634484dc85d3136c22342df85be18bc174452b882e52e4295547b82fa51ea9a9c54d26a6204aa5ec47308b152ee07b80dea9731e2c3d98432a96f4fe412c54b5811e02d2a59c2a1011152c627a8572a95f03dc11554ad8ab21622a55c17d045550fe0ac943ea95307ac11554a78c06194c35654a5a7060552a51c17f222150fe096877d0f1250faa50c7432371527e08a820502a952761bd86daa9370a6c88154958ed21ecca4a549989ea15ba462c8c7118a0222a4bc50726b55256252842f001a02d288cc04b2231524e00a801d011152160fe9484a923129405a548f88fe041426f548d883a111aa45c865107e173aa44c47f0a5e1162a43c04b082e497a1b2c36504b14d860b09360814302840518642a90b14c4a3e54838b76111aa40c2fd019d51fe0eb82f5019d1d8601b8760a8371964a0d547d82e64bbaa3dc03d01fa0222a3cc47f09cd51de1ec87c4861b0f448554305860a0c343215475821e4d62a39c1fd25dd51c628e8142a8df05cc2988154a8db012423485c70eba51ae3d88260a8d300e40af804708de4b82a33c53702420552a32c45f08c2020401480e0a8c70a8414c85bea8c313cc2a88510a8bf139426f945d8cae1312a2dc0a7060a0382a2cc47124e143c608390f0a8af0c2413b802701c1515604a80cea8a7100c66f54519eba218c1c74cb99972101c666544f814a45ba995c0eb2655510e31d9442a89b0e84a15544b809e51260289336a88f0134036831f067530be6178ccca88b03ac60a544385ce50dc172544182b250fe0868140a4a3053c81b4c8b9916494464e543d8f0604b2a1dc0ef2873023c05954378b3e1694997543583ea0c7a617cc2f06b6323a645c2870502322aa19c0ef17d550c61b7942a998b02740704cb1a862331413e8cb0a8630a2c1408ca2a82f11d4a0b542f81d244aaa16c789028150ae2cf85a5280550a60ad8142a84f1fb43c754258096011c62754238daa16842d1845b0a81508636b85a10b4a09dc1fc838e9a3734742c88d1aa83f167c2d2829b04b15076275855ea8370ce435850eda41a43b2309c07500fe04040838612a833167c2d0925923763322a0bc5a10b4614bc22e541582021ac2a09c479088d4ff601f93fc99b3327461e835b19b1504603487db086d503e23c8101096e139aa06c88721860eb2a05c59f0b4201cc038860ca81307b41c74cd799b2101c6624cc19902335c2038cc0a80f05fc044829d05320b8aa02c10109bd487e240921ea8070a6412c54018dc216ac1af4cdb98de31a41ad8c249993321c66d840719914ffe19886aca7fb045c04f916ea70b167c2d0925b810a020c30650bf89021a9c3d54c21833a066401845d5808e36ec02580491c1a37a461085d30baa1bc49c286f2984301246f4804b1c1a013c6108c1f07160e1429c804b1c1a308492d90bea7f744949fcc65f21c5205e3f688168a7314e436d53f79bde101c6fb53f58dbe1b7453153f384b2449414d85d8877b0d4c16083bca7e3199417353ef81fa130a3f4c04f009a085a2f9c5f30fd21e129f6c4910ae14fae2758564a7d30fc439e53e78ef21e6a9f2c4f30db51ad637284eb0d694f8e2b28823111a451a9ecd2750e4942de27593d88d6b15e485b46b38d6a189c35950a18b3a42829f0c1dd1ba54f7e2288f5ea7bb05bc0aa53db8db215a485383c4a7b315e438c9133233d47be246866d0c9215e438c887d10ea21fc40391a70eaa134c8f78560848b0a1c12253d78afe1cf29eacf1f1e92100479653d390fa209c34553d189f614f29e7c48909994f3621385b0a6870ad415c93428e831d0438e53cba2be18741d5476590721d929e4c47d088d4f1e2289147278b)) (q (ReplayFast.packedGroup 6 0x4eaad1c6512b45595e31a84c4acab1c0c33c82a91071594e21385470a19594623d8512abdf57bcb24413b827602221e8c66307a147261e78a66a1d7472486290eaac9f457c8c7867717155936159868106620c5ab25c6810631592633b915eac8f19e433b8a90ac8b19f42ed564388921332b20c0bf0926130ab1fd5212a5958e61549638ac7b109ca78563b8cb21ab2b1cc3ab23ba1c62b1bc2b52a2158ce3139632ac6b192438c5633a6ba131423c84e4ac630a7488f562f809e013410652ffa5fe21eaaa5c48924f71a2c93d84cc8c3f21ec43a8d43234e187a407d54b101d58b624084dea2db0aa4b124575832a15d2271c4e322d958ae335916cac530cfc1b1533387ce19e41549332ac4f032418f56258cf6122442555a1891a5682b11c5890e75588631b82e4ac3f1964171561d84de0e32a9dd5392a7615b29e5d0af21d24f2ab0dc26f236d586632c82e48b9f19c42e7561787ce4c0ab0ac33f05520ec23b1c33f0ec63c02b09c647107158460e081c7013e069aa2bc29128ad583e1f2948aac1b0d34b05c19f21a5582627d81530b0214fab03c57f2ad5581611b86daab070d3cac15603832a046aa6fc3dd21811cdea6f86350e6d58063208495092e01ac018411b8b02046aaffd0c32b6642ca2bac4fb0afe15d2afec5832ad54f5e34393d6aa8705b4aa155fb87c24c0aafcc65129151b3637f86cca51b112485247e5a51a1f92afbc19f25ed57d633586492a5957ce3848681221957c619e83aaabdf138c8cf55ed817e06fa99ac7d32bd91b3699a86cd1a864794af6c88927954cd63109334aa47548c3e251b18d0246c2a98c6812a61518e2ce848d28c557ae06284c2abd3160caed55e78afe1cea7a2c0811e89579638386872219578e2c2873a8e6f15fc39b55e187f61ce2aefc3fb23714ef61ed93bcabbb0f3caee55798b0655e27a6ce031d7207447a655dd86620acc8d455db87f61cf2aecc3fb2baf161439e55d5841a1ccc107558f821a0564ac755d3843206fa1e6c3cd24a50e7e15b90cc826f0d1409b839f06e9574634185d6aab30c94aac55c38d0e570aae7c827105d57361ec885710aa218486187b521b60c02ae5c3252b95570e2c295c2ab9719bc34755c9808601042e155c7843206f21fac3f522b1571634395c387fa1cf2ae0c3fb02a6161410a55bf87b60f644f555bd85664b2c8db933904660b8aaddc12906c145ce0a884ff024d068e3e5888083430d341f791730346488c0d0916ea4934af43529248ab7343a4ad955b787ee476a8bbc6e722ed56d65508275176d56ce31086c9075556c62f095acab5f04fc12d8394ab5b0e8437b55ab9e423efaad4c03d007e06faad3c5e1084e438aad2d56b1539568e244883884c31ebc13055a18cf620e2acfc5e10f81567602880530bbd566e32082e2ab3317044724301864a19bc1d78301039a103aacbc3df25653c867908fd8ab2b08cc1c85593846609da974c3f125d1564620084071e99563e9838140ab1b2cac95e8abcaaef1674abb47518f621d42aa0c34f2a81562e1fb92f29e43100c79043af87b20aa41d7558990864282ac3c0d90211561627d86daa8c719cc4255249879e4a6495e825706f24924a31847d05be030c88f558386a200c2ac0c5630c460ebaabfc66d0d15198633083d2aafb0e0418d557ba7561a2aabcc19527d955de3738d42aaeb1f54874912f0fba0bfc205825b072e0e32ab9c6830bb155c6381881f104a350c8f28621076555be316864105cd55b6020803d05bd55ae34383f90e792d8e325864716c55596ab28a0f07b227a2ab4c02d034d559e00881a6aacb0f6c1ef8a78a217195c8855563835e0b9a20ec41d09315586529832513d137f60e88dfcaabf031c0e3555d8cda1a3a25dc4b30976190aaadc6270c6a12f2aacc66f0d19494e1f69252aaaf014c22b8030aaab0a4c13b55538c6a15d23fac7f510a9554613a9380aa9f013c0268214a36746cc3208570aa9b053c01851b7862e46dc18f53e9a7d218dc8cc554b9086173a8dac3e3236955261f191a4a4c345b42759261110d551e4258854a3571964358483b8cfa1abc41d91aaaa8b05c40aa5543822a0552aa0c2bb04de08eaa9fc64d0dba16caa77c66f29dd54f6a9c8c210ade15c4281953b892e00c2a9cc501092a15b2a9bc491018e051aa9ac34721a554ce36c856ca3b71a143e082750bc2476a38ec8750c3a1c72a98c2b30cb2190a875c185234a1ca430e861b0d8643aaa97d0a50f824fc623b8458a3870c948e146758cea178ca77532f8cca4fc499782e4aa5b49d48af548b9e0247743e24bf78b3a522a2f5c5eb17ed4e2e304938aaa57168436d50538e16414a896c59d225902b631e80aca6a705949a9548788ca521aa36c28128d9511e0389446a193122c864481788ce205aa77c64929dd14ae233852aa92b03bca4a547f812a51fa9a0c15b26814f1e33b93c6a66b186499a45f7807e17da3a0c6550e81545e0af9516aa17058ca85550388f2540aa38c15f28e1515e07c9456aa530584096425f8502097a865c65d2195544614d951087a70f4c39054dd892653721b2c29906c9527e0b6949ea90711f4a41531384f64c4a309c6290c25549e32d90caa88718a4a214c75874231d2850c6732141173637185cc90d7056443548698dc621a2431c29110c5175602285d4998b) (q (ReplayFast.packedGroup 6 0x4f62b66c6e527b15b2e2468560ad930a541c95585813e00c28b1c7092b091f6636586c307ce1f648b156c78d961b0c35e963f87ba1c76a90963f0e3a1c4ab62c8750e255b0e020803f06ed1dbe3b7840ead834774b3540578f021d3402b812ead7f37dc75681d11e654d3e117934f262521e63818878a37f19fc8df55678c9a15f4ab356bd89d606142b251558cca455243cc185091a594c3ea88212d7621e2879c3e5044243cab5dc6cb0ac943ce0c2848d21e61e748be90c30aca1b2c8b156b990ea1f3a966c659259945b6381916cad6f08842cc56b5820e137ab04cfe50b563de2a71c1e729c544fe22495d0910b582489f847511095ace33b867914d95aa63e08a98ad4f42bcb50c3dd264d5a7e33c83e1234956be8a991a4a64f4694394861d264d149ead78526aca70aa4ad05571aae21592aa9c88b25b14c1e0868159260d203e4078526a94f19ac8d252878bc6428291cd2f923d52cde2f1966e966b191c3e78b2b90fa209cae54b23ab122082587c5e32afd2c0eaf485832aa515d6246857494eb19b43378a92941719fc2de492b88ea1172494c3252cd1046e494892b0236439459a86df2471046e5958b030236282c11090e5166a19442be9221161e29d40d481b11e7929d653a8b3716452c3e53a8b0f16452cae94396a7294e1114595811b14160884ad8c7cf2a4b21fc3aa8598a94f1114595892b14ea2c8c854892908763084213811b1416088427a85470a1e06a40d781b12a4a2cd432687cf10fa48b479c85b7096a08f415a82e6a50f29d4a9b8b22a3df10eca9b51e98cd64e4c8de4b3790fe1d5443e87fd09ea15cc24385931667594c2544b0f90fe1d5427a850f0a8e164a53acb0f166e29d458185770236282c11083e31666165a8c2c74506392cce415882922fa42bc91586c30e512c3e53a8b030aee046c5058b0f0e7e1d0c59a8b3304424a1c8c24b0f961e046c505822114ea2c0c2bb8597105e201c958969e9f131b7c8f745bd8ca6180ca538f890b7a1aac8f486f2aacf1b7438c928790ee165a90ec65924392c662a88588957b53f4ab34a75ad52439458c8a750236282c59a928710fa21fc91687552d42471cad88abd0dbe046c5058743166647bc58755b18a8e04f428a8427088a2cac36e95b10b612c6659b8a750236282c1108559161e163494e848d0cee3db4443888d24c21d4c3aa8b19250e471c2798b350a8e54947b7c1b70a1d29d608d85592136163408d8a0b04423dbc4378a74ad634beca694a75961e046c5058a75019a4c2470e56af823a5ab605281a6ad4b04e428a56a18c92193459993b316554a1e9458b2b2316111494387190c922ccc06386a3097d4a1e36f928715795a7e4378a74a9671204a59558d9c3e074476945758cee498208dd0e5166a5a7cb508b030ca2046c43a928b230a1c645958b330dbe180cac6411b8aea2cdc08d8b19215e451c58756a1966a15d459b811b16325a6c59186b50dbe1b7455e90d516555a7e2be857916062c8cb4dc19521514a66324859310ee1c622bacb350aea2ccc3a195de8aeb15d4324969b2d420ff453a9299161d4616494892b1e524a2c8c252998c92572c42b87fb0ea64a622bac57d0af215d458152998c925a7c94c963d16055a86324873b0e7a1a1c5878a752b965a9442b8b030ff61d4c2be96a129e15a6e08d8b190b062c3c59195d989d64f0291cc6dd230b2af49a18b2a8aeb55e4591411bad4e2c3c8c28b030aea2cdc08d95d910ea469c85790dd164613ec2c09238abb3154494595d9165645fc9208b228237046c2bc969aabb34a2c38c8b2b0c924ecc5995185a30a2cdc2bac5750cfe57628c2cb0f230a580c59156ab8af24a2ab54c5792d4f439459a5699864a103a865c7530e2d15d61fd8b0f1666432c58184dd0c9612242c28b0f0e7a18d4ae18a752d32572c42a96a70aea2c8ab53c8010e02416c68f84d305f6212a865d6a70c8e192459590cb16695a9e2c295c314ea1cecb52c73f166a572c42b87532d3e15e489c8b22ad4713cc2a8853ead43109c94c569fa5164a642228b2aad3b1af438c411b8af2046c5915299a5163ca4595929915795a66333969914ea19e4aec8b36ad3706545915699ab862cdc33b8b0ead2f0234067569588f6010c02680f9240951b6117946ca01f1014807569380261e6c0c541978cca0adc1e58849018e1114128819709895a46275919ea45354fc914928aa9ef11aca7b568f8252144ab46c8270fa95a060c081bea6870f3c09e92992d020de421e9342ad1704343b05689891620e2b43c6550e4143ae1f490eaa8c71c04a3151b18e1646c2b42d6072a5d442e384910aa8ff03b4a3f56838dca59222e7c6e30b9d068631d81a096c719245b14365846e0d92b40c65f079e04f494c825705ce0de421e80bd069159fe2458577095959f632b86acacf705843b05679a56241cc3eb4d438cc647b2310c81f104a350c8f28621076159de32d95c8aceb49bc5b25673904e55fab38c82b0b2559be334868aacdb41cc3de5661812a5982b35c2a9075559a6325955ca38306548e05269a4d21c52b33d2290e315996198950eacc7106c223543583ee50d29ffc6590d024ffab30c1d7267d597e363922aacbb192c347565b8cd61a2a886c7090b421a148865659888a54da2d6c5ad2351569e34595a7095504ee286850f087e) (ReplayFast.packedGroup 6 0x7bc0f49068ae3b167c2d0971b810201fc3065707984244c2b75c221149550260be80f70dae08ac0f99408aa5306c409a81bb206d45ce872917283f707ec81b545185c2475e0dd82e2a2e71d1c3794ce98dae0e341da80a52dd609a41ff4cb98dae16842d28277071a5bac1ff49cb8c761b5c31485a10b4a272a64ec6d706160c241c64c9b997231c22f2c9cd0bca2cec4e88c818c6218e436b8629033517962cf85a10dae179455786f3270a5c5c37a838d0722120c306941900fe2f360f7822a955f43943a349cba8a24cda2f2c5e507422bda2f2d0e517a20d5c2f29443285627444e6863b0b4a168c42480bd16da00c4674857b1776066489845e5a2e60e84a2683a521ca167c5e385a1179a2abc2f285e715ee0b4c4e889cd0c721b545e889cb036e06b442e8573177615e461c8c9b0b56340a61cc6d5139f11ec28749cb8b3e2f1c326833f0dc20e5c4e589d1139e27342d285a3193a06040d88c21177615e45f7871918723204077887502c243a43af83b10ed60abc0594c9d8b3e2f1c32686e10c721b540df857302522eec2bc9706955f2bdc169829d072e27444e686d5155e02242318c9d08fa120c2864c9d8b3e2f1c370833f072e43945e8864d1396273c31c86d50c522fcc64e82412a5232148eb8c3d2e0e0d840d887c90ae648b45dd85b10af6109c2628b6caa5318e436a81ad1a6a15cc2bc8bbaa3af0584077875f22561dac3c180b300130024a944aaf86420cbc9dd8aaea2e75c6c1d0944d0b3e2f1c57b86e113a2273431c86d50c761b5c31485a50b4643941718bd1018e06cc05e81bb0ae62db40188bbb22e6475c5d3571b874218ec314942b05c15c6637a84832375513e08e944eae2f167c2d082952e2b1bd4b89c4830c1909a6318863b04d20c622e7c5410892173a905c47f241545d632491828b9f473c8ba85ceae1b5c340d0971189e64b72b87c59121155c3601f804328c15c1e97f8718a9b3154437852b790e62024850528390ae200c33696691caa0c8495b4b0f8c12182c04445db919e033445045458bb601b40398545126e2c3c49d94f509ca1cfc8494b0f8a8a24dc2ed854729b22484587891d2e0e014c0278ed3210a4a0c28f8923245615dc40d57078bb601b4029805100e61d1437484e70bba046c83c8451123d2c3ea6c8545126e4834374918b124e2c3c48f54d98bb65bb22a2c5db00a6013cb83892329b213ec2a254d9ae0e248cb86893b0bb6151c4909139123a15f448f94d90b255c362ed806d00a601ccb8294f50236247c27296fd12425c2e2289078adfb13ecb7e5707923e15e42ed85470b261234029804f105645f48cf885309d2151449056ed89e65bf28dfc5790caa59c22edc5db123d196e8e7811a8cab45f43a9922b0d7a5bb22edc5db0a8e196c49b91bf0d7a1adc2a889212e0e164c4168829101a42bc291914708a21952b83c57d2e0e247232dc5db00a6014432d8551124247b4374873f2316177449d891d02365c2624493c6a37f176c2a3926f123a46fcb83c65d00da01cc2bc892309224ecc22284e5097946fe2a391e10e293d7e9d9892e8cab24ecb82811a8bb701b403985db09ca195449b87450caa24dc039806d0bb6483426f46558caa01b403985db09ca249c028849d2e0e046a32ac9270c9a1b7403680730bb613940378053009a013cb82811b0e86154449084511c1a3b0c85b89230b0622840e8822b1ebd176e49385db126e1954028849d02365c1c3a186dd0a8e49bc48e91bf0cae1784b84883f2142154449057098c9a1b7441987530b624a2c2138579097a124449157078dba151c49d91cf24de221c48e8753251615e42a889232d36163a32ac9270bb624dc32686fd0b36014c028804d125e19b432a893b2e0e046c2ee85df0bc21ba4342957f1c2e41f47d988cf10ae132417c90b2ae0f19348e785e32ce6222a32ac92f0bb624dc493864d2e0a046c2f1957f10ae1d4c3e745db924e01c403985db12765c1408d873f0e8224bc30685e32129176e49385db0caa2284037806d00a6014437487450bba24bc115811b0442178c7b34655961e160432a4b0f80a6014449091470dd21d1444585dd125e209c08d8647161d195639185510b0d176e391805300a201c40398551241a24842c3891d0e3612243138655098e176c9e3811aae0b1a0cace570383a23d8ab80c3250ede572ab7fc5fb0bad068e0d18362a9370104a4d56fd809e014c2a256fb92d2259c01844a7869e1b6a250c4a7094220e2b7cc4052061530602994c0994319043178ca08783067c1e056f789ba4222b7ac22121f5589e12d9626ade742948fe952ea19b0adc1e590ccade313acabb56ef8cf220d2b76c57b24215bae1c681fb07215ba6246969123ea135ab73c1cd1c095b968c791750b995b8e372915ea29b1b9c8a656e1a2621c242b98495092e5b7eac186daadbb1a0c13985deac27166cb0956db87b23f72b6cc4f9232e45e405f84c4ab731c0c389887d10ea56e4b2951878b3619348c387ce8eb31d641d850b98d8e1aec36086c9217116de2db87f110f61f3a998d4772d1a556241ac8352db21afc99856d9a2be1adc41a56d7a3e609dab6ac6490e25107e411888d104a4794b5043538bbe176420f93f085830d4c16083c4ada737e479a81d11d5d5b4675a81d11bfd5b3e21e8512a29b19cc8a653d98dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x414358419b879618ec05d8629289a0b9a0a5c36b05c902ee0cd81fb0176512c36b852306ee2f0c01e96671982052c57c8ae9018e15ec568414b84d202ec0cd81fb19361794a258523178600f42d285a319b2094c06180bd0062052c5874bc3817607ec5cec63b0c520b8a291cc9b082718ec31491d686e331045fe81d118b50ba614a827684a71b5431d86d70c5216942d182e3037602f40d9931483f709a42f282e907961b5c2f280bb05a655341c683d70662154c31c86d50b42094c1ff96c313a624544e188f31272351c0a986fd0dbe1f1419f856d131a1f4cb7889a6833717942d085a503f62e740cd42e999da1a94677419b83f6154c05d944b0bca18c431c863b0dae18a41c681ef05d20dc41ff806b03350dc62f2833103f50ba62a981ef289606e40d690b507fe172465c41fb8c5202ec31d82e1017631a2099c2850512323205dc1fb0dee507c05d83cf026d02ee2f281fb0dea1bdc3528609283e0104a2586d7079e0dd409980ba83f70ba4020944b0bca18c431483710d5e50dc16781fa86e30104a2586310c52182430586e928361ac40448c010aa50ba62f28371179a0ba21b8c6f70d461bd2174c5e504d20dc417486f30d52335a1b8cc8505d31a9c3518cc884d3178413482e90dee151c209852317860dc4ad84bcd808211fca2586d7020a05f4044828f179a0e321b8c5e10dee11fc2f286f30d521b5c2cf85a506e209648928391170e1b5c1c8838d04320104a2585a11936328c16c8cdb04425c8c52843718bc2179437986a90dae0dc41e78374994732942038cbb0b8e328a652cca50b8e333a66dc6d70722512c2d285a319d20474018437184320dc464d4bc38bc20ba429185e50de61aa431d862928a22f0a634c63b0c524d1a5e1c5e105d21bdc291847f0bca1bcc354863b0b3e18a42d182e30a4a12de25b84468a4b1b542894523882617942f082e90dee512c31886390b3e18a42d186af0aa605cc2928bc30a46010c22384c301fe0cdc0444bc380820a5c9044b9d85220cc413b4b878b42168c299845c8a4b178417485550ded148e64a85ab1a01104e2f082e90dee1554174859f0bca178437b86310c52148c357855302e60cdc209452384d20ba42f086f70a46512c5c385470a4a164a5c3c59f136e5c82292c5470b3e20b4415880d21861d4c2a88b9d0a4a1c54910857916ca5a6c5d845258b42167c5e186e7136e068459886d70d7a1afc292813f071e0f5c1fb966b154d148e2cf85e50bc20ba42d08bc30dee151c13496eb18d21af435b8551173a1664416880d0a4611445c34c718ca231ae2be871698d3178437b859f2dd6155c2a38c69241e08ac2d0859f1786151c6418599282e20ac63d87530b8e48846358b65051e031caa64c6989b659d2209c339241d094ea2586d706620cdc169911b19720e3205dd16f0c52168c12780bb04a50ba62f086290bca18c420983a1289a09a463486af0f9e21d48748cdb18e2010c1744cdb8c5218c431d89171f5623d4a3b915b127531c62f086290bca18c42098c70999b599cb834c718d5a1bb492c4c698bc218a42f2863108261ab4357859f136e26e4376925905d3167c2d1847905d223da617c6d50a1d104e190839704d2179436a8629109e104c021803f0066272e3768510909f1b5c2cf89b924460f5c2fac84f0f9d104e1d0944d0bca178414e8321072e1a242cf89cb0102118c198911b1916104c5778aa70bea4eec4228b3122020684b7590ff18d24d8c63544138bca09a42f0889d0dda1aa41cb864d0dba0c84389888121b6346c20949cb8bca0ce447b489d8c6218a4355921f020e23da134c5e10bca18c431489d513a609a435586ad113a1bcc90f810719f9154e36b85a10b4a0e3c431933684d317942f0826915f227544e983cf03f756b41d086d70b4216941ba837302f230bc14b82d10662272c19c8277022a02241c68553293e07ecaa14c2f8dae0dd464d940906ce22460da81a9206d09a62f0863b0c520d5c448826928560b842f286a919cd09a637b826906ae50dc61786d70b42169466d8ccd18e20884a298ceb14ae218c6a34cdb86ae32060da944284d3274c4ea85e50c6218ec36b86290d5e11fc64d817d28120414044822b04d206845588b3d07b2337c7ae8bcd979a0e42448c59f06ae17842d2913d0dee320412c80870b422f3c4e989d50b46599c2a8845d17522e442c388909903336c4e989d50bca320465c82d3018e06e46608b6f2cce5c962bb8bbc997318ec36b862905c65534198833707220ffc65c9723829e081481b4cdb86ae179436b859f071a449466d954d8c7618a41718331066e446a66dc3570b3e1b5c1c69125071e274c4ea85a50b4606ec0dc8cdb0442295c05e954ca27b179436a86ed190244f4b914c8193a62754640572386ae50ac1cb863b0c522cf4171832106624eec55857218af2599c5d857078af215f45af549b8536526c24184c6accf16942d19706abd7081ca375419acce16c29c2c6690cda2e3292cc6d50a19184e07a80888bcb2abc9c2859f0b42179492c84811a4d17969c28d450de217942cf9419074226e44db86130aaa23da309c6131a4d5066a268c9f074218e42cf86290b42168c2f185ab138a270c684847b088e23dc30995eaa70b1b5c8b993852e3a2abc37a971709060e341c88bcd28315c7e36a86d70d9e) (ReplayFast.packedGroup 6 0x4ee08a86ad01762ffc0b5813b0bcb1ba4617416b98fa168c2cf813b0a1631fc23e84470936168425b86a3224e1bac6828bdb0c1a31ec6378c6d04f2012c233816b0bc904ee63e813b0d52205623c9368827712dc5ce8c85027631f2309c04d008618e42cf86290b4611ec0bf84470c26130a09dc04d00861b542cf85a308f203ec2238815053250ac044817f02752056637828d0b42449c63d84690096167c2d18479088e126c25b8bdb102a142c6128ccf02c6179463648158b3e168c23c8447093612dc5ed86d50b4231fc287846f02d62ff462d90a9011e02dc3b588150a9a145c641913b18f6162428e820718851ab605d86ad190d34b6150911e9977111c31c8629020a4fba654c5a50b46013404e80310daa1b5c0f681e7024d317623e8c1f8c721b542cf86290b4632a2356c11519761ab460f8479020a167c2d184470daa143c0ba85a1224e010c0268c5d1a811ab665d810502fa08ac65d80430b42449c23c90ed0a16041427286ad02fa0724587804f009a2feca1f8bf88d5b05f408286310c721b5431486ad0456536c5f38cf7a40a1bca5f3c5a1009a01446088c1d183230142e38be69977010c31c86d50dae18a42d285a31976142c4e784c3183e013499c809d03da079c98a4cbb983e03dc36a8cbb02ea143a65dc22b03ea3502654c4470a1e06d426140bb822a02ec9044c5d8c621b541158c6303e207dc86f854118b902ee08a80c9017630e436a850f1a42010c31c859f0c52168c23d8447098606ac36a86d70c7215cc65481270c52130c07e85a50b46590401894ab0dae07dc91140bb822a34b436a850f017604140be84b70b42449c65d822b0392487c0e281eb19ed487e038859f0b4a487c1e78258a43f1b54287810502fa08ac02886d728921bbc645921f03ee0e5290fc04518aa2fc46898c3b1a7a03a4234915a99ef3154a1f8c3a99771b54287817d0192010c36b86cf20d2318e65d822a817711e408284e502fa12dc05d81e5045502ee2cf85a3088e126c02186390daa15cc6548bf129961d9c3b9879501d2023465480c9009e40dc085817d29ea02ec11581c92e3e5a5c6318cf707ce062a654c1f1195134b608a84b7036e34b2904c5a1224e31ec63e8c830b3e168c23c8447093612dc5ed94cb0ed61e0436a9209184a143c0df94d3290a310a904c815096e010c2858c7f08ce4824621851d02be1532904c13d0192013ca949442a3af014c36a86d70d9e40dc09a850f170e41a265dc18f197530e60da8c38a2b70564b45477b8f621dea684c17d0a1d341e87f9213045534162cf85a119fd340e08290fe99ff1a9c8dd49cf8daa167c2d189cf088d30e631c859f0c52168c261844700e630e4448c1351121338e344860c99bf43945bf4cdb8e661632654c5310b1131e632686dd0e55317639c8586896f167c2d18479096d31361f380ba98631b743269418981f013c08e8d0882db2d7458381851439045608a9258822f04440a141158aa2341466f8c310dae0454aa1816d072a303c08b8cdb0b15303e6829259282e33fc0b68ca919be30c408a9543266e16843778d070b8e3134026806d116e303c0e890ff18f12f9e4c98579138105b608a8d0500a2162408bccdf186200fcb3341159a0a337c618803f0c7218ec08b804f02da0454a39820722de340c0574117989a045c5f38c5c822f341466f8c31007e1b5c08b81910406488c8b74be799be30c45f381b719c52f9e66f8c3117ce340e0dd8ce297cf072463c8d0302b604445f3808f01de05043c587690f2e02d42bb818ca27b0444a1d93230ed5446635493709ebb04548b74d45822a57aa69ac6d50b1a161c10385409a5b04f4a214bfd809a2ff268bc769287134262d285a3007a5612680c2910612446a67ec28b223133b6078943899d31dfc9b04cdf8252149266dc7331a11335e02482810eb5002e00580b2999f1b5c1678375286d04ae086812a999b0a7c352860c999309fc12e4cbb832245ba603c0eb01e6301a448c03f112132e601f952899675c5c3794c6998d2072c0e68bfa994b0134028831e9947167c2d097190de5327e0258469253531a662181d717fd2ff601f85a50b46029408b80309787311c62b85c7189d272e6418c3b17e24d0462a484f88d2119c69645e581e2443a291c203063d0dae6a28cb30b8e345a134c4a5221d066e6a28d090b56327a0bbc1f321fd02ee872817713aa066c05d85e50c6218a413486eb04a603fca0a426981760e941d1819b04d2179431886d50b3e18a41b58ced05a61abc356950313950dae0cd8269037633b20bbc19b017609a42f2836b178605dc4278523179b0b4c676484f80e600f426c8ccd1a6905de1d181770bca18c436a859f0c52213c35786ad2a061bb4286484f807a0e5c19080ff109e23da5e1c0bb0bca066c1b583a302ee1b542cf86ef0a1a540c291889d85a6339a1b5c525033602ec2f286d50b3e0e8c1d295030a460b4c1b586ef0a1d148e31886290d5e1bac358436b84d233b20cdc5e50176066ca2683a106d60e5c31d862905c60c84198889d0a462cf455893bb15f1227605d83a104d2179436a86290b421bbc129804f00a6245c4e288f512761504a3b8975131e56243ea4523817618a431d944d0bca0b8c1908397109e148c35482691a45148e314803311390dae19c8b9c84a70e94375938a83f7)) (q (ReplayFast.packedGroup 6 0x2e743748c651a7a52144484b9d9a823164a428c66939702ec08a80630a16273c24d92c70c272fd43748bf2827702ec10e816b022a018c23d84b70c262e1c6078d0d18c2012c9b08783197e04ec6934613822a12dc4e58783017605ac0318cbf18a234846938047282e343409dc13b017608740b080370dd6348c30986ce93970874a698c50909f0454031821d01761dfc9b0850b139e126c00494d3109e12dc6308c0f18a1213e0318bd917ae52145f840098ed21dfc004461382d6018c08a86310c7616842d282791962184cabe82768ecf05ac05d80f3197d087608a85a1224e0454031850b186630dc05d816b022a018c2858c2b043a30f437784071859087608a80630a1612dc5ea80350176012c0b58c2b01e6273c24d847b00860a2c23489cb185a05fc06b884f185203ec5fc94cb05ea1dac3b3875f0ee60874b4b49cb82d60454031850b1856101c05d484f88d205ac08a80630a1630ac14584b717aa02ec02580f3139e126c10c8043109e2fe4026910f037e056ca278c22909f0454031850b08f605fc02191111852171c5ea816b1856273c24d86310c76168406494cb05ea0c643b588e90f5e022412f8299045e309a356c063022a168442791270d5a317a427cc11282e306a356c5a1224e544c689416b822a018c23d86290a16273c31c816b0986341405d821900861684356804d224e3404b4a8ccf19162e74a89944f1a7a344c23489ca8d5b1ab44278b9c97cf03bc9b092fb29692e7608a80630a1605acae980ba8d5b18a408a80630a16273c31c816b0986041c23d86ad1a81213e427811500c611ec314850b139e18e40b584c31a0a041c05d8043282e52145ce8bd3183a30445fd846926820a341408c09294630125cec84f022a018c23d86290a16273c31c816b0986041c24d8b9d17ce532c3b5878109ca534c3548c5897cf50fc5eb4b9d817603ac0b08037022a018c23d86290a16273c31c816b0986341424d85a10b4a07440ea8bd71122315c62594cb10c61da466b8c46909f18a408a80630a16273c31c816b0986041c23d8c3f0d5b1aa4272416b822a018c28584b7186e02ec08a84b70d5a51140b0884f03660b44031847b192a305463080451a42349ca0b816b1a1a348c143846902651ab605d8161109e06cc07f8115096e018c23d850b00861b5436b804d013a34048b7810b024e05cc5c3808917b6343413c829f0d5a1d842348d22909f045425b8ce68d9f11a489546ad844a02ea0a5c63b0c5232340a5942a8bef4384a2045e5a99e1d6a130c0f92475002600480b48267043c3b040d78c6218ec2d085a5052609dc8888381020e49ca067c04f1eb9018e05d811500c612dc68d406380c61b54954941f022a11f4314859f0b46111c31c84c31a0a18ec17140638176045402186d50dae16845ce8479096e143c09c80cf009e035c03180e701e603bc0448bd317c2449c680829d071a3274a4f91f90a79018e08a8043173a12dc36a84790a1e04d406785a30b4a013c018808b0b3e111c24d80bb0b4204cc03181690d9e2fb4a188385224e02d464c8caf263a1dac1178260826704540218b9d0daa143c09c8135019e035c0279667255202ec09985e517fa2f9a2f2c5a30b4a0454021804f0062022c2cf8479088e126c36a850f096e02ec318863b0dae168481b80fb224e022442782790bca550c29e91f90bee0e3414e83168bcb167c1038bef224a1ab42f2804b1a1e16446884bef8dae0e34a1886ad17b617963ad8769016a2fc2099c04f022a04d425b80430daa16840999037224e527c29e91f907f234d2099cbfd0362302a06bc115173a1b5428780cf009e4aa425b80c91972510a067c115173a11e436a850f026a04e4954859f0b46111c25b80430c76169460c80c9019e2254a94932e819f02ec2d0811508f2508c89d884f17fe509425b8bef022a12dc35680bb01d6167c2d18479088e126c02186310b4a0234a65876b0ece1d7c3b982791916179402882eb00620224067810701ae07440998381189130665ce86d50a1e04d409c80bb022a12dc23c85a1284644ec4278bef17ce02ec07780350b42045423c9423227650942cf85a3088e126c25b80430b4a013407d80310112022c13c8c18983f03cc0778be098332ffc3ad8769016a2fbe5f6859117dd213e4278d0f08de34525ffc16902b6314a5f3cc170b2230625edc04b009232aa5cecd1b01751b3e0b4816719a91ab601c803517b9179613c911b191504ee2038cd281770454356813b0bca02ec3678b9d036e06d436a92a928852e7661786cf81ee05f4367822a9123315c2348c4e8d9f05f4026804301ee11ec04482790a16273c31c86290b4207b40fa8ca90986449ca1284e50d52344c62a8d3d18762fc4661846901e2456a05dc5e5027602ec08a88910d9e1b5468446cf973a2fe411581c90d9e013ca1f8bfa8d9f2e7411580430daa1b5c3678c6317b606e4928906897b7273c02186d50dae071405f916f024e07c460d4b9d8b3e168c0408cba9123010c3148c39036e06a489881b508f21c8444891d717cd179609d86ad022a2e742f28c3911221a8ca0545e58bca1ab25cec11508fa167c2d184470276010c31c862901ee2e745ed8bff02fa130c654822a97ff045409d8b9d18b92f6e23e850b183d2e7609d80f70d5a045423e86a309c905ae2cf85a11999) (q (ReplayFast.packedGroup 6 0x24225d5c01726062e768af867711a92a8e85780171b4a4b5a4ddc6590d2d26261f387c492bf0f2cab6493da2a658d2431d0e9215e0fa499345c99116209cb2d44718cd61a321acc04100864a5a00bc359007e010c2389461002e262437288631116209c4af85c9138e19ac323868b0bc2178c49e495f802e010c02092971365218e1ac91cf0e4a26fc33587bb138d005e021803f002e3e14021803f28c2218c32489bb24aa1c4c38b86df0af2240a00bc043007e518400b85150a261b6427a8aa300f6169c1ac87230082010c03c85c90c1a1d1c2c3895e95471f0485282750dde0e441c683f726fd26ee1ac8875215e473c55189ba970f0acc8ed4aa3803654ba4ddc35912fa1724b1589ba948b096c24e48638082010c94b8862939f011c8ad49cb8bf61bc24dbc6dd244126b601e8043092251724cfc48b0af649824afcf95213d24f63e089be9167517c25f477589ca12fa292c0410086194c2e14359807e010c7c28775008600fca30898d00ee01d403c807b134e495448a88b312b248dc411887f06b2483cb3b92bf13a50d663ba88b312b2269c2e489cd0c9601d403d84e7008600fca30898d246e2084916881f24aa245427587010036169c37085250b6654bc01f807900f6270c306957706b2398a459c775008243444db89a71166274c3269255122a1b84021803f28c2263485b8972916701d401e804300f6483425f874509c922ae2cd920690c717244d847758d0e1b543ba83fd29e6528439f8862913b47c491b486380ea01ec2728043007e51844318989133e25b44e3889d12aa48dc8be82b32505227601e8043097d218e44e886312be0acc4cb88ab24aa240a457c57d219522ae336803d00823ca443e8753104e4a0c34789490642154a431c043007e5184431489d8c8a193432495c91361218e03a807b09ca00f40218863097e24f44a1895109d6224632493c090c719442bd848b0e2e21d48d3855d09d248c23bac6d50eea22bc021803f28c222ac03b80750456218c45f886d8e7e21ba431c7750082010c2bc886325164a5c45948638af213ac43a91a70abe0604ad4484f8c921c5a422c6d90a251dd6021803f28c21b543ba47ad9db21ccc76f477583921d9e2c4956a8dab010c01f8f848d5b3b649808e828c270a1c2f8c46d2681154e33282e28a4b17843e085248a57023407487752d2d14964e685e3138512de1a2916288e30f54159866300d5097e028804f0db20e5210fc051009a190431a831e843b11c4b314205806a0114a17414b87c60f6c53d413b8a0e1b6a093d437027a333a08ac6390c521312085c063084e4962067c063084e149202ac06101ce018c07780eb022a0154a198bd3027634045f98bdf096e2fa420b85c7019e2f5c0858bd90222072c093845323c650a2093c4b717d2018c21386390a3a2fb423f945e8217544c5f840cf81de015408a943302762fcc0758bd31a022f7c25b8be90b8e042c026944f019d042e031859f0b42010408589ac819f015407780cf17c5042e2d58bdc819f042c01f80cf00aa03bc08a80eb17a634045ef943302762fcc25b8be90b8e018c2cf85a1059e2f742d58127040a087c522412797b218c431d86d70b3e16845f283c5039e046c522820701b61cf46268aa2821703bc02a8bd9022a571c167805501de04540758bd31a022f7c5ee8063286604ec5f985ab096e2fa42e3859f0b42042c5f281cf148a081c5f8410b861647e45f8405580aa227408a40558b4a045416880eb00c6168409d8055183a300c2d584b70216049c0288863029605ae1c286f68297303460b8c110432018c36a859f17f6150428e852b03a62fe451893fd0419049e0758055096e30440318115027630741688c030b56018402f8c050b8e17c40a58844821703ac02a84b71822018c08a813b183a167c1688c030b5600f407385a108fe05ac0938c050b8e26bc085416b88fe018c0758055096e304420b8115027630741688c030b5600f403080e7009e05cc0448291180a171c0b587ef086505ae117805f28d5052e880945a824f0144085d2050aa5015602a8063084e01349fe852480ab013401e809d22de0454680813b05a2015407386d7024e0384175886d02d612dc10e810b00c618e436a85a1188231146238c4f178608bc20b825f023615cc0a587ac896f16842d194ec843b0454a5f82d319d505ae08a813b1799052e031803b0b3e168411785ab0e9606245d5413b89023412093d377013a039c070809d009a00f48b786d50dae04fc093813b0216017602e81408277045417581bb1a020b4402f87910f62329ca638c8e822b307c603804d007a02748b78063084e02ee36a81350a25018e08a80bb02d6018c60f84b70ecd018e05d811500c6142c09d89cf043a05840b5849b0b3e1694356889104f2184c5f3814b13961dac3c0813129a60d5c5ce82590dd2322c66c838518ad052e145828d050e052c65b461380c605ac5f0828b0c251ab609d821d022a018c28589cf093602ec3568be717e2505c5f446ad81760454031850b0276213c3c58629139e18e4261821d093616843568b87021a534c0e8878328521db428b94cb22762fa25c3c11500c611ec5ea8d13170e31525ead417189e521462f489181760454031850b0276213c4e7821d02c200dc24d804b08921d6c234861317ce272c3b5878129a6) (ReplayFast.packedGroup 6 0x15f450748fd82e2519c9ad48f3aad6081c1ca48efa0e6217a475c015225246ba40ac4c5102a130a2fec34527c9130633b848d0999038e2fe84c0814f408c07180df09ca137c053868129f1239e00a94b280f311a403c45e5806a1792472c1cb028510ce20b8465086523860f894d091ab13cc91748d18a7a15040a9858c9013172c40484cc91930e4c969838e917f088485d94a6917311fc88c44d181de52d21eac66d104e201caa54375891219b4266436788f214521acd0e515610bbe1768f5308023cca176c407201d0306235842e80f7199415c80c105c501e601c92e080ef057c0a140758fae479441188810ac601ae30a871680870b7c172823504b1010600a8089240a0a7c379403f802a041c8788cf6807b06dc0d8820c8067194c30185be8037005409e837506ce1b648e240178c4e18dc1734015a4aa0f5400a803d002a006c0198951002e2344324807716563ca201ec9550037005c03a807900660cec01e80410cca328417140198dbe58e200ac017002a235401989670cde0f544b6865100ee3ca41929168802b005c019801511d619b41ea88ef0ca2122403a807b0936138403580770032010403c82ed00364afc43e8807104e133434584490bc20bbcae8827711ce171c7b9401b806601ac03b803f0082010c03c807b1f0e39641ad901309a2006c37591f306b2183200dc06b008601dc0208f87007e39641ad901300c61c1c00d807b20de22e4ae8957308b20df488448b9802e006400d804300f201ec13b845b11ce3eb42e3906a89a3010c399907085df005c02080430bc216acacc42ed802e00cc00a88eb0cda0f54477865100ee1b7c03a807b0936138401e8041008641b46cd8f8f094a1c6443e882706b21a2c2d588e4802b00cc1ea82ed138e194403b86df0dfa19ec03a807b093613840358015002e038403c88b918261344908887d10ea568c8b6833b125a37b41f882ef1c0122e6176803307aa271c32880770dbe1bf403a807b0936138406688b9117e0bdc17d88c92c4a21d491048c98066005c03a8079067632f245fc03307aa271c328806b00ee522c1fa892c85db01d403d8033093613840358015002e03841ea804105da23246498c971bc6033445f88db07f63e0a46dc64b05ee0becb34962510a9232601988c9002e01d401f807906760c9472348c980ee00cc00b807500f20d6c464833b064a3ef2464c8c900660f5400b807500f20cec19283591fe626cc37585ab1fe12326019801700ea010c03c833b064a3f82176c64b00ee1bf436f82ed0e25134601e80431c1212946a442ed8c9619ec244807500f600cc24d84e100d6005400b80e100ee006403c887d10ea201c413868f0d16178446484d118261124b1295d105da09dc6f348c98c9600fc02082f705e20bd4b128cad19ea30d4649838106b63342423c6df2c6901ae0358033139a005c03b807500f20cec035801711e60f544e98f2910ea43a4a3b895f127101de019890f002e2324192807500f20cec33783d51222192437e806b122a00fc00a801b008601ec07088fd09ca572c6f68ff3197a215ca3084591fce3fbc264873321660bec7eb403387aa01dc0358033122901de1ea806b00ee00cc4e940778dbe0f544238033008600fca308d2b00d601dc03a807900f6483c4ac898d0c9a26b44b990b7134d211e1ea884700671d0c32c8032908f211c021803f28c201ac4c689c300d61b7c2be871510fa201c4398972908f010c01f94610dbe01ac00b85a1107623cc4c6857d0e2a21d48d390e9246e51dc4d3893909ea4b7241dc49d0bf61d0ca5083810de51b561fd95e90b060e3431a95328a4b1ce431391ec87ab005c03a807907aa55b4b43833a80d7005c03a807900d60cec36a85248eeb191c1f086792386459c8c74525908e01ac00b8075008201e4292833b10763de2292c52500d6271c1928774908f149403589c70eea0c9441d852500d6271c3ba801700ea00fc020804300f20cec1f08e4d24aa24441ad840b06b21f8c4d988270c8e5824238483b80d61c8c3a345af867e4cca035c8470a4a5a1cab68659006601ac35286a90b5e0adc49945afad0e14942d7877505520f9c33c8525067e51dc99987d50dc644bc41d89be908f1dd433c852507aa0f84423925512221f14466d1e529cd211e29292448eeb005c29290e511dd1b561ea956c8d2f0f9c5e145258d2e00fc02185150a8e1494a30851309ea1b54b1591bf12ed1b56446875527311a5e2928649007e010c34b94610a26250c27a962b1292221c2bc90ca8d2f010c03a85250d1200f403d87748a4b005c29288eb0cf2211c01f804328c2260c4cf86d5132d149692a86970a4a211c328871310ea26ec55146978dba1b7c48445258d2e005c29288e50f9e21d48578b9d002e00fc02186e528c2236a34bc3dd0cb2005c1f086971199211e92a89b1108e14944a6801711a21f3c43a90af2d3d211e4238525120619344d683e1002e2382481c0172429211e32c89030c1e193448480170a4a23948d2888721862624423490392fa23f466e89ad120525f636f897d24ea2eaa4bec043007e1b943719461003601ec22c897d179b19f4b7f49b1a4aa00fc020804312a2243c86889b10c9a2f4c5e686e528c2260a5e9c01707c223aa5e6c6df002e23ac33c952c91c3235466e88e097870aa4b7749098a4a)))) (q (q (ReplayFast.packedGroup 6 0x3f547e98fd7083652247ed4cd182b6011c077803526821d6c721850b1fb252547e947f780a611dc6964435820211e421a47718fee1dc2667d38327b91d8e37e876292bf0cfc36f895e8ea30f643a84ccd82c6059c7114cc381f2022265fc0f101e603b46b481f51a9132f66a880ef1c6532ee0278051072508463f48217042203dc0444cb7a18a529a14ac051052a0222658d0e7294d32be337866d0cd22a32652c62f0c4e3292656c03b007200d46b64cab85ee317a654c5ab08da4c62653c48b0aee1582387c6150d7a1c3c2ae4ca1879a208c9154c9d892a125c0184c99a6a2493264bc3a10de5324e2c19364991f0654a584c8d867e0eaa43bc59710ee1c5a63dc57b18f5322e1f894a0990f192c34942bd8cde212a052c685057a0fb413a92f7236e029418f4c85a37247ccb8a86f29907021494f4c7f8c9659ba63dc651277e48da4aac3ef12a924f649e962a98db19c461b4c67867e22aa632c3cf2589015eb28850e800f0f748af90c52499001614e829905bd000e00380050006000402b934c98c700d4078912a98c3011ca8b84672479317e0ed852a98bb04440eb818c98b7167c36d4c59a4f20f3262bc1b1129131561e68729234a208c9764c538a6231360f895428e0b07dc8f544c1879a41cc22884c0879b2234394888d234a1b9444694a718a631348c7872307721f5c30e867718aa16845c78b750e0a0f342798b112be21b6a62ac88d294e314c62686770cf22a3a629c88d10fe15e49724c5188e653ea626c88d23424614446918f17161eec6264c4f8d960eb2626d6472349312e1ec95b8988f1afcb6a4a37a1ca28da622c57916552ea60a996a28f8b0a3cac94751881e48cc3e243c7a1ca2ea21bcc0490ea22e7212bc3c72a6a0adc1a383790cbe095cab14b2b8c922cac38b4c418e025a2261fc0c72ade49fa61ecfa5209530b636f8c2c9877180c3554c398c064af2270c47909c130de1ee915f110e430c3a98c358e2a1afc7354719a2d61c62619c0350076122432584aa985f112446a4c2d807200dcb144c2b8796494a614c0f104fa4894676405d83ae04443b9878900ba515206bc6e708a219cc24684eb228a133200ac01501ad309e00a920a984b0054b334b0f802a2c3a113c015044d308e00a94c098430054b6f4c1f802a5b82505c015141516f600a85bc832f00540cb4c1d802a4d0a60dc0152b05306600a953a834300540d04c17802a555a60ac0152a790d2600a8348982700548564c0f802a3082606c01521e1302e00a9406981300549ed424f802a093a161c0150585301e00a905289fb005427e4c05802a4712601c015206d23de00a88f697ff0054685485d802a21725fec015214d2fee00a90ee97f300548bc4bf5802a465a5f9c01522212fc600a9102806300540184089802a02225f7cd7d1fda12947f04bed8e0e1b6a5f4d5af2da92f9e343868304ed2f9643796d697c7005423f91e697c3472c0ee81d51d212f7e0ae814097bb126cb7b4057806e015a004c0ef0011006619f801897b31bf48c34bd78e02594a03cc04b00f12f5636f853497a7013c65c417781ee05da1a9c63506a5129e2d284a68fb319e43ec4bc384f64d3a442c58111092eae0ac937c91e71a1c4794b9d84f6531a558c0eb2a0d29d63358a74954703a4b4b49d38afe5bf2180c3e50601273601395bc938f18d4b19461f8e02187a4e1c653249126fe37e95a287d70fac87a49bb8dbe548a4dcc62d2c0126ce38095a09363564479040ad8c7202b24d6c4812711269e01d9486933f0144a2349978c9653c24c6cf43080640124c1c75321860cfc7808617075525f61fc8687259525de32f844521a208f412883632d1e25ce00a84452db1257e372963e92b3054c2a88585233923ce1a783fb057609bc479831e92ab00540d0919b03264b74160919682430e541c681212a89252627985510a1d250e029804f0aa24592463c6031371228e45188c721ca27544b9897712b524468c288ba914724444a4897709ea228c4a1908c9147228c2be90e5118525362c791389287250c2c749499222257c0398949004625dc2238959129a2554488495f809e257c7634977a52a24424b6c1d503ba3a224b3c15926b12566026894d1c26163c488929d111a1d5402984fb009e15042a396b692ab07440ee91a1111a1d542cc854724ed25364a489111152258c4a690e512e125364a688870ea626dc4a8d295127d253602992d9239e259485288d69293259c4a68949122125364a6895112220134027857d211a3b14708858f12b2227c36f926f0a8e25524acc06f00da25b24a6c9510b3e24444a6857d12b242324b9c57d00de01b4026804f1d8a38444b6c22b2e052536488894d12932524451494d922201bc036894d0b3e12da48ac06f00da24524acc4b70b1d2546488806f00da014c028895112ce230c8ff822b12b2163c456908d1eca41e42c88451211222dc37485dc92ab014c027895492cf2444037806d045608847b2895f8b1e256627d894292ab13ec2a04951aa4e25c24a6c58f122b24541158f64929312448b8494380a6013c2a885408197122406584d29273147484449118b1a2442499c1d503a636e2496c06f00da08aa488c06f00da4394115908d1eca244448ac04d009e384c0e88ec6922322c42bc88c2921f06d428a4909a46e47d443949039402) (q (ReplayFast.packedGroup 6 0x59c672903d1f46240c6898244848703ac6628dfa82630b2407f899f0d0e0cb4856807987f20c7a005c0390b5611b4a084003848e059c2ab85550aa21ba434485a90016144c71c84f70f56000c74a8e3b1ade3e1c7c88047021a03bc236828d0ec1000e142816700f23b1475f8e291d92356423684a506b603bc001910e80f30a140b3804700f20a4466191090262354472f8e59094a443c2368e6282630d6c098407988b201e48478e631b3a41bc83d810d094a259a03cc079197a38fca368e5c80f30a141ad950b0f061e9c12593130b563eb2005c0cf0e0e16a40df8011038e091c0b3873f0aae1bb42aa85510dd21a24032833d076e4de416382d50f5649c403c800b1d2a38ec6b78f911f16011c08680ef217501e6383948d088e37f4321802f05222f9a005d5d1038e319416a81bf0302126c9ae929524fe59040d3807900da039c00540798936574438386891e0a0cec86c80711a92002e5fc822d00163b047148ec906b601e2005c2850016398c6ce835b0486273a005c047050a364c005910f08d239726c9cd511fb6364a782c32d07fa087c0444dfd8e0e523432187a98e620e4a2d4c5570aaa1ba434480ff133e0b4c0e0809f00ae01c42d485130db21d7e5fa82b5047516a6374868905a64de42aa85570382015c0678707048e503c063948d05920b5c321872f1f1e3ac4383948d05920b5c19686430e5e33147288dfd06b6563a123c6ed0aaa1ba43838c650d1216a4283850b1dfe43c478285a90d12091c2aa875f0f563a223afc50b18ca1c1c37485071dfe32b42ab85550d12011c0ae875f0f521eac781475f80a20a446618be3221237647b18f571eb235a43af808d0ed652423d4c6890f563d9c7b18f571eb235a478885ab094a1ea22d4c68918ca091c0e381bf059e1a242aa91110dd23c142d451118dda43c63d58f2c8b53033c39f85570dda155437485a90a261b641c880510522267c5f180e71c66216e7ac89cf1d1116a60c085550aa21c1c3448065067a0edc3d58e331ece3c0c6b492711d125744005c35b29a6002c3c186470b52178c3d38af30236216c3ac424785a2091c0dd8f391bcf031c45c42478aaa155c07f899f0dd21bb46f38551048e144c36c8390848f5164a078f5b1d1238cc7968f671e0611a4a6989cf06b6091c3c247a9886e1fbc3d4945a9e0b0a141468f049dff50dc14b9605296d38560238e14933f0144148808887e73c9c1ad8efe815b011c887405785a203fc06787072296022416482d7018e4de4343899f0c86015c1fe83f309ea02b26f3c2792206379a84fcf1f1dce072c74f4fe19bde3ba40eb8ea29b7f50e4059808d1b7d388e8788d7c97c32f847038f5303a23af229ec53d0a8138560228daa9c130bf42954de79c46379a6e0ce471fe23f847de8dc11d3d17c66f08d6b011a427a098c16702621e0c3b691110166023470a8e091b6a0a342f851119b3a36446e08d5899870134661510981ce35240268088a207014404451019fe211b47f04dc1851a3d72664c22f199136a66d78dc103aa074c6d450f5a86a571202bc51300ae540404450f181d237b2877c6ed1e2543b678f80ef1af935266a490eca18b43146ec50ed9ad203a46ec4d4981de03ac6a450e19f7a100c7eb50cb9dc637840eb8e90a18b25b47a44df39be6100c70050bb851a11a43b050b19c2e07447654e2782ce056c71350ad809a03d404446938e0e0554807912880f304c403c87828d231a4c307869081435c1434180a10061429e7e18f2508063f7284fcd6b1c6e3694748445b88fa106c10e85f908b541c62bc887681430284a7e81bea0d718ac31e84c2a0d31f3c36e93289f37393c6c28df31f363a9a829c6852b39412e77c8f6903963b2a80fd01f080e3da2790cf211c9d31961d08c64a06f37140e88e72a01f1c1c9c1938c9fdb0804b564145821a05127edc469139d3f66a2c8459084310842894fd5ab8a03827e9c2f70a553e960768f9a9f3f11bc4e74f9b811a36927ccc0bd17e93e5e06384e69f2b1014804873320351b3e02586ce9f073cac7ae8e7e9ee703cc0788d5e9ebb11b44e745ed8bda092a799c10509c93c862008e569e27033c3a386f70aae252438394a49e1f1cc4a7e4c65868a3192435c86b260a534a784c03b24bd39be0db89489cd7012c0248f0e9c87390c735828b04fa3e7a735ce431f2e0a047e04e4384fe0a341448f9a9c470a041468f089bcf3c4c13f8f309bc7190c2b58abc8a7b07f429e4dc19cde3b640e88dc09b5f36bc0ed81cf03b236aa6d7c6ad039a072c6d7431186224a226dcc1f326112c66a588b189b4b5ac40594c5f9dce3f5c7cc82fd18bd35b60b187609a833b047538e291d7e35647398ec502c61294a3a4d3d83ae50fa69ad0711b3e12948484cab9fe6367c70b905d19563be2696c73f1a8534865ba83251511346e2958b9e97e30a7c5f84d158aee4752689c703055219bcaa395ca857b0aa415e4d1188961332687c43b00613436336848d0af213348e896349a172164abf4d0989d6495cb484d05830a469c87492a72161282e3a18a0a99ef16849db4ceb88a2135266cc6df0e21239e0bd810511cd335e2bb94ca99ab1c04245868f10ae45f4b2f90b2984f1b943944bab809a309a124c36500c9002e5d587830eda1e9c125824900be002a669c6d90a193346668846908da) (ReplayFast.packedGroup 6 0x10bc20a841708b23a1a05ad50d0ec209a2006c03b008e05744d3925f2a1a1054006876b016a11646b3428589363a141428437876e3d52142c15d008e443c6b2407998ca1ba437680030486000412386890aaa027c00480790509091e14582830512091a03cc6ed0dd21a2403c84e108da1744a3c80fb080e361c75584371be91746203901c89c313842038ea489c31a24270947901f6101c6c08df1086f0744192852a80f31a2403c843709ba101c75344378d1213740ad8047086e09a42039018886f101c6c240798d1210dc2e88ea502ce3afca3c80fb1b62011403c45d18d12011c0ad84e128f203ec03c84071be113862039012886f101c6c042858d12090c374828509ba3d62142cc650dd21bb404f824300021a242aa800900064484142870709c217446218e7f1d1e3a24a3c807f01f638546d5808d00f2333428386db1d161294a48876b0fce10dc2d385ab00b239e22e8d1210d1217440ae84dd1e591746023868904d23d8ca3c80fb00f2376a270c68909ba35a2142c68909ba3d5a03cc08d006a489a004c0e701e603c42728d688003090c04f80030dda15542a886e918ca1a24004861300f2126c6328285000217ac1dbd117028d00061db816709c200eca8689a70ed600042e8925e8003011c00080b51aa9174620a800d016a11646bd44e19af202b474e43b79aba3c7473e8f23008e0574236910e8013090c04f80030dda15543748c650d120edc00480799aea3c5c7dd8e9b1f823efc01a804702b611b4a4a80790eb5002634485550006027c1db800904861bb43748c65050a13745f78f1f02ce44042e884e103623f1c01d950d24be1dac00680b51aed17460238e9e89c3059c5f784e10076543492f876b001a02d46be44e19af2179477240098486027c00186ed0aaa15443748c650d12138424d86130012390474d8fc10ebe01e614385ec80130a142e881670012392c7128e491a9a3914023803508da01e2004c0370ebe35547508e9d001211b4a86875b0ec31dac9ba475f939e3f642f54613897e039c27245ed877e3dd2270c6890006027c12184e08bd717ac7f184651fd117ae23684691fbd17467158f1d1cfa3d7479144e18dd21bb42aa83b709ba37021dbc0e709ce43b2142c3bf0509090e04f80030dda15542a886e90e0e319434484270a16018c0df806500220edc12185d11ee613842f6843d26f2197c12880a1227617aa2f6c21d0bd713746c28ea7203a393c80b803502b6534c1458c9e89c338b46af8f2d1cfe3694270808d01f637422e8c6890512137420385d11d1238cc7b389cf08d23f647ad45d181ce03c42708d6884871a2463286e90aaa1bb4001809f0a1606fc383842700c6019400883b70ba2090c6ba8e411d363ef46d284e1011a03ec6f543b7884e018c383918b087619941468237224a22541c98f0f00610a36332807b05c60ad491a803100da1392121c6890dd21554001809f0a160edc26e8e471fe23a7c6be943f051a074c1218cd08ba3039c27090ec876f35747158e7d1e3e139407380fb1b4a02346e7409f8dda1554344809f03760edc9b78ffe876f155404f81bb076e101c2aa8003013e06ec34485a9a6de3f221dfd3fb1c850a16142828d1eed0ede344936f1e71027e00186ed0aaa1ba4344809f076e0efc2d4936f1c9d16a6344840726de391a1dfc689077e16a407985d10d124dba2e8d0131d4e4074236828b139d16a69b78fbc877f1a24203936f04963a7c0d9909f287d0ede04f80030dda15543748689076e4dbc71943b78d120edc890868906524dbc42d43b79e3e43f47cb42479c864fec7be409f80061bb43748689281e027c7de8f951e59027e344940f013e091c16c824a848f0b6479c409f8d12503c123809e8497101c7e442478806101c7eb82438e663fba04fcf1f22423a247198f671e060d6ca85878306521e9c2f685d080071bb42aa86e918ca1a2412381310006027c121850b0f563a9c80e90131ef6361480c804702b611b414380ef04d1090e04f86e90aaa04c437682430f563a9c727901d20263dec3098d8484871554098855124e21eac80b8ea71c9e40747bd8d8508d20a1c9a0409f8dd215542ab81310dda090c04f81bb1bce3ffa04fc2d300af03fc4cf851303821b6404f805700e21d7a121d40f05a63ffa098c70705a2090c77f85070261090e168850b02630b3c0e3400b88da4c6ca2d4003848e1cfc2ab86ed0aaa154437486890006141c28581310f56002a11cc3f90725002e65685c102ce002c74a8f8d1ade3e1c7c8804701de11b41468079a92a1d6a005c70700f20a444cf942119861b6c0058291047201440d895d5065e09dc1c38c1f0b12419a03cc0790017410414281671d62011c81e8d8b206603bc0054079850a059c0d883cb058e01e47628ebf1d92356474b846d094a03bc024910e80f355cc0b380791dee36740e5913c80f3011c14284bf16c6059c190824b01de0edc03c8242876f018c68e800b894a002a121c0ef0e0e090c36d424b82ce36446ad8d7328b6072c088942d0f41090e201816707260cf40238733195e1a3c42b90c31f6208bc12285eb2cd6046a03cc687065a330c03c41318dd2000c28585c1048e1cfc2ab86ed0aaa06bc0dd8de71efe3ac48208ce705ae0b2407f899f0262031c38387a90c860efc2438243198a2d8caea8dfb03a2))) (q (ReplayFast.packedGroup 6 0xfd419082190e0e151c63284e5023a0f5c398847b097e109c032833d01750476ae28caf035a06e434482170e7a047431a88148177103c3f187df245a210c41390c30ea602ec2828f290f4d02eeb3586751e5202ea08fc11f0d121ba42a88d2d2a863c4a08fc6e9000207c40f7906703da079402787070aa21554696873d044e571431b86350c62117c9c18955023e141c28581b502761094099c0af1835047e22f8689268a199c31a86370c4e151c2b8811f02660714170828f071a0cf44228427047a319434485a904aa058a099c6350ae218dc3138c65037202bc171823d051e0954126838d001a0cf4213813302c70c943af93f52daa21f443d922d0f8e1d841af840120b504ce6f68c5f1af904c61928750823f319419082970b7e49fc08ecb6304321a3c42b875310b63ca43d487510ebd00063768000801b00c45fa842480030004632800d0e66521439781330dd2058c9fd811d28de047c1c6411d98ca000400681630dd2521439781330e664fec08e81310392081c3748c65296e1a249a293d50c2643846f982d9064a10142958d8e82c71ba40b1428dab9e1a3a0b1cc6500020034a42872f0a6204cc3998173009e1c1c2e081630a0e04d46a295430aaa1cfc4aa8837054604ec1c5957308be0a32151cbd319350a363448d4705460d3c04486ad018a2fe4212828c8d5b1a2435648378a62550c2c181731a8a5214027870712ce55cc41b496782e6013c1c5899f027603fc60148378a8e351c36b883701122f8c07f81c3097e0cbc23d48378d124d149478b630d124d14190832d195e1a3c42f87550b32184c23dccaf06422d8c34788570ea63ea416a82c710b6190c79484871cb61ea43af82a92165058e000800d290a1cbc09986890e7e43bc2aa948502e6013c0b1847b0b560222356c4dd018604222d5c0c3037d11ee02782a304ce144c7cc81be82c752140b9804f02c6022407f81be82c70a444228d4682671c1c285847b037e070437480c70005047611b838c801b00040b98133001a04d42a8938c801b15440068001026605cc9c6811d12cd04ce00086e902661544aa18c650d12003483386e90266142c9fd85070002013c383873d23b20e3477f863521c60164043807f08be109460d80bd098a51e40b18f64877f4f540b1c6ad21c104ce833800d000205cc027870718ca1a242d593fb0aa2155439e81310c4e18d4318845f077e1b541c686d9084a306c05e94a50d121374270838d0e7a18d436c8425183606440b181330d5b101c2029008826744047238fe702663b9a0b1c6ad1c663d647358f2d1dba3c7c7888d6902c630a22d5c0010d1216ac8728f128b57003400085ab087a259c2138063106d16ae0068967000200346329125084e018c344838d106e016421d84dd052e3d942d58fee92cf06fc16c81c0906f013c383819118360192178c2f10a551a4e0df82d3038119d608d8b1d165e4a1c58940bb823619d455d40578c924f4c794400d800205cc02787070a8e319434486e90aa2155439f800d0b8202ec833873d0c4e18d433386310d0e117c34989550daa2d8c02b8507027610942b6838b1836064410980d501120a8c190868f10ae430c3a9885b1e5220dc3af485b8a0a1e843e78c4515c1015e34485550e7a189c31a86d502e6013c02b46d5898a12f406284e480af25542aa855120ce1cf434386310cce18dc31385c10a8e015c36a4837a8ee1ea23d0cad915e62b9c06b8ade8dab2d8c6328845037e21c41c6818104b60b8c190868f10b2215c8a890c30ea61b54794875f2c2a046c58e9177165d1d7e5488a991556035c54f46d58a0a0ebc08d8abb22ee2ada282ca630f9e299a02bc68909ba09a410981b300ae1d7a05dc00d0aa200040b9900f01764e32099c04b02c204ca006c73f0aa21ba40008173009e1c1c2a38c650d12109c285850500c643bc36d900f2b8a419c39e8caf07164b7436a91d90c6e16fc00681bf030206441718c1b064210ec5b1868f10b2215c3f890c30ea61e8479487a7075e1ea608d8b1d1626035c59347a7954a2aac37093a08f431d841d7811b15722ad406b8ab68ec3298c53393f527422992006c269001a084a3afc61327a90036833912703661a24a07800d0c27184c7ff400d801a3c447b38f031eb6171c5e146ad806e00ec01a8d4e8b57101c80d44e18b561382309c403204d17b60e981d11c01174672385d11f7917ae283949c816b129405a45d1a9a6542c74a45ab81e643b2270d0ed01e235a221bc0292ad101e66d4807887e713e427a9610876f395ca1f8eb6850b15dc2be8a40801b06cc006426981ea02747ea933884973bd40e58ec6848f1a0caed424384963ffa056c99f0725027e6da896d1d6d01e63568daf1b7a0774736400d87e620da004c1cb03a63bc2001c42700c60b6416e82cd0b7e5234321400198ca1a2437485510aaa1bb4001809f04860004004824700f2003420383b7015a11b4202900d0e664082056c4bf2316126c3838689086e02b47558ea9189209a405a8e9302c2389c28382850db510de01d8d57008e056c92f89a7082a11646c143b7893640546c08ea5015a11a41db9010815b056c056400d897e462c24d868900121c1c0068f2b18de357c7988f831c5a141c36d82691dfa0a1699e805884d311b42d5951a801b126c3448009050a10dc0068d5326e6) (q (ReplayFast.packedGroup 6 0x521412480030156080c2ab820103d61bbc241948502120a541c94249853e2322055c0010de6000c5f180ab16321c1c067824903660fc41f9949c8493000c38380cf00021bcc2ab885b2316220c5f186890e72297c31386370d0e092402081b305c1216e000800301562f8c0d98b190e0e033c42d83f107e6170a42dc003000202ac5f181b30e3e155c4418b19290a1a2439c8687267201048488be110b52f9e8588f6897c700043798be30156000c38380cf0b1215a4a4e4be38002000c055873916321a1c9258d4917c502ae0018be704060804a4281b301552f9e001820116323524000800317c7521408ece171b3e023408e4b199632000c00081eb1a4e1c1c2e185690b112c66000800303d61ce431b86270de64cb40d68cf2956f12442c44a63994657942c4499f933e3fea25ec5bb1909000e00190a9097a16221b8cc6906e1297eaad873892cf199417244bd800600043448555097a259c2728a5f0a16556caf04a5f8d12000c00084bd2745267e7ce85c71fd5259e0628229038512f62aa896709ca12f428581bb097d12f606784bd03ee25b606381be897b1c1c39c86270c6a4d7425e96410372019421d962f1835259e0628229037e142c41b95e092ab199415a82e2906f189cb2b4379845e0de2356c6ad1ce637140ee8eee8d5b20dc3568db4906f076c0eb8eb68edf377c77081d71d1d170ea4e86f281ff255c2bb89a2808303fc8a580710081000e00080030d12137482145ab9c2e3be40eb8eca807b00f47718e9103b23d4a099c86f119100f601e8ef303a639da01ec1cf24c5000e00180010b561a2428385550a161c1c167803d296244c43168635092e125488b85c30ede1ce201ec50b0b1206ec0db85070e0e0fec39c91f3007a18dc31a8631042e351409d8425026500f60db855502f258bc3d3803c8b571a2426e85aa8ceb28744f78a012916276a2d5c0030cea550c0008507106e15640db81bb09c2259c4aa85aa92cf3be47658d9f02224cea41bc001212243940018001036e19d4aa1883692ab013460f46758006141c0dd81b70aaa0fec38380010d12137469386db0a1605e439c91f32c5e189c31b8635042e109409982e318360354a4988f70ce9211686588451b92074473b4867ac123fea2d5c5ab108a40da42dc6891fe60c94ab0857d13b521160e681cb1b7520de8258285850a28742bc8a168f4f03e402045ab9d1237640eb8edc823b3b2c7328da51b3d000e2d585570aaa1c1c2c484f50a262c640678065092a000c8f586928007000431a87390d121374383811d037e000c37787a1a03e3fca08ec1b9023a0deca4186f28edf1b6ca4e838718361bcc03884c68d5b076470045ab8b560fec00094f30aae155439c86270c6e1dbc0268cc50d591dbe00087390c6e189c34484dd29e6155c2aa876f2c5e022402083a3077d1dbe2ab855503721ab434484dd00e20cec65545ab845216aa3b0c601011104ceb1781328d5b02240208c0b05c619d614d86f28ba3074c0ea8dac8b533a2c0ee8dda8ae3124c05745058c5218e425e44bb88023c62006cbf91a1e003223dc17d295111d6a9c8436888f56ac4d88405201508ce1198be685ab0b5443343b79b3214ac708424f853e330a121c2431e7108d69a284e509ba4dbc036866505be095417284c5046a019421d82590696093a1afc6290c760b9a16dd2d500b244941c842a385920b5c32142698c5218ec1724155abb6055212ac62d255d091e313962081af2fd406b421788ea117a108c2cb05b507be159928880070b3425d800283db1c1cab995d1222e44720f2c6650985058e335938480031bb42a8800081af5b3c01840bb871e306c21d8844815b1a1c18c40ab9d6237ec81381dd01750006000817d0dd2035c056870718ca02ac283850b036a4fe4a21822b23d61b6c03f805905bd02ae067800102fa035c056870718ca1a2411591eb23f601fc03680fd038a0044055884510e2162481f40ab85be019402c82370cbe10f401880ab05c9047e56785791591035e374800102fa02b411580f700fe02048f581ad023e08642a38c6521ca0f2c2a881632ba207941eb8733293255ac0f687a10c925c045328a6114ba035c52f41ed83da5c0409886490f5107b63af95251e5107960f2872f259623220f2d56b119102b600086e9015a499cb82957304da089a0b1c1b71fb102ee728943f1d6102b6000817d01761cbc39981f503d608a40e4811f0d12155427281ed02c607940da80ad03de0edc7908401287e3a9a0f7ce471dce37b469e8e9e82c706e40b141ed83ea4b2c159899f28690796464839305220a3c16f41638aaa1a2411484e503ea07ac0db8163259607244648393051e07941db8cbf08023e6a0f2ce231afa36fc3b587810ba1058e2aa817d01590476316959a8177091c0b180010176047c1fd873d0c4e18dc08e82e482c700040db81ad037215542a8845f045202ec08f817d07f61a2427295c503921cf410882170c4e18dc9ae80e105c600a412a84471a8250fc73040bbab8a000469685550dd208a408f817d0d120c844cf833b2ae60a5c9bc80bb2b8a08a410c868909ca058c1eb8c3f195e2d8c3b7868e82c71cf400b811d835609a410b40bbab8a1a2400086e904520cec14b937902fa15544cf95731a5a154408f8001036e033c0d694990d1208a4ae281b905aa) (ReplayFast.packedGroup 6 0x1b742db47598dbe0cfc3ac41d99dbe07647464d8b89d612349f14d0f8cca09548d484c505720ad46874d698b2235a2248c49109b9361e27a850e8b931724a534d8584ea0e4a049d05720b216447a440918126024441c4d83869e0e426c0d3c928261aba2b3c10b0acd138e33584e30ac9357e6af908c98cf1c0c6334ca9995240f22b3d0ab0acd354e6a990489afb3d3c82f859120c535ee1ee8a0c9aab1b7c53145678ace1d1c6b28d551af6159c3a3858f1ab135ee8e084dc9acb35948484d599ab2426a6bcc4db09b202226b3d3e709c132a679c85912075159e32c8d550e12359c79e903d20924134354869b1f9a101c20290012056163c1018bfb0ace5272143c287195135de15a80309aeb13d46b9c58f0add359e6aa8d7309ea143c3848139032a070ca5880c31acd35ce2c78d529adf41842c88f529acf18d432c8b0f0a1a10d4357833121b2359c6b6d35b0ded359e106949d0ded3596b878f689abf3d942c890889abb45fc35a4d5b891a2074b244d599ee2164484c4d57a46e208c1e64d559a9e161c6a9cf3f0b2241126a8c5872135353e2c390489a9b37740ee8e8c9a9318b431a86b09a8b01ec00644479362111c79744c389861a6c3214beb80c612945f540a781f6029a6a0c67f235504260848a810af22a1238fc6572c821c7a0e9cd4103a607447014d419d7207546db4d3d88fe53ea69ac57f29e931b63718c6c99e708841f18f4e866b420c84e8fb486670ccc19a808899cf0cdc19c808880d715e40354ce587b60f644f34cd181920864ae04ccd8442330e328857d10ed32fe1ee83e113b11c3e38b870f0e2932f62bc8c9e996f19349e04cb38dfe1b8c92e91ce995b0364965406bad8e0f7462a841f110e15743a9806a99574d743574ca387b259aa64fd17f23021c5264ec67127b132164438c5498df1a249b6436b86d626ba634d0070609317ea65934915451e9e02687a698bb05f48f54c5b8c9243e2624cf6d1d9e074470d4c458c9245a44274c439b960bcc17b8de8987f4a4438b4c29985230fc0ec81db1b7530fe6e481dd1ced30a67038ebd03ae3bca605c41708ca114a0e6c1cd1bae3a1c0eb8eda839b07346e181d11ce107360e681cb1b6530161e7912498071da426848e5822223925f4d58d1ee12f8e8328ed103ba387258ccc1b071d22fe1f188be94c719ac5f441218db2048252fc64d20d123960ad88e4939f1924abf48eb84f64c7a42dc1f92d5d05160ac814484670a3c1194809997623aa3d5c64b2b4d00fe23f803e8e3f1b6460246d58ce620222f2c0ef0bc91a6608d85e3165d18ae1f4862a8ceb38247ee414b87be052a315ccb70759170e34485c28c1b18ac31e84c48c0f07cc0df45eb84060bbe17790a68b8703ec9b545b98cca1a62270c09518b912f6abd85b2876b0ed484643f3a2c2459c23843bb9b0a129480943b59b3612948364369865e0cb4044435f993a52c2188d39d0d1d0b5e0dd9024859304149b54243849a2552108c9cf1ada3ab20a3cb8b091a2ed2020c64922d25b52001c003000238f2001c003008206bc00080030082084428588370e72080c55b81468423000c02081af000608441214249ada23d0a121c04102f2000c000868905921bbc124873504860b5c314863b2e3a328c659949b05c50b5e000800300820b2434482490486080c2aa85070a1605e4a4287070db60eec16b81b10e3e0b7c9b8870523760a7cb828089065e4b3c5b183d71a6a2f9c33a42d786d20a6c02c42438e6a000c10186ef0082141c28587070d12167c62d865f252e0eec6f181a903620b1426e824284930b2437782488593141c285870727f21bcc0d882c90e7217aca18835e8593001431880170db60dbc02c40d7819e00449bc825101ad08461008001042108d64378276842321bc92540a18cbe2af2020c689008211fc9b780a0823b03ac0778d4a821315f42bb8a9e81bb3a8c055d43f1c99028605586ef008211fc00180010d1203740509371020e0a7c531833a81431a240008003008211fc05586ef01ba1c1c08485690ad6144c26e934523f6033c25a84450876004464282350c1a1cd410889550141042634480010006010423f80ab0dde162406ec20309ba4d1439c8c850cca18d422286d48157033c34480010006010423f86f3290a02ac06e8707021215a42e141098d12010423f800300025214055858881bb1c1cb1187390ad2189c31b86310db6144c26e87ab05c611141b240ab8de6080c26e87ab268a1ce48c586650c6e0b8c1198365072901063448001000602ac06e8109023a1cd42ab84830e0e033c188804105ae0b248c68de2862302ac00180dd036606ac3778242823b155c37784832c461ce42b486870082144c0d99505053612f2084c5570002000c05586ef03d653cc06e84830d1201040d9902481bb1a2400180ab07e6216ca4287350212120c00080cf14be21c47ec83870bbe0c44b8d91bb10de0374270811c862302ac2418a5f07e61cd40018707019e216c1da85690a26155c08494850002181c2dc91091bc60c4408e4a5f821216221dac3b5038d216e00181ad0156155c42d86010bf20fcc38286ef290a0b6c16f485b8156000c08485890e0e033c008868910e211ec036971b033a0d3c06b43f381561bbc0008003049352148f996c90265042605580030002080c8f994f30dde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e6328864d16ad32b66da88fd2046462264dcb2b14fd325654f8325177132065c78325152114de3738dc0802b005429b472d802a1cb2166c0150599108600a842082e300540b842a3802a0a8a63ec015276d130e00a84c285ab005416a40a1802a0282634c0152949318600a8cce8bfb00542fe4809802a2022053c015014d309600a935a97db00545f648e1802a238209dc015027512de00a84b698430054a4b4c11802a3082604c01522c52af600a8abc97d700548d84bdb802a57ca5e9c01529f92c8e00a95e49257005488548fd802a54c245cc0152a31227600a90d8860b00541824011802a0042438c015293914e600a8538901f005496447a7802a4ee2390c0152721019600a80648db7005496e46d7802a21c208cc01502311ac600a91288d5f005488946a7802a4452321c0150c8518ee00a86da8c731924b2d4631802a5c42229c41708a518a635b96348b4b1a04b3245a396465a422d0c3450721167e51e80a513c114f633595af109d141606492ca8967450c00a80f918d1104e1ee8a0683b700546b641cf8826073c76f81db1bb9104e0e78f4e86f300549c74373802a23f21b8c57711390dae33c8e0285cb30248d942878af23572135c6a71b9d09a61978cac816302c46d540ff82ba03fa031c66f00c5028e05184b2849f1a14135419b8ce633aa099c64b19a9049e0af8c60822b1b9c407410ba3e604ca07fc27f0739018e1ec913680ab00e41bc40458a7a161a00ac063084e18e431d86290216015400a8045022a131445c82e4802b18a402287210029033e07f85790afa252a02ac63900aa018c21380cf00da01cc08a945e819f18a48f6801580aa005403184270a0a045406781a92262347407f857917d6252a08ac115002901560cd8055024e005402a80450dae0dcc64080ce80ab042c00a80550337011400a8269022b06d406740558aaa2172022c015036e033a00ac0152896033c09e80452886033c2d285a3026a02f4018401580aa042c376817f0dde0a740679431022a11fc0838015007e308c03184270b3e16840cd836a822b042c3768d2680ab042c02a80450dda326a02accef008b018c21380cf022a43940858413019e093c16785a10b461544495804503761ba445c8d1d17d62f6c3448c7d00c600ec02a8c95050e348a127c4130216093c23f96b4849f18a48f68413019e042c0bc85510c62093c37981b1226215543d38bd306e234e41428db12bc2161a127c10b0c5247b420980cf037605e4241824f1a722fac0d88cb9226203fc2bc894a8827018c21380cf022a033c0dd810b082611fc03184270c72517c69e806d197104560dd8114882718a431884130d5e018c21385050216154469386ed19821ac45f590e517b71d1c0018b6b12a615e46128b5a8d6306ec06744138b42042c318859f0c521ba435897130536104c067428784460a1a022c0451a022f6a022c04b008a3042727c75b0f6610ca273c07300da139a725c46f2a29392610495428a6f4edc29b91229c8f2fd42874e458b1a4e542c74255848e0b7c12a915704b11b560829106889b113436a4e43a7f20d92720c551000538fe16f963705c938ee2798c91184614fa140c2810d9d38e610482ee97af2f5c3ea4d6b823a36ac6b547b998863f747ce82fd1bdd18be31787b8843b150410e850c9c67154437b4e2d8ba60ba2715d17d233d12ce259841c85bb3f342009000859b0b3416e86429c5323dc37b4e278bb21d862ff876089fb0ad427e4e2588f23cca021c6650085388e26e8f689c37430c646428d851a165a685d1510c2a342a293c6d909d21144373880d22a2149a70ad0771c1314747624e0582361f04b594e0387ce2334b354c3b8bc2273a329c5e31761187e275861e8c0b194c61d44418c0a1102700c6010ded12f632384bc89c713ac271481d89d620726fec5e10ded37ee017845c85870d341614df58ce61144403884309ae589c8a64dc78e0219cc6e34df18bc237b634285d699671674659441f891a107a6f5d68d2b95373e97c8c0c84d709ac30085d88587429416192f29b8f11442ce84eb233e5ba46e3882101920a944218dbd063d107e20f96bb1b6501d6b6383dd00ea428c8998dce9bcf0bf49604de38faa328a6efc23d26f1376e87483d92b6645b26e8c68504e2177a4b9c66512e532b63428cac9b9f313cac045278a4e45326e5c45106e91fd63fa868a8c4318842b24dc7891a4524b484dc589ee4a8a161c13f261506861f7834d0342488c1614dc3892e125410f803087ab192c1ea4dc188a21b52310c7030c4136fe10593209b7b096c8a64cf78e1213d467b47638dbe1d8a6dbc32125952076246881c9b6b1a0419891aa9b670f74a0691a49b63084c1c1820e80330f6400c4daf9b5e3cfa210c06509890766495913b084100260ec80091e9d36be80184071f9d2c6665d8b189b5b09fc1448f9c9b5704740748de085874b741a682c30789302660485729907320c9d34da9810a01f42724d9d84be23da6cdc08f012a352a655c2bf0ae1076600481d8849b516488b945c83ab195c65541cf83aa073cb7341d59de207546e34009849a002473a4d99848e543a25dcf3509763c9a0b8c1712949364eb7c8fd09b231aa43a3424d839e072c75d423b849a08ea6c7cbf5254600c22d4ce051d7607447a741d383a616a47a645b78c9a) (ReplayFast.packedGroup 6 0x7246938ea303d63ba4088805d1fea01dc3c584df0936037202ecd271d463fe40f58ee9022207dc7ee81f51bde086400581c91996151c0be80831fe6041404491031f3a0c5417e88df00ba05242cc85290efa32ec8ca8c7d0f2220b41cb833d11961ec43e394d3173a0d72041c47f1fe5002e0f38ea301063ba40e4800b035202aa005c00b072e020c7748f25204a03460d8852c81070344005807f010e084407181d91e4a020c0da82d7222e142c45942d78a5e3fe20ecc0e304220604068807f05ae08640df8ff30a163fe441b9107135a59f2041c397010601fc038855103b21d8437942d7818e0842071c00b072e0b5c7518d2701c50b5e0058ff50422126c1cb85331e4a10c43b4877f09a235fc9ab82d71c9910c60058111039210c2299c11103920374218c78b17bd03763b4877f073e35fca6580dc873f06d49ab8e4c845f4d8472640dd81ba37ba068c0d1042301fc04384df1fe5034606881e79a4e002c1cb80e39c723fe2068cfeb01c63fe40e4800b072e126c751815d1e4a079c77480d11bde082c17740d19d4609e407580d111ca1e2c7f98769134e13447f284351afd03467518111009609e428e8ff5134e3f94623850b0efa39343b98211089603420f3c00b072e17ac7fc40e381c63ba40f58ff881c703746f78ea30936002c0e4811117be1e2c3b494cb189e35fa06ec1f51ff1002e7f98fc30542002c06e81e71e4a0a647bc803900fe021c0418bf31f3a012413c84351fca219ca02936f093612e4344967d1fee038c3408cc51bde03ac11794ed124a105421885910f663fd43ad853302b63a8a117cffb1fd6267c20b85ef2a3e10c206ecffb08da3fcc21a8fe480173f0c0f38f2500fe021c0418bf31f3a01241508ffb1afe002c06e8ff904063ba4117846f08da11a41cf422f84f201fc04385e52a123fca06ecf2502b60e0c751400b83ce3c946bf82991ef201fc043808317e63e74117827903923f742fb8def00163a8c1038ff88017072413c807f010e020c5f982a105323de47ce822f03ce3c946bf8fdd0bee37bc0778ffb02b6002c7fa94690f1e4c945a78ee88017056c09f8d7f01de0a847fd807f010e020c5f98f9d053209e406e8f7900720124285800b1fc917de0778f9d011a52043bb87af270d079e03f808701062fcc7ce81c90bee079c0d581e91bde19d46bf45f780fe021c0418bf31f3a3ba47e881b7037239346bf808f1ff2349c75181f503ee37bc7ee80e90bed312e6938ea3022204346258ee89a4f349c0f88ff89a4f05bc691d3a71fe5341e0db8fd09a0b52ec6f74c9b85fa3e741c282ee852b120414a4c97810e09e422c84151e11313e0dc8fd0989706a47264c478a16534c7264c139fea2d562c88ff6969f08047fc484984063fe2296ce4d044250fa1cfcff51fd63f94297945881bf039c06f4167999605a40b3815b02c23fd47e18ea31c9a550c1bf852d0c75065e424819707964dec0c98c13209e0e7c2c648498796065c15b8849046e0e7c8729191018e1c2c3a38d9106721a9425f8065087e38a25a6c08523d52d2e21f84be832f0adc1e580c7032e4cba59fc3df2d312cd634387388bef07742fb9480913700dc01c88bd0346226a0fdcd07020607ea57ecc0118d1146628f85191d99146e83f851b1d8521061ec8840958f134c40395528c2314a400142838dce184202dc28301e60cac02d936094ff39149f64a15a1d206141ed8c4f1a0926261548c4b0d761afc4d98de2928f1b74b6a4945888a49924a0c64b2afd20c607584d28f3b1afc1d5471d83fa4e7a241c3e910c6260c43a8887218d049e63290e50e3a2d548668ac716a61b7c4a08afd090620c450a822107b6260c3ce87df100620ac1fc840d081e0e641908b3f12fa52840648b5103c2078c33683290b32049c26a483187fa1a1c4a289412bd22d2c59f85790e2a528443e8b51104e1924336957f2532311443b846f02d203cc19392f48e3b2b1c8728b530dbe20c457e8483067e0f7438e89830dc6215c5a787c10f7617845a889cf167d20c68728b5307960adc8ae8a15069a494c1e1960b14fe06045a592d90e4315e4418448395fa29fc1ec8b53128e2d3432684830f9e1a5c4408b5521b6103c1108a15166a326c3a18b50890729fc32683d906420c945a8848329162b1a241c3a10c9a1f3c34b887516aa43a4383874329420ebc64d86f5192e35040c08a1509061c84a7d93a91089251e5a98afd14fe251c6238989064a2d449fc92bd14162b1c5aa85af0dc62d3ca2c8bcc9313311c1ec8989072e0e849dd8ac6988f17843018b5129de215c522d0c30ea6311c651498985521bdc6918b550d2e192495e8b51148a26245634a458cf21f548f2912f111e463c17f8a45169d348e4a38a0b00062d4264dd5df167e348c2c18b4b091a53cc53f8b5109ba000c1928d2521163fcc9b381031c4616441fa8afd1936344c5a9864523d9348e71e94f516a12fde1a286d68773473c1dc476589e618ea308c4510b3a1c0c275848d10ca2fdc3b288031bce184268ec57924061572684c649216d1dee19f86df25fe3ca20d1c6df1e520cfc0d1425d85ea09743bd8aa2909719b44254d01a15206648f78cef857235da25ac4b5095e190a675c15f021a4d5218cc62f06313356328864d16c1333e634939e9983114468447c58f8a0e42357c6590d5d)) (q (ReplayFast.packedGroup 6 0xae427e44778af2187a231c579137511763fa85ca8867192c218cdeb28ed0e7eae695ca872b178c25e4387900e0f54439811a81ef2c7411084f51b0e49dcaa1813928b20e1c1ca8ec71d121ccc11581a901ee1ab21cacb1d126e14747ad81a9183d0e1e765851d20f90db62b3835d8352361a17dc0cd125223bc16bc66d1ca90a0e33b80cd158d09fe32886770dfa15f4910887d10ea21fc3fe8807215e1d545cf8e5523424a4c392852b05f61b04b12427b90e21bd2131c21726be1bc2117c2a9050508760c28a1510ea4b8c2bc90f68423114482a420f8cd2518c8c941e78faa222c99341d98302537a0c5c22110ed05fe1f183db1611027e86285ed013d052632386e10b6105161ed924c82873d243998f68823b13cc10e40ff8e7e1cea05ad6c10e2502c605f8caa8157122c27140838a720e52033c0670106022e0e4892c8107019c6ff804f1b7606dca1f8da680cf37fc0458df700a638340288de9009e36ec2ea8de102b602ac07f80b11b4e0db40dd81b11a96372405a8083006a019c3c78de504f644aa07fc11d01e60b4c00540b1809e50fc6dd40ab84423782033c8950b4e013c6dd815b00ce382c2858e1d0b223862033c0531c1a02d401a85d5082e10cc3d9875b00ce129470e408b809e36ec04580ff016202ac6d340b588ca119c705850b1c3102c609e80ff011601440278de904fe36ec0ae839700a63834037806d00e224041c984f30a8238ec2858e0b1c3a11940a18d4b016a03c405887050015050e0dd8dfe81ff03fc6f2814305b237fa0a1c357004203fc6f2808b00a2013c6f4827f1b7605740298e0d0baa352c01a81431b4e05143c78dff059e002c0788c630d9e119471095111c15050e0a18de1036e37fa0a1cdff01fe37941cb82cf27ed03fe045804f1b7605741ad8da71bfe06dc0dd81b11bc2352c6e488451c3a366c472933f0f1615dc601408b8116385a071c1f71259022e0278dbb00a6383428e8e19072e1bcc036883d00a638340278dbb0a3a38640288de900da126c0458df702ba09fc0718e0b08ca105c4d3842f0fde1ec43e680ff06ae050c9d9936a828701446f48073112a379466488eb0646171467f800a81c701446f4804f1b76142c2228da729a61e143e680ff06ae0d6c44a8de481bf0cec00540aba60e0512045c51d0dde3862005c0ab1e4a349c04580df1fc203dc0058ccb045602140538ff281bf3fe40558f251a4e3a8c0d481ab1c9a35fc06f8def011a03a46d240dfaa263fca045c0ab1e4a037c7fa814901163ba40d580e31fe5022e0558f251a4e3a8c06f8ff502be312c0a18e4d025a1df43ca81490a2e3fe400585890ab20634270808b1a09059e0c694d5025905260a18e4d01563c9406f8ff51a4e33ac75141438156341c79240e381563c940828d271d46145c28e8feb08e6516488b945e81bf02ac792817d0016348a055cb551fea034477482211ff2521475180ab01a23ba45aa8ff50432332c0d88d93204a141c43840d3818e5012068c0d116aa3fd47f9847f16aa3fd406981810a163f942838ff701be37bc04a800b1fe63fe407195431d4652b4270879b0b121db486f9491280a35fa071cff71ff22d547fa80d30a163f9406f8def012a002c0b382210a2e14c42978ea31fd604440a1933f082e11943c585772485037e7f98b551fea002c665847f014d034e726810f26c21df43c4879516aa3fd4110800b19963fcc23f8ff9014e37bc04a818d0ab2162429881e681a303bc6bf800b01d637bc04e80de80bb3144a5e849b082a0302005c0e31fe601740688def00162eac0bf82ef01a237bc1058ff881a3034c774884901a63ba40688ea303fa3fe2068c0d31dd2017479280d11b25038e02e8c131e49034e02e8f250422034c75181810192083c07181c907f6052404140e38302032402e80d3041e16147518111012a0724792851711ca1e2c3cb818b0422038c0ad96610b020764665822f1f860aa475185172656123433d815b07ae03ac66384f304c60cf41c383ab1b5a1f5440389b305ae142c2978fe51fd63fdc25189a685af590c4684263999618ea117c37b0ec9034e069821181c60604064805d1fba326c10641d981c602540e48e4d021e084475181d90efa1e547fc818b04125b6a108ce4d00ba3c941088ce90f15084602e8f250392020a0f3c0831d45076602e822f1e49038e02e8f25156207243bb878d01063a8c3c080e307ae0bbc117805d1e4a332c6108c1281c7072402e8f2515621ddc3c680831d463f74069c2091ff1020e0ad932480bb07246938ea300ba1ddc3c694411a0e393202ec1c91a4e3a8c7fc81f503d63ba40fb8fdd00ba020c7ce80e31fea05f46f782fd062a025400594551546034c0738d7f18463fcc7f5847f09ca1144a3d849d11d1038e6f782fd0a2e057c28e93251fd61e443c787b10ef2515402f82631fe61714a8e408381c63fd4028800b0106089a071c05d0a2e349c751851d1fd6057c7fc81eb1dd207d46f7800b01c611cc7f940e3822207dc0e480e317ca05040a4c78b0f2e161c2ac84e081c700bc139845c81bb11dc71685d31bf501767f981c91a4e3a8c7fc81eb1dd2044402e8ff500ee1e3c3f587790f161dfc0fa8def012a011c00580dd08c6120423c84731fca3fac01d841708a6004c2e2899f045a09dc1758aa3073e35fa06ecff9020a) (q (ReplayFast.packedGroup 6 0x41f4026806700da01c4101858507fa3be4001833b01a21e8c845431987f622ea10fc21f07ae1dea10fc319043e0f5c18e85390bda0f6c44c45ed91ae5c1447495e329ae237c33a88e28a73087c18c83d9063b0f5cb8288cf02361cec48f83df1142160caf189230cea248218cc21f0632233c06f892e8633087c18c83d911e10c661eb8524843f0f5c383821f194a1a1c1598642813f027c29c8ca5043e2fac022804d00ce417424f81dd063a17b446189372bbe0f7418c4539808a027c026806720ba1c8417e831d0bda23c224fc04f1d950c7604f8045009a013c033905d063a0774765431d863a1c84026806720ba0bf429c889910de127a29cd5df0e420134033905d05fa14e484945d591ea0f7446745398b0e065429c88f507ba06844674539832a087ca58431d8e420134033905d05fa46e418e849f80de01b40388073118a226410f8ca517d60f74450431da3721c84026806720ba0bf484985811b6a23d4471806b2e1a233a05ac051009e14e204fc09f016a0c6402285ed2bbe1df44614319808a0c744ea40b5813e0114026806700de01b403880730baa02d43678974816b1754022804d00ce0f5c33f86050efe1c8424f877d116a193436e83190bea0e5c43783d700a2013c44c8391067a02d218cc051009a0c8417a83191131176e11585f6893f36d40268067093e176a3bfc8a9008a1df6026806f00da013c1158be68bab0114aef809f12ea0fdc0228721009a014c03388f505f241f40298bcd138a19cc026806700a213242ea8bd9118e4252390c0511f651b3e46280cd1b6a23d22fbc04d009e2f9a2f6c045063917562e38fb2813f011484987230bda014c5e6872307ae01143be888b110e201c8be809f063a17dc4ab45a180a64a2c841897b243226ba04fc7230d9d01162d085d50e1a027c3a380450d9f1c84367477da39e46844b247218e421dceb4d88a28e431df41eb8053179a250c45182032962121c02987730e424b9c027875520e61dfc4b2897f0cee164c70493ce8eff473c443875325e11df60298bcd0e1a1dfc4518581032a5a6ca5884870afa1dce4ad894f127e4f1c09340458baa1c3404f87470b4201bc036804504561dcc3bf877d0afa5a6c4ad477f819e17b64a185ec8efb01bc036822b03d6014c5e685812d3615f44a7893f024e52c424393c68ee7168404f87730d9d1dee1a692228ee716842ea809f0e1a1d1c022806f00da08ac3b9905907ba0f8402891592c9a233a3b9c5a100de01b42ea809f008a08ac2c0870d0e8e014c5e68721938a263c4ba845120ed1b3e4a18586808b011445145e5a5d62282022d62f032a014c65d825f0dda01122d3d4df239e1c84491409f8b425c1439986cf0ab2160c2bf87430b4e000c037806d0456014c04f88b7115222b422890751eb6164427045a780de01b4115970500a6007c00e8021004601344de96fb1176169c11084511e9217940ee8dd68d9f1684367870592861622367c5a10baa1ccc3a1858519765c14036804f00e61b3c4b4896112ca2574324939f1b3a1b6c2ce86e709d623fc3b1891e8d9f16842ea87330e86161465d839703925c140368053009e01cc367899b132625e49cf8d9d0db6114448289231d8250fc3bd46cfae0a013c36789bd12fe34249cf86df12191b3e1cb806d009a013c03986730cea261c9cf8d9d0db6240449086df23ee010446f832112f919d62288673091a15e4b4893c31041175687285d48c3f0cfc1b545ef90aa59722eac5ef0b4227243a397050e66270430f89a3013e230c2c289711316123448486e71b8217544ab409f80de01b4026804f039208ac04f461f80de01b4026804f0b0608ac04f88c28bef250c4c58051246e268c451819512e252c44398353138117be2d0805321ca1d0c5e689d51382473c44588071286262c2f6895710e625c22f6c8a32d36161a2f2c04f1d1117562f193b1136916862f285a1125a22a41108f648b43179487289710b425bb44ae93e9123e17b4029804f0af217540c0941d104a208c8d391e510fe20a42f7954f043242042ca45ef87ae428a2f6cc9312c117962d085e50bda17bc2fb8e4100a641e40268e13009e3b1c2a1908902be14744bc9661032a3bd22fbcc93133517be3a185a08bdb5c140298915116222dc4e9970b115917962d090e50bda1794844800129ea014c0278c91130d179687285a10bda014c02785470a8617944c545ed80a6013c76385170bda000c49c90788bdb42342bc94f5139117561fd87e88b4343942d085d50bcb15e484645d58baa17944a1898a8bcb27542468053228e13ac443917d114615940c087e907ae1d1c2608bcd1381168687285a10bca268a2d0c94321ca16822f5c3e92341168684685d500a6013c2f289ab12f2033c7639147110e1d4c2d090890dd2462c3e789908bab25c44ba85d50bca25842f5894312b917ae35a86dd0dbe258c61c88fe8bcb52640ca88a28bab25c44ba896918ca250c47f895d0dbe1ad449e89610afa44e449f45a7930e274c4cd45a18a3a41e229cc3a10b4114ce02980510cfa177a0e6c053009a013c0e640df8d1201b403882eb064a037a296d1e10e2d14a64e788ef06e913f62bf913909f61c242a896a311aa076c22d927689c3421c6c392772a86516470a44d1891a1afc3658d1c873b32341ce4349869218ea251c6650c86) (ReplayFast.packedGroup 6 0x15e42be8905215223ea00ec071003a008403a801f013e464449b85450af24e94491409f812e01c400e802100ea007c0c0802300de01b41e780c7013e12bc09e81c70a2a08ac0c98544813f008c85f805100a6591434e804500ea1abc49b854502364e942d3407580ea008a010c021004601b4039918509c9008600e8071008a025c00f808b004224dc48f88cf197a5a7c49188872cb21d4c3e789268043031c0118021056e0f2c8c8932f217e462a00fc0cf033e24dc2be891c803b01c40c08045004601b403983dd003a439404f924d23ca223c8c7801f0a66139204fc181008a537c489408b85660cc43408faa803f01144e0890d090615e400f407587a219841e986a109cd007e4c98195116d007600e81d9008900761e78071061a0e9c0c0804500a6014400f801d011604f404f80cf034e031c0e3807503d21efc4c5409f804601b4039913909bd022e04583cf004601cc09e80d3038d01d604f83dd29be268c03a8970813f248c6c5891e80eb2074b41407180e2064c0ca8181008a439403a80d1124501d603a893718b6169c4978533023501d61ee83cd1046027a038c07500e20114391858d030201140cf88a107ba537c46180df23ca223ca538910811701bc03694a880eb01bc03681c904560724022872300a601340278075033e074c1eb83ff214a011498786770ce2259203ac07103921c12038c04d009e01c4624808b00e301bc036807100ea418c0f4822a80eb01c40d6804500ea06540c983d700a601441ee89230f7e247c2ba892080eb0f841ee889924a62282038c04500ea01c41eb83dd0bc901c603a8181008a1c8c02980711162067c450906307fe429445b94df231e230c44390c301bf198c92683d3113d01c603a8181008a01c44a188ac80eb0114029804f2a9e06540c983d700ea1514491854312421b9427595ef123d01d60ca81812a9e0114872807501a3537c4d1409fad96027a03ac07507ae31641fb87d911e1027e03a897080e31b943f24045813e0114011806d00a60144026807301a2025c354869b0d461d144ea84df00e24c848c888f512760f644dd8917079e30f2038c045013e025c3a289d50af226ac4a1807081a301b40298073138a02b65e684e4813f01143a18097813e008a038c02300da01cc26f8067ad362532022c04500e20134033802300da01cc272809712e2577c46180cd10de23c204bc02300da01cc3a084e480e3250c011806d00e6137c011806d00e61394038804d00ce008c33f93b312ba25ec32680970af225e4649939b215224ac456892103020a94066875911be57744804097a76625ec326970512fe2574339859d0dfa0134033805300a23ed48418335012e132485f887d10720a9417c80ad11bd01c60118071009e3b4402990830a3a164c41587530a2e5c140368073013e025c26f409f80da01cc2724097a7661682038c517009a019c011806d00e615e403884e509be53d404b809f2bbe162204fd4a107ae4ecc33f85472af24e6c49590a90dae15141528181067a0ecc3eb91e50eaa22042cc81d10f9e22d204bd4a107ae4ecc33f85472e0a014c0278ec3012e55e49cd892b21521b5c2a282a503020cf41d987d723ca1d5444085990f9e088445a40718af2014c02780711d863b342c88e912e0a008c037806d00e6137c04b9579274d01c62bc9705009a019c011806d00e601c428f85210a3a34bc27284df0cfe025c9cd9241274a24ac152809f08a213242658bd9135d027e48f896311fe19343b14097932611444b0407180a6013c83f8591210a3dac28b802300da01cc27284df011601c40fb94a080e32adc458835d296101160228943131d011602289ab1a8627542bc85171aa10116011806d00e6139426f969b12ea0134033806f00da01c403988c5019a2f6c47a402380de01b40388073008a027c068802301be025c47a89752126038c10f85810bb6231210fc05320fa263c22890531389038e022809f01a2013404b90930046037c03389ab0b1a07242958d9f018e087c4ad409781c6031c02680e30936025c022809f01a2008c06f80672126367c2c681c918bd038e022809f01a2008c06f82650462038c4ab866323da255a132c045013e034401180df04ca08c6118893e84cb025c38680cf008a027c068802322ea038c4a54097808a027c068802301be099404b929511a5025e0688773008a027c068802304ca25443908053009a037c0338d2520fa132404b8c8f1145025e335804d00ce014431a93211a860c844ab8649012e1a3a132c045013e034401180df01c608c6325866b00a6014446b8fb320fa08c4190868f10aa42bc85291cf12c908c63358051009a441418a896507ae463c2e3939281c7011404f80d10046192c06f804d00ce014c02887210912349483e80972cd255fc07185e10b8e177447440978cd61bfc42b8855216642bc04b8231294e473c13283dd0f5e0ac2071c045013e0344026909300461c8424f864b01be019c028832106520c541eb80e3294e17dc7b4888b0a56056c4138d9f208655fc16c8245848a3e4a011c0231a86272210fc5772121008e4e8801f003a008401196fb043e32f44cd926d2d36254a10fc06f00da176c45d40d1808a027c10f80d10bee424c071905c81a3011404f821f20ba0c6484980e31ed2127c39080d101be21bc44c40d180a6)))) (q (q (ReplayFast.packedGroup 6 0x8848d1866d105e0a3440383210a0a39521c3c18b0aee192c43787330d0e48dc4108b1307aa371c08d418b90de1d0c24d84dd031615f4846418b83160e1c58d95c3199a28321c3c86f0e661494ae1857f199a1a1c5018a070cda0e1a292c18b0d0e2c2c3368ccd140a57f458b83878caa200c42b8e552cba03246db418b870e15f432880f718f6062c503438790de1a1c3a195fd070e31ec586449998ca2ad21c3c57d18f64bc4592838710f9107620e84990846143207bc86d09361494ab5857f0a52324c507822109ea137459c800301ee143c81d81b71ec114963288c930afa14940c58a028a530fe4a5045258afa194438b852d10fa151c3fe963d24ed12d62bc870e88bb11742928a6f0b7a12d453b918514f214a443a90af234e03fc53d857921ba29b2294c4b514ee176c53993b314d614a491045db8a4a29bc22e96ab0b7912d622e852514de12d42ded60314e112d625a80ff14f616f4324918314d916f62928a6f08ba580c53885790969149607f8a7b21ca29e437285bd14ee46f444387530a4916f68728a7901fe29ec29486b514e2117407f8a7b2d3629ac13f8a6c8a531b7c36e8a59187229ca22ed0e514da03fc53d85bd13b229e48d088870ea60ffc110845d14d614a43a385db23f64172294ca7927661f3c53945259e52149225ad0e514f1117607f8a7b244215f44db86df117e29cc52c8c3914ed03fe53680ff14e21c1c22e94a129ea1d0c0e68a73096a29e432686dd0a52161485b8a6e8a53162427988711ae112d63a0845d81fe29c453b845d13b212d47c4852598ca296222eca770cda03fc538848d0a4a161446a845d089229e426685791a1a200c35e8e2a8a4b29dc07f8a7114de13ac44884b59a5a29e207fcc930a4a276411080ff0a5212d453b873314da13f4537883b0236098c9ef4529896a29dc0e68a730a4a03fc39a87331a5a29e410c956714d6195c0fd44b589fa000c29280ff0e661b5c0a1c37b0de903fe29289d909fa03fc38394a114ee000c294822102863d4c26e872f215249dc6e28011090612d2294d4a114ee13f400189d90e0e4c2463091fb06ba1ab2292c9d901fe53d4292822120b647ec7a7452589fa53d453b800314de1b5c27a9139071229b4a7a8a7714d61c1c22e8bdd09ba29e4763851d0a5221c46fe445d8e7e38f207fc0ff09fa0f5c07f8a6d294229dc336800308ba1cfc53c86d7067a0d1452c86df1e52010443d84010f8e56ec6c3445d87ae528453b800314de03fc536866d23e61ce408d862708a21b9c38d8a790de219242f0845c81ff29c453683d7294229dc07f8a6f09d6224429240ff87ae528453b80ff0b0a13cc4ec87a714b23e24292ca790e7e149207fc3d7294229dc07f8a6d14f2224435e84eb1a1a30bc537426789d632ca11dc2670475176e1ff814b1ea517560c980648b7b052c65f45a787b610322d0d1a3217a3452155c119002206f2153c1c3038a05d49d341338c96572c42f875510ae45f4192866f091604cc8e9856123460a9c15584ef09e25a4a2a2c64b0cd649842a245678f821bac6c24545879a32c498685c910461ffc0b4846f0a9a08942b0967f1a2e204a2a1c3e31af514e64f389fb28ee2832299c16f23d50a3e00282df051e0e4a290c52b1ca9147e0b793a68a37054cac544e784420f6c20689830fbd13963248a4510ae572a265c8632d7105ce2a8817318d11326037880e895f0c94005434982d24bd200ec01d0691128e00e84a286db00741b64197803a065a24fc01d1a01120e00e8cee87df007447343d3803a391a1e8c01d1c4d0ee600e876084d7007413542e5803a0b921d9c01d2c610da600e8d8e86bf00742b34335803a35e2199c01d1a890c7600e8d0e863300741994311803a1c7a186c01d19cd0be600e8368856300741af40d7803a035a05dc01d0175003600e800c84cb00742de425f803a25ca129c01d12ed006e00e801a807f007401f4231803a094a113c01d161d087e00e822683a7007460841d1803a307a0e6c01d1415064e00e8c1a81c700744dc40df803a3062069c01d1385034600e8c1c819f007460a40b5803a303a056c01d1819027e00e917a812f0074603408b803a23da044c01d17fd01d600e885c80e700745fe4071803a2fea037c01d17f101b600e8bf4806300740184053803a0222028c5911bb1013e6b48d96809b50742b0848b024d0116335831080471c8cb1583b88043191c59b401fa1ce1c9200ed0e5004602d400e806d1382025c00f80210089007e00e802300da2704037801e80431b8c489808b11e257ec44390c328ee01d449b401fa74e01cc461401d816a007400f8021216a23e2010c6df004601b400f8071008a1c8c0298051009a013c01080750a8a027c1eb83e104be488c2ea8541067a0c544908cb31b22146428d409f8dbe1b8c66c8c792bea24747af892680eb0fbc3bd4021804601b400f8071003a01bc9d3802100e7011400e872300460144026804f108a073411087470d461dbc2e38e7b1b9a075c76a4071803a42d408d401f804601b405a801d008a01c400f807312be01ac4bf8885132501ce022801d016a008c036801f067e1b7c039401f803e31b44864071816a011400e8071113e007c1ee890d0ce24c3a038c6df067e01c4039c6e32c7d01b6036805300e602b2038c483116d008685a88a0803f) (ReplayFast.packedGroup 6 0x3634047815b039203ca0add04d208e0c2c75a80770f16410c3b48473060e5242060ceed06160a440759035082e3ad408890470a2e01a40da904d1b1a056c2528077284e0302148c0eb206a01a42a7904d209e14bc81c81a9036a3bb46c6808f094a0c1c255949081d7142c82780eb1b1a411c28b8069060a410c0bc847906163ad40af8cf10222023c03b878b0f1e1da43bc8291014e41346ff8cd72cc10a46034817503ea07dc6ff903101d22a8ca4082f71f4e3f440818291220611e4821430580d2056c0bcc1a91dd9056e0e4806902ea0c2c75a80f383ae52bc6ff40ef83563bb2075c1b500d303ac8278453208e142c81a9043020201a4236846520a226b481c406988a6411c0bc80eb1e86410c080847f00a609e428590350076413c04e830b1d6a056c02380690fb603bc24d94c3085e40e420a948881df114c823904308fe5014075cf43209a03ac2c8904681d7413c0bc850b0a0e40d482690431b1a12940e18f4319e2544c6ff94cb0ed61f9ca6190390a5e547401f952b1b260dec812409da08633c407980ef01d63f446c68dff013a331425884b906090c2e185904e8a0b06d46c64499864e1412185c30b208607c428f430b9e861264185904689331264a4281c08a43101c0054499893233c4724903118422632255c76b0fce530a24cc531208e114e7a1830b8b22413207ad035102e011c82890350a3a057c23480f50fe620442a640f581ea3f442348035181617142e385e71f4e4bd4a2b80e91bfd03d6234803501e20a2c97a40e18802002a01cc15702ba056402990051ca60a6401c409d813a03d4070830b27fe1372185c0f52c590c26a2c9038860f33c407490431bfe0a4e0fa80a680733e041498fa7054241440438075001600e413c81a9036a3bb46c680f119da1dac3d2945b206a0c1c75a850b1c96411a183ccf10a123092168d47123c61474605424585220222101c3731ae100561d0801482c712342758d1c809b0cc426e90e5226a01343a38163048a080c9368b38840743940e4833105d649b45e88b8f0cee0f74849905d234a0c1c18581f70406221c7d98e170a963da477c90c305a22ac41848f930eee32343d2931285a719dc2694245a1ca2dac5b68b45160a0f7433b91a5110e1d4c4c187cf159a03445b04163a26a43941908163048a21f443a8827215e43a41698afb160e1924aae42d385a61924aae96a116910b4e2218b6f07ba4692122c163226a43940e482eb06420b4c229844316de0f7482e91a521260c1c18581f711163ecc2a58f69104e0b441118225048a1a42229c6491e5231945628ad10e2655741ee86b70d7e4f2c42a42d3960e3ca46328ab282c744d4872816310ae21543a9880105a6114c5898f290931114e0e4863885a7439489a816310ae1d4c2558d251a52192c0e482eb08a64174290848921660ea48218ef905a6063c0ca854b1fda424a290c64b07ba31ac5c844ab8c9631ac221416386425974643959f02c5114e0e482eb0616152c1699042888719ac3368b9086130bac1d4904320ba0b4c185854a809b439419884dd03920cb419783212b860ff4afe804d06122dac5a98b470006114caae86910c8a2d8c2f085bf21c60b3c221821f1951114e5b5866d16ba123442a8801099a112422890a516d10c26190830916ee2e3c5bf92371042209cb2e8c870cd217843e08b8a86131a1c17583210912114c5d28bb9121215dc91b84eb179620848d391f30ffa201c41485970956183c864852b099e1124ae885df0dd60c246f944ab89120bac72a852b095a53a43278bc488a7192c336955d10ae21543fd880108a61484b3f44538cda000c3258489172a21cc72a8375176a14ac22484ab2ba2109cb5283b8809b57f4ae181c9009a114c2be86750cda311233ac57d0cea31ec4278c4510fa19a4413866316f519d62be884f188a21f4334882716e6198eacf8c8688a71924ae1812708a62d042bc84eb109e21f443a8827234e157430d868e88a71924aae88570ea63194aec8f29159101360268b51168a2d6c275848d1a3a4f0436f8cd501a22b32026c04d16fa31ec5ba404d8ca201349108f010cc5013624486510afa0bac43e887510fe1ff440391a70eaa2e7c295804d172621cc267928d176501362be865129e22e7c24491bf10a60134a7b84d30b2e133ca1d86730ee2114a331c6bd0cc603449e08ae48cc71b7435e93c1175918e6175904305a6152c06482d68a97367c2958e1688970d4431d401f8c961b9402291471116209c31c828b091219b440384d301da1334225804b0ffa30cc44387530afa007c4db89970a96393a314c87d111618a48de46618caa20822c0d265224e45922a0c4fb27a215042c083728cab1224336864b0ffa201c4138839095a3954178955c8c0b178c6e044578736088c206431f8d0a09d4852851b063e115c06d81928b4315dc2d045f78a0600c22f6c3e5091a061443c86c70d761b0436495708bcb0334192866d2aba21543da88012282565a2edd55d0a4a21522dec2d70a561eaa2a2c0c72c9a4494296c3310566587a292c701091a212a009c0132879141668b875a80a3014470743d5891615121c3ca0f14a627a48fb89fc851b127c495418b8dc647a207bd56b10de062c07b87430e7e2ce207bc0f721ca192c437873303161a1c5938577070e2c74ae18a0f1626)) (q (ReplayFast.packedGroup 6 0x43941ae87468a3f0674233451b8dd60ddc0ce86d706ca390c21e819286bb0ddc376819d06ba1d0c376835f181204bc8fe81928a0707dc87f4423892a125c23341598846140c0ac4505869e5652073c34f01cd0026428924b001112ee4dd8039079e27ea25cd64322c912c6909822700a112ae100852285071224141426f84de360a252c4ef00aa16ca251c32902490d0e5eb8ca285a30f740bf8a00824b134c26682d102490d061a1834088f73f2c2028f3a86830d04b4943b78b163dc2166c29700b1059625d82cd0806101c7e240518de6220c045404f809e14ac028404f809e0eda0b0c16102ca3d2a23cc19506ed052e3208635092e1254b0d81931b86140c31d40eb81d6052a20bc41713fe0f6c56144738ae20032051d2170145104e2bc83d484c746e4aef87070f4e0d141d092d11076104c283826286ef1b5c1a8834f0561098e3e2837683a31c2425b8afd273d01c60c08070828746e48a787370dba193436c834f06f6074441d86f304c602d42b585e1279a050a01ecbe1249600f2217c221085d11ae33494eb0bdd11a60458e3288cf064c36b446598124e540ce819288ab054c079858088a7054c2c0442f8aee47c4915441589ea361c0d881d082030f6c64c407d80fa040420a442987ba0f8422e43bb8776406220fd18f13f1086e10d839b081901163728044882f0f7420b40b18322036c058441787c627b220ad2ef2a8606fa209c38315fa1f441bc440987c6104a1eac6e719810f461e7803882470f2c01c40df8db20d3c09180de802f1a1c9618016877b0184287434b8cee107a1a4d29d16f90c7e09e83cf03890c7607b845c862303445d641c181a2291a051c1c1037e06ec0518514852325b493f80c7097e124c247829086170f3c57243098c6e08cca2b82e2860f19bc3368a5c859b12ec7fe84051f71028e05182cc810b1a247a240818bfe021404086851bda0f4422a827100610c1637585d685a3557467e957e858b12dc63442c3903648da15ec88b22c1056624b803082570f8ca53403782b2011c01b812a852b089c3594293836e00e2079c0f30a36429415d82bf06a2305a076c649091a19b44e7955d2d22134c26685930b2e0a2c076846906910a460c988b8850313cc5f6427d8d1236a213cc34f2c39097634291cc8297052cadf8a1084ab0ef412a42498c76141c37b423bae0e5c945b7422b8cb20b9a102c14f0061075e186963a8397462c222865d22e21314240936e80a30144708417b8b16426a0bcc5df27e217620b7c57707a9056e36e96cc82871404212414189121c0c15492b10cf62132097c7090a8104b638182bc824357742a2411184fa0972086c0c7063903d61a5831081e70fdc18f40ef8da2128a075c3e3197d03a624793ac81cf0ad411d40e187da0b0a04ec6711c0901a60b788e080c315542ab805280bf2b3c58385af1509017627981208077154438387650e86050ca50403980ba00e404e8f4280730174073904f007237fc0fa923b00d100e6060904706163ad401d851d2072145c02e806100be00e4729815901da410c7e886d52a3a42fc34485c5085217cc828403b80ba0c2c75a803b01c237fc07481d701de3632070d4e300760724034d3390072071201dc30b00763ad202ed04300ba0c2c75a80391ca601a4075903908e60304823830b1d6a00e4729810d02b2011c67881050daa137c32b849b01c2145c2a4945908b2547488b9035082a19f464b8f09085e190c02987db02f61e1c802812f051210241628fd081c303ac81c8473020a137c24d805d1bfe0c2c75a80391ca604340ac886b025a075c3c18eed0eda532c07040eb8182411c1858eb50a3a119c01c8e53021a4d4a02ed04f00ba40e482180c1208e0c2c75a851d19e2544c77680eb03ea4ce40538d8d08f2120407a40eb8072394c1858eb501e63d0a02ec0391ca60c2c75a805d01d63d0c82195131dda03ce0e5886a81d733c40fa904308e6029a02ec0c1208e0c2c75a80391ca604340ac851728b240d409687830fda017482140e183563632060d043018200e40e093a901c240c40fb904e81c3072423f810502fa014c045830b1d6a00e472990052b1e102414b80e08183413c060810508f50306a89830b1d6a00e47298069849250fa01dc03910d6394a01cc06902f201a4821810502ea00e40e4822a80730c2c75a81110076030401c9034818303041858eb50a16411ca388308807301a401d830b1d6a04448218105209e03ac823847f00720502075d04300d206d46c6904d094a0414060817506163ad4023815f28e211ac81c847300a60c1c64b403ba08601a43c587690076411c23f850b206a41340da8d8d011e056ca48403b86163ad40af80eb1bfe03cc81a846b0f262064821803b08e640e428e854c80770c2c75a815f01d637fc079903508d600ec3c78069208604140ba804700a6081413c912a840b01a4282815b860e413a079d04300d233c423c8293209d03ae03480eb01d21412075c09506163ad40af878f0ef21e2c0888069208604140ba804728aa0bac0758fd1015a4144a348f81052e014c23c8473206a40e401d841705a20a043a585c51f4e08b413b40eb86163ad40af877900d2410c082817528fe3e9c14a905108de0a2c1028504818301a40d4904f06163ad47768111052203ac81a851700d205d40609039036a) (q (ReplayFast.packedGroup 6 0x15441678b9700161004935810f0de61784a9f8bb129d22edcabb84ed002505460a8869d0d1a54fc19084071762197c9bc82e305c21ba40dc8f0682ab1a740198bbb005a187402b823d00662eec594802d0552054455040fd8d3a00cc5dd8f2910f61f1c594802d05522a8430e833f0dbe0d8c11e80fd02a317843e093790ca62eda07ec0570d39036634e8b29067e00b430b86df00660364935818117763ca444090db10f61f1c1548aa101fa0e5c2068bd506c2086411e81292a8206fc05e83d281fb1a740168033177618748b980f58bc2015a06ccb29005a0aa4550861d0d3a00cc5dd8f2910fa209c152861707ae476c5db887b0f8e2e04aae957f080200842f08bd51bbe2ec2019cb29005a0aa45508617054a1a7436f865906621c4c019887d10f621fc1eb88430f8e1d54b2680d904b656d429682e1170206ec8a68949172d00ce594802d05522a8430b82a5067e1a7436f8713130649ac43e882b245a00cc1cb839b0f762edc07a805b01fa2ec207ac69d0dbe00b430b871310f61f1c59482ad055e0cfc4d289a90f2e151c2a88b972aee044c276874d00261e641b1818d01ea088411d859481fb0cc432c86f70bc254fc11e852d05c2550405e81bb07a5016e30186f680671a7436f802d0c2e1c4c43d87c71652260c3ef833f24d61a24154840b081a2f5402d8360805b2ca401687c90faa20bc43e9477191a2a8434e8f291776036401987cf176103661eb964d06ae1a7411e912517aa180c1cb840301371bdc2a38598805b2ca419f869d0dbe1e5c41380fd047a03645dd86491e521d6443d88750f8e43a45ea836328ee32341cd810f15420f5c1ed82b3005a2edca75809b02cd0366421869d06ae0544a3b8c8d15420f5c1ed964d2312290c12d95b5224a03642ce8b810ce626fc8a68b5f172e1104301846882a30cfc34e86df02a103f6594833f0d3a1b7c07e8c8d02a31f4c8f288810e261f3c3288bb116be1f1c12940fd904e2ca41eb83d915420acc07e8bbb005a2edc2ce8150805b1a74324802d23b5054634e82b30dbe19a45c089bf16be031c2a98321008103f6550869d0a5a593406395b517022d7c2ce8673137d03d61ab869d047a00cc5d8864d018e065c2968b292c1e2a82016c66d17010096016802502a22c6205fc0bf052606d407a81550a1603f408284bf0dd2040c0db903d1b322abc0018294836b02fc0d4822906ee16220aac0bf05261bb4285810301fa04145f783bb0802055408281b50e8608a42c741b5955e1ccc0db902682ab02fc28580fd020a0ed207ac1a9293102fe0da81b7295603d428581350aaa018414986ed05ba000c3a18c930592055405f8c4d051d05560ba81b501ea06dc122839318a6005c0aa42dd85261bb40308555036a06dc07a82dd189a0a3c122839285bb0a4c55781b5036e4b3407a81b70aaa0a4c33e86ed205a141c0d4856f026a043431e82dc8cfb2abc0ba830c8c7b08ec1f08108884b1b7c35a429596b615e42f340f5836e0a5407a81750aaa0c3214ad4ab02ea03d40da81e903e6142c283863d0c6618dc31a88370cfa02bc41e8217052a109437686950da518f60ba850b036a03d434d847f28be523c113863d0926123cb3e86ed0da7064c124469b844e543a07ad4ab03ee00e455787312bb502fe25f83b516b6179c2bc90488037195c09e92c500361b4c07a80bf0d362f4c0e243ef8dea0fbc37847eb82a63b421caccaf072917de33a85e70d9e1b04484865c803b1c242fb801c8fd31ebc3474443a1ca110a02fd0e500bd0e1e87283868fcf439444d47e5a1ca32523edd0e519011f66872964e8fa3439490d4699a1ca1a620a3d0e5028d042687281088477439411d47a9a1ca1ea208fd0e5023d0a1687282848ebf43943af47c5a1ca240a118d0e5046105b6872816c8f7f4394b5447b3a1ca591a3d8d0e523911ebe8728b628f574394ab047a5a1ca55923d1d0e51c691e6e8728fa88f2f439478a4795a1ca23023c9d0e511791e46872896e8f1f43944b5478ba1ca23b23c4d0e513411e1e872899c8f0b43945e44783a1ca2a7a3c0d0e515551dfe8728a668efb439454c477ba1ca2c4a3bcd0e516ed1dde8728a2a8ee7439456c4771a1ca27a23b7d0e516391db68728ac08ec3439449a474ba1ca24c23a3d0e514811d168728b268e8343945ca473fa1ca2ed239bd0e515e91c968728a568e434394507471fa1ca293a38dd0e517151c3e8728a528e1b43945484705a1ca2e8236ad0e516791b468728bce8d9f43945d246c9a1ca2f12360d0e5171d1ace8728aac8d5f43945c846ada1ca2dba354d0e517a11a868728b388d3b43945de4675a1ca2ee232ed0e51795193e8728af88c8743944fe4641a1ca2b7a31cd0e515cd17ce8728af28bdf43945a345e7a1ca2daa2e2d0e5150916fe8728a1c8ae343945ae454fa1ca2b3a2a6d0e5160d152e8728b688a8b43945d74541a1ca2922298d0e5154914be8728b848a474394576451ba1ca2e6a21cd0e5165d0f168728bc086bb03c4913435586ba1bb420a42e58e120acc6e182d5062d0b061a780ce80e701cc16082e5078a125424b835500610d7637692770dae0d7421c834f06a2119c0ce82b086bb1bb46c386d70a46146c1ae87090dda1bac08c84fd28b214bc0ce81a90a620d3c006453189ba32a2297d0a92962523431685be8a47) (ReplayFast.packedGroup 6 0x6f40b0885b06ba02346ea405d870a3c346b1850900ba070ca5b81c903f208b40888dd4851b19446ed96c484c7143c6b981b106d9075e1cc828d104e075c13187ab0e1e1a442f087710cde59748c585be8733075c13187ab051a209c38787710cde1504323868e851b1f541318771219a1c8463294770c85098e86687210e06075c387828d0b7e55ac1fc87070f261e5413185172c0e005413a8747050a0294321871f09160cfc2ce86550f922084417922b0b2e18f42c986bd0d8613c411183410bd211321a0d2f526a60e641b0426383ae21bc387828d2ad60fe4001826309ba16241aa84150c25098e0eb870f000628dc437828d0b7e0fe41b88747014a098c6c3871f2a86159a146c28d146e1c1c3438765055b0d441a784c8851b0a345918746851b156428b876683af075c01d858929e9075e0eb867f0519075e0eb82ad146e15fc9529499035206c46a942ad83ae16fc3a180a504c6272c38f41d7814a34d451b85bf091219fc3a185570aaa075c2f085fb0a6e1c7a131d2b704af178407e417facaa222cb0b40958c921c644cb401f814a1a242c7801f146e28e437e864919ba28bc89c812709ba15f468f86550c51007e05280950d721aec12b913902fe1b7c00f8c6513fd007e00f8c6513dd05fe336817e84af025405282570e4a1d1c2468575278e0a1438f8c650c861b84942854084af025435b80a50dba1b7c12b8c6513ea27fc65a89ee84af192412b91471486292c276918b10ae30ea12bc6491116221c41384ed139e4ec451d4095814a095c04a8d09148658ac44387532da902563cb866d0d121e543c987250e8e58ac37284eb091a222c44384e3100e134c2668c65012a113c3218aaf1a7e219419f834084af1a2489c84dd016505fe39285bf2c56192c2449709111620e438f8807104e435c266868b0ee211246f840b38d122abc84940a582fe02cc3bb8257144615e438a8875069a02949748a2c84af5834059417f81661ddc36e86df144a095c4f840b38eb228b450187770166277427283d9145207343a18a2504c61934a4589f081671d6451680b30eee0fe4ab5886f0a52162451484f506aa05fc3248e410dee27c478085e110fa209c1568a272d0a42942b3841b2a861442156cc7f1646284a059c759145a1c1c3bb8a0309e602cc1eb83d913ba17f49eb868713e2288c36f833f0af212d438a91e510fa21d48d392bb07521d9401d84a706a228a43248275144e16743348c410992284a13ac86f04ea14ec2b340b38eb228b450187070f321ddc4c1882b067e1b7c2798707114e22943b284fd144615e425a92ab13764ad48f281870312277443e83ab0d0e1ff430b8623055a18f468e84ef0e9a1dac05984a706a21324b3f8a128eb3280c3bb83dd00d6288c3ac8709052a1e662fe89f08eb31c8c3bb8a210b1e1b9489c87291426221c32888ae814b42bc87491cf2d3e5a8451389dd014a280a2cfd1cf2d3e167a398c18d00d6221c32d43bb87761eec51f8c9f14510eee39180eb0e4e281c1dd89e08e4f063464246d393be0294519469b81fa1bd43018aae8cfb19442be8c3e8ca7220444790c6896b209444084b48c7b08942cb459587ba0a522b7c677279d15360c083768a0f0f64afc411f8afa047a27fc94906bd0ce619c921c858b1c2409b82c481df13fc03780ee89db15e48be87532d3a467a234ca5d14c21dfc65e8a6888830df431d443d80723abc3998eb288071b9c23b43e78dce18121ddc679052630dc43a86b70e290e4e2d2843525990b7633b91de85a34f4c91042959306221c99391dd218d0a4e15483e70cf21c9a009cc8d081a0ab41118012831b45f40c6428f8c46049213bc6c70ca9091e0d581ad048d01fe03f810704ee1ee200bc017048d09166328772836b1b7c36e8aba82ff12dc3d3858e82ab01bc26240d78a9a043c58481b505a228040bf870902aa2c141108245024e46d4443888f0ea6436c3e7840d16020e5c1bb8d2b0c06016c0ce850b01ad09160da8a01021e2c24122929d15f509160da8a01044215340878b0905a205545828887111e1d4c86d87cf081a2c041cb855100b506d623c817f82fe2bfa0c6c753096905fe0878b090a9a32f457d4155821e2c242a6864902aa11e457f8cdd15f505560878b09140215346328ab30dbe05fc531410f821e055457f867f0e861b5c0c680fd1106155c0eb418d839a2c0457d8743036a049c2a685e10bf6046c850883f1066050a0aac18d140208842a681550af22c143a194a1039a0f5c580928b10fe22043aa90db238e151c97e86f4836b13f457f815500762c120c6c18d19262bfa087c10f160906362a6818d024e13ac57d8579233e208c43f8155160a07349458b00831b16140aa94f51609043e632815515fe15343248ab31e5221f4413810f140257f40b3d5cb08b9043e2a68ab31e52220486d815515fe043c2f08221167e1174b03800301f90556632854d0af2246448d8ab31e5221f443a887f100e209c8d3875501da2bea0a8c10326cd043e794887d104e273c57d40fd8dee0d5437840d9a4ee10f405a4033a76210e2016c02d18ca2ba2016c357005a065c11d80330796353a019c631005b1a740198bbb1e5221ec3e3887d104e48b4594802d05522a8415682af0c3a185c152833f0dbe26944d4879701b203f40aa8bd5072e0e6c0a88aaf0072))))) (q (q (q (ReplayFast.packedGroup 6 0x124354870f010e061486686a0810f1c3c36780490d52433463286a10e6e0f6c92687d710465af424686c080931b3c37286c1009219dc8af80f10d66020c04393c481e31b0402480f10d4219dc36786e522be221c861947718ca1cda078c0f103421c3a024c72307ba0122078d0b50d4219dc36786e507c6457c443917d010e5af4060c3770ce9021e244848d0bce42a433a40838d9e112422890a50cb901fe3f0881f0aba1644206403d88a219cc08a4009a612002201bc48b091a2d22008cb35294200dc0058f4703ba2cd4a50803700164be400880830e0e000c03f8afd146a47ac01e40378022020c39d8b352942348401b8003010d00de00894a101062cd439d8037010f2a5c03f8a3507be03341108f5303f2381a03fc6cf00722cd454b94d7172612d48f283cf07962b74a3b8b1a806f00440418b35064a1df446c88dd0c9200dca6b8a950af213b442788031056215c0888874806f020c01c84152c450046008803701822cd4a50807f064a002c07c936680ff528459a8739018200dc008807f046618dc313808702a24d2a043c4af1e8e359203fc0c1166a52843dc8f471c2e417417e8fb2802300dc0418739294247cc00880870c6a15642bc85f7018e072c4e3971b0de10046a508b350106030403f803725a20044043908308a21b0456b90cd096a2c448f29476810f00dc00894a1010e11445be84150071021ea508b350106030403f90550182020c39c8b35294247cc03f80f100163d1c83e407fa3e65194230845f005e021c7a282350f7100de39c8637006e466401b94d70106000c00880c10e722cd4a5091f30e0e151c03f84dd0bee042c1ec905c82172c942098b1080ff18d431380c7084207944e38815069e01fa01bd0cd23e6020c10b800300220304a5081a5037a0f7c085803720a906f605283d90421042ea50873901820044041800323e6085c0d296230c6a0f7c82a845103a22b5c11084e71ea60e5ca6694e1021506965888a0d08a206f2008d1f32942020c0d2800317121cec59a8707045a00442ab82471766160c634803d1499091e32e95d918f619345b3918b177d004600886f2845b47cca508083034a000c32e80390a8e1ce431a8b350dde08b400582ef05da0b240dc867d03ca2d9a116c65d217e0a7c8a581e524da2d9a0d2cb3529421bc40d2800b217e07760a88d64834b077437886f501822cd439d91f30e0e09540d282f305ee091c116425586e60e141038c42848f091c28e8dbb1d320ba4765802729fd091e70c81f9080a3daa116cb350e7247cc07841f983ea4c220eec0c101062cd4a5091f328ca118422f935f005e1be4aaa8f450f7106f61ef905481e3189c17982f71f5e383466283088183020c06080030e72199c59a91f301e20f440de927d02f906f63c08a6524fa015a0bec5371a164282078cb3501e2117404180c100061ce4333873b23e62a340be92d114b90696923905482fb000c93e86e70b3a1c343248707067e3ca436f876310fa11dc4218a8b0b96160c57e851881e3020c07883f52c4503c60cf92de81832cd4a5091f315522a3c07880c107821172078c6b3153a15e41ea92db0b45030659a873929422a3c8f98aa908a21acc04186270e76160c4f38ce5199a41544928a8281072cd486680f108ba030439d85850e4605f4023877b007a03349848e1701060fba0bed4a1166a1ce439d85852bce433406080f1034a199c324817d014a281c24684ed1006390425c41a5941a1a84592803d0af24c245f140f1abce1cec2c28b3529421c8c078817d008e28fc2bc89e719ca12ea0bec0c10e76161459a803d261230a40d4894882c31c8c02380a50fce19242bc818d0e2e2624401882b10ae21d444b8111a34e03b2078c0c123e639042c040c18e76161438382028093012497b86a0812f35bc832408f8a9e15dc31c408d8f82361460083b880e7069403940118022041423f808a810746e416440118aa2020c37680110b1e424a008c5510dda05f404191eb0022588c39c84f50c6a091c2b940838dda1bbc4418229011501763e8845d07c21b52024c6a907c21aca01bc4510d810046376801106f61b5c2a881050452162484940118dda03042a880bf070606e40bb817d0a06004414e800b1c3e3b4c7348fa51b450046029847f2125003e1aa80112d5900160078049006e00140b28d611e323a0471780f100721bac3768f4108f60a2c7cf4049806e003c002816518e6358478c8e81006a03c401c86eb0dda0d547a0847b02320a2c72590cf0ed63cfc0248ced1ba63fb476b404983ba3f4a023c1d70e4900de0b28005001e3c6401b8d61008e3f4c6e981f90385011e00780051e3200e40b286eb1e8231cc1aa803702e20e141bf8f0b0106025c0e182f31e6e177442d85c7062a279201bcc7303920dcc79f400f800a101401c81650dda531423d4005801e05949508fc519c2362401c8035006e001412a86ed205205a43758355205e0aac145846f06ba023c0468eeb1bf23fb481640378092011c7d083851d5d003e78d8f5302ca1bac7a8828b0dda3d2c1aa8d6301e200d40078c77000a0b7c02e8e83008e057c1ae808f011a3b646ea8011006e09547f68f4e806f003c1ab836f006e38c202ec16506aa1bb437583a102ca0b7c0028f1b1ea20a2c6b18035001e31dc12a83851e1a076c024805d1c62) (ReplayFast.packedGroup 6 0x37c43a90af05262a7407991cf1765008e0498b9301be21ec43a880d215e03e459286db09d243345dd86e5004657ec0708a9c81f3024c07c818101be220486d887f0eaa21d487483af01fe2a74383810b2b4a1a1c1fe88f3031e0804264804d259503fe01e94df1775025e01e87cf0e262eb4328809681f3024c07c90cd164a037c07f87530126037c43a90e90fbe20ac085410f807a1d4c4c187cf06222b92085c093147e08845c9899513320f6c206840f02220454087810a822b024c19185892b4904462a48598821f1c1c0ab815d073631a4185843c82170a243ae82890f861f341ce82a9065503fe43a90e910fa44bc43d80f9007a2e4c1fd8b7d219a2c9407f84f70a4e2ecc341952f02f22a7412d82730cf6328c15483d9060601b435f80c9051a53745ad40ff964a2df443a90e910fa1ff4383803d0f4e2b9436f9477153a1a1c479863b06a213245ad86510afa1224599926e81f300f45c98bbb01be21d485790e9236a5a8451f81a11649037e01e87cf18e22eb404bc04916b5024e01e809301be28d404b90a9199a049a060c87f0eaa468a04bc18101be28d401e8221033e2c6ca6f8ba716ea025c06040df832a13d401e90a916062abc26e926d024d024e23c80932c1a037c59d84f50e1203e45e380ff18fa2bda07fc03d0f9e21d48748a5507b6153492640f994aa0f6c01e804916da19440688af70dbe0cfc2a6926a81bf00f42a180df141a257c4fd8cf7149a31e40e040df807a46d444387530f9e03c406f90a900920604a6f8b2c81e300f427a87090ca21c4c36f8c7d06ee076455f40df807a1d4c3e78b0516c2257c06880bb959a01245754093807a433427a87a7017627ec36f809309ba286c2be926f0a8e1382049c03d141a0cfc36f90a900920604523864d24d62c8c04940bb807a433405d82211986037408740bb844202ec060c03d198603044378a8301bb42a48f7851e81830f6c36b8377067a0d3c0c080df016a0eb439787330fae43a43cf87dd03c2103c064832123de4b2c54140bb87b613d43d3803d012e1b5c1bb8ad7069e02d4a45865123de2d1204bc54d21f5024e67280ff07be2832043cf3305920d9a041c66503ca3894262406f8ac250742468b7480930124034d0d104a2097c9cb4049826a4344128806f039500f6043870f00d21a84024867501061aa401e86b321e61b0201ec3f90079020e024867500d21a840418087807a0fec01e80690d421aa4557803907ee1acc30f83cf0e6d020e875870e807b01a435080490cea00f404180870e1e0f6c0c282211db239bc7754087810e00f42a884f3007a16140a9853e810f01a4350803d0d522abc1ee80390aa213cc7b780968107020c3878087030201a435080490cea00f404985850d520d2c3604093a05a06b42a88d7c810f01a4350803d07ba0f6435495c30d65020e03486a1007a0f6c1108083129206a479a408398ae00f2034d0cd010642d40c080690e1e012433a86a907c60f344118ca7032e179a041c3c901062abc01c4083868e0a0401e4069ae1a00f2024c0490e1e00f403486a90d82021c0c084b70e6e0f8c94e8887218649340414087807a1b0403480490e1e021c9ca85e70d524bdc14186b2810f01a40248a7f00d21aa401e86c10cee179c024870f0d420fa4043888b100e395406484dd0e122abc82e85ab07121d92043c5eb0d51020e0cf86a080d313f401e4049ac0600f601e81810d9e1b0403486a90092362c33a40498092067c01e4069a19a0126360803d03021b3c350804900d219d424693eb1042207c412882323ca223416e86a907f6020c39b833f28ee0ec435982a529e61a1cab58df503fa159c32e408387f600f436787a70a4e197438e906680d3065401e40498d421c3c1ed86c10d9e00f40c080490d6601a433a843709d61234a9796bd0cba20843738d5b0d521a1c1fc82b31be901a602486b30d82020c38786a1007a0884034858f155e421423a952f08c101a61ed86cf007a060443783f92ad60d542b487a70e6e49343ea87d710861e7c0ef813f0ace08e46de865c80931a8438786c1007a0604b7a403d81820124354808707f60044043803d0ab2012435483fb00d217dc3e085670bfe093c0a6826900a501a604980490d5255ac05d820700d102ee02486a90d0e23cc1fd8707041a053c264409380921aa4ab5855907f607c42b385f700d30124354868711e61c1c264811909f2532201ec0490d52021c07886a107f61b3c38386b307b200f439b94770fae43a441187dd246e179c03482190452103c2068321072e031c35889c7021a576c0db81f103ea537405d406980921aa404386c10d6603c4350803d0e6e51dc3eb88230d9e48dc2f387d307b212341fd87010e0e25b408c80dd005e0d3c31d813b00d2149c6be80930dd6197439794bd0bad03764b681290d661a8439b94770fa61f1c3ea833f0d8219ec15480490d521c1c03781cb0d92166c370883906c619140638291047a13147a39459066501a602486a90e0e04643e986c107f61b3c1c7863b02760e34124852709ee35f406e80c70cba120c10396dd08e500f602486a90d821acc33d80f10d420aa41ec83fb0d9e13ac38383450f4e0e849cf8c75027e096c01e865d20ce09cc03480f905fe1edc8be92370bce04f4af6806c81f30c841e7816481e3012486686a8810f)) (q (ReplayFast.packedGroup 6 0x744eb89f32c0e4e544ff80a504fe27ba05ac46d0931011e384814b042100760a48709008e075c00e80b50cd6056451b84fb0aa206f413d40b582de0e9c0eb801d07fe0524057c7090846084200ec16f015e190c19f81490e12011c05a8355003a0b741b58770803b02d41cb816f074e0074057804707ba0524384866b05da056451b84fb0aa203f460484a7184a17841a8837d225a0b94342871e816b02d4023866b02b228dc1868d7082b302bc321804702de052437280e38a9a001a05ac0b503ae052438486f71c6605cc1c7858f058102d60b780af0c86011c1ee85e1036e1c7c37196e50b5e096c18540af97ee052200ec16f074e052438481d701c6190c1d0834518fa0b1496783910a02448c28280b5003a05641ff8313061e02f4057426389ea098a071c1490dae05bc01c8047069e0d4418680e30c3e1dc2186c1d70379038e0a4870901c608420b7c7212c1a0526186831518ca011c1ee830d0292075c321861f03ce1dc442181f90e3e13cc2a8816b045e05bc1c1858d2d4505be023830d02920f740f388430c86187c3b881f90e3e1b8c3a3833f266a13cc2a8816b045e05bc3388db3030e0624a90922d00b61bdc2a085e118ce097637084a482df0c3402385cd0b9e17841c186f682d7096c2e685cf0bc205aa0a4c30d062a011c1ee81490b7e05bc3a34149808e19ac37f8311063205243b880a52342222c44390c304ba1c8415494772c26190c86a854084bb18c4186414985660c6418880470cd602948d0888b100e209c0a4871f29d21f0485285410bc21124323847109ae0c84064825c8293011c18c91a1111648b41868551128a05242f185408633011c1eb83dd25d61c8218ac6310e410c463a3848d01490c363a38047146e0c342ba80a4861b0a14186872118ca065a186c747146e13ac02386e507ba1ca4444830d18ca190a186c047146e1b9437f81d7067e22ac2a0801f040d05262798c65128a190c2868541084e0522185c22f0ee10c262ac85790b1a426a011d64b004502ee34480ba86071a2491c40878d12021a00bc689002d016e02d802285ff0e4c011401b8036008a17ec3390045050e0a1802285ef12c401142f38b4a008a0e5c689039508ae1158022807700ec01142ef8a52008a176c689070d0486090802285d314b401141fb83f6008a16eccad00450b2634487e485771a243ed42ad8c5e008a150d61900450936126802283ab0754011429f8d12124214ecd4900450a4ea2e8022851b4804011428b9b02008a144c33500450a0eb1d802285030c640114275861a008a012c025004509968d5802284bf099401142558d125c6a123c68924b508e66458022846308c40114227844e008a11acbcd004508ce9668022839b0734011422fac9a008a116cbdb0045034e0698022844b577c01142139256008a108c8fd00450836a7a8022840f4ecc01142018d123d1a0fec68925f107e63dd802283e31a248dd41e59a56008a0efd4a10045077624e802283b71bec01141d9a312008a0e8d14f004507063018022837b1a2455741b78bf6008a0d2c74300450686352802282bb1a8c01141578d3e008a0a8c6950045053e3408022829b19fc011413b8cb2008a08cc65700450456305802282231824011410f8d120cea085c3310045041626d802281ff0cdc01140f989b2008a078c6ab0045002600483ea81d3192483840bb9e6a320c813407d820a01f201ec2bb0079025e1fc8274811f047c047409389ee03a2041cd6b0be101be33d822e807b009cb0d40258cae130a011c03d004a008c2bc818d044220ac2cb40498af21c9a012c02500922564012806f0aa24992037c02500de2abc6b8406f804a01242a884f3155e536423e82a1043e054c8b2841b08b6143c3fb806f03a634c464485911a7501be0c880d529b9012601e80230af2009427984b523ca01241eb872714aa0fc43d383f90a71012601e8023031a029465e8a550e0e200c25a91e50af213cc3d389fb256a21f43fe90cd141a51dc4f386870eca09d42538351149a13243398a1b1caa194468d4025804a28d401e802318f6286c0248a470c9a1b7485b80a4804b01bc866802480df0094011803d0af201bc4c2898116ea2c6c26884b50f964794041865125e246fc66193c110fa151c111822509d21af427887fd29e253dc213834125722b72041c03d004613446518a970d0e1c1c0938049173219349e084e9055a18ea037c023004a00f463d84eb0e0e15e40498b4500922e0c36e96ab1a3a21d424391a707f601bc00881810cca031c93f8083102a06fc26293452baa084c284850b087e22e4a2c838b0e5e131c0ed4093807a008c63d8163007a1b7436f8c650175009655780230ab200f42bc8d508047008c012960309fa024cb06809701e22cec01e8aaf01be139a078c03d07c62abc110865321b6038620680df872e35c204bc03d096e2bdc55f8863099621d407880ba812712dc4fd809314aa18c401e8a0d0a860a52049c03d096e27ec2bf956b219a44e44f38a0d0a0e286a012c0230c622c94012809312b22eea012c0230c622c9451f83db09e6043c44380250f4e0d245dd4025804618c459283db021e200c3ef803d09e62b9436f809710ea43a4a3b8c8d153a187411085a7081e0e5c1908d71155e1c1c34383f912fa129c01280c916fa132472a8b5a8127) (q (ReplayFast.packedGroup 6 0x11a2052c42700d208f406e86470b6e17cc05a86692af616d204fc29b04aa091c052809f090212fa00bc017008706f401c401f818e259c08682b5057248d409a83d3038a071c0c793a8802f01a40638e41002e007c16f804305321bda00bc0ed1c8237143838197018e1994081801701ea07146c38abd03d207ac39e40f5818e040c00b870700d2199409a81a909060b9c8928297059a043c45c84bf21ea0a9a076ce411b8a1c1c0cb8069018e19940e381c30556043424182e7265e449416680270dae22e40d38837097e080425595c481bb01a4291890b120e03745708579109e21f443a887f100e209c8d3875501da2b52034c0c70cca01a48688445026a09440aa40eb856642943e085d304d22fc49c040b58be6178c29140afada617449f08e80814b0a6c67140958e6600e2038cf691c2e3b2c77c8d671561019658684e51515011e06b84e514f9007e33280c71c7e16b200ec01f00ca08e400f8065041a00740e68047141200ec3e7887d245a16240d281430dad0196052801f003a011c03280af140a154403887c50af237142328a0680e300740238065014a02d4504864d003e02bc502855109e6025443e884318ca27b436f807101fa06dc08d872b02d60f5c11780ea80e3011c00f8071003902d6023801f015e28142a8801d0382081c07e87c500e1019600f870b016a07040f28207069a18c436b80651172162c14286f71cce05c4a1f8ece816b029400e8c65069a18c436b80b513ee28ec2128a30816b007436e87cf10ea42bc8e7969f0b3e1ad436940a5803e00740238a11069a18c436b86db147200b42748c7b143e081c5258cb70149007e05a90cd0c62007a05ac01d0c92319402389ed0dbe02d450881bd0cd65b34502801d01ea536205ac047016a0c7406b845d0d0e1c1cab583f9164600f205ac047003a31944f68f2910fa209c19286492aba0292057c09510ea42bc02386e52bf6473c22e81f90235025600e80470f9e31c4504820701ad01c650383bb0e61011e0578047012a02d4038802c816b00742bc858d1a65025604a80af037a011c00e80b5148604dc3b28c65147227fc27584b50dbe0cfc68e91e5090e328c10889ea826f00745218579067a0d3c1a8834513fe4ad443e88750ffa201c8748ca313d6053c10881f90992121c52880a5143e19cc269865101df14acb3f40b5808e01c66328070815f011c00e8707015e02d427289e107f255ac343803d050a213c43e870707f255ac343803d142e0a1400e86fd01de28eca748a3d0b3a052a077c01d0dfa166c0a5403d901e00f42c48493091e03bc0e940b5834a0252057c095003a15e425a91e5015e02d405284d10292275c09b92b48293029400e81490d7a4f0432482ee8293025400e80a509a202bc05a84b523ca15e438a813790ea469c95d81a5091a00740c688571056200c2bc86490fce18f433680e901a7088c09240af812a02bc39983cf0f4e04dca33939e815f025400e956b015e0d143d384e9016a02949e0864d0c92034c4f140b5803a12d48f280b4815f007425a91e5015e02d665184d1014902be00e8095031a215c41588032ad615e4449889713ae4ad443a91a7014a03b40d24095812a011c057962307ae00e41e7886f016a05244eb8159003a19244c480a48293011c04a886f003a00e41e780af2c460f5c05a86fd0dbe0cfc0a489df09d60564b6a887b2aee27942c4928082b316240e8414988c6007205ac01d13ea2784a45864d0c9228ec0a6825e815f007401c83cf012a21bc023801107ae02d44fa86df015d02d604a8039079e21bc0b0803a815f00744fa89e1067e51dc4dd948b0fa60a1432687c704a628ea04ac04707a201c45218309003901c600e83dd00d60a544fa4047812a01c400e80471e5221f441381bd014a273c2f094d9003d025600e8071008e3ca443e8827012a581c00180a504ae273a04ac071003a011c794887521d251dc43d87c7185a220486d887d104e1ff4324833f0dbe225c04a926b191a060430e862308ae02bc85489da815f19242be965d05a212a425683290169025600e8f2910ea43a4a3b887b0f8e21f44138649067e1b7c052955d2afe10042f08bd5047a02bc4ed857d012a109ca0085c113c502be190849f22a9011e03880af008e0f5c0ef4047808e00740a481590afa276ca45864d039a28620acc01d067e1b7c2a69268808f0fe40234149829a0562057c071067e007436f83a7015e08b453f80eb03021654935864d2cb2292a057c071003a0e9c05780eb1306221c0a491a10149052600e8a1f2bf227aa038c3a7003a05245fb807113fe105c0b789ef0ca231c434b887513ae42bc0fc841e82df27fc1168a7f13ae06045784071827600740a682ef039a275c4fb80a5055219ec3e78bd910ea121c8748071075d056624f82128293052400e857d18ca27bc27290a913ae060459194df13fd052600e884f10fa21d487481730c3a1864335866f02b205bc1eb879d029105ce00e884f10fa209c32495cb003a213c43a90e902e6052435f854d075905ce00e884f10fa209c32483d707ba05bc4eb8159056616748ed89f882df1c2425b83cf026e333a0a4c01d109e21d4874887d217205240c083ad0d8a57d46328159803a1bf40ac4149803a213c43e86fd029224f4632815993ae27fc59189ef02971954052414998ca) (ReplayFast.packedGroup 6 0x43ac2e2857103f2152c33886e301c5039602f801d0e4603942e2925307da4bdcafb81ad19e618c42c540e5869a017c00e83e304424b64446879f21a606040f080cd0bdd017e02f80dda2ba035a02fc0dd024e1b9463283a707ba017c0fc84790a9615c426085ee81bb31942a7970d01ae0374371854b03f2187c2e240ddae1a035c1ee8c650a9e16bc2e2814f03f20fdc2f787d91116221c40390c302164b2c64680c90c460b4a067c3f7045d03061928c2b0b8902fe0fa81f7063502ee6df822e814353642c740978e0e1a1c407403d8902338a01dc72f0e6a0042017c3e30091005632084510be5003e27a8f6e800b0054632800f000a00740178f291102436c01d83df04425a6201dd0cd0e0e00ec22e831d0d0e0fe4ab5803d01ad00ee0178f2910ea43a400e83db191a187402b85e109ce0e5c72086f6805f4334383801d005e00ec34383f92ad600f408f80c1109d00be324839f005e2ad201dc221198600ac52d402f8bca18543078617064a0334acb966d09a5003e0078015800a390436b834f06a20ddc6c38415033a06a41b494b91951003e00290cd005e55ac00780f70076035a007c02f07f255ac00e83db0b1213cc7208221001e033c05d94b91ede3d22007c01d0e0e00bcab585890d0e0fe41ed8097002a43340c280bf001e52e40508eee817f00ecab5402f9c82433400e87a501ba00bc386822102620912017d0cd01ba00bc1108c65017d00be86680dd091a039419083250b4231942e2802b00d202d49de8531047a1f54323802f0d0602b2072d0cd01ba088450a91ac81bb1d143bd845d064a1794956861710161d5c95940cfa19a1d1400e8221002a00ec05f40158b121c1c3d380150c22336c968403b8e0e1a1c1fc803c800b0014106803b0b11032e015854e817f0b243c187510c71003e05f800f019d02fe3d790cd0f361e1c3c48cdf0e7e15c431c85450cda178c24489410dc212f41ed885910ae215411f82412bfe1fc48618801055e4e84926842d0856060c3a480bf0736032c3a740bf817e18e4067c5a10a9d02fe3d7800f19be1cfc2a285e3044259cc3f185a6801f003c2d085ee801f1ebc00796730faa4ef205acdc5018e455403d8955090602be09a83d2801f178472086f7072e17b43368185297202bc159800f06421fa443090db07b61042057c5a10b89003e72086f70de21c1c0e4800f06fa1d943b3400f8d0e433438381c926420c5c007817707ae0e0c399824b0f5902b63368807104e49ea04fc66d2aba1a4430a85e1227e133204ac1252575020e324857909da59c2040c827004101660859320800b07340a6820d000a0164040856b0b0604ec0cc819d0d4e07bc383809f0afe025400e81a51b0e2bf413282830dde10d4b5f85210105027e16a82a3038d02560028f84810313d40a690a9296218b424a86930516144a02cc20d0b0600140a684f5034a361c62e93a90a2602040d68058810342a4a58862d092a4ebc5a6828a80f3039c0294005813e324c09c801d00f206bc0d88081019e15fca398004810313d438384a6800b020405782610009020627a80790362020404a856c810315ac1064079992604d404f814d0e0e52c4a4c82b10c5a125c2bf954300f21ccc0404079803a01e407284b313990206aa1801d0e0e211431684b30101027e0a68175035242a464994b1293247ac31684950afe0a2c05f92768103408c14e405b8796016a01fc03f0b51016e0d282b700b6020415081af09fe020402d819f034a1bb42a8858b1b5d020607f82b705fa018402d81a50c620d7a02dc2b705fa04eca6681a919f606ac87f94ab0a6608ac02d82da80b30ab417e94aa807f24cc6a6402f8a621e0437083948057031c015802f007e109c25f90bf037a31bc378403f805e00ac190819701ba191c01f85e114be1db432783dd08e20fcc42c86b70fe216c201fc02b007e0cb41978061010100fe01580c70cca07f402c8081000200fc93f84bf2c8241ac24785d480b300bc0158321032e03742f0826b24fe121c53a8058810300bc0de86f0805f005c01582c70642065c06e80c70cca1c1c720802f010a07f404f8427010213cc4a48f6f036208041484081860e191c040868d10b2215c42a91510ea61ed43e7876d0efe1dcc32080ed00c64a1c5e1409f897e334c28a8107015a0ecc12440818bc2178c37b81ed0be6046c532839707b217d202cc6470b36297c346876d0efe04b442a402f802e00ac7208707059e1a1c4078493005e04d4aa084c8805f55041e9402b813e005c06e864700d2031c33280b50566093c34282e304b2016411e8c05005e009c0158dd10bb202042f080f5084e16dc2da87f110b20434383965b0c9d04363b2845881eb031c306876502f102d604f801701ba01a40638665014a301405a8837098a18349f985df06a608dc3969264816b08f421385b70efe0c940058001016a03b42f085d90bba18cc3b2945881db191c2da93ab2ab102d602c83651c01029606380a4813f031c04f80a58b72154c4aa807b087618fc241806d0895027e00b819701ba01a40638665047a3014165809f014a20dc26284bf2a6e18342438493091e064c3b280b5037a03b41fc831681db03b43d893f5072a2992076c6470b36572c42b88550ea604b44a3876c800300040de40b58de2002c72085c30b0e4c8470f8fb705ea)))) (q (q (ReplayFast.packedGroup 6 0x9dc8cf40878f8209a42ff808b011901de2468d1080c30f5caa8405f81e65c3402e401798ca005c02f8c65005615e4423887d104e19240b38c650056031c2bc884710f61f1c43a90e9234e21f441388070936192410e833f185a00640308e41012201dc0434091803a19242bc861d0c46214c04880e9010620c40b480948123256454440878af23194015884710ea43a464683d7043a00743248019234e031c24d8061010e4d7493f95d7090e157442986c70a4a2a22043cc650056211c43d87c70dbe08048aa823d034614d40948087136101de16582c70169018643a91a710fa19242bc87010ab206f453a8da11a6e024405b876b0f1a426c2c38551212e0c2428b81c90fd6057c03b811709e2157a02fd15d219a06f42ac85790c6205ea01cc3c7002200e400e805f04c61a74275842e80bf0f1c2a380a101ce00e61e3805f0a8e00e202fc05f08f208ec2c3908c80bf0f1c3578011001e11e434e823b0b0e48dc48491a70da220a411a81dd036e165c62886f704320e041c28214807311e4050400f802200ec36a870300c2003ca5c8039039211e41e386af2972004434e823b0b0e48dc68f866080730f1c357864b003a163c68f826302821a741ac818500bd003e030803b037a02b4b01801d044252e47b4800f007102b601d81bd047652e484840618076151c03080a10aa20f1a030c0610076010c0d6837680c300ec0de80608143004434e823b0585018601d80430076004436a864b079e193c2188359015a1bbc1d283a30aaa018417c80c32972561c05040ad815a52e43d040ad865a0cbc030405f8916017c1ba91f527d5017e2248451214a1b4201dc0050022017ca5c80dd01ae160c023864b01a202fc3c180f5007603bc056882081a3004402f94b901ae160c06880470c96034a07ac77d246e1e0a077c77d12121e02069c3d901a502fe008805f2972037406b8583039203bc0089669064202fa077c2eb0c96215c42a917d0ff620041ba82d70892429407680ef0e8103b691b88730e7d037606b85830c961de43bd8cdf246e20844128371104e4794ae58c650e1a1dcc06e861d0cd2323438d84050cc5037632595cb0e1a5974190807e81af0fec39e956b20ce199c06b871b19261dec38682a90e06192c02382bb08d5035e83380d70ede046c64989090e89035e24490670c96035c3be87050b3a344a06bd0671a3e416c06b8781192624243c140d78e06122432582a911b6189483982d681a7344c6928cf50e66347a068c0370639017e4ac8004808f12242458cde806f1d843a587450aee04ca008c05f006e1ab4002805f006e1ab400881270b0a011c0a695da808f017c01b86ad0022049c2c293e901ae570c2e283250cde31942a7833f02623344420401180be00dc35690cd01a2035c00883d90b8a013401b805f0d5a011c86680d700220f642e280d101a602fea5c807f91e600ec1fd870705664b2c18b80bf01b60efc03684408023034c02f80370d5a011c86680d701a2160c2b88517000600ec1fd80110bde31942a7848d09d652e482b80dd072e1bac8fb807f0b8a45443e0804d0566152c6de831681bb00dc02f86ad008e433406b80d10bde52e41fd8cf501a6160c2b88517000631942a7833f0dee17840be854b0bf218042ff87af043e0d0c1df804d0b89034e01b805f0d5a011c06894b9219a035cae285c507b20fec82d40d180be00dc00286ac808f00dc02f86ad000a00dc02f86ad034a00dc02f82250d5900de02380372c1a035a023c04700be08ec068887f0eaa034c8d1801c81a7037401bc0d3003a03b4023805f08f22d7c11d80d110ea469c01b885281a3011c02f92b50f9e034456840ed824e017c02380d3003a580c11d855109e64aa456892b510ea43a4a3b8455150d034e023805f01a608745af40d381a6011c0e480e78b1e35d40ce953908cd034e023805f043a2d7c023805f0aa249dc07e84270bc2116c52f812f0d362d92068c0d116c9011e02380c1834a08940024047800a433406b86490182011cae195fd07fa049c5a0857909d61c5c0c6887b10ea215c8d388530c36034c6328ac481a7192437e86df067e55dc5c38b428183324c06080ed2daa21fc3aa887521d2469c43d87c710fa209c40381c9219a035c632866d0c92039c6169477067e2a0408480e9091a4aec31e80d281db1b7c63280e794b6047c59540c18c9257f406086bd0dbe31949e08ac881835b5443e8827100e570c09383fd0d0e57f4336864902c655744e783210bc24b2c06484d5089211446f68b5880bf017c07380c1079642d402d803881cf457402f40d987c60072060c05f0e4606f4091405f81ae0f74632805f01ae0a5406080e7024e03640358ac881b313ec38484a70aa203641bb40c181ce049c06b80ed096e017c32991e52d42221c3a987cf018230d2076c05f01ae0a5456586530f9e4794b53887481cf319402f80d7052a2b1402f828700be035c14a8c651592153486040a18142424a060c57916ad017e391805f037a03042e283250016039c1a6915d2c16007418182210c620eda073c0c10b8a31942a7861f01ad0306391805f037a030400e913507ee035c1ee80e5a9724172060c05f04420f8c095888f21b6039406b80c1081d039602f81c90cd631942a783a7067e36cc0c0837702d9017e632854f00be007407280d70c3e) (q (ReplayFast.packedGroup 6 0x1902001c01718ca009c02287730e3600cc866803b00061dec30a8487039614bc2f19331012e1c32019c017008a017c02280170d5e0194019870d004e1c6c6328773067e01fc3bc804b2d3601a466f852f0dc2099a025c017004e011438d86af07ba463c443917d00ca00cc386807f0ef206f400894b901ca48dc059809119bd01160258017008a457436a804d008a009c00b915d023601a48e784390d32222c3239672809b011400b8011091200cc02b804d009652e40598045002212240198057004e005c02783d700fe161c039811b278e1dba027c045002212240198057009606f41fb80e4808b012c0de802718ca005c0e48703008a193c01585f307ba0044a5c859d0dc6473c05980e50c9612240bf888b0122023c32a40458e060e9c02581bd0cda005c0e4833f008a0044a5c800f086634941ee8db30166079c072818103ee195410582090aee01c2022c04b074e009c63280172d3601a43328045009e01fc02e83590f0214c404081e6809f06f42c38925009e421428d84510789013e19f87030cda01ec036804f0f46426c1ee8db3266a156c455407f8aa21152036c64700da1cfa03dc647028e1234036c5e3031600b2025cc65002e433401d8c9300061854243848d0c721d1421880970f05009e0138487002e323c02380110c2a3194025877300ca1abc866877b012e10c43864065802e31943b9806300bd012e0138487191e123402580650059012e00b8027090e323c2468c650c72011c0088615219a1d14218878312b202c402594f280cb319400b8487191e18e4031915d0e89018e30d8623067e0f7446683aa80c301a4008405fa2ba1dea027c6d1078e0f9c3c2404da26a003a025c685000237140bc8271006f02bc1b44027806e009c0018033009606f4b4d8587212609f41fb80ea809752e40de82b3009a018405980e50122161a01bc0f3004f005c0018443006631940e483590e1a1dfc8ae80570f160cfc02e80270efa580c3c191a10696222c443888f100e209c86190db0756185caae84570945009e02b878b0392009a001c03312b2000c00b90cd0076371401b804b016201b2025c70d0efa1e040be83e70bc2462c2984037802e433401d803312b2000c6e2870718ca072434192852a5e05e4892826d0cca031c05280850402227410f804e806700cc4ac8033009600dc00b81bd00c6215402f970d215e1b548d0877a80c7005ca6c85e10bf25564b8686470871012e019832518ca005c0de804b01be4eea025c3d90c9e01943b94037ac06319400b970d008a1b5408d80370eea00440348438808b0bac02e83250cde0aa402280632349011635786d1001e00b4034820f0c8e1e12019c66f18ca005c0258033008a01ec35783c70c9e1b44a3b845127861f5203dc3d90f461f64031c887218651dc03187728067012c00b90cd0076000c0198017219a00ec1fd807a80671dec3b7811b0dce1814019853680f7319401583d905523714192866f18ca51dc9dd9575072e1b641a78cd30dee064c91f843f2a2207c403d404b80960c941758479037a161c0058201016501968d0806387b20aa44458887104e430c4948c8d00fd011619282eb002e06f4005915d04021b543b780b3008a161c325969b0021012e192866f18ca005c38390cd0076324c001868307f657849428dc502f2096c139804b0ef61d1421c859b0c8e572c2ed8855054a2004266866508920c14404404b864a0aa41ec80630f6e1ef43ab90c320e62184646809f0ee5009e19f866d0dca451c6d9836b07ba222c443888f2a42201c41390c321b60114646845706520a3a00bcc6500ca5b5443e8827002e19b432480270096020c0208a6280975b5443a90af22ba473c87490af2d42046a013c065002e009c04a81c9009600b2041c2b32b6d012eb6a8875234e21ec3e3887d104e192437e955d139e4f042bc808301d2343419483270d9613c4045846f080e012cb3d801106c200aa032c01700ca192435e93c080ff00ac00840658dbe005c0138095039200b4632806522ba2ae2032c6dd0dbe319457086bf0d6e19b4324869707ba20d49e591610c461fe442a802b0cbe222c00888070b79005e04a8027002e00b4335864900ca01fcb6a887d104e44d41fb8b0d07ba20d439582a523b62dea03fc6df18ca2b4a032c04118ca35545694041a2ba10a200bc649008215e438b887d104e019402b866f064a597400b4065a26a19242bc871710fa209c15980650cd656dc3984065804e010458a4057a2ba117200bc017002101066328027008201ac56d4041804e3ca419f887521d2328c020806b1525010601381bd07ee021c035833f1e521b7c5c6804108062de2020c55108a5009e032866d18ca4334720807f002201a401586df1e52015c020887b0bc20c8419287c71b8a1bdc05a8397047a500c5ea802700da1172032c06500fe004404b848f092601b2032d0cd00fe004404a801700c901fe03f95c50c9215f438b887d104e572c40387fd219a02540e480ad1752028203fc6490afa1c5c2c290cd10fa209cae588070ffa126ca5c8095039202b4050804d00fd02b65cf852b05ad0286324857d0e2e21f441395cb00ca31ec5444095992606f4b4d8195012a52c414f9090812b15f40084091832a1564105820903ee01c2046d0a91b8a147a036c70711e6064c036863a8117) (ReplayFast.packedGroup 6 0x43ac999801d067a346400a877280ab00042f091cf1116210c2e6825b0dc619c408881150dd206840ae8151249e007410f80bb1abd001e0008005000e0f5c1ee804102421d1408d81b519723272003c005009e151439f86390e8a19c437196e5231e4c5c370833f0b5e001c3669335110e548420c81130fe2430c2d983ab01320152027c069009e463c63c8617110e2b8470d8b2080d32b8c2ca811a80b344d400e404f8dc619c4a968c79262100e6000805900f2013c03684eb000a01dc6328069067e1c0c03880810072123424d8207012e1b84063803b046a01cc37395770ce611440378621100a135c6ca818518bd002e040800a809f0164002804f007101ee36b8479013e0b0202cc07109e6001403b855100ea01ec9548069067e023c02d96030022016400e408f80ea01ec002807709e61544954806928ee1f5440380710cf601b40538089891a590a03ac00103f201fc2a884f3129249942c0912711aa029c3848377025e03f41bc8203036206a40d0816480b30f94b3c966a807b1b7436f803e806f019c042960f010d007e13c80b1003e00dc04980590aa2085a00fc2051631006e0638001079e04f4aaf801f007a03fc03a808900361bd2029c04719be19dc07684cd089208d2026c753031a1f3c0168c710022462c59083dd00970a54a6f8ae10302031c18f4045802202ac084804d0c3e023a001c3a507460464144964100060d543768037008a012c029843f090a4994492404b823259046e28193018a41ac0ea8765020602046af40038232000c07880c526b900ce1d283a300021bac37782270066000437581db038206dc377800b009611e4229808080971bbc1b9811d015e01f2019c00102320a2401980c526ba08a40fd404380ba010401684b5009631ec8f286cb012a328c0454039808600e2057c04304c50176021805c805b010c01640ad80860d7a055c0430475029e02188d0814b010ca7240a180861e5a04fc0430b1d025e0218784812b010c58f409180862de2046c0431745022e0218a9a810f010c549408580862c52041c04307fd0206021858680fb010c2c5407b80860d6203cc043078d01de02186d480e7010c368407180861aba036c0430d3901a6021864e80cf010c56d406580862cc2031c043154d00fe0218aee8017002c00e800103b601948498d5908fe029c031803f17d201f41c182f680c7018c032c00b2126340c9d486f480c715446ac404584e60772005c00b0002046484981050005002e849800100160444441400b80864d943cb80110392501426f8229020e03ec6ac8551000a426c11d85770afa011402f8cdf2d0634fc0058da31c3e19dc44582f10941017e021801104760f74026405b8aa2023202cc0f30f821ba4b794057829e0162028c0690241013e02180668083010406c404d8afa15dc3a2404ba5e244cc8e940458afa15dc3a04031826a04e403c803080870004060403f803a00fca3e81ce807b03e45a5403ba8b2093407c84be806b031c1214033820a3592015c3b50021001615b800107960bf409d915d069a434c02d800385ee08c4028400198ca00cc0008003003a00141f1802a806700440008003003a00141f1857d0a7900ae53186df0055008632093bd0edd00060028003003a19acaa4888f21b600041f18723037a0884070400198ca000c00e800507c600041e5834d24a6582c0cb90d30022060401082fb19be19ac8d2888722fa122c019856480431df40558782800300143358003003a0f8c8d2888f21b6221c861888b104e201c632872300021784010803b06420ca419381bd007a010c2c5821b008a00440638da3006a02e43b4804b0ec21dbc3a2877b00ee1d6a025c3e3191a185c2e440458cd60f8c8d2888b104e4ed201ec5e1007a4ed4008403d856600f48aa40438eda43ac31c403d85364a5488695370b7600f201dc66b003a0f8c8d2888f21b60884207402180023194001801d000a010c192803b22ce0082021c77f08ba43ac19f87830a9a18aa010c5e10d210006001801d000a0f8c01083250076223c86d840b072e0004379403b82560072010c003000a319401d801d07c619ac02187a300420af2021c7c10f7e117437290eb000e15343c1402180060014632803b003a19ac01087a3023643ac003854d0e7d0086001801d000a319401d87a30cd600843b790eb000e15343a04021800a000c00e83e30f46319401d8021008600440228d570e890116001800518ca00ec3d18021000600740028c650076018c87593c719bd000600086f68087000c002801d1086010c3a2877b091a4f1a021d0eb19be4a1c03485448043209c33580430042038cb2c84388087201c00880431b961dea021c66b01c500ee00e83e30cd61db432096e303ce221c447912f100e430c86d83010efe1f043b9801506ea032a007c3971c6500166328003000a003a013d2950021003e013803b0c9e1b540078003003a088402181bd00d21e1432386e1008a06040d881ad028a040471b87d5072e0d6c91685b30bc21bca022c01d215200b40c2858d1df500ee0de8043000600ec184802c807700ec00894b924d900ee8548c5700cd009e0138649219a065c1e582b72c1a0044016857b09161c5c43a91a7069a0f0c0c08563006713a436d4027800600740cb8011219a0f2c929835905f61aba00bc77d0c3e))) (q (ReplayFast.packedGroup 6 0x740028153002a002c003833f0aa238cc8b283970006112400885771942329c62a86bd09e213bc0c48889110e223c3e390c321b615bc3c7879100260d8200bc019001e003400a8009003a001431c861f00fe1e0a00ac00d001e006400a800d00120074002807f00b9005600580070012007400281530e8a0f34839877b013a15440449164801b002400e80052c06002c003800d00320f74035801515a646840268886802b00642ca800d80020064005800f000e00545868677001a221c8e791a5023607e4020400d801a002a007c00908f20072004c001001e005c004801900160f8c00d815d038206dc0da811b0e22009a00dc00b001e0d547198004801f002400c80050016001c1f182210ca6436c007840c802f002400c800500160fa4860865310c606048f28875264e31c44438011272a0036003804c80130724002801900160f8c00488630fba00340038e3304424bf2004c00903921d14006c00100160d540028e330aa21b5c1bb894902ba0b042b581a900590026000801907c60f343aa800b0ab2001c0028e33000600442bb91a2800b000400c800b00f6001c00d8005001a00741f18009003e0f343aa81f90f461ca444390c3044231940108d57002e004200fc00100f6006c00c800d003a0f8c3a08c271116201c443917d003e014c008401f8002006400d800d003a0f8c03d8741184e22343aa82210016001c00bc0030135002603d800d00fa0074002801b0032020c00f80170f06002466f401f803a1174004877a802f006400690eb0039003603d800b000e009400b800d015a000411982ff121d00360008017029e009403d800d05d206e40dd81b301450036000800b00f6001c00b8c65000a0bcc04080250032006c16c80230192036c0068011083a007c108805f1a65003600080db0216014400681f303fe04e40df401f808e007c0f3880705a61de46ab8cde8047000401140178002001400d805d004a319403d80190016001c3d991a51116221c403917d0052004400f80171aae014a014c00100061bda012c001004a002c2aa85570a8e319403d800700520bcc00085570aaa09d40068d3d00470fdc0ec400d80020acc1038051018e00ec1449155006a44940068023031e04d43034029800209d401480c7000201ec00c801b000a017400587b3234a22343aa80070076075411a8093020a1d7c01885990f522bc410c9680805301ec00c801b000a01743d991a5111a1d540194025800215542ab854718ca001403d8019003600a40c88037004a02f40408459046a1e8c3ec888d0eaa0fdc01c8db901aa02a40df850b0526517c0154039800a01eca6e8033808a164a012c001003600142ab8555006e09d40008c65000a01ec0058033017a00e404080a920c633e402282b9004900e60c88c65000a01eca6e8081008a418a019c001006500de00083d700ba0a04019c2bf01b60a3200fc7451aae1dba00dc00500f6006c008857d25e221d4857801f0066010a00fc01b002215f49788875215e00dc03d8019184e46845b8401b8002002c03d80070006000400c807b006e081c00f8039007e00f40fc801b009d00fe33c8697162e056c590403d806e002c03d800700322a540268887184d00e60008207006e01ec00c864d00962c8200fc00b00f600641eb8041003e102201bc00b00f6001c00c8015809200540204033800200641ee81f90cb500563e08014805b32a40d880a480330004019800b0c62154401c803d010a00dc003802d1c6656b42bc821d0006019c00e801100fe194400c8086806f00f401986310072580c02d8c6500ea00740088651006d00f60198039007a580c02d801d199a004201ec001001600cc2a884f30072001c01680a71c6615e40c6848d0892000c401882b0022194497891a3279e21f4267867b0ffa346a019c039000a01ec632802d0af2063425a880323ca00cc01e882310fe1f3c95a92f100c200fa01ec001091a00e42bc919f10a615843658095030a328c00e808b07ee053c0fc810b25960234064867309a500ce0008039096a47946328091010a019c63d821d28ee004400e8087040e0fdc090400b807a00cc005403d80f600cea6c80331ae100be2b78010800f31940008007005a07043758111022a0684017803f007200b42bc803d0e2a21d4874800500ca0874a3b801d00c6087c1fb8446805f000401c85790dd206840ab85e1186248a4213823d0a2a04e41138515026a030c171848309ee1432003cc65000d0056024802f0e6201640204007800217840d081c1036e055c0038115000a1cc400a85f30236187c1ee90eb0f0200741598055224a0ba48aa82e1018600440dd8ca109d20ef202ac001019d005600081b70bc2068437481c1000e001439886eb022a057405091cf11162234421879f0b9a096c00a876d08720154117805707ee007202bc001045e0f5c02b80c9039208840f1813f04de096499c82e880ab473c44588430b9a21a4224888d0f3e0014398804108ba015400e80830442232409f81e3019a1dea02ac25b239e222c4038055067a351c68c8fef0ede0bd40cd877a80ab1b848e788890dc60284455826709d2029c3b74015800217848e7888b1086173444390c3245a222437181c1036e1bac1ee8055002a4934a3b833f0312061c298952104ba22aa00ac8430b9a096c43486e30efe) (q (ReplayFast.packedGroup 1 0xf74000800b001e001c0068009003a001400c8153002e0f3483980110ee6154471991650006112401740118002006400b83cd20e6208c007800d0012) (ReplayFast.packedGroup 0 0xa18c46328019002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37072 : (runProg 6 (evenMask 217) (s37072,get4 s37072 0) p37072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h40 h47 h48 h64 h78 h86 h91 h96 h103 h106 h110 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37072 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R (R Z7693 u30 30) u110 110),(R u1 Z8 1)⟩,⟨Z746,Z4967,Z746,Z746⟩,⟨(R u32 Z1611 32),Z6043,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2701 124),(R Z7003 u40 40),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z170 68),Z3879,(R (R Z7827 u47 47) u110 110),(R u68 Z170 68)⟩,⟨(R u4 Z980 4),Z5250,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z6334 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2836 117),(R Z7192 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4280,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1153,Z5526,Z1153,Z1153⟩,⟨(R u121 Z2126 121),(R Z6606 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7402,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z599,Z4605,Z599,Z599⟩,⟨(R u91 Z1372 91),(R Z5731 u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2440,Z6831,Z2440,Z2440⟩,⟨Z3415,(R (R Z7530 u30 30) u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R Z7730 u47 47),(R u65 Z26 65)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z5003 u103 103),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u65 Z1700 65),(R Z6100 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2732 53),(R Z7036 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4068,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1016 68),Z5291,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1933,(R Z6400 u64 64),Z1933,Z1933⟩,⟨Z2899,Z7236,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z428 65),Z4388,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5560,Z1182,Z1182⟩,⟨Z2209,(R (R Z6662 u40 40) u47 47),Z2209,Z2209⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7430 u110 110),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z637,Z4643,Z637,Z637⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5809,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6880 u64 64) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,(R Z7588 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R (R Z7757 u30 30) u40 40),(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,Z5034,Z879,Z879⟩,⟨Z1750,Z6170,Z1750,Z1750⟩,⟨(R u117 Z2751 117),Z7107,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4115,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u117 Z1067 117),Z5338,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z6478 u110 110),Z1973,Z1973⟩,⟨(R u57 Z2920 57),(R Z7272 u40 40),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4477,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1244 57),(R Z5655 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2239 u123 123),(R (R Z6706 u47 47) u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3292,(R Z7451 u30 30),Z3292,Z3292⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4704,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1497,Z5855,Z1497,Z1497⟩,⟨(R Z2610 u122 122),Z6923,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3547,Z7641,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3832,(R Z7790 u64 64),(R u4 Z154 4)⟩,⟨(R Z941 u27 27),Z5200,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1817 u103 103),(R Z6270 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2787 117),(R (R Z7160 u40 40) u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z330 u103 103),Z4222,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u86 Z1124 86),Z5391,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2079 u103 103),(R Z6536 u30 30),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2955 57),Z7305,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4524 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1311 u30 30),Z5694,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2319 u47 47),(R Z6783 u30 30),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3355,(R Z7474 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R Z729 u47 47),Z4929,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1562 32),Z5982,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2666,(R Z6945 u64 64),Z2666,Z2666⟩,⟨Z3616,(R Z7661 u40 40),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7699 u40 40),(R u1 Z12 1)⟩,⟨Z750,Z4973,Z750,Z750⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6058,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u124 Z2709 124),(R Z7010 u40 40),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3883,(R (R Z7834 u40 40) u47 47),(R u68 Z174 68)⟩,⟨(R u4 Z987 4),(R Z5259 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),(R Z6348 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2859,(R Z7196 u40 40),Z2859,Z2859⟩⟩,⟨⟨Z384,Z4290,Z384,Z384⟩,⟨Z1161,Z5531,Z1161,Z1161⟩,⟨(R u106 Z2171 106),(R Z6626 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7412,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z619,Z4614,Z619,Z619⟩,⟨(R u91 Z1379 91),(R Z5743 u103 103),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6839 u30 30),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3422,(R Z7545 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7736 u30 30),(R u65 Z30 65)⟩,⟨(R u78 Z786 78),(R Z5008 u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1715,Z6118,Z1715,Z1715⟩,⟨(R u117 Z2738 117),(R Z7047 u40 40),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4080 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1038 53),Z5303,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u40 40),Z6418,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2905,(R Z7244 u110 110),Z2905,Z2905⟩⟩,⟨⟨Z440,Z4402,Z440,Z440⟩,⟨(R u32 Z1202 32),Z5565,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2216,(R (R Z6671 u40 40) u64 64),Z2216,Z2216⟩,⟨(R (R Z3234 u47 47) u64 64),Z7435,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4647,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1461,Z5816,Z1461,Z1461⟩,⟨Z2575,Z6901,Z2575,Z2575⟩,⟨Z3495,Z7597,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3799,(R (R (R Z7763 u30 30) u47 47) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z889 u22 22),Z5045,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨(R u53 Z2755 53),(R Z7114 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z281,Z4190,Z281,Z281⟩,⟨(R u86 Z1105 86),Z5355,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1990,(R Z6490 u64 64),Z1990,Z1990⟩,⟨(R u57 Z2927 57),(R Z7281 u40 40),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4482,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1270 121),(R Z5662 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2247 48),(R Z6725 u40 40),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3317,(R Z7455 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z705,Z4716,Z705,Z705⟩,⟨(R u78 Z1532 78),Z5862,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2633,(R Z6931 u64 64),Z2633,Z2633⟩,⟨Z3568,(R (R Z7646 u30 30) u40 40),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3839,(R Z7796 u64 64),(R u4 Z158 4)⟩,⟨(R u91 Z948 91),Z5207,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1828 4),Z6294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),(R (R Z7171 u47 47) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4236,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1128 86),Z5396,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2083,(R (R Z6554 u30 30) u110 110),Z2083,Z2083⟩,⟨(R u124 Z3095 124),(R Z7342 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4540 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1322,Z5700,Z1322,Z1322⟩,⟨Z2334,(R Z6787 u40 40),Z2334,Z2334⟩,⟨Z3373,(R (R Z7478 u40 40) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z734,Z4935,Z734,Z734⟩,⟨Z1569,Z6002,Z1569,Z1569⟩,⟨Z2672,(R Z6970 u64 64),Z2672,Z2672⟩,⟨Z3633,Z7671,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,Z7705,(R u1 Z16 1)⟩,⟨Z754,Z4978,Z754,Z754⟩,⟨(R (R u32 Z1631 32) u64 64),Z6074,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2722 53),(R (R Z7023 u40 40) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3967,(R (R (R Z7839 u40 40) u64 64) u110 110),(R u1 Z181 1)⟩,⟨(R u68 Z1002 68),(R Z5266 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z6366,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7201 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4306,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1169,(R Z5538 u103 103),Z1169,Z1169⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6638 u110 110),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3179 u64 64),(R Z7417 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),Z4628,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5752 u103 103),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u48 Z2467 48),(R Z6857 u40 40),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3428,(R Z7555 u40 40),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7740 u30 30) u64 64),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z5023,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z6138,Z1735,Z1735⟩,⟨(R u117 Z2742 117),Z7073,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z4092,Z228,Z228⟩,⟨(R Z1044 u22 22),Z5312,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1954,Z6442,Z1954,Z1954⟩,⟨Z2909,(R (R Z7251 u30 30) u40 40),Z2909,Z2909⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4413,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u86 Z1212 86),Z5576,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2222,(R Z6688 u64 64),Z2222,Z2222⟩,⟨Z3246,Z7442,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z684 78),Z4678,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1472 u30 30),Z5827,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2581,Z6909,Z2581,Z2581⟩,⟨Z3505,(R (R Z7620 u40 40) u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3808,(R (R Z7768 u30 30) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z897 86),Z5050,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1782,(R Z6210 u40 40),Z1782,Z1782⟩,⟨(R u53 Z2761 53),(R (R Z7131 u30 30) u40 40),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z303,Z4206,Z303,Z303⟩,⟨(R u86 Z1114 86),Z5362,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2000 u40 40),(R Z6509 u40 40),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u121 Z2940 121),(R (R Z7289 u64 64) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4498,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5676,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6742 u40 40),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3325,Z7459,Z3325,Z3325⟩⟩,⟨⟨Z710,Z4720,Z710,Z710⟩,⟨(R u86 Z1544 86),Z5871,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2645,Z6935,Z2645,Z2645⟩,⟨Z3591,(R (R Z7651 u30 30) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R (R Z7807 u40 40) u64 64),(R u68 Z162 68)⟩,⟨Z956,Z5227,Z956,Z956⟩,⟨(R u68 Z1848 68),(R Z6310 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),Z7181,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4248,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1132,Z5408,Z1132,Z1132⟩,⟨(R u57 Z2102 57),(R (R Z6568 u30 30) u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7367 u47 47),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4548 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1331,(R Z5717 u103 103),Z1331,Z1331⟩,⟨(R Z2345 u110 110),(R Z6805 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3380,(R (R Z7487 u47 47) u64 64),Z3380,Z3380⟩⟩,⟨⟨Z738,(R Z4941 u103 103),Z738,Z738⟩,⟨(R u91 Z1592 91),(R Z6018 u47 47),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2690 u60 60),Z6984,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3641,(R Z7676 u40 40),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R (R Z7719 u40 40) u110 110),(R u65 Z22 65)⟩,⟨Z758,Z4996,Z758,Z758⟩,⟨(R u1 Z1674 1),(R Z6086 u110 110),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2726 53),(R Z7030 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z192 1),Z4056,(R (R Z7847 u47 47) u64 64),(R u1 Z192 1)⟩,⟨(R u68 Z1010 68),Z5283,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u103 103),Z6382,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2892,(R Z7226 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z421 65),Z4373,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1178,Z5554,Z1178,Z1178⟩,⟨Z2191,(R Z6652 u64 64),Z2191,Z2191⟩,⟨(R Z3183 u30 30),(R Z7424 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z632 78),Z4635,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1405 32),Z5803,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R Z6870 u40 40) u110 110),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64)⟩,⟨Z3445,(R Z7572 u40 40),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,(R (R Z7753 u30 30) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),Z5028,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1740 106),(R Z6154 u110 110),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2747 117),Z7087,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4106,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5332,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1966,(R Z6454 u30 30),Z1966,Z1966⟩,⟨(R u57 Z2915 57),(R Z7261 u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4418,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u86 Z1224 86),Z5582,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2230,(R (R Z6698 u64 64) u110 110),Z2230,Z2230⟩,⟨(R Z3259 u123 123),(R (R Z7447 u30 30) u40 40),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u78 Z692 78),Z4692,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1484,Z5833,Z1484,Z1484⟩,⟨Z2598,(R Z6914 u47 47),Z2598,Z2598⟩,⟨Z3539,(R Z7633 u30 30),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3828,(R (R Z7783 u40 40) u110 110),(R u4 Z147 4)⟩,⟨Z914,Z5194,Z914,Z914⟩,⟨(R Z1813 u103 103),(R Z6230 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7146 u40 40),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z315,Z4217,Z315,Z315⟩,⟨(R u86 Z1119 86),(R Z5371 u103 103),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2068,Z6526,Z2068,Z2068⟩,⟨(R u121 Z2944 121),Z7298,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4510,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1296,Z5682,Z1296,Z1296⟩,⟨Z2295,(R Z6758 u40 40),Z2295,Z2295⟩,⟨Z3341,Z7466,Z3341,Z3341⟩⟩,⟨⟨Z717,Z4923,Z717,Z717⟩,⟨(R u32 Z1555 32),Z5966,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2661 u123 123),(R Z6940 u40 40),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3596,(R Z7656 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R (R Z7820 u40 40) u47 47),(R u68 Z166 68)⟩,⟨Z970,Z5233,Z970,Z970⟩,⟨(R u68 Z1857 68),Z6318,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),Z7188,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4260,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1141,Z5417,Z1141,Z1141⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6592 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R (R Z7387 u40 40) u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4592,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1339 u122 122),(R Z5724 u103 103),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u48 Z2351 48),Z6821,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3386,(R Z7511 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z742,Z4947,Z742,Z742⟩,⟨(R u91 Z1597 91),Z6030,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u124 Z2694 124),(R Z6992 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3671,(R (R Z7686 u47 47) u64 64),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R (R Z7694 u30 30) u47 47),(R u1 Z9 1)⟩,⟨Z747,(R Z4968 u103 103),Z747,Z747⟩,⟨(R u32 Z1612 32),Z6046,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 Z2703 124),(R Z7005 u110 110),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3880,(R (R Z7829 u64 64) u110 110),(R u68 Z171 68)⟩,⟨(R u4 Z982 4),Z5254,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z6338 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),Z7193,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4282,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1155,Z5527,Z1155,Z1155⟩,⟨(R u121 Z2128 121),(R Z6614 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7405 u40 40),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z611,Z4606,Z611,Z611⟩,⟨(R u91 Z1373 91),(R Z5739 u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2443,Z6832,Z2443,Z2443⟩,⟨Z3417,(R Z7533 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7731 u47 47) u64 64),(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z5004 u103 103),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u65 Z1703 65),Z6102,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2735 53),Z7038,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4076,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1018,Z5298,Z1018,Z1018⟩,⟨Z1941,Z6402,Z1941,Z1941⟩,⟨Z2902,(R Z7237 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z430 65),Z4392,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1190 32),Z5561,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2210 u47 47),(R Z6666 u40 40),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3211,Z7432,Z3211,Z3211⟩⟩,⟨⟨Z639,Z4644,Z639,Z639⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5810,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6882 u47 47) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R (R Z7591 u30 30) u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R (R (R Z7758 u30 30) u40 40) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z885 u22 22),Z5035,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1752 106),Z6174,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2752 117),Z7109,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4116,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u117 Z1069 117),Z5339,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1974 u110 110),(R Z6482 u47 47),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2921 57),(R Z7277 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z515,Z4478,Z515,Z515⟩,⟨(R u57 Z1245 57),(R Z5658 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2240 u123 123),(R (R Z6708 u47 47) u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u124 Z3295 124),(R (R Z7452 u30 30) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4706,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1498,Z5856,Z1498,Z1498⟩,⟨(R Z2611 u122 122),Z6925,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3550,(R Z7642 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,(R (R Z7791 u47 47) u110 110),(R u4 Z155 4)⟩,⟨(R Z942 u27 27),Z5202,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,(R Z6282 u47 47),Z1818,Z1818⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7161 u40 40),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z332 u103 103),Z4224,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u86 Z1125 86),Z5392,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6538 u30 30),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3010 57),(R Z7306 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4532 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1313 u30 30),Z5696,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2320,Z6784,Z2320,Z2320⟩,⟨Z3357,(R (R Z7475 u40 40) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R Z730 u47 47),Z4931,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1563 32),(R Z5990 u30 30),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2667,(R Z6953 u40 40),Z2667,Z2667⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3688,(R Z7701 u110 110),(R u1 Z13 1)⟩,⟨Z751,Z4974,Z751,Z751⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6062 u30 30),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u124 Z2710 124),(R Z7015 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z175,Z3884,(R (R Z7836 u40 40) u64 64),Z175⟩,⟨(R u4 Z989 4),(R Z5260 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z6350,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7198 u110 110),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨Z1163,(R Z5533 u103 103),Z1163,Z1163⟩,⟨(R u106 Z2177 106),(R Z6628 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7413 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4616,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1381 91),(R Z5745 u103 103),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2450 u112 112),(R (R Z6842 u30 30) u40 40),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3424,(R Z7546 u40 40),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z7737 u30 30) u110 110),(R u65 Z31 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5010 u103 103),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1718,Z6122,Z1718,Z1718⟩,⟨(R u117 Z2739 117),Z7070,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4086,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1039 53),Z5305,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1947 u40 40),Z6422,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2906,Z7246,Z2906,Z2906⟩⟩,⟨⟨(R Z461 u14 14),Z4404,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1205 u22 22),Z5572,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2217,(R (R Z6672 u40 40) u64 64),Z2217,Z2217⟩,⟨(R (R Z3235 u47 47) u64 64),Z7436,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4648,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1469 u30 30),Z5823,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2576,Z6902,Z2576,Z2576⟩,⟨Z3498,(R Z7604 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R (R Z7764 u30 30) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z890 u22 22),Z5046,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1770,Z6198,Z1770,Z1770⟩,⟨(R u53 Z2756 53),Z7116,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z290,Z4192,Z290,Z290⟩,⟨(R u86 Z1107 86),Z5357,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1996,(R Z6492 u64 64),Z1996,Z1996⟩,⟨(R u57 Z2928 57),(R (R Z7282 u40 40) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4484,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 Z1271 121),Z5672,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2249 48),(R Z6730 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3319,Z7456,Z3319,Z3319⟩⟩,⟨⟨Z706,Z4717,Z706,Z706⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5864,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2634,Z6932,Z2634,Z2634⟩,⟨Z3570,(R Z7647 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3841,(R Z7797 u40 40),(R u68 Z159 68)⟩,⟨Z950,Z5223,Z950,Z950⟩,⟨(R u4 Z1833 4),Z6298,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),(R Z7172 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4238,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1129,Z5404,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R (R Z6558 u30 30) u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3096 124),(R Z7353 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4545 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1325,Z5703,Z1325,Z1325⟩,⟨Z2336,(R Z6792 u64 64),Z2336,Z2336⟩,⟨Z3375,(R Z7482 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z735,Z4936,Z735,Z735⟩,⟨Z1573,(R Z6006 u40 40),Z1573,Z1573⟩,⟨Z2673,Z6971,Z2673,Z2673⟩,⟨Z3635,(R Z7672 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R Z7706 u40 40),(R u1 Z18 1)⟩,⟨Z755,(R Z4991 u103 103),Z755,Z755⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6077 u40 40),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2723 53),(R (R Z7024 u40 40) u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z182 1),Z4053,(R (R (R Z7841 u40 40) u47 47) u64 64),(R u1 Z182 1)⟩,⟨(R u68 Z1004 68),(R Z5267 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z6377 u40 40),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7204,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4308,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1172,(R Z5540 u103 103),Z1172,Z1172⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6642 u47 47),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7421,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4632,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5792,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R Z6863 u40 40),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64)⟩,⟨Z3430,(R (R Z7556 u40 40) u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R (R Z7742 u30 30) u40 40),Z35⟩,⟨(R u65 Z840 65),Z5024,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u42 42),Z6142,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2743 117),(R Z7076 u40 40),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4098,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5328,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1957,(R Z6446 u64 64),Z1957,Z1957⟩,⟨Z2910,(R (R Z7254 u30 30) u47 47),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z472 78),Z4414,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1215,Z5577,Z1215,Z1215⟩,⟨Z2224,(R (R Z6692 u47 47) u110 110),Z2224,Z2224⟩,⟨Z3247,(R Z7443 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z686 78),Z4686,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1473,Z5828,Z1473,Z1473⟩,⟨Z2582,Z6910,Z2582,Z2582⟩,⟨Z3521,(R (R Z7622 u40 40) u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3823,(R Z7775 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z901 86),Z5052,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1789,Z6214,Z1789,Z1789⟩,⟨(R u117 Z2780 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z307,Z4208,Z307,Z307⟩,⟨(R u86 Z1116 86),(R Z5365 u103 103),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6510 u40 40),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u121 Z2941 121),(R (R Z7291 u47 47) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4500,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u121 Z1279 121),Z5678,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2276 124),Z6749,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3331,(R Z7460 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z711,Z4730,Z711,Z711⟩,⟨(R u78 Z1545 78),Z5954,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2649,(R Z6936 u30 30),Z2649,Z2649⟩,⟨Z3593,Z7652,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R (R Z7816 u47 47) u64 64),(R u68 Z163 68)⟩,⟨(R u91 Z958 91),Z5229,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1851 68),(R Z6312 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),(R Z7182 u40 40),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4250,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1134,Z5410,Z1134,Z1134⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6570,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z7369 u64 64),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4550 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1336 u122 122),(R Z5720 u103 103),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2346 u110 110),(R Z6812 u40 40),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3382,(R Z7495 u40 40),Z3382,Z3382⟩⟩,⟨⟨Z739,Z4943,Z739,Z739⟩,⟨Z1594,Z6022,Z1594,Z1594⟩,⟨(R Z2691 u60 60),(R Z6986 u40 40),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3642,(R (R Z7677 u40 40) u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R Z7720 u40 40) u47 47),(R u65 Z23 65)⟩,⟨(R u32 Z764 32),Z4998,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1689 65),(R Z6090 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),(R (R Z7031 u47 47) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z193 1),Z4057,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u1 Z193 1)⟩,⟨(R u68 Z1012 68),Z5284,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,(R Z6386 u110 110),Z1924,Z1924⟩,⟨Z2893,Z7227,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z422 65),Z4375,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1179,Z5555,Z1179,Z1179⟩,⟨Z2193,(R Z6654 u40 40),Z2193,Z2193⟩,⟨(R (R Z3205 u110 110) u122 122),Z7425,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z633 78),Z4636,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1406 32),Z5805,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6871 u40 40) u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3446,Z7576,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,(R (R Z7754 u30 30) u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,Z5030,Z859,Z859⟩,⟨(R u106 Z1743 106),(R Z6158 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2748 117),(R Z7089 u40 40),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u86 Z257 86),Z4108,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u117 Z1062 117),Z5334,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,Z6466,Z1969,Z1969⟩,⟨(R u57 Z2916 57),(R Z7262 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4420,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1233 u96 96),Z5583,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2233,(R (R Z6700 u64 64) u110 110),Z2233,Z2233⟩,⟨(R Z3260 u123 123),(R Z7448 u30 30),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u78 Z695 78),Z4694,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1485,Z5834,Z1485,Z1485⟩,⟨Z2602,(R Z6916 u64 64),Z2602,Z2602⟩,⟨Z3540,Z7635,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3829,(R (R Z7784 u40 40) u47 47),(R u4 Z151 4)⟩,⟨Z917,Z5196,Z917,Z917⟩,⟨(R Z1814 u103 103),Z6234,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2784 117),(R Z7151 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z321,Z4218,Z321,Z321⟩,⟨(R u86 Z1120 86),(R Z5372 u103 103),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2072,(R Z6530 u64 64),Z2072,Z2072⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7300,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u4 Z551 4),Z4512,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,Z5683,Z1302,Z1302⟩,⟨Z2302,(R Z6773 u40 40),Z2302,Z2302⟩,⟨Z3351,(R Z7468 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z719,Z4925,Z719,Z719⟩,⟨(R u32 Z1556 32),Z5970,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2662,(R Z6942 u110 110),Z2662,Z2662⟩,⟨Z3613,(R Z7657 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R Z7821 u40 40),(R u68 Z167 68)⟩,⟨(R u4 Z973 4),Z5234,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6322,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),Z7189,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4268,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1143,(R Z5521 u103 103),Z1143,Z1143⟩,⟨(R u121 Z2121 121),(R Z6598 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3105,(R (R Z7396 u47 47) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z589 68),Z4600,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1368 91),(R Z5727 u103 103),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2356,Z6822,Z2356,Z2356⟩,⟨Z3388,(R Z7516 u40 40),Z3388,Z3388⟩⟩,⟨⟨Z743,Z4948,Z743,Z743⟩,⟨(R u91 Z1598 91),Z6034,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u124 Z2697 124),(R (R Z6995 u30 30) u40 40),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3672,(R Z7687 u64 64),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3683,(R (R Z7696 u30 30) u64 64),(R u1 Z10 1)⟩,⟨Z748,Z4970,Z748,Z748⟩,⟨(R u32 Z1614 32),Z6050,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 Z2706 124),(R Z7006 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3881,(R (R Z7831 u47 47) u64 64),(R u68 Z172 68)⟩,⟨(R u4 Z984 4),Z5256,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z6342,Z1865,Z1865⟩,⟨(R u117 Z2845 117),Z7194,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4284,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1158,Z5528,Z1158,Z1158⟩,⟨(R u106 Z2164 106),(R Z6618 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7409,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z615,Z4607,Z615,Z615⟩,⟨(R u91 Z1375 91),(R Z5741 u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2446,(R Z6833 u40 40),Z2446,Z2446⟩,⟨Z3418,(R Z7538 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7733 u30 30),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5006 u103 103),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1706,Z6110,Z1706,Z1706⟩,⟨(R u53 Z2736 53),Z7041,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4077 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z1942,Z6406,Z1942,Z1942⟩,⟨Z2903,Z7240,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z431 65),Z4398,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1191 32),Z5562,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2212 u47 47),(R (R Z6669 u40 40) u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7433 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z641,Z4645,Z641,Z641⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5812,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6886,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R (R Z7593 u30 30) u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3794,(R (R Z7760 u30 30) u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z887 u22 22),Z5042,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1755 106),Z6178,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2753,Z7110,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z269 78),Z4118,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u86 Z1103 86),(R Z5352 u103 103),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1975 u110 110),Z6486,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2922 57),(R (R Z7279 u40 40) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4479,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5659 u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2241 u123 123),(R Z6710 u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u124 Z3301 124),Z7453,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4708,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1499,Z5858,Z1499,Z1499⟩,⟨Z2613,(R Z6926 u40 40),Z2613,Z2613⟩,⟨Z3563,(R Z7643 u30 30),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,(R (R Z7793 u64 64) u110 110),(R u4 Z156 4)⟩,⟨(R Z943 u27 27),Z5203,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1822 4),Z6286,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7162 u40 40) u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z333 u103 103),Z4230,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u86 Z1126 86),Z5393,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z6545 u30 30) u40 40),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3011 57),Z7335,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4536 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1316,Z5697,Z1316,Z1316⟩,⟨(R Z2321 u47 47),Z6785,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3359,(R (R Z7476 u40 40) u47 47),Z3359,Z3359⟩⟩,⟨⟨Z732,Z4932,Z732,Z732⟩,⟨Z1567,Z5994,Z1567,Z1567⟩,⟨Z2669,(R Z6958 u64 64),Z2669,Z2669⟩,⟨Z3619,(R Z7666 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z7703,(R u1 Z14 1)⟩,⟨Z752,Z4975,Z752,Z752⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6066,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2715,(R Z7021 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z176 1),Z3885,(R (R (R Z7837 u40 40) u47 47) u110 110),(R u1 Z176 1)⟩,⟨(R u4 Z990 4),(R Z5263 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z6354,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2881 u64 64),(R Z7199 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4296,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1165,(R Z5534 u103 103),Z1165,Z1165⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6630 u40 40),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3158,Z7414,Z3158,Z3158⟩⟩,⟨⟨(R Z621 u14 14),Z4618,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5746 u103 103),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R Z2451 u103 103) u112 112),(R (R Z6847 u30 30) u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3425,(R (R Z7553 u40 40) u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R Z7738 u30 30) u47 47),(R u65 Z32 65)⟩,⟨Z811,(R Z5011 u103 103),Z811,Z811⟩,⟨Z1724,Z6126,Z1724,Z1724⟩,⟨(R u117 Z2740 117),Z7071,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4088,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u53 Z1041 53),Z5308,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1948 u40 40),(R Z6425 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2907,(R Z7247 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4406,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u86 Z1209 86),Z5573,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2219,Z6682,Z2219,Z2219⟩,⟨(R Z3237 u47 47),(R Z7438 u40 40),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z681 78),Z4674,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1470 u30 30),Z5824,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2579,(R Z6907 u30 30),Z2579,Z2579⟩,⟨Z3500,(R Z7606 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z891 86),Z5047,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1771,Z6202,Z1771,Z1771⟩,⟨(R u53 Z2758 53),(R Z7117 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z301,Z4198,Z301,Z301⟩,⟨(R u86 Z1110 86),Z5359,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6494 u30 30),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z2929 57),(R Z7286 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4490,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5674,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6736,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3321,(R Z7457 u110 110),Z3321,Z3321⟩⟩,⟨⟨Z707,Z4718,Z707,Z707⟩,⟨(R u78 Z1536 78),Z5865,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2635,Z6933,Z2635,Z2635⟩,⟨Z3586,(R (R Z7648 u30 30) u110 110),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3854,(R (R Z7805 u40 40) u47 47),(R u68 Z160 68)⟩,⟨(R u91 Z952 91),(R Z5224 u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1834 4),Z6302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),Z7173,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4245,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1130,Z5406,Z1130,Z1130⟩,⟨(R u57 Z2097 57),(R Z6562 u30 30),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 Z3097 124),(R (R Z7361 u30 30) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4546 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1326,Z5704,Z1326,Z1326⟩,⟨(R Z2342 u110 110),Z6798,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3376,(R (R Z7483 u47 47) u110 110),Z3376,Z3376⟩⟩,⟨⟨Z736,Z4938,Z736,Z736⟩,⟨(R u91 Z1590 91),Z6010,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2678,(R Z6976 u40 40),Z2678,Z2678⟩,⟨Z3637,(R (R Z7674 u40 40) u110 110),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7710,(R u65 Z20 65)⟩,⟨Z756,Z4993,Z756,Z756⟩,⟨Z1659,(R Z6078 u40 40),Z1659,Z1659⟩,⟨(R u53 Z2724 53),(R Z7025 u40 40),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4054,(R (R Z7842 u40 40) u64 64),(R u1 Z186 1)⟩,⟨(R u68 Z1006 68),Z5277,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),(R Z6378 u40 40),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2890,(R Z7209 u40 40),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z415 65),Z4310,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1176,(R Z5541 u103 103),Z1176,Z1176⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6646,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7422 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4633,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5794,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6866 u47 47),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3441,(R (R Z7565 u47 47) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R (R Z7747 u30 30) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z843 65),Z5025,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1737 u42 42),(R Z6145 u40 40),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u117 Z2744 117),(R Z7079 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4100,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5329 u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1962,(R Z6448 u64 64),Z1962,Z1962⟩,⟨Z2911,(R (R Z7256 u30 30) u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4415,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1218,Z5579,Z1218,Z1218⟩,⟨Z2226,(R Z6694 u110 110),Z2226,Z2226⟩,⟨Z3257,(R Z7444 u30 30),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z689 78),Z4688,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1476,Z5830,Z1476,Z1476⟩,⟨Z2583,(R Z6911 u40 40),Z2583,Z2583⟩,⟨Z3536,(R (R Z7629 u64 64) u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3826,(R Z7781 u64 64),(R u4 Z144 4)⟩,⟨(R u86 Z903 86),Z5053,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1794,(R Z6222 u47 47),Z1794,Z1794⟩,⟨(R u117 Z2781 117),Z7137,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z309,(R Z4210 u103 103),Z309,Z309⟩,⟨(R u86 Z1117 86),(R Z5367 u103 103),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6514,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u121 Z2942 121),Z7294,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z541,Z4506,Z541,Z541⟩,⟨(R u121 Z1280 121),Z5679,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6752,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3337,Z7461,Z3337,Z3337⟩⟩,⟨⟨Z713,Z4732,Z713,Z713⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5958,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2658,Z6937,Z2658,Z2658⟩,⟨Z3594,Z7653,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R Z7818 u40 40),(R u68 Z164 68)⟩,⟨(R u91 Z961 91),Z5230,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1853 68),Z6314,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z7185 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4252,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1135,Z5413,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6577 u40 40),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z7385 u40 40) u47 47),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4552 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1337 u122 122),(R Z5721 u103 103),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2347,Z6818,Z2347,Z2347⟩,⟨Z3384,Z7501,Z3384,Z3384⟩⟩,⟨⟨Z740,Z4944,Z740,Z740⟩,⟨Z1595,(R Z6026 u64 64),Z1595,Z1595⟩,⟨(R Z2692 u60 60),Z6990,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3647,(R Z7681 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7721 u40 40),(R u65 Z24 65)⟩,⟨(R u48 Z765 48),Z5000,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u65 Z1692 65),Z6094,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4058,(R (R Z7851 u64 64) u110 110),(R u65 Z202 65)⟩,⟨(R u68 Z1013 68),Z5288,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1929,Z6394,Z1929,Z1929⟩,⟨Z2895,Z7230,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),Z4376,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1180,Z5557,Z1180,Z1180⟩,⟨Z2198,(R (R Z6658 u40 40) u110 110),Z2198,Z2198⟩,⟨(R Z3206 u122 122),Z7426,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u78 Z634 78),Z4641,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5806,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6872 u40 40),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3462,(R Z7577 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R (R (R Z7755 u30 30) u40 40) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,Z5031,Z864,Z864⟩,⟨(R u106 Z1746 106),Z6162,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2749 117),(R Z7094 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4113,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u117 Z1064 117),Z5335,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u110 110),(R Z6469 u40 40),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2917 57),(R Z7264 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4470 u103 103),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1235,Z5586,Z1235,Z1235⟩,⟨(R Z2236 u123 123),(R Z6702 u47 47),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3263 u123 123),(R (R Z7449 u30 30) u110 110),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u78 Z699 78),Z4696,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1495,Z5837,Z1495,Z1495⟩,⟨(R Z2607 u122 122),Z6917,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3542,(R Z7637 u40 40),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3830,(R (R Z7786 u40 40) u64 64),(R u4 Z152 4)⟩,⟨(R Z938 u27 27),(R Z5197 u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1815,Z6262,Z1815,Z1815⟩,⟨(R u117 Z2785 117),(R Z7152 u40 40),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z328,Z4219,Z328,Z328⟩,⟨(R u86 Z1122 86),Z5386,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6532 u64 64),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2951 57),(R Z7301 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4520 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1309 u30 30),Z5685,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2316 u47 47),Z6781,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3352,Z7472,Z3352,Z3352⟩⟩,⟨⟨Z722,(R Z4926 u103 103),Z722,Z722⟩,⟨(R u32 Z1557 32),Z5974,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2663 u123 123),(R Z6943 u47 47),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3614,(R Z7659 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,(R (R Z7822 u40 40) u64 64),(R u68 Z168 68)⟩,⟨(R u4 Z976 4),(R Z5247 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R Z6326 u40 40),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2833 117),Z7190,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4270 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1146,Z5523,Z1146,Z1146⟩,⟨(R u121 Z2123 121),(R Z6600 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7400,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4602,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1369 91),(R Z5728 u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u48 Z2362 48),(R Z6823 u40 40),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,Z7520,Z3412,Z3412⟩⟩,⟨⟨Z744,Z4950,Z744,Z744⟩,⟨Z1599,Z6038,Z1599,Z1599⟩,⟨Z2699,(R (R Z6998 u30 30) u47 47),Z2699,Z2699⟩,⟨Z3675,(R Z7688 u30 30),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3684,Z7697,(R u1 Z11 1)⟩,⟨Z749,Z4971,Z749,Z749⟩,⟨(R u32 Z1623 32),Z6054,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2707 124),(R Z7008 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3882,(R (R Z7833 u40 40) u110 110),(R u68 Z173 68)⟩,⟨(R u4 Z986 4),Z5257,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,(R Z6346 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2847 117),Z7195,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4289,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1160,Z5530,Z1160,Z1160⟩,⟨(R u106 Z2166 106),Z6622,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7410 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z618,Z4608,Z618,Z618⟩,⟨(R u91 Z1378 91),(R Z5742 u103 103),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6837,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3420,(R Z7540 u40 40),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7735 u30 30) u40 40),(R u65 Z29 65)⟩,⟨(R u78 Z785 78),(R Z5007 u103 103),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R u117 Z2737 117),Z7042,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4079 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1036 53),Z5302,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1944,(R Z6410 u30 30),Z1944,Z1944⟩,⟨Z2904,(R Z7242 u40 40),Z2904,Z2904⟩⟩,⟨⟨Z436,Z4400,Z436,Z436⟩,⟨(R u32 Z1200 32),Z5564,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2215 u47 47),(R (R Z6670 u40 40) u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3233 u64 64),(R Z7434 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z651,Z4646,Z651,Z651⟩,⟨Z1447,Z5813,Z1447,Z1447⟩,⟨Z2560,(R Z6900 u64 64),Z2560,Z2560⟩,⟨Z3493,(R (R Z7596 u30 30) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3795,(R (R Z7762 u30 30) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z888,Z5043,Z888,Z888⟩,⟨Z1761,Z6182,Z1761,Z1761⟩,⟨(R u53 Z2754 53),(R Z7112 u40 40),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4120,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1104 86),Z5354,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1976 u110 110),(R Z6489 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2926 57),(R (R Z7280 u40 40) u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4480,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 Z1268 121),(R Z5661 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z6712 u64 64),Z2242,Z2242⟩,⟨(R (R Z3314 u96 96) u112 112),Z7454,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4714,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u86 Z1531 86),Z5859,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2623,(R Z6929 u47 47),Z2623,Z2623⟩,⟨Z3566,(R Z7644 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R (R Z7795 u47 47) u64 64),(R u4 Z157 4)⟩,⟨(R u91 Z945 91),Z5206,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1827 4),(R Z6290 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,(R (R Z7167 u47 47) u110 110),Z2806,Z2806⟩⟩,⟨⟨Z334,Z4234,Z334,Z334⟩,⟨(R u86 Z1127 86),Z5395,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2082 u112 112),(R (R Z6546 u30 30) u40 40),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3013 57),(R Z7337 u40 40),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4538 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1319,Z5698,Z1319,Z1319⟩,⟨Z2332,Z6786,Z2332,Z2332⟩,⟨Z3372,(R Z7477 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z733,Z4933,Z733,Z733⟩,⟨Z1568,Z5998,Z1568,Z1568⟩,⟨Z2670,(R Z6965 u40 40),Z2670,Z2670⟩,⟨Z3620,(R Z7667 u40 40),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R Z7704 u64 64),(R u1 Z15 1)⟩,⟨Z753,Z4977,Z753,Z753⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6070,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z7022 u40 40),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3886,(R (R Z7838 u40 40) u110 110),(R u1 Z180 1)⟩,⟨(R u68 Z999 68),(R Z5264 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z6362 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7200,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4298,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1166,(R Z5537 u103 103),Z1166,Z1166⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6634,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3175,Z7416,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z626 78),Z4620,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5748 u103 103),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6850 u40 40),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3427,(R (R Z7554 u40 40) u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R Z7739 u30 30),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5021,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),(R Z6130 u30 30),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2741 117),(R Z7072 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z4090,Z225,Z225⟩,⟨(R u53 Z1043 53),Z5309,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,Z6430,Z1951,Z1951⟩,⟨Z2908,(R Z7248 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R Z464 u42 42),Z4408,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u86 Z1211 86),Z5575,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2220,(R Z6685 u64 64),Z2220,Z2220⟩,⟨Z3245,(R Z7440 u110 110),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z683 78),Z4676,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1471 u30 30),Z5826,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2580,Z6908,Z2580,Z2580⟩,⟨Z3501,(R Z7617 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R (R (R Z7767 u30 30) u47 47) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z895 86),Z5049,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1776,Z6206,Z1776,Z1776⟩,⟨(R u53 Z2759 53),(R Z7122 u40 40),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z302,Z4200,Z302,Z302⟩,⟨(R u86 Z1113 86),Z5361,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6506,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u121 Z2939 121),(R (R Z7287 u47 47) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4496,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5675,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2270 106),Z6740,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3323,(R Z7458 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z708,Z4719,Z708,Z708⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5868,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2639,Z6934,Z2639,Z2639⟩,⟨Z3589,(R (R Z7649 u30 30) u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R Z7806 u40 40),(R u68 Z161 68)⟩,⟨(R u91 Z954 91),Z5226,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1838 4),Z6306,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z7179,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4246,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1131,Z5407,Z1131,Z1131⟩,⟨(R u57 Z2100 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3098 124),(R Z7364 u40 40),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4547 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,Z5707,Z1328,Z1328⟩,⟨(R Z2344 u110 110),(R Z6800 u40 40),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3378,(R (R Z7485 u64 64) u110 110),Z3378,Z3378⟩⟩,⟨⟨Z737,Z4940,Z737,Z737⟩,⟨(R u91 Z1591 91),(R Z6014 u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2689,(R Z6981 u64 64),Z2689,Z2689⟩,⟨Z3639,(R (R Z7675 u40 40) u47 47),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z7712 u40 40),(R u65 Z21 65)⟩,⟨Z757,Z4994,Z757,Z757⟩,⟨(R u1 Z1663 1),Z6082,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),(R (R Z7026 u40 40) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z187 1),Z4055,(R (R Z7845 u64 64) u110 110),(R u1 Z187 1)⟩,⟨(R u68 Z1008 68),Z5281,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),(R Z6379 u40 40),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2891,(R Z7221 u40 40),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z418 65),Z4312,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,Z5551,Z1177,Z1177⟩,⟨Z2189,(R Z6650 u64 64),Z2189,Z2189⟩,⟨(R (R Z3182 u30 30) u64 64),Z7423,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4634,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,Z5795,Z1394,Z1394⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R Z6869 u40 40),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3443,Z7567,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,(R (R Z7750 u30 30) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1738 u42 42),(R Z6146 u40 40),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2745 117),(R Z7081 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4104,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5331,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1963,Z6450,Z1963,Z1963⟩,⟨(R u57 Z2914 57),(R Z7259 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4416,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u86 Z1221 86),Z5580,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2228,(R (R Z6697 u64 64) u110 110),Z2228,Z2228⟩,⟨(R Z3258 u123 123),(R Z7446 u30 30),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u78 Z690 78),Z4690,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1479,Z5831,Z1479,Z1479⟩,⟨Z2585,(R Z6913 u110 110),Z2585,Z2585⟩,⟨Z3538,(R (R Z7631 u47 47) u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3827,(R Z7782 u40 40),(R u4 Z145 4)⟩,⟨(R u86 Z908 86),Z5056,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1805,Z6226,Z1805,Z1805⟩,⟨(R u117 Z2782 117),(R Z7139 u40 40),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z310,(R Z4212 u103 103),Z310,Z310⟩,⟨(R u86 Z1118 86),(R Z5369 u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2003 u47 47),(R Z6518 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2943 121),(R Z7297 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,Z4508,Z546,Z546⟩,⟨Z1288,Z5681,Z1288,Z1288⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6753,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3339,(R Z7462 u40 40),Z3339,Z3339⟩⟩,⟨⟨Z716,Z4921,Z716,Z716⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨(R Z2660 u123 123),Z6939,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3595,(R Z7654 u40 40),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R (R Z7819 u40 40) u110 110),(R u68 Z165 68)⟩,⟨Z966,Z5231,Z966,Z966⟩,⟨(R u68 Z1854 68),Z6316,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R Z7187 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4258,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1137,Z5414,Z1137,Z1137⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6590 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z7386 u40 40),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4590,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1338 u122 122),(R Z5723 u103 103),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u48 Z2350 48),(R Z6819 u30 30),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,Z7510,Z3385,Z3385⟩⟩,⟨⟨Z741,Z4946,Z741,Z741⟩,⟨(R u91 Z1596 91),(R Z6028 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2693,(R Z6991 u64 64),Z2693,Z2693⟩,⟨Z3651,(R (R Z7684 u64 64) u110 110),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z7722 u40 40) u64 64),(R u65 Z25 65)⟩,⟨(R u32 Z766 32),Z5001,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1698 65),(R Z6098 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2731 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4060,(R (R Z7852 u47 47) u64 64),(R u65 Z206 65)⟩,⟨(R u68 Z1015 68),Z5290,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,(R Z6398 u64 64),Z1931,Z1931⟩,⟨Z2896,(R Z7232 u40 40),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z427 65),(R Z4380 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1181,Z5558,Z1181,Z1181⟩,⟨Z2204,(R (R Z6661 u40 40) u47 47),Z2204,Z2204⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7428 u40 40),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z635 78),Z4642,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1423 91),Z5807,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6873 u40 40) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3465,Z7586,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R (R (R Z7756 u30 30) u40 40) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨Z873,Z5032,Z873,Z873⟩,⟨(R u106 Z1749 106),(R Z6166 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2750 117),(R Z7101 u40 40),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4114,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1065 117),Z5336,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1972 u110 110),(R Z6470 u40 40),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2918 57),(R Z7266 u40 40),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,(R Z4472 u103 103),Z493,Z493⟩,⟨(R u57 Z1242 57),(R Z5654 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u123 123),(R (R Z6705 u47 47) u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u124 Z3291 124),(R (R Z7450 u30 30) u47 47),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4702,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1496,Z5853,Z1496,Z1496⟩,⟨(R Z2608 u122 122),Z6920,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3543,(R Z7639 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3831,(R Z7788 u47 47),(R u4 Z153 4)⟩,⟨Z940,Z5199,Z940,Z940⟩,⟨(R Z1816 u103 103),Z6266,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7159 u40 40) u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z329 u103 103),Z4220,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u86 Z1123 86),Z5388,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6534 u30 30),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2953 57),(R Z7304 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4522 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1310 u30 30),Z5686,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2318 u47 47),Z6782,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3353,(R Z7473 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z728 u47 47),Z4928,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1561 32),Z5978,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2665 u123 123),Z6944,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3615,Z7660,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R Z7826 u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z978 4),Z5249,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6330,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2834 117),Z7191,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4272 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1151,Z5524,Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7401 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4604,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1370 91),(R Z5730 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2439,(R Z6828 u64 64),Z2439,Z2439⟩,⟨Z3413,(R (R Z7525 u30 30) u40 40),Z3413,Z3413⟩⟩,⟨⟨Z745,Z4951,Z745,Z745⟩,⟨(R Z1603 u96 96),Z6042,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u124 Z2700 124),(R (R Z7000 u30 30) u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3677,(R (R Z7691 u30 30) u40 40),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37072 ok37072)
