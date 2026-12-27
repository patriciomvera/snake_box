import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s24452 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123154228576346) (lf 155653) (lf 155653)) (node (lf 11476967565) (lf 1080989262411497526) (lf 11476967565) (lf 11476967565)) (node (lf 14430036119) (lf 1044913185855340558) (lf 14430036119) (lf 14430036119)) (lf 1711436586065756268)) (node (node (lf 13624270987) (lf 136347495350300) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296204436) (lf 9150666036628746534988) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 57731139018789) (lf 990879889018322966) (lf 57731139018789) (lf 57731139018789)) (lf 3260721)) (node (node (lf 5838921751) (lf 1144046255204073500) (lf 5838921751) (lf 5838921751)) (node (lf 104465954111648) (lf 1022399588314824718) (lf 104465954111648) (lf 104465954111648)) (node (lf 1941731) (lf 855771894291857440) (lf 1941731) (lf 1941731)) (lf 3375473)) (node (node (lf 1318945) (lf 1144013269854765108) (lf 1318945) (lf 1318945)) (node (lf 8707854109071898132620) (lf 738667308729532428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 12348522552) (lf 811091) (lf 811091)) (lf 131948911902727))) (node (node (node (lf 1335435) (lf 1144039658604183652) (lf 1335435) (lf 1335435)) (node (lf 34637904994319) (lf 8486421110491804434490) (lf 34637904994319) (lf 34637904994319)) (node (lf 1843353) (lf 82473304375316) (lf 1843353) (lf 1843353)) (lf 140204310257855)) (node (node (lf 9597698182) (lf 112156226453532) (lf 9597698182) (lf 9597698182)) (node (lf 11511308765289750265880) (lf 1135043453861691470) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 108203214782563297027211302) (lf 108861718052886) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522875)) (node (node (lf 12416393367) (lf 6040240174) (lf 12416393367) (lf 12416393367)) (node (lf 15369576645) (lf 124805307662368) (lf 15369576645) (lf 15369576645)) (node (lf 7584194637) (lf 990893084097576996) (lf 7584194637) (lf 7584194637)) (lf 3375485)) (node (node (lf 10773348927599102173188) (lf 9150548929844295155764) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 62128917192781) (lf 114358605185036) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131061) (lf 1818684) (lf 8121131061) (lf 8121131061)) (lf 1116991672695062580))) (node (node (node (lf 188423) (lf 112155286683676) (lf 188423) (lf 188423)) (node (lf 16174686353) (lf 1116994970223067194) (lf 16174686353) (lf 16174686353)) (node (lf 140202833862871) (lf 91269397528596) (lf 140202833862871) (lf 140202833862871)) (lf 3260681)) (node (node (lf 10805715085) (lf 117653784674332) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998078634) (lf 1135039055815114842) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500754985) (lf 999890387076431898) (lf 66527500754985) (lf 66527500754985)) (lf 3440975)) (node (node (lf 50031738707979) (lf 1135009369000722478) (lf 50031738707979) (lf 50031738707979)) (node (lf 7047094345) (lf 2056412) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 999900283486535718) (lf 7584211023) (lf 7584211023)) (lf 9060073500)) (node (node (lf 126455045701766) (lf 9372062981116543303732) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 990874390923231246) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 122060556337232) (lf 8121147495) (lf 8121147495)) (lf 136348502523958))) (node (node (node (lf 1253521) (lf 98962086723612) (lf 1253521) (lf 1253521)) (node (lf 33538930286613) (lf 9372026955618059157562) (lf 33538930286613) (lf 33538930286613)) (node (lf 123710025113761) (lf 8560181044298291658772) (lf 123710025113761) (lf 123710025113761)) (lf 3490079)) (node (node (lf 14161207443) (lf 1035951066443415580) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705583) (lf 9298194966416557129828) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150666052579048063144) (lf 108861986488346) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408225)) (node (node (lf 33537050976269) (lf 1035953265466703918) (lf 33537050976269) (lf 33537050976269)) (node (lf 13758980235) (lf 81373255860236) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 990893084902883376) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 138546786828295)) (node (node (lf 11879653541) (lf 139646433083446) (lf 11879653541) (lf 11879653541)) (node (lf 2007237) (lf 999887087736193038) (lf 2007237) (lf 2007237)) (lf 2039929) (lf 1035940073407561804)))) (node (node (node (node (lf 286731) (lf 138547391594586) (lf 286731) (lf 286731)) (node (lf 15906152589) (lf 1080990361923141686) (lf 15906152589) (lf 15906152589)) (node (lf 9076798001593970114710) (lf 104463134605326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516)) (node (node (lf 1155085) (lf 102259816349724) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 1135024762163740750) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705812644037) (lf 6789149499130388987926) (lf 134705812644037) (lf 134705812644037)) (lf 3408183)) (node (node (lf 963853893275631750) (lf 98959670804526) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13356277955) (lf 16845488142) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 999903581618815008) (lf 1958115) (lf 1958115)) (lf 3482023)) (node (node (lf 15100813465) (lf 8264979113515059462196) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 7010555458514021908492) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023669) (lf 14899675192) (lf 2023669) (lf 2023669)) (lf 139646903238702))) (node (node (node (lf 1597603) (lf 1117019160351539302) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169870) (lf 9371864826031473524794) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1117015867253129368) (lf 990876590349172756) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1148555360443547838)) (node (node (lf 3288473615) (lf 1080976068271767580) (lf 3288473615) (lf 3288473615)) (node (lf 16711622837) (lf 9150593984532266614870) (lf 16711622837) (lf 16711622837)) (node (lf 128108608413863) (lf 1044957169407819798) (lf 128108608413863) (lf 128108608413863)) (lf 3309885)) (node (node (lf 1253525) (lf 136347495350318) (lf 1253525) (lf 1253525)) (node (lf 56630687899719) (lf 1022418281489170468) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 104464611000356) (lf 16175177957) (lf 16175177957)) (lf 3473789)) (node (node (lf 12148088997) (lf 8855446060660679245876) (lf 12148088997) (lf 12148088997)) (node (lf 123709085556937) (lf 127552744914956) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980582645) (lf 14899724350) (lf 16980582645) (lf 16980582645)) (lf 102263641554998))) (node (node (node (lf 1237127) (lf 123151745138716) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 8855446063959214129210) (lf 3691421747) (lf 3691421747)) (node (lf 17047486687) (lf 96766955749396) (lf 17047486687) (lf 17047486687)) (lf 3244301)) (node (node (lf 14027071633) (lf 1080981565829988380) (lf 14027071633) (lf 14027071633)) (node (lf 9224227823600260169882) (lf 8855464099248444571744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642313) (lf 828746997858500634) (lf 66528037642313) (lf 66528037642313)) (lf 3408215)) (node (node (lf 12483518602) (lf 131948912164910) (lf 12483518602) (lf 12483518602)) (node (lf 15638012103) (lf 5903597691702104670220) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 120957419618342) (lf 7449927727) (lf 7449927727)) (lf 112159112134684)) (node (node (lf 3825541159) (lf 1008908577555300406) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 6125012664882062114830) (lf 1728707) (lf 1728707)) (node (lf 8523800663) (lf 1818844) (lf 8523800663) (lf 8523800663)) (lf 918836587491065914))) (node (node (node (lf 1646745) (lf 1080962874132037660) (lf 1646745) (lf 1646745)) (node (lf 93091568025196665124454420) (lf 963882476215320652) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101206689) (lf 14765162516) (lf 15101206689) (lf 15101206689)) (lf 3277089)) (node (node (lf 1220629) (lf 1144037459110920220) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 9372063007504822370404) (lf 8523341879) (lf 8523341879)) (node (lf 9150666052578913616040) (lf 1044957169676255258) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391845)) (node (node (lf 4228128795) (lf 1117019159478976558) (lf 4228128795) (lf 4228128795)) (node (lf 44535388872717) (lf 7010456379322219577356) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587504) (lf 122057602334768) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8925921326)) (node (node (lf 15637815465) (lf 1117010363385823286) (lf 15637815465) (lf 15637815465)) (node (lf 16443285653) (lf 90169483231246) (lf 16443285653) (lf 16443285653)) (lf 16712130793) (lf 123154228576334)))) (node (node (node (node (lf 1138821) (lf 1117015861950873696) (lf 1138821) (lf 1138821)) (node (lf 129754184630412) (lf 1135043453861691446) (lf 129754184630412) (lf 129754184630412)) (node (lf 1761433) (lf 108861181181966) (lf 1761433) (lf 1761433)) (lf 1139548161054703836)) (node (node (lf 13758472331) (lf 1026922976333217820) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407757334) (lf 1080987063388209230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003074085041039229092) (lf 96767089967126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227961)) (node (node (lf 1677910037) (lf 1008905279020367918) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 124804502355988) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 114359947362336) (lf 1859755) (lf 1859755)) (lf 3473779)) (node (node (lf 2617548835) (lf 9371783757939645825076) (lf 2617548835) (lf 2617548835)) (node (lf 12322920480632667160590) (lf 828739301277106188) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023603) (lf 13153894460) (lf 2023603) (lf 2023603)) (lf 98964972617780))) (node (node (node (lf 172037) (lf 1135039056419192944) (lf 172037) (lf 172037)) (node (lf 62125695688721) (lf 1080966172667134010) (lf 62125695688721) (lf 62125695688721)) (node (lf 1558312547386998810) (lf 720657308266528788) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3293443)) (node (node (lf 5435957261) (lf 6040436764) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 9298276023513268551766) (lf 1531963) (lf 1531963)) (node (lf 8781695141208057757862) (lf 720660606801412122) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227973)) (node (node (lf 1269787) (lf 102259816349742) (lf 1269787) (lf 1269787)) (node (lf 1035937878814244998) (lf 124806918275128) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484325) (lf 127554355527716) (lf 16980484325) (lf 16980484325)) (lf 3383707)) (node (node (lf 1368103) (lf 8855464075059188760628) (lf 1368103) (lf 1368103)) (node (lf 132505178579089) (lf 999880490666328078) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980549861) (lf 114362363281476) (lf 16980549861) (lf 16980549861)) (lf 123154362794038))) (node (node (node (lf 1187975) (lf 136347495284764) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 8486529196882861523002) (lf 12148170915) (lf 12148170915)) (node (lf 23623114832) (lf 101165002326036) (lf 23623114832) (lf 23623114832)) (lf 3227925)) (node (node (lf 1543675923) (lf 123151745499164) (lf 1543675923) (lf 1543675923)) (node (lf 68723570810909) (lf 9150666047623862812768) (lf 68723570810909) (lf 68723570810909)) (node (lf 132506789404841) (lf 120956614311962) (lf 132506789404841) (lf 132506789404841)) (lf 3359067)) (node (node (lf 18143888236557) (lf 1117010363385823278) (lf 18143888236557) (lf 18143888236557)) (node (lf 1712329) (lf 999877191997177868) (lf 1712329) (lf 1712329)) (node (lf 16175194343) (lf 990896382766727206) (lf 16175194343) (lf 16175194343)) (lf 9060433948)) (node (node (lf 7046766629) (lf 1135009369000722486) (lf 7046766629) (lf 7046766629)) (node (lf 1810643) (lf 999883789201260558) (lf 1810643) (lf 1810643)) (lf 7986667575) (lf 1026922978548154426))) (node (node (node (lf 1006739467) (lf 102258474139676) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 8855401037858544992332) (lf 101716973625493) (lf 101716973625493)) (node (lf 811075) (lf 5903651740395191353366) (lf 811075) (lf 811075)) (lf 3359023)) (node (node (lf 10182836931263069331460) (lf 1135032458745249820) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819308721) (lf 9298276032309361573990) (lf 12819308721) (lf 12819308721)) (node (lf 892971) (lf 747685503100567584) (lf 892971) (lf 892971)) (lf 3408231)) (node (node (lf 1812127759) (lf 1144046255204073518) (lf 1812127759) (lf 1812127759)) (node (lf 114912724033677) (lf 84671790792716) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085497268139327664) (lf 108863462883376) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 112159112134702)) (node (node (lf 3959808043) (lf 131948912263222) (lf 3959808043) (lf 3959808043)) (node (lf 1540295949585891350) (lf 96766553096206) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 1024123) (lf 131950455947342)))) (node (node (node (node (lf 1138823) (lf 1080989263955099748) (lf 1138823) (lf 1138823)) (node (lf 34637904994347) (lf 7896125300132025040954) (lf 34637904994347) (lf 34637904994347)) (node (lf 16711868617) (lf 1044957168870948878) (lf 16711868617) (lf 16711868617)) (lf 1720444884832141374)) (node (node (lf 5301985295) (lf 1135009369000722460) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 1135033558256894030) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 855766396733718550) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 3825410069) (lf 1144013269854748718) (lf 3825410069) (lf 3825410069)) (node (lf 13758931139) (lf 15234940950) (lf 13758931139) (lf 13758931139)) (node (lf 9224444023323630321834) (lf 14899478560) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408249)) (node (node (lf 11476983971) (lf 1080962874132250676) (lf 11476983971) (lf 11476983971)) (node (lf 53331750412361) (lf 120955674787852) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 13959299132) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035926879268028468))) (node (node (node (lf 1220741) (lf 1144052852743716988) (lf 1220741) (lf 1220741)) (node (lf 1450153) (lf 9150548933142830039098) (lf 1450153) (lf 1450153)) (node (lf 16980386013) (lf 990882087907393556) (lf 16980386013) (lf 16980386013)) (lf 3547567)) (node (node (lf 9731956877) (lf 131948912164892) (lf 9731956877) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 1080989262411497562) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62129454243941) (lf 999887088541499418) (lf 62129454243941) (lf 62129454243941)) (lf 3391821)) (node (node (lf 3959644179) (lf 1026922976333217838) (lf 3959644179) (lf 3959644179)) (node (lf 4899528773) (lf 16845881406) (lf 4899528773) (lf 4899528773)) (node (lf 2072813) (lf 828753594928267302) (lf 2072813) (lf 2072813)) (lf 3506559)) (node (node (lf 88859811120682653817520134) (lf 9150666023434607001652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1080978823225868432) (lf 5903633721598635327502) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16443547829) (lf 114362497499206) (lf 16443547829) (lf 16443547829)) (lf 131950321729590))) (node (node (node (lf 1187973) (lf 837768490630152220) (lf 1187973) (lf 1187973)) (node (lf 837768498751226002) (lf 8855473085556978401338) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025212113) (lf 9932603412) (lf 123710025212113) (lf 123710025212113)) (lf 3293463)) (node (node (lf 12013707411) (lf 136347495645212) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148527) (lf 9372063005305799114848) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904835899561) (lf 990896381961420826) (lf 136904835899561) (lf 136904835899561)) (lf 3490139)) (node (node (lf 33537051025421) (lf 138546787336238) (lf 33537051025421) (lf 33537051025421)) (node (lf 5302231115) (lf 666609714691473420) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 114360350015526) (lf 1974385) (lf 1974385)) (lf 131950321729564)) (node (node (lf 11342766245) (lf 1080976068271767606) (lf 11342766245) (lf 11342766245)) (node (lf 14161584277) (lf 720654009731645454) (lf 14161584277) (lf 14161584277)) (lf 17114783975) (lf 1144016568860000314))) (node (node (node (lf 11476770955) (lf 6040240156) (lf 11476770955) (lf 11476770955)) (node (lf 1098979476296319140) (lf 1080976068271882316) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1859779) (lf 999883789738131478) (lf 1859779) (lf 1859779)) (lf 3506479)) (node (node (lf 810731505810817156) (lf 1135033558256893980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465954111648) (lf 9372081032898448162936) (lf 104465954111648) (lf 104465954111648)) (node (lf 811051) (lf 999895885037305888) (lf 811051) (lf 811051)) (lf 3359083)) (node (node (lf 1288063580436119574) (lf 98962086740020) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 130306960629901) (lf 7674566187574735667212) (lf 130306960629901) (lf 130306960629901)) (node (lf 958515) (lf 14899609648) (lf 958515) (lf 958515)) (lf 125353251864622)) (node (node (lf 12550758563) (lf 1080987063388209206) (lf 12550758563) (lf 12550758563)) (node (lf 14967038151) (lf 8560117990604973473806) (lf 14967038151) (lf 14967038151)) (lf 2072827) (lf 1008923973201428566))))) (node (node (node (node (node (lf 90119) (lf 125353251864666) (lf 90119) (lf 90119)) (node (lf 11879620749) (lf 1117018059967332406) (lf 11879620749) (lf 11879620749)) (node (lf 16577650839) (lf 9529950222) (lf 16577650839) (lf 16577650839)) (lf 14020088513050675347516)) (node (node (lf 11476885643) (lf 138546787041308) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930791) (lf 9372026965513663807564) (lf 34638441930791) (lf 34638441930791)) (node (lf 107598678076773038304280644) (lf 999887088273063958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309873)) (node (node (lf 84023517546404981246148614) (lf 1135043453861691420) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12349472928) (lf 1022401787338113038) (lf 12349472928) (lf 12349472928)) (node (lf 2056429) (lf 120957016965152) (lf 2056429) (lf 2056429)) (lf 3408241)) (node (node (lf 6509830173) (lf 7527109350565335220276) (lf 6509830173) (lf 6509830173)) (node (lf 8707854107422429315212) (lf 90169349013516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 104465953177656) (lf 811059) (lf 811059)) (lf 136348368306222))) (node (node (node (lf 1597579) (lf 1144039658738401380) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 8855355991966666555450) (lf 34637770711055) (lf 34637770711055)) (node (lf 2040009) (lf 6789095454835348815892) (lf 2040009) (lf 2040009)) (lf 140203773386943)) (node (node (lf 1187857) (lf 1008918473160097820) (lf 1187857) (lf 1187857)) (node (lf 11511308765289616048152) (lf 1080981565830021206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135805726957799) (lf 114359276273686) (lf 135805726957799) (lf 135805726957799)) (lf 3195197)) (node (node (lf 1253527) (lf 123151745204270) (lf 1253527) (lf 1253527)) (node (lf 15369609413) (lf 138003608764448) (lf 15369609413) (lf 15369609413)) (node (lf 8389501029) (lf 101166076067876) (lf 8389501029) (lf 8389501029)) (lf 3391869)) (node (node (lf 12148056227) (lf 1080962874132348980) (lf 12148056227) (lf 12148056227)) (node (lf 62128917192777) (lf 122060555780108) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566565) (lf 108864402407486) (lf 8389566565) (lf 8389566565)) (lf 1135006071070359604))) (node (node (node (lf 319495) (lf 5234868252) (lf 319495) (lf 319495)) (node (lf 16174686377) (lf 1135009369000984634) (lf 16174686377) (lf 16174686377)) (node (lf 139653010940118) (lf 7010555462912068419604) (lf 139653010940118) (lf 139653010940118)) (lf 3293449)) (node (node (lf 11879456909) (lf 1008923970718318620) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998078618) (lf 1144046255204073562) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642341) (lf 91269800181786) (lf 66528037642341) (lf 66528037642341)) (lf 3457359)) (node (node (lf 102264984453258) (lf 1144016568389681198) (lf 102264984453258) (lf 102264984453258)) (node (lf 13490512069) (lf 1859806) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 8560118003799113007142) (lf 7584210991) (lf 7584210991)) (lf 98965106622492)) (node (node (lf 1384489) (lf 9372080995515052818484) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 999881590177972238) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 14765654096) (lf 8121147479) (lf 8121147479)) (lf 138547391594550))) (node (node (node (lf 1384593) (lf 1008905279020367900) (lf 1384593) (lf 1384593)) (node (lf 31339638464533) (lf 9298276008120105762874) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305041) (lf 999913476418306068) (lf 15101305041) (lf 15101305041)) (lf 3522847)) (node (node (lf 12013756563) (lf 1080987063388209180) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 9298240002412830916708) (lf 8523341883) (lf 8523341883)) (node (lf 8855486620552901755048) (lf 114359544709146) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473761)) (node (node (lf 10478020867438799962124) (lf 1080989262411497518) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 112163810721930) (lf 82472767504396) (lf 112163810721930) (lf 112163810721930)) (node (lf 13577312605488510795824) (lf 8560118009296671146032) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 138547525812252)) (node (node (lf 12416524453) (lf 1026938369496236086) (lf 12416524453) (lf 12416524453)) (node (lf 1613973) (lf 87970459942926) (lf 1613973) (lf 1613973)) (lf 1693419988264583272) (lf 1080976069681348684)))) (node (node (node (node (lf 548875) (lf 139646903238746) (lf 548875) (lf 548875)) (node (lf 96768433094796) (lf 1117024657037197366) (lf 96768433094796) (lf 96768433094796)) (node (lf 1843415) (lf 999906878945787918) (lf 1843415) (lf 1843415)) (lf 1139548161054703836)) (node (node (lf 9887580933094851559428) (lf 963872580610506780) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424633159703) (lf 131948912263246) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705812644005) (lf 747680005542428694) (lf 134705812644005) (lf 134705812644005)) (lf 3424567)) (node (node (lf 117657945956486) (lf 837768490630152238) (lf 117657945956486) (lf 117657945956486)) (node (lf 13624729795) (lf 1022405086275698708) (lf 13624729795) (lf 13624729795)) (node (lf 2056431) (lf 104464342564896) (lf 2056431) (lf 2056431)) (lf 3539313)) (node (node (lf 15100813457) (lf 8486340042399976734772) (lf 15100813457) (lf 15100813457)) (node (lf 12322920481182758551622) (lf 7674638245168773726220) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007267) (lf 127555697705016) (lf 2007267) (lf 2007267)) (lf 98964972421172))) (node (node (node (lf 7158066364012550996100) (lf 1117019160485757030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 102260621819962) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 50033349713947) (lf 999883789603913748) (lf 50033349713947) (lf 50033349713947)) (lf 1148555359906676926)) (node (node (lf 5435957263) (lf 1135019264605519900) (lf 5435957263) (lf 5435957263)) (node (lf 16711622825) (lf 9150611998930776129622) (lf 16711622825) (lf 16711622825)) (node (lf 135805189808295) (lf 14899396630) (lf 135805189808295) (lf 135805189808295)) (lf 3350935)) (node (node (lf 12416458905) (lf 138546787041326) (lf 12416458905) (lf 12416458905)) (node (lf 56630687948871) (lf 124805576097828) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980517101) (lf 8560181053094384680996) (lf 16980517101) (lf 16980517101)) (lf 3506557)) (node (node (lf 15369314469) (lf 9150593965840568942644) (lf 15369314469) (lf 15369314469)) (node (lf 132505178579145) (lf 6124985643284297842702) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712114405) (lf 127556100358206) (lf 16712114405) (lf 16712114405)) (lf 9060335670))) (node (node (node (lf 1368199) (lf 125351036829724) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 9150593969139103825978) (lf 3959857203) (lf 3959857203)) (node (lf 139653010940118) (lf 828743699323617300) (lf 139653010940118) (lf 139653010940118)) (lf 3260685)) (node (node (lf 14027202705) (lf 1117010363385823260) (lf 14027202705) (lf 14027202705)) (node (lf 33539064504349) (lf 9150612004428334268512) (lf 33539064504349) (lf 33539064504349)) (node (lf 132506789404901) (lf 999900282681229338) (lf 132506789404901) (lf 132506789404901)) (lf 3424599)) (node (node (lf 102264984453258) (lf 138546787237934) (lf 102264984453258) (lf 102264984453258)) (node (lf 14027399365) (lf 6124958620587021942796) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 122056931246118) (lf 8523735119) (lf 8523735119)) (lf 9060335644)) (node (node (lf 7046766631) (lf 1026922976333217846) (lf 7046766631) (lf 7046766631)) (node (lf 1728659) (lf 7010456380421731205134) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 15571058792) (lf 8523800631) (lf 8523800631)) (lf 102263507501114))) (node (node (node (lf 1646761) (lf 1116991671687872540) (lf 1646761) (lf 1646761)) (node (lf 101716973740197) (lf 963882476483821644) (lf 101716973740197) (lf 101716973740197)) (node (lf 1013431976714698912) (lf 1044957169273602068) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195173)) (node (node (lf 83417800140907063963435012) (lf 1035953265466703900) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523341871) (lf 9150666050922397696102) (lf 8523341871) (lf 8523341871)) (node (lf 909421) (lf 14899429402) (lf 909421) (lf 909421)) (lf 3424613)) (node (node (lf 2214780943) (lf 1135033558256893998) (lf 2214780943) (lf 2214780943)) (node (lf 12249124497688531386436) (lf 990876589812301836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8892402629997261095088) (lf 11811651632) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 9060139054)) (node (node (lf 15637881001) (lf 123151745499190) (lf 15637881001) (lf 15637881001)) (node (lf 1098999269451923604) (lf 7010510423617259749390) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16712114409) (lf 125353251864654)))) (node (node (node (node (lf 1204357) (lf 1135030260326170720) (lf 1204357) (lf 1204357)) (node (lf 129753781928076) (lf 1144050653250650166) (lf 129753781928076) (lf 129753781928076)) (node (lf 15101255881) (lf 114358739402766) (lf 15101255881) (lf 15101255881)) (lf 2089087)) (node (node (lf 13758505101) (lf 1035930175722176540) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730988573316399126) (lf 1117015860944044110) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8707908163813707907236) (lf 828744798835245078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277113)) (node (node (lf 2214797335) (lf 1080962874132037678) (lf 2214797335) (lf 2214797335)) (node (lf 55530505183301) (lf 1022401787874983958) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056395) (lf 122060555943968) (lf 2056395) (lf 2056395)) (lf 3506547)) (node (node (lf 11208532131) (lf 7896125296833490157620) (lf 11208532131) (lf 11208532131)) (node (lf 1712209) (lf 999900281741705228) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 13288128572) (lf 2056371) (lf 2056371)) (lf 1008905281503756340))) (node (node (node (lf 303109) (lf 1144046255673950320) (lf 303109) (lf 303109)) (node (lf 1369121227842846736) (lf 1116994970222968890) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12765696388194831515674) (lf 7010483405318030360596) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3416479)) (node (node (lf 3288604689) (lf 123151745400860) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 9372062999808240975958) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076843046387410583718) (lf 7010483408616565243930) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293509)) (node (node (lf 3959660571) (lf 963872580610506798) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 16846143548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 6789194543922755797030) (lf 15906676941) (lf 15906676941)) (lf 3408255)) (node (node (lf 56628003282983) (lf 9150611980239078457396) (lf 56628003282983) (lf 56628003282983)) (node (lf 132506252353737) (lf 8559955861018387841038) (lf 132506252353737) (lf 132506252353737)) (node (lf 2072821) (lf 122060556238916) (lf 2072821) (lf 2072821)) (lf 125353251864630))) (node (node (node (lf 1253511) (lf 138546786975772) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 8855464078357723643962) (lf 12148170899) (lf 12148170899)) (node (lf 23623114784) (lf 855765297222090772) (lf 23623114784) (lf 23623114784)) (lf 3277077)) (node (node (lf 1812111379) (lf 125351037190172) (lf 1812111379) (lf 1812111379)) (node (lf 1423171021246464028) (lf 9298240000213807661152) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 136904835915977) (lf 122056125939738) (lf 136904835915977) (lf 136904835915977)) (lf 3391835)) (node (node (lf 33537319477275) (lf 123151745499182) (lf 33537319477275) (lf 33537319477275)) (node (lf 15638077641) (lf 78074720927756) (lf 15638077641) (lf 15638077641)) (node (lf 17114734831) (lf 999903582021468198) (lf 17114734831) (lf 17114734831)) (lf 125353251864604)) (node (node (lf 3825606697) (lf 1144016568389681206) (lf 3825606697) (lf 3825606697)) (node (lf 1728709) (lf 84671925010446) (lf 1728709) (lf 1728709)) (lf 17114800375) (lf 1080966174076698682))) (node (node (node (lf 1812045835) (lf 112155286749212) (lf 1812045835) (lf 1812045835)) (node (lf 134702591025317) (lf 9150548943038434689100) (lf 134702591025317) (lf 134702591025317)) (node (lf 811043) (lf 7010456384819777716246) (lf 811043) (lf 811043)) (lf 3408175)) (node (node (lf 10268876947) (lf 1144039658134208540) (lf 10268876947) (lf 10268876947)) (node (lf 12819308705) (lf 9298276037806919712880) (lf 12819308705) (lf 12819308705)) (node (lf 909387) (lf 8560036935707285307424) (lf 909387) (lf 909387)) (lf 3424615)) (node (node (lf 4228079639) (lf 1135043453861691438) (lf 4228079639) (lf 4228079639)) (node (lf 121510062301325) (lf 6493974566855176880140) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 114361021104176) (lf 974965) (lf 974965)) (lf 8926117934)) (node (node (lf 1400995) (lf 136347495645238) (lf 1400995) (lf 1400995)) (node (lf 12618104419007622332438) (lf 828740400788733966) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1040507) (lf 138547391594574)))) (node (node (node (node (lf 1204359) (lf 1117018060839911524) (lf 1204359) (lf 1204359)) (node (lf 26941189349391) (lf 918836584605384762) (lf 26941189349391) (lf 26941189349391)) (node (lf 16711868569) (lf 14899331086) (lf 16711868569) (lf 16711868569)) (lf 1720444884832075838)) (node (node (lf 79174434898054) (lf 1144016568389681180) (lf 79174434898054) (lf 79174434898054)) (node (lf 66524279136281) (lf 1117024657037197390) (lf 66524279136281) (lf 66524279136281)) (node (lf 57731273252903) (lf 10066821142) (lf 57731273252903) (lf 57731273252903)) (lf 3440955)) (node (node (lf 3825475609) (lf 102258474139694) (lf 3825475609) (lf 3825475609)) (node (lf 125907840311491) (lf 1022405086678351898) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941613) (lf 127554087092256) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 12013854883) (lf 1116991671688085556) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192783) (lf 9395732492) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 14899970108) (lf 2007157) (lf 2007157)) (lf 1035926879402246196))) (node (node (node (lf 1351813) (lf 98959536537628) (lf 1351813) (lf 1351813)) (node (lf 16174686377) (lf 1008908577555562554) (lf 16174686377) (lf 16174686377)) (node (lf 139103322218701) (lf 90169885884436) (lf 139103322218701) (lf 139103322218701)) (lf 3383707)) (node (node (lf 10805715087) (lf 136347495546908) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 1117018059967332442) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755045) (lf 87971265249306) (lf 66527500755045) (lf 66527500755045)) (lf 3457357)) (node (node (lf 3959644171) (lf 1035930175722176558) (lf 3959644171) (lf 3959644171)) (node (lf 5436416071) (lf 15235317828) (lf 5436416071) (lf 5436416071)) (node (lf 1941709) (lf 7305739406784581795878) (lf 1941709) (lf 1941709)) (lf 3539327)) (node (node (lf 92370185240710) (lf 9298239976024551850036) (lf 92370185240710) (lf 92370185240710)) (node (lf 1080987069898653840) (lf 675618013457858574) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007221) (lf 122060556255302) (lf 2007221) (lf 2007221)) (lf 131948911968263))) (node (node (node (lf 1253509) (lf 918833285130780700) (lf 1253509) (lf 1253509)) (node (lf 1482805) (lf 9298194943326812946490) (lf 1482805) (lf 1482805)) (node (lf 123710025212065) (lf 999903580813508628) (lf 123710025212065) (lf 123710025212065)) (lf 3490077)) (node (node (lf 14161191059) (lf 138546787336220) (lf 14161191059) (lf 14161191059)) (node (lf 4228341815) (lf 9372081019704308629600) (lf 4228341815) (lf 4228341815)) (node (lf 136905372803273) (lf 999903581216161818) (lf 136905372803273) (lf 136905372803273)) (lf 3539291)) (node (node (lf 18143888187405) (lf 1080987063388209198) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107537483) (lf 7010429357724455305228) (lf 6107537483) (lf 6107537483)) (node (lf 62129722499121) (lf 122060555993126) (lf 62129722499121) (lf 62129722499121)) (lf 136348368306204)) (node (node (lf 11879653543) (lf 125351037091894) (lf 11879653543) (lf 11879653543)) (node (lf 1810629) (lf 7010483402019495477262) (lf 1810629) (lf 1810629)) (lf 17114783959) (lf 963882479369502796))) (node (node (node (lf 13624254603) (lf 123151745204252) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296319124) (lf 8855446073854818779212) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1859747) (lf 84672461881366) (lf 1859747) (lf 1859747)) (lf 3522863)) (node (node (lf 1237015) (lf 1144040757645852700) (lf 1237015) (lf 1237015)) (node (lf 12752191664) (lf 1022398488668962828) (lf 12752191664) (lf 12752191664)) (node (lf 614443) (lf 96767761055776) (lf 614443) (lf 614443)) (lf 3391851)) (node (node (lf 1288063580436119566) (lf 1026919677798301748) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 8707854109071898132676) (lf 990879888347234316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 127555160834096) (lf 974947) (lf 974947)) (lf 126452763508782)) (node (node (lf 12550758539) (lf 1117015860944044086) (lf 12550758539) (lf 12550758539)) (node (lf 16577716439) (lf 101164599672846) (lf 16577716439) (lf 16577716439)) (lf 2089211) (lf 1080981567239487574))))) (node (node (node (node (node (lf 548871) (lf 131950321729626) (lf 548871) (lf 548871)) (node (lf 15906250917) (lf 1135032458745249846) (lf 15906250917) (lf 15906250917)) (node (lf 122609976533143) (lf 7231979438893234110478) (lf 122609976533143) (lf 122609976533143)) (lf 1711436586065756220)) (node (node (lf 13624369291) (lf 139646432886812) (lf 13624369291) (lf 13624369291)) (node (lf 34638441930775) (lf 9372062994310682837068) (lf 34638441930775) (lf 34638441930775)) (node (lf 107598678076773038304280612) (lf 87970996813846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391797)) (node (node (lf 83573018345606) (lf 1144050653250650140) (lf 83573018345606) (lf 83573018345606)) (node (lf 1597507) (lf 1022405085873045518) (lf 1597507) (lf 1597507)) (node (lf 1941707) (lf 122056528592928) (lf 1941707) (lf 1941707)) (lf 3441009)) (node (node (lf 6509830169) (lf 837768491972378676) (lf 6509830169) (lf 6509830169)) (node (lf 8707854109071898083468) (lf 7010510422517748121612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 122060556140600) (lf 679987) (lf 679987)) (lf 138547391594542))) (node (node (node (lf 1335443) (lf 1080990363332509798) (lf 1335443) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 9150503897146556252218) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 2039961) (lf 693635710502256660) (lf 2039961) (lf 2039961)) (lf 1148555360443678942)) (node (node (lf 1140973581) (lf 1026932871938015260) (lf 1140973581) (lf 1140973581)) (node (lf 12416622761) (lf 1117010363385856086) (lf 12416622761) (lf 12416622761)) (node (lf 131407277777095) (lf 122060555862038) (lf 131407277777095) (lf 131407277777095)) (lf 3244349)) (node (node (lf 10805780629) (lf 125351036895278) (lf 10805780629) (lf 10805780629)) (node (lf 8412634141899923931268) (lf 15235022880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693645) (lf 120957285400612) (lf 7315693645) (lf 7315693645)) (lf 3416479)) (node (node (lf 15369281699) (lf 1116991671688183860) (lf 15369281699) (lf 15369281699)) (node (lf 62128917192721) (lf 14765096972) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566517) (lf 114361960628286) (lf 8389566517) (lf 8389566517)) (lf 1144013270325116980))) (node (node (node (lf 581639) (lf 117653515911196) (lf 581639) (lf 581639)) (node (lf 16174686353) (lf 1144016568389943354) (lf 16174686353) (lf 16174686353)) (node (lf 15034212566) (lf 990888684977258516) (lf 15034212566) (lf 15034212566)) (lf 3326217)) (node (node (lf 14026940557) (lf 1026938369496236060) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998013082) (lf 1135043453861691482) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 62129454227529) (lf 7010555466210603302938) (lf 62129454227529) (lf 62129454227529)) (lf 3490127)) (node (node (lf 10403070090) (lf 963882476215304238) (lf 10403070090) (lf 10403070090)) (node (lf 14027399367) (lf 2056414) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 101166210285606) (lf 8523735143) (lf 8523735143)) (lf 9060139036)) (node (node (lf 2751782949) (lf 918836583665713206) (lf 2751782949) (lf 2751782949)) (node (lf 5839151171) (lf 82472901722126) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 14899871824) (lf 8121147447) (lf 8121147447)) (lf 138547525812278))) (node (node (node (lf 1646737) (lf 1026919677798285340) (lf 1646737) (lf 1646737)) (node (lf 33538661720085) (lf 9372062984415078187066) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101304993) (lf 114359142055956) (lf 15101304993) (lf 15101304993)) (lf 3211553)) (node (node (lf 14161240211) (lf 1117015860944044060) (lf 14161240211) (lf 14161240211)) (node (lf 4228309039) (lf 9372026978707803340900) (lf 4228309039) (lf 4228309039)) (node (lf 9150634525732254580904) (lf 122060555894810) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490145)) (node (node (lf 2214813719) (lf 1117018059967332398) (lf 2214813719) (lf 2214813719)) (node (lf 1679437) (lf 6789095450437302304780) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 101166881374256) (lf 132506789224625) (lf 132506789224625)) (lf 139646903238684)) (node (node (lf 15637749925) (lf 1035945568885194806) (lf 15637749925) (lf 15637749925)) (node (lf 2007189) (lf 7674584203072756809742) (lf 2007189) (lf 2007189)) (lf 13872496543863466164280) (lf 1117004866700378188)))) (node (node (node (node (lf 548883) (lf 1080987064797626464) (lf 548883) (lf 548883)) (node (lf 129754184630436) (lf 1135039055815114806) (lf 129754184630436) (lf 129754184630436)) (node (lf 1761481) (lf 107761669537806) (lf 1761481) (lf 1761481)) (lf 139105000128748)) (node (node (lf 81000833945388945089052676) (lf 102260621656092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407855654) (lf 136347495645262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 128108474179749) (lf 999890386807996438) (lf 128108474179749) (lf 128108474179749)) (lf 3473719)) (node (node (lf 117657878806662) (lf 98961281417262) (lf 117657878806662) (lf 117657878806662)) (node (lf 14161600707) (lf 1022407285298987028) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 108862389141536) (lf 1958091) (lf 1958091)) (lf 3391859)) (node (node (lf 123156108083344) (lf 8855274923874838855732) (lf 123156108083344) (lf 123156108083344)) (node (lf 12322920481182758551566) (lf 999895883695128588) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007219) (lf 122058541875260) (lf 2007219) (lf 2007219)) (lf 837768495663366196))) (node (node (node (lf 1089541) (lf 1135033558861054054) (lf 1089541) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 1008908577555464250) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1558312547387064394) (lf 8559982885914686996500) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 9408965512754617893054)) (node (node (lf 2214731789) (lf 1144026463994478620) (lf 2214731789) (lf 2214731789)) (node (lf 16711622809) (lf 9298239994716249522262) (lf 16711622809) (lf 16711622809)) (node (lf 9076870068535266394310) (lf 127553416003606) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 1319065) (lf 139646432886830) (lf 1319065) (lf 1319065)) (node (lf 98531217821732469624815622) (lf 15235055652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177933) (lf 114360215797796) (lf 16175177933) (lf 16175177933)) (lf 3539325)) (node (node (lf 15369412773) (lf 9298167918430513791028) (lf 15369412773) (lf 15369412773)) (node (lf 132506252353741) (lf 7010429358823966933006) (lf 132506252353741) (lf 132506252353741)) (node (lf 2040053) (lf 999907982081310788) (lf 2040053) (lf 2040053)) (lf 117656670355510))) (node (node (node (lf 1630343) (lf 126450682675228) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 9298167921729048674362) (lf 3959873587) (lf 3959873587)) (node (lf 17047478486) (lf 990893083023835156) (lf 17047478486) (lf 17047478486)) (lf 3293453)) (node (node (lf 7674638256168252850316) (lf 1135024762163740700) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 68723570860085) (lf 8855473106447699329120) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904835916005) (lf 101165404979226) (lf 136904835916005) (lf 136904835916005)) (lf 3473751)) (node (node (lf 102264984453258) (lf 139646433083438) (lf 102264984453258) (lf 102264984453258)) (node (lf 1646789) (lf 6493893502061884063756) (lf 1646789) (lf 1646789)) (node (lf 8523735087) (lf 1044926379994873894) (lf 8523735087) (lf 8523735087)) (lf 6040027141)) (node (node (lf 3288670245) (lf 1080966172666970166) (lf 3288670245) (lf 3288670245)) (node (lf 14430134467) (lf 7674539167076483022862) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 15571075176) (lf 7986798679) (lf 7986798679)) (lf 102263507599418))) (node (node (node (lf 7379454317793767374980) (lf 1135006070465789980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973740181) (lf 8412679180088710447180) (lf 101716973740181) (lf 101716973740181)) (node (lf 827491) (lf 14899380244) (lf 827491) (lf 827491)) (lf 3227941)) (node (node (lf 10182728842672787832836) (lf 1080989262411497500) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 17114325179) (lf 9298240003512342544486) (lf 17114325179) (lf 17114325179)) (node (lf 893027) (lf 127553684439066) (lf 893027) (lf 893027)) (lf 3457381)) (node (node (lf 4228128791) (lf 1117024657037197358) (lf 4228128791) (lf 4228128791)) (node (lf 114912724082829) (lf 999883789067042828) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085498367919390896) (lf 104465416306736) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 102263507337262)) (node (node (lf 8560118009301034123428) (lf 125351037190198) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1761367) (lf 91268994875406) (lf 1761367) (lf 1761367)) (lf 16712016057) (lf 126452763508814)))) (node (node (node (node (lf 1335429) (lf 1035953267547095140) (lf 1335429) (lf 1335429)) (node (lf 129754184581260) (lf 1144052852273938486) (lf 129754184581260) (lf 129754184581260)) (node (lf 16711950551) (lf 122060555796494) (lf 16711950551) (lf 16711950551)) (lf 1720444884832141422)) (node (node (lf 918813498284261508) (lf 1080966172666970140) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515577) (lf 1135030259721961550) (lf 1515577) (lf 1515577)) (node (lf 9003056068993060733092) (lf 999900282412793878) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309881)) (node (node (lf 3825410071) (lf 1116991671687872558) (lf 3825410071) (lf 3825410071)) (node (lf 11953832472922519257092) (lf 1022405086409916438) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056363) (lf 14765260832) (lf 2056363) (lf 2056363)) (lf 3252619)) (node (node (lf 11476967587) (lf 9150503893848021368884) (lf 11476967587) (lf 11476967587)) (node (lf 53331750412365) (lf 101164465455116) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 120960238354492) (lf 1859763) (lf 1859763)) (lf 1026919680013271092))) (node (node (node (lf 565253) (lf 1135043454465704056) (lf 565253) (lf 565253)) (node (lf 11216124826914795094032) (lf 1135009369000886330) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12765696388194831515674) (lf 999887088138846228) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3482023)) (node (node (lf 5436088337) (lf 125351037091868) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665754) (lf 1080987063388209242) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870067985174806694) (lf 7674566195271317061658) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342661)) (node (node (lf 6107144219) (lf 102260621656110) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575462789254) (lf 122058542374974) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941733) (lf 8560081975002093977638) (lf 1941733) (lf 1941733)) (lf 3441023)) (node (node (lf 30239724199971) (lf 8855473082258443518004) (lf 30239724199971) (lf 30239724199971)) (node (lf 132506252353681) (lf 81373390077966) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549813) (lf 14899773508) (lf 16980549813) (lf 16980549813)) (lf 126452897726518))) (node (node (node (lf 1384583) (lf 139646432821276) (lf 1384583) (lf 1384583)) (node (lf 12550824099) (lf 9150611983537613340730) (lf 12550824099) (lf 12550824099)) (node (lf 193520556703776) (lf 120956211658772) (lf 193520556703776) (lf 193520556703776)) (lf 3293461)) (node (node (lf 10134659219) (lf 126450683035676) (lf 10134659219) (lf 10134659219)) (node (lf 1423205656064065564) (lf 9372026976508780085344) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 136905372803301) (lf 10335256602) (lf 136905372803301) (lf 136905372803301)) (lf 3440987)) (node (node (lf 15944730714125) (lf 125351037190190) (lf 15944730714125) (lf 15944730714125)) (node (lf 1908937) (lf 5682263784414951669772) (lf 1908937) (lf 1908937)) (node (lf 17114718439) (lf 104464745218086) (lf 17114718439) (lf 17114718439)) (lf 125353386082332)) (node (node (lf 7046832169) (lf 963882476215304246) (lf 7046832169) (lf 7046832169)) (node (lf 1728661) (lf 6125039686479826386958) (lf 1728661) (lf 1728661)) (lf 16712130791) (lf 1116994971095728186))) (node (node (node (lf 9597722763) (lf 5234933788) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 9298122895628379537484) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876195) (lf 7674539171474529533974) (lf 1876195) (lf 1876195)) (lf 3440943)) (node (node (lf 12147925139) (lf 1080990361923141660) (lf 12147925139) (lf 12147925139)) (node (lf 12819243169) (lf 9372063014101892137072) (lf 12819243169) (lf 12819243169)) (node (lf 909355) (lf 91270202834976) (lf 909355) (lf 909355)) (lf 3457383)) (node (node (lf 4228079631) (lf 1144050653250650158) (lf 4228079631) (lf 4228079631)) (node (lf 130306155323533) (lf 720652910220017676) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 122060556075056) (lf 958563) (lf 958563)) (lf 117656670355502)) (node (node (lf 1532075) (lf 138546787336246) (lf 1532075) (lf 1532075)) (node (lf 14967038163) (lf 990893082621181966) (lf 14967038163) (lf 14967038163)) (lf 1007707) (lf 139646903238734)))) (node (node (node (node (lf 1335431) (lf 1117018060974129252) (lf 1335431) (lf 1335431)) (node (lf 34637904994343) (lf 8265060181606887161914) (lf 34637904994343) (lf 34637904994343)) (node (lf 1843401) (lf 127552879132686) (lf 1843401) (lf 1843401)) (lf 14093884496544902529086)) (node (node (lf 79174434898054) (lf 112155421147164) (lf 79174434898054) (lf 79174434898054)) (node (lf 11511025036863824265240) (lf 1135039055815114830) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 108203214782563847118798918) (lf 999903580947726358) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723)) (node (node (lf 10268893333) (lf 112155286749230) (lf 10268893333) (lf 10268893333)) (node (lf 15369543875) (lf 138003608715290) (lf 15369543875) (lf 15369543875)) (node (lf 7584194661) (lf 7674593222366639472676) (lf 7584194661) (lf 7584194661)) (lf 3449251)) (node (node (lf 1351717) (lf 1135006070466002996) (lf 1351717) (lf 1351717)) (node (lf 53331750412305) (lf 999903580276637708) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389599349) (lf 1802300) (lf 8389599349) (lf 8389599349)) (lf 1080962875541815348))) (node (node (node (lf 1613957) (lf 3624255516) (lf 1613957) (lf 1613957)) (node (lf 1450129) (lf 1035930175722438714) (lf 1450129) (lf 1450129)) (node (lf 16980353229) (lf 7010510426915794632724) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 11879456911) (lf 138546787237916) (lf 11879456911) (lf 11879456911)) (node (lf 105015911276699) (lf 1080990361923141722) (lf 105015911276699) (lf 105015911276699)) (node (lf 66528037642343) (lf 90170288537626) (lf 66528037642343) (lf 66528037642343)) (lf 3359055)) (node (node (lf 6107389979) (lf 1080966172666970158) (lf 6107389979) (lf 6107389979)) (node (lf 7047028807) (lf 13959454800) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 7674674288259443916838) (lf 7584211047) (lf 7584211047)) (lf 9060139013)) (node (node (lf 1035920284480454790) (lf 9372026952319524274228) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1080987069898621072) (lf 7010438366023221690382) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023543) (lf 14899789894) (lf 2023543) (lf 2023543)) (lf 131950455947318))) (node (node (node (lf 1384581) (lf 98961281417244) (lf 1384581) (lf 1384581)) (node (lf 33538661834773) (lf 9150666026733141884986) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101321425) (lf 104463537258516) (lf 15101321425) (lf 15101321425)) (lf 3359007)) (node (node (lf 10403111059) (lf 139646433181724) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 8855473108646722584676) (lf 69823216705591) (lf 69823216705591)) (node (lf 136905372803241) (lf 104463939911706) (lf 136905372803241) (lf 136905372803241)) (lf 3318163)) (node (node (lf 33537319477269) (lf 1117015860944044078) (lf 33537319477269) (lf 33537319477269)) (node (lf 6107553867) (lf 990873291277369356) (lf 6107553867) (lf 6107553867)) (node (lf 62129454063665) (lf 14899527718) (lf 62129454063665) (lf 62129454063665)) (lf 136348502523932)) (node (node (lf 12416524455) (lf 131948912164918) (lf 12416524455) (lf 12416524455)) (node (lf 2007261) (lf 7674566188674247294990) (lf 2007261) (lf 2007261)) (lf 16577781975) (lf 112159112249420))) (node (node (node (lf 10403045515) (lf 125351036895260) (lf 10403045515) (lf 10403045515)) (node (lf 9002839869819446395028) (lf 9150593979034708475980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876069) (lf 7010483406417541988374) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 3691192343) (lf 1117024657037197340) (lf 3691192343) (lf 3691192343)) (node (lf 12752191648) (lf 1022405085738827788) (lf 12752191648) (lf 12752191648)) (node (lf 109412288176133264657432618) (lf 999900283083882528) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457387)) (node (node (lf 1288063580436086798) (lf 1080962874132054068) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 8117504253868195217548) (lf 999887087601975308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 855785088431390776) (lf 974931) (lf 974931)) (lf 131948911902725)) (node (node (lf 11879669925) (lf 1135030259721961526) (lf 11879669925) (lf 11879669925)) (node (lf 14967038103) (lf 120955809005582) (lf 14967038103) (lf 14967038103)) (lf 2056379) (lf 1117010364258517078))))) (node (node (node (node (node (lf 155659) (lf 136348368306266) (lf 155659) (lf 155659)) (node (lf 15906250893) (lf 1144039658134208566) (lf 15906250893) (lf 15906250893)) (node (lf 135804653068439) (lf 999903580410855438) (lf 135804653068439) (lf 135804653068439)) (lf 1711436586065690684)) (node (node (lf 7453250302387237781643) (lf 918836583665713180) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 1117010363385823310) (lf 31339772698647) (lf 31339772698647)) (node (lf 107598678076771388835266596) (lf 90170020102166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424565)) (node (node (lf 963853893275631750) (lf 1144052852273938460) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4765294659) (lf 15234875406) (lf 4765294659) (lf 4765294659)) (node (lf 1941675) (lf 10737909792) (lf 1941675) (lf 1941675)) (lf 3457393)) (node (node (lf 10625756950164750401552) (lf 837768492777685044) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535523106831) (lf 91268860657676) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 14765457464) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 138547525812270))) (node (node (node (lf 1597587) (lf 1080990363466727526) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 9298077849736501100602) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16711950537) (lf 7010456383720266088468) (lf 16711950537) (lf 16711950537)) (lf 1148555360443678910)) (node (node (lf 2214731791) (lf 1035940071326973980) (lf 2214731791) (lf 2214731791)) (node (lf 12416622745) (lf 8855446079352376918102) (lf 12416622745) (lf 12416622745)) (node (lf 135805324288199) (lf 14765178902) (lf 135805324288199) (lf 135805324288199)) (lf 3277117)) (node (node (lf 12416393365) (lf 131948911968302) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 16845635616) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 11006345252) (lf 8389501005) (lf 8389501005)) (lf 3441021)) (node (node (lf 125906229436579) (lf 1135006070466101300) (lf 125906229436579) (lf 125906229436579)) (node (lf 101553901350691461298454544) (lf 14899314700) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852564533) (lf 14765506622) (lf 7852564533) (lf 7852564533)) (lf 102263507337270))) (node (node (node (lf 1171591) (lf 6040174620) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 8486511182484352008250) (lf 1466419) (lf 1466419)) (node (lf 139653010940118) (lf 999895884231999508) (lf 139653010940118) (lf 139653010940118)) (lf 3195149)) (node (node (lf 11879587985) (lf 1035945568885194780) (lf 11879587985) (lf 11879587985)) (node (lf 1126002723126591642) (lf 8486529217773582450784) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500738633) (lf 96767358402586) (lf 66527500738633) (lf 66527500738633)) (lf 3244369)) (node (node (lf 12483518610) (lf 123151745400878) (lf 12483518610) (lf 12483518610)) (node (lf 1646791) (lf 15571116136) (lf 1646791) (lf 1646791)) (node (lf 7449927759) (lf 855775192826740774) (lf 7449927759) (lf 7449927759)) (lf 102263641554972)) (node (node (lf 3288670247) (lf 102259816349750) (lf 3288670247) (lf 3288670247)) (node (lf 1761491) (lf 5903651735997144842254) (lf 1761491) (lf 1761491)) (node (lf 8523800679) (lf 127557308317776) (lf 8523800679) (lf 8523800679)) (lf 139646903238710))) (node (node (node (lf 1384601) (lf 1035926877187244060) (lf 1384601) (lf 1384601)) (node (lf 93091568025198314593337380) (lf 9372080998813587701818) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890896033) (lf 122060555845652) (lf 123709890896033) (lf 123709890896033)) (lf 3244321)) (node (node (lf 7748434236364146507923) (lf 1135030259721961500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672815) (lf 9298276031209849946212) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150666052579047833768) (lf 14765211674) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3514795)) (node (node (lf 2214813711) (lf 1080990361923141678) (lf 2214813711) (lf 2214813711)) (node (lf 42336231399437) (lf 693631312455745548) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919587536) (lf 120958090706992) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 98964972404782)) (node (node (lf 12416589993) (lf 1080981565829988406) (lf 12416589993) (lf 12416589993)) (node (lf 14832672917) (lf 8560027918612425900046) (lf 14832672917) (lf 14832672917)) (lf 1693419988264583224) (lf 1135019265209892940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015861816655968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280492531852) (lf 1144046255204073526) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 2040023) (lf 8560181040999756775438) (lf 2040023) (lf 2040023)) (lf 139105000063196)) (node (node (lf 9887797112474236461060) (lf 1008908577555300380) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93696104730989123407855638) (lf 138546787336270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003074085041039229124) (lf 91269531746326) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211577)) (node (node (lf 1253401) (lf 98962086723630) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 1022418280415428628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958059) (lf 999913477223612448) (lf 1958059) (lf 1958059)) (lf 3424627)) (node (node (lf 1335331) (lf 9150422829054728552500) (lf 1335331) (lf 1335331)) (node (lf 12322920481182758518798) (lf 96766418878476) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2023635) (lf 12751192124) (lf 2023635) (lf 2023635)) (lf 918833288956182580))) (node (node (node (lf 106501) (lf 1135033558995271782) (lf 106501) (lf 106501)) (node (lf 1450033) (lf 1035930175722340410) (lf 1450033) (lf 1450033)) (node (lf 1558312547387064346) (lf 84672327663636) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3260675)) (node (node (lf 3288473613) (lf 117653516173340) (lf 3288473613) (lf 3288473613)) (node (lf 1116994424494424216) (lf 9372026971011221946454) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076870068535266394278) (lf 6125039693076896153626) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195205)) (node (node (lf 1515673) (lf 918836583665713198) (lf 1515673) (lf 1515673)) (node (lf 963880284776317062) (lf 16845766704) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1974509) (lf 14899511332) (lf 1974509) (lf 1974509)) (lf 3359103)) (node (node (lf 8412526037914533249156) (lf 8486529193584326639668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 123709085556881) (lf 990873291411587086) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712114357) (lf 999913479639531588) (lf 16712114357) (lf 16712114357)) (lf 123154228576310))) (node (node (node (lf 79791760605869320014184452) (lf 131948911902748) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 9371954898024021098554) (lf 12550840499) (lf 12550840499)) (node (lf 1843297) (lf 999900282278576148) (lf 1843297) (lf 1843297)) (lf 3195157)) (node (node (lf 1204243) (lf 1144031961552699420) (lf 1204243) (lf 1204243)) (node (lf 68723570860061) (lf 9150621011627589025888) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803303) (lf 855768595756974106) (lf 136905372803303) (lf 136905372803303)) (lf 3490135)) (node (node (lf 18143888236565) (lf 1080981565829988398) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638012101) (lf 7010402336126691033100) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 11140562982) (lf 7449731119) (lf 7449731119)) (lf 6040027143)) (node (node (lf 3825541157) (lf 1116994970222805046) (lf 3825541157) (lf 3825541157)) (node (lf 14430134419) (lf 990876589946519566) (lf 14430134419) (lf 14430134419)) (lf 7986798647) (lf 1008908580038639674))) (node (node (node (lf 1138699) (lf 1144013269854748700) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 8486466156383682871372) (lf 99517816152213) (lf 99517816152213)) (node (lf 843875) (lf 127553281785876) (lf 843875) (lf 843875)) (lf 3309863)) (node (node (lf 10182836929063844724740) (lf 1117018059967332380) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 17047216314) (lf 9372026979807314968678) (lf 17047216314) (lf 17047216314)) (node (lf 893003) (lf 90170691190816) (lf 893003) (lf 893003)) (lf 3359079)) (node (node (lf 4228128783) (lf 1135039055815114798) (lf 4228128783) (lf 4228128783)) (node (lf 121509793849485) (lf 8559982881516640485388) (lf 121509793849485) (lf 121509793849485)) (node (lf 1085498367650955440) (lf 107763951239216) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 102263641554990)) (node (node (lf 1400875) (lf 126450683035702) (lf 1400875) (lf 1400875)) (node (lf 1540295949585891398) (lf 7305703364793423233038) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 1121531563521933496) (lf 131950321729614)))) (node (node (node (node (lf 1597573) (lf 1080989263820882020) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 918836583800078394) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101255833) (lf 14765113358) (lf 15101255833) (lf 15101255833)) (lf 14093884496544902529086)) (node (node (lf 1171471) (lf 1116994970222805020) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 1080990361923141710) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003074083391570215076) (lf 101165136543766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035)) (node (node (lf 2214797333) (lf 1135006070465789998) (lf 2214797333) (lf 2214797333)) (node (lf 11953940559313576148996) (lf 10067140630) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1663147) (lf 1044957170078908448) (lf 1663147) (lf 1663147)) (lf 3375481)) (node (node (lf 12013838499) (lf 98962086936628) (lf 12013838499) (lf 12013838499)) (node (lf 62127843434573) (lf 855760899175579660) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 122059749982268) (lf 1728691) (lf 1728691)) (lf 1026919677798285319))) (node (node (node (lf 1155205) (lf 1144050653720461432) (lf 1155205) (lf 1155205)) (node (lf 1369155862660448272) (lf 8855401027962940342330) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 15101305037) (lf 87970862596116) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 5436219409) (lf 126450682937372) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550600218) (lf 1117015860944044122) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 990879889286758426) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 50031738724379) (lf 1008908577555300398) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 138003609010238) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 96768163708966) (lf 16980484301) (lf 16980484301)) (lf 3473791)) (node (node (lf 56628540203047) (lf 9150620987438333214772) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080987069898653896) (lf 5682272792713718054926) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007269) (lf 127556503011396) (lf 2007269) (lf 2007269)) (lf 131948911968261))) (node (node (node (lf 1646727) (lf 98959670804508) (lf 1646727) (lf 1646727)) (node (lf 12550824083) (lf 9298185936127558189114) (lf 12550824083) (lf 12550824083)) (node (lf 15101321437) (lf 1044916484390223892) (lf 15101321437) (lf 15101321437)) (lf 3326229)) (node (node (lf 10403094675) (lf 131948912263196) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 9298276029010826690656) (lf 1564735) (lf 1564735)) (node (lf 136904835899593) (lf 7674701303260138422298) (lf 136904835899593) (lf 136904835899593)) (lf 3473755)) (node (node (lf 33537051025429) (lf 131948912263214) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663051) (lf 6789068428839538032652) (lf 1663051) (lf 1663051)) (node (lf 139654084813030) (lf 108862791794726) (lf 139654084813030) (lf 139654084813030)) (lf 126452897726492)) (node (node (lf 7046897705) (lf 1026932871938015286) (lf 7046897705) (lf 7046897705)) (node (lf 14832787605) (lf 6493974567954688507918) (lf 14832787605) (lf 14832787605)) (lf 16712130775) (lf 1135009369605242938))) (node (node (node (lf 10403029131) (lf 117653515976732) (lf 10403029131) (lf 10403029131)) (node (lf 828761849185206420) (lf 9371909871923351961676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1892579) (lf 990876590483390486) (lf 1892579) (lf 1892579)) (lf 3457327)) (node (node (lf 12147957909) (lf 1117019159478976540) (lf 12147957909) (lf 12147957909)) (node (lf 12416589985) (lf 9372081028500401651824) (lf 12416589985) (lf 12416589985)) (node (lf 811083) (lf 7674638256163890004000) (lf 811083) (lf 811083)) (lf 3506535)) (node (node (lf 4228046863) (lf 837768490630168628) (lf 4228046863) (lf 4228046863)) (node (lf 121509793800333) (lf 7010483400919983849484) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 14765391920) (lf 958547) (lf 958547)) (lf 123154228576302)) (node (node (lf 1400971) (lf 1026943867054456886) (lf 1400971) (lf 1400971)) (node (lf 14430134471) (lf 999900281875922958) (lf 14430134471) (lf 14430134471)) (lf 1007675) (lf 117656670388310)))) (node (node (node (node (lf 1204363) (lf 1135032459349426276) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 8412634134196832010298) (lf 26941189316623) (lf 26941189316623)) (node (lf 2040033) (lf 999881590580625428) (lf 2040033) (lf 2040033)) (lf 140204310388927)) (node (node (lf 9664848006) (lf 963882476215304220) (lf 9664848006) (lf 9664848006)) (node (lf 94300641405253634983526424) (lf 1144046255204073550) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 108203214782563847118798886) (lf 104463671476246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491)) (node (node (lf 10805780631) (lf 5234933806) (lf 10805780631) (lf 10805780631)) (node (lf 125907840344261) (lf 16845586458) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389533805) (lf 96768029491236) (lf 8389533805) (lf 8389533805)) (lf 3219847)) (node (node (lf 10773132748219717271556) (lf 8855401024664405458996) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 62127843434513) (lf 104463000387596) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131109) (lf 127558247841852) (lf 8121131109) (lf 8121131109)) (lf 1116991672560844852))) (node (node (node (lf 122887) (lf 102258474074140) (lf 122887) (lf 122887)) (node (lf 1974449) (lf 1080966172667232314) (lf 1974449) (lf 1974449)) (node (lf 138553499295948) (lf 990883187419037716) (lf 138553499295948) (lf 138553499295948)) (lf 3227913)) (node (node (lf 14026940559) (lf 139646433083420) (lf 14026940559) (lf 14026940559)) (node (lf 105015911211163) (lf 1117024657037197402) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454243913) (lf 7010510430214329516058) (lf 62129454243913) (lf 62129454243913)) (lf 3408207)) (node (node (lf 50031738707987) (lf 1116994970222805038) (lf 50031738707987) (lf 50031738707987)) (node (lf 5436416069) (lf 1859804) (lf 5436416069) (lf 5436416069)) (node (lf 8523751535) (lf 990893084231794726) (lf 8523751535) (lf 8523751535)) (lf 138547391594503)) (node (node (lf 126455112851590) (lf 9298276004821570879540) (lf 126455112851590) (lf 126455112851590)) (node (lf 8855446076609772716176) (lf 7674521152677973508110) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523817079) (lf 127556637229126) (lf 8523817079) (lf 8523817079)) (lf 136348368306230))) (node (node (node (lf 1646725) (lf 963869282075574300) (lf 1646725) (lf 1646725)) (node (lf 33538930286629) (lf 9298239979323086733370) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101321377) (lf 107762072190996) (lf 15101321377) (lf 15101321377)) (lf 3408159)) (node (node (lf 12013723795) (lf 1026943867054456860) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 9150621013826612281444) (lf 4228341807) (lf 4228341807)) (node (lf 9150666052579048063176) (lf 107762474844186) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375457)) (node (node (lf 33537319477261) (lf 1135030259721961518) (lf 33537319477261) (lf 33537319477261)) (node (lf 13758980291) (lf 8559955859918876213260) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992464) (lf 127554489745446) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 138546786828293)) (node (node (lf 15637749927) (lf 138546787237942) (lf 15637749927) (lf 15637749927)) (node (lf 1810581) (lf 990879888481452046) (lf 1810581) (lf 1810581)) (lf 1144050661371723990) (lf 1026932874152804428))) (node (node (node (lf 11476787339) (lf 131948911968284) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 8855473095452583051340) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64328477483077) (lf 7674566193072293806102) (lf 64328477483077) (lf 64328477483077)) (lf 3244337)) (node (node (lf 5838675991) (lf 1135039055815114780) (lf 5838675991) (lf 5838675991)) (node (lf 12752126112) (lf 124803965485068) (lf 12752126112) (lf 12752126112)) (node (lf 1958125) (lf 101165807632416) (lf 1958125) (lf 1958125)) (lf 3285391)) (node (node (lf 1288063580033433614) (lf 1116991671687888948) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8707800064226900869260) (lf 87970325725196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 120958627577912) (lf 974899) (lf 974899)) (lf 131950321729582)) (node (node (lf 11879669901) (lf 1035953265466703926) (lf 11879669901) (lf 11879669901)) (node (lf 16577650887) (lf 122055320633358) (lf 16577650887) (lf 16577650887)) (lf 2072701) (lf 1144031962022789206))))))
set_option maxRecDepth 524288 in
private def p24452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aee75d8626932b1c7436546fb932a14e44df44fd8a820e5c27e86fb07153b7637386c49db704bc0f38ed5819601b2768c6ad0d41265629d89950bee3b5439087310da226941ad8ed09db31a34724c7090de91cbe2fb82dd1c91185e39786970be6185c2bf82b29daf38143904ed58bee146c30085a30a6a26ca769c5f71da304f42184ecf8e4a1b82766c7210d7b1cc435e4e4f88de393a765c97f1d9317cc1748e9c9d8f171c2a286149ce302f404e4e6582020a4a72bc32b093937463728e708c37186c48a4aeb80fa0512319c34f00d9186e4d28e570a9a17cc30d87330c662bac73289be95d72bac2fe85391ba12bae72b854d0be6186c39986330da6269476389bf087a2654575886a9d8f395c2a685f30c361ccc31989a51ccb399474d4ec5878610b2320c641009d1a4638a86909d8707942734ec18132306a37dc6fb0e4a1afa34ac6dd0d293afe1e183f09d7b14fc741463b8c76185275dc59105813ae629f86149d6f10e46e446fd8dfa13f275ac5530c493ace0808caa9d63176c3124e4b8c661c8a31dc5f50e5e1ccc31d86330e421b4c72584ef0c0d398e2fa835b0a4e398a741c5f50dca39c436886150c7615cc7414eaf8e621b42738c5f5086210bc2798e709d3717d436987231d353ab6747897e9d57060c68c4ea98be6186a753c06500d20632752c6e108a93a8e2a5861a9d43154c3154e9f8132301a74ec5cb0c311b962f8872f0e6618ec31987210da63a6a31bc6370dc93a6e218842f09de15dc3004e9981ba043274bc53f1c113a566ae828719553a4e0db8d529d230f241e5802a9d1f15342f985cb05ce185a746c1b71aa13a2e2f986010d323a262f985c70a8a185a250c46f09413a1e0ef81d909211be627e87210e621be236cc6370db13a16210806c9d071c843004e818a4e39fe2f98e7b0c0239f6390863b0da21cbc5774e7b86ba152c2f985730aee18541dd842c9cf31c943694e678a3e14fc73386149cef0d841af802a87770eec3694e75804e0512739ce510e6939c62be86149cdf172430a46bb8e121aea21dc43b0a6e183a736c5611cd71c8c39287029cd319c439887009c5b14ec7164e6786b617cc7314e65826a21aa731c7330c661b4c397863b0e4218042bb842c9cc314fc72fc5f30c2d39763908e5b8c761cbc30a419b8336070272cc4750a6a38b272bc2e712fd1a6671f872e8cf7143c27f820c8c6b143c28582c0871311bc34c869d0c6618d433986f10dfa08b4250838909f918e631c867a9cab127c729c6751ca31c743794dd99bb213f2727c32b0941393637a87090d99392e2fa842d0aee1812724c24d0565086e27884fb0ac6086c1c64e47873608b427d838c9c8b07c412682ba8c2b17cc30a4e4388723742720c6d11c7f1cc439046778e1219da71ec6770e121cda083c0a1013e007c03081069c7700dc06d80f885430a8402786930c831bfc3204e3986120cc2140c03b03b2064c0d7427784ee16341404e378096076c0dd40db81b603642cc4e35849e0b02719c4610ad90fee1fa83fb0b3138c601c812700d938be026830b065d38b62fe81f50a3138ae06b80f89c53074c14e4e2781ae049c07c4345868a0ef2712c04d069201b2711cd1b0aba3442710c4770bf617642cc4e1f812a387629d820c9c370bcc17b8d6c8cd71c7c3354e1983b2012c0c981bc9c2f012c0ed81be87530ea40364e15857605fc709c6990e4a197a708c5f11c1e10c415a86d10af2182631d87210c11383e2f886970d3e18ec31b87210db210bc218857709de1822706c2df013205ea306c5f90a6216c43064e0b85560ab40364e098be6172c174861c9c0f1c3c38e869a9c0b1cc434b4e038be609342e582bb1bea185a6fdc7310dbd0eee3198732876f0edc03283ba9bf317f40fa82c49be317cc34c869f0c6618dc39986d90c2a13cc2184ded95da37ae2fc85390b6618326f3c24f04fd376e23a848e95df17cc2a5835d0c2a15f42164aeb826a376a56ec2a904f5296609e82ba8c2318445758aef14b22bb42d4c5a914ff17e453f4179820205e253fc5390c19296653f8a5905c637ac6f84a7f8be637b453f87210c761cbc6fc4a7f8be637ec6f386050c0e166c2d285a30a36149c4da8add14fe38060d68dfd88ea0c8c24b4de79bfe37f42d18add0a6a379a6ffc5fd03ea0b1a6fec5f30c02146c2918de715b937ee12789b50b4a181416888f49bf318642e58a089be337c447a4df78be6186430d857309d6180a6f8c5f3026637c431d87210c0a15cc2bc8619056a37d63998df38e4a1a626f8c5f30d2e1cbc15a857f0c31379612582b29b9f17e4306461195de37b457785bf0be618646f28aed0bf216cc3088df11b9e2af26f8c7330c661b4c21e8a7f1bb62af26f7c5f90c2314e43084de595de16fc2f98de50e4218ec39786191bdb0ba45044de58b3a2bbc2f986010c0a146c2918add1bca29646f5c2cf11e937962fe81f51bce37941634de783ea379c15e88f505a226d42dc81ad1bd3083417882789bcf17f41608de5849e23d416889b49bc717cc36886d30c7618cc39087330c0213ac30a4de1896e17926eec13d03e237742174ddf8a6e17e421e860e9bbb161415d4ddb86b610c26ecc7250df5375e2ce85270c0537562fa813d056d374e398872e9ba316cc3084dcf826a23d2270c6370e71137e26f806b09c1) (q (ReplayFast.packedGroup 6 0x194638a86508cc71ab433146cf8dce1b3a330c6e70cc1196e373865a8dd71c2437e46dd8e121c1a35ac71d0e351a1e38e86868d5f1c7437546ab8d561ad2354c6dd0d511a0e36e86828cdf1b7433746a38e3e1aba322c71f0d45161e38985868c871c442c3404f8c8a013a31ec643009d18be31e804e801f18bc00746318c62003a6d1c2e3027a0ad42c285f3056e13ec2bf84f51cbe1ccc369c7250da610ca6acc5f31d450ace2fb82b2857717dc15d42b58bee0ad215cc5f7057118062f886008c0f17c43034d578be2375a218c5f5086110b62fa842c885f17d421744338bea10ca242c46d0909121e23684869a7b01247794d3b8bf63c4a644c5fb1dfd32060238e7097df11dc77e4b198bf63a823ddc5fb1d691ede2fd8eb08337012c0cd46f588ea3a1a316c04d1c7118ae0248e98887717e421d46298bfa38d2313c0391c4d189601c8e2a8377012c0dd41bd809606f20e0c04b03810cce026833286630134198432f809a0cba19ac04d0669183e2fd86288c1717ec31345578bf618aa26cc5fb0c4911e62fd862c837f012c0df42c98bfa0b2204ac03701290c3e23c830e81f300e407c40a1808e028225ac477096904260248108821b0124086410b8092042a04fc047013d0276023809c820b0124082449188ea124224ac475092912ce23b84b2896311dc25844af88ee12ba256c477095906be01d81ae864b00f419242c18bfa0b02161c5fd05850b162fe82c4858f17f4163449388ea124a24bc475092d123e2fc860e874f17e4305432980763202150c5291df103fe50680ff13ce27c428d85f10a6a14ec50089d90b460d6c3008e411d8906ae09e8e0f1ba903fe0d580fe83670d744f841ab8aae249c4f38a09066a277431f832b00c635c46de81bf0c46355c10e8da281ff282450681ab074e123c08587b70f76279c2f08927141e0bac23785cd1d121cdc38486f50c3a06cc2a4849d06520a843dc867f140213640368b19089e028c2238cab01fe362258ccf2f13f119fe29185a31d150a866e38d8b1af60a84656448f93ce042c2fd85d30c4e19fc4f88c91091e05c466386cb85da051a247c5fb0ba6123a33fc5fb14121734493854908de17c44f883c30cfe087c24f86f10e4a1b4c74d842d02e20d5c6478b190a3206640e0467f8bf6174c4f8848f8c4e0b5c17689cd027a3a6c392865f1dce05ea1d3c7b91e5a018c31f41ab83560e9c33f8d37037e018c247467f8bc2279c3dd87b70216075431f8063014606fc6ac8d45191e0d0407f42a1816e03fe07f82a08c7f249c4f38a09066a277404f809909830cac608448f924e279c504833513ba027c04c832b17dd0e9e0d584b713ce28243dc87bb0f6e042c5058f2d097613045008475074e16dc31f43a788ea10a42db844f091e3a1c33f831d1ab2323c08a8333016e0e9c6ab463f9d0e18fa33fc4750b6e123c743831d1a7a322419980b701fe0e9c69d41ab9412283424d81ab0cfe0cd46b8467f896e282424d89e70b9a249c2f8821d0cfe283c79587350e3a1b2c1f783c313e13cd60c1887e8cff174c0f6c5ad0bdd06ae50481b1096e1ee45058f2d097607b40d58a008c7f282425d8a0108ea34dc24d8f351ae108de027863f0e2a19fc11b4f358b6e0ccc184848e9e033c0411643a786560cec1d3409b813601fc04085189e5b3cb409683029e6730740b38cec9e6312f46af4f2d9e5a01b2797c18b06053cb618186c5831610a21e6c51103f607e42cc83cd079e00aa30ec545093d13862f9854b071a187427086c49c7b153404c8e091c7a08b2795c5490b8e1872794c359072a0e32793cc09043e3552792c5ab069a123a791c14f02b62daa790cc6702b62e8a640c055003a06ba5efccb7190205c45ef4f1f8032006c0a246098be2182278dc2e105b21f1a767c46f0a92173c78d47239d9e1c8a78ec4b70ad13c6e0db849e8c2f17c430b4f1982320a8278bce53044d3c562d185230c0717c430144cf88ee133a789c5d31dfd3c4601c803b0b5e379a302c5f10c0937960f88de4899f133c2ea8efc9e1f08bc1134f0d986e2dfc0aa8cba9c7f133c658c5510ad12dd61e1842e8c2f180c71f86168d871c243614b678d2e2dd40aa8cb08d2f053c0ad8b668c13182434b43f787ee1662785c5f703e20b641594f098f463c1e15482769e0b08fc10a4f038a1e15b2780c6770d39381e70385869cab15242e781b71caa08aa338c7310ce13bfe2a986269dfb15442574efb847e3bea77cc4751df13bee01b803b04291bce379871d0d813be62d584d5091d1bb638486ec8d8f1c5431f804e874f0e9c363804e8cd7013c335819e9def0484036470d8e4a1c342c3464f8e3e193a77ac67d046d199e33381869de7048c0824ef1876a01b2777c7350d171c74345470f8e3a1c3c2c346858e4a1a12776ce490d3939362e683ef1c9a1272323c71f0c8d3bae09680c700d93ba616e82e112553b9e0c08302904708fc181466b8cd618f2363c63f0e2a1b1a336c7150cd92086410882300d9091605f806c829304bc03641478292007c0a34243848a090c0364435856e1a8421a4ee583061152771c25704aa39da770c5f5049a04f452c842f0d431a8435686da9dbf17ec2ec85550c4d39962fb82dd1d3937ee22a86d19bf61b42721c5d11cc91bee2fc8e428c371bec4c7861b1382141c28184ff05da) (ReplayFast.packedGroup 6 0x28042368f491d420c9c197830d1c42091c1f785878d9e161a79cc9e71de627644ee835d0b860f0c72a84b70b3a178c79c8718924f249c6f7c4391bdd3d262aa85d9068e0d542564ea18aaa176425a84ad03be13a2743cf47089a27c44938ea101fe109c7a48a0113ce0f0c4ee835d085a168c7434f498aaa176426685ef095a12bc0ee832f005206ea7a3c40b124d3d160b28c9e924f277449384489e77077c0dd492781fe3b7c4fc892713e13a1e29184c092fb1cac300492785ae0d741768927139a026474340ff81fe25f277ecf390e6528261688602809f0c54355804e81ff3d1407f89e71dfa283450489dd1e8e282c4f8832b0a8e173423786f71e761c727a3c41f1e8b03fc2224f2f8b3e120a77ec0ff13ce3cbc4ee8a0b141227c419585470b9a11bc77e8f438dee1c72797c41f01fe3cba7a0c6b10e2d03fe20680fe8e4b135c392431f8a660c7c6ed4f3f852a09e279ece4b0e313be606e8eb18242041207fc0ff12f934364ec89f913ba0edc1ca8dc492fb27744938eb10132018404f8c1a81ff03fc4be8d0d1412282c20589e71e0a27c44ee8335065636fc25d8a011df23bf67798efc9a1b107c4bec0ff12fa283c6868f2d881e111a686ca091d8e1ccc72587350d6a171c14a8a0b1e7a2804796859d1dfe343279ec59f09761792782c1eb09cd25f622289f901fe25f4705cdeb141925f64ee89f1052a28244be8a0b0b3a0d7449380991e0a17042a386d70daa1b0c35a8f291a1b3bf42f2497d93ba28242a389f113ba0d742ed82a9124e25f468689d91c161c847578f049c170aa44be85a50c0a180428d87bd0f720aa41568e0b12fa389c04982cd042207d44e646f786ba0f0c37886f71cf23b743678433072205c41f94f3b8df612ec2988a009e7339e42164f37932a1b52341c6830c793cd609380f89d833cd42184e8b80fa028272ac5331ca93a1e7458ed29a1b16941ae80990a4e3ca474386bf0c1639e42878ed30862273409882c499c3036c07c42358c7a1a0c11a40ff9d8203fc0308a0913ba105c4f38335065604b40918d0d194205ac0b28ce09e6b39043014ec19d823cbe4f389f107863cbc4fc4efd9dfa2762797c87f0da3060c09a86d09e5b18345064ec181fe019c030841b09ce3cb4493809f1d822772796c9dd1412249c0df809f01322fb460e849b07f23042640c07d190133866088ce11e5701f404e4f258ba61362789ce2b0dc91b4621786d108a53c1671584309dff149c3004efd896e12ec5008e578a66395a77cca0d0a621bea779c59d0e23149c31f84c19c8218020d9ced7056d03fe38880ff0726249c50489dd013206cc5078ee7183611044f3833509813b9e05f809e9dc31b0c36b45378a6e10f41d34ec58192063275dc16708a93ad61fc84289d43283474ec5390df51c4638880fe9c9b18dc228471193f2249c1de89dd019202fc04c8f3517c518fe1e184e186b610b20d9c2eb0b8e02640d984e081ff03fc3888927141218fc5058eb1088227744fc8e4d0132283474e8a0109be12ec6e38c1d072a027c05080b913b20d8429b843d07013a7607f87111d6211047268a0d0b6214c44fc89dd0c7e3a842d884411d3a27e2758c92713ba026460d809f014202ec00f807d1a320414751cceb02ca32aa726c63f141616742f88a090b82249c2a4846f1d46280426f8523097627744f8809906ba3074300809f0e5202f47248e4d0dd53a8e2db8a09124e152431f8a0b0b3a27e44ee80991d463a74750cea11bb53a8e28d85330c02276439486c31e513a8619183db13b20e546e14e9d924e277404c84e700c6079404f8c13072a27642998dfc9d372f8c0b68bc49d330d742164e8b8db6198c4f8887f030604d40bd4e27847a389a743c2d705da273416686031dae1c22722c0dd02091c4631f8a0b124e283c1758a090e22146c29c8a0d0b3a3a2a388c63f1416249c50782eb14121c443998e790e6a1ad42e38e45141a3a647438a009d33167c25d85e29d0f16c41d3843d10fe27c44ec81351ce30d6c2184e458c7e282c4938a0f05d628242ce8e450cfe280470f89d91caf16dc72ac3231bb5393624f82171af53916505859d05d6282426f84e703ca16dc24b832313b2387e2938e8a8c7f103c07fc0ff1412249c3de8e1f066a277431f8099017a304270fce1f13cd38f60f882ba9c7707a42734e3982d6346271ac0bd013d38ae09a887e9c4f08e40364dd99bb21bc270fc32b13b903fe3de8deb01fd38562d98dce8713153c1c444358bee10d227ec35909f9086e2a7821a9c0717dc70a4ddd85be377204dc047013537962378e4c9baf0b6c7704b75824a38ea52cc0371c3d1cc61728e3c8e4b11d4792471f88de395238ec5cd1cad1c6e2fd8eba8e2b17dc52c471385ba380a30ec46f0c391c462f98f2a8d2f057434b47098bee3792383c52f1e091bfe2f98b748dfb17d476241078092041a377c2d91c891ba62f98e9c856f17dc15b448388da120a075c03101d51276237849c833f00cc0cf4315806a0c5218bc035062d022e017808a811b00bc046408f805e023a081c041020503be01880ee8373010c0dc40f1806203c20d0c033034103b601880ec865b011419646198be6186224fc46f093d1ae639286b88dcf1c9437446b18e621bba32ec7310cb9003e37f800e8c971bfc32546818dfe1a02356c7150d61))) (q (ReplayFast.packedGroup 6 0x18ca7fec5c307dd3fee2758e5e8aff15fc159422983e208a27fcc6b50e693fde0c8819e9feb0b7c0f88e0d1c260ada398c1b70e613fce2c682c69fe3047c0854fef8176027a7f6c07702893fae2a68e5e97b705c45ed4fe98b3a18127f3c64b0ca53f962df86189fc7149c3034fe181ba0422216c57d09e610b27efc249051d3f76518839514453f6e28782c89bab07c46ea4fd98b7e3eb27ebc5bb0b3113b66f584ec9fa31b6c36c8ed10e723f427eac7331be61c527e9c2eb0c313f461718ea90c3213d42bf82ba9f870bac7e14fcf8a4618027e2c2cd0e113f0e2a68ea89efb0bb47bb8f7d1b9d18c635486309f67031c0c64fb18b6a373a7d7c2df03e21c527d2c2cf059a21a274fc2df03e21b6c76887149b0704f415c43cd849e0f34314497186ba153c1c844ed89da25c407f8ac114be04f42fa896f0dde1a7c36c843106ba2a724b8c4ed01fe360c4b88af709da03fc7e28ac095ab0eec218497185da183c2ab896f0b22143c17282c91d163a7c54e44ed9b0613b44b88a3f11ae051c0998cea92e303fc2768d8311ae25c456182e90b962b5455a843714f2149c7d28abf0b3a3eb630086990c313e962768d8311ae03fc4b88ac30b960ba456a8f87883e2ad256ac1830c321ce4557c63708a525c61768971155e0b944ab4aaf85da36324b8c2d11a1a268a2d7c2cf1f5d13b607f84ed0b5e0ba47d945af81fe13b417485cb1b0616bc55784371f5625c44544aaf85d2172c3098fad087e16747d48619026a1cdc39986771c96213c7e186010a9a0264278851b183608a4050822f03ea024410845af81fe13b417485cb081e16bc55785a51f5621a2557c2e90b963ea47aa8135078623224b8ce630c3113b607f8fb109da298416d824d027a3e14167890089db3ec42768af50b3a25c421b8901150604d4293835b1f4925c607f8fb115aa240409a818312e23e1c54f44ed8b5e3ec42f880ff120204d42078aaf0ba20f0c21786d50db21cac27644b38b5612ca7e6c4f7085916be12785af05520f7c13d4fb19b063f347d84a7b8a4e29ea7d8cfb1028e33aa7e6cd831f970bb431ac60f0aae164431a4fc98ba6183a54bc1b7152d3a4e1728e929f8f026438f454591ea12dc2a2884f1f763822504c5a5141137a60d68de905813f1654e8fc106ba1ccc73c8431026a23fa7e1c8b91f8604d43724fc39f862a7c17486189f87172c2e28af489db24044de82490b4a0b44276870e9f83152c7044d8388ae360a276c4ed0c053efe08e81049b07360c2244fbd835a12427ddce731d9d3ee62ee84ae9db3173c0db8ecf1db20a327dbc24f05853eb67d682e915e93ed616d8a609f67172c7d48fb1827a04d444a4faf826a3e127d6caf511fa172c7d5c1351f531b9430c4fa789f610c2162c1fb05893e967b786009f4712dc2574f8785ca3e1a700c5b71c013e860d684969f3f0b447cec5a50c093e6e35a85e69f3302642a782289f2f09347214d55836e3552794c0990a9e3ca27cac59d1dfd2b762d78adc9f27145c1084f8d8202174475f4d8f86ba02642a7838c9b0703fc6c18ab51582235c0c185f11f1a363c51f814705b604cc66e4d8f91ae255c7b082e513460b446c74f8d85da28fc4ab81330dde1a7c3308e0d15153e2616d824d05693e1670782b49b07360c0a380ff1f0a3e3409a8cd51f1203fa7c8c12302153e267c48f8f85ca0b6c49e4f8d912a0b6c7c5c13d19b93e166c1814701fe0b5c7c2813519aa3e267c48ad3059e29227c4c13503063e244b78f8715393e260c18135059e24f45188f8786ba0264218817b0cc61b6a7c2c5f5109e225409e86ef0d3e22e436c835d1da53e0e060837e93773e0c4dd82cb14bd3e0e16882cf13193e060ee81be9eff018c033818c9b070bb47b88d831efb13fc283871a9eef16242c686350c15360e07f8f611b060b944ad884f12da25bc489818305a20a5c6838f751b01360e7b082ed1dbe03fc6c18df903ea0b040cd8f7703063df27bbcad3159a256c4d482d11eed360e07f88f5109e360c0db81811aaa385c17f4f7d85da07d468582ed0582095c0a2807704223dee11e8f79825a06327bbc1b71a8d360e07f886911fa0a5c6c18d0b1eeb04ac7b9c18d00c60aba7b8c40f08893dbe72084309edb01841df4f6b82660ad27b4c24f04f53d9e08f81049ecb06b47b1c535092d3d861768d0c9ebf07d41604f5d849e16627acc6d90e721862789c7331c96180275bc5230b461802715c07f014134360fa862893b307e432dc1fb1d2103fe07f89f0861b068c10640ff861a196c07f8eb7141903fe4ee865b01fe0c347ad8a0f1d02276421b8dc889671754259465b81fe0c347ad8a0f1a1a38ac4f841638cb6058a715c5ad141638ac7ac4d0d93e203fc1868f5b141e2774686854b0a6e28347898e7f0c2a148c2df8a01141639562668e549eb717642aa84d89eb316cc5064f57878617242ce8f559bc610b427784f31ea739743004e2b8b7e16746f18e2b1ba13d4601082589e9f12dc19384ac8967133425684b309fe3d2e37a8f4a9e9b1a643014f4b8376064c2484f4786120cba79cceff072a3936726872a93cf180c76b82b4861b27744f8835d1e8e279c1e1830d0b3616cc50685b71402148c743c6010e423abc216492781322fea186c0ff1e8e11344f889e7078617d47438a0b0b86249c506859d1e72) (q (ReplayFast.packedGroup 6 0x403a084c045182201ac03384010666009c084508d81aa03e2845c0451822422c091908f0b76010c5f6804518222c24583908ca11f01141a38c108f2f098c2408796a11b0424013903f09560cca845c405183542260ee81bca10f035408e81089ffb0f0c7fe508384aa07e41604f3b896a3cec256507b892e07946ed50758a76084a7e7c1290c493e862cf8fa09f37174c6fe4f838186032c1bf4e6781923e0a426c0bb1e5520ee733884f109a2c6442a883b20ea21127a9cf9b0e692c661768b189cb7172c72f483ba0f6215441d87211ba63d4a41dd07b10aa420c42983a71f9e21442df8601107613ac72d87169f9f420c42983a71dfe2104733884f20c23f3c42550858bba0f3282fc025035d213682f884d10a141f611f8e3e909b21342078844a0bf420c42990850e66392c39a86b520fa215441dc3a71dfe2104733884f0a5e16fc7e7884b1076417c2f25085a0fa3d4c42a50839cce41dc42750818a4612ec79f507f88ee17747eb507d909a211483dc5db1cce213c83cc5531bf93f5e1e38fd6a0eb399c427907510a641de2958e14a0eb0e9c4238f558b920f0c7aa4f4387863a1a2b8c2430adf15c427f856e8e3b11bc38e484d9cce213c83a8deb10a60e9c42383c30e22210429683ad109a21542e48f54909b399c427855305da159c4218c891dbe12dc2de884d0a8e3d0a83ac3ed1cce213c223907385da3224838c5911ebd3d4e764883c9d0f18047208e989ccf0e9c4238f53108a0f0c73388530a3e41c47434f4388de210c1958f42a0e3211c1ae8842a0db170c300906b9e7a178a7a9c8471ea621541d3906d08822124421906b1d770e6c1ae85410a3e180439487210e561b0c7578637071a3aec218506f8bb6183a836cf5310aa176c3078f5305da2152733cf531ccd41ae7be8852a0d30bb476f50678242042a831c6b10e413ef61768fc88ccf1b1c3334fb18a6a08427a9cdeb10a6147c29f8deb10a60e9c41e85cb1ea53b1e26185e29ccf3df442a4dfd85da182a241c311090537be2db8dfc907708fc0fa8211041a20f40d6883b052e214426a82a106e215c233ec0af0466022c323867c921b24342f14de584a6036c13f46438bca1ad438245378aa61eda292c4411eb511fe3758642874f166c1d3884908fe212c2d18def10a511fe23f88530a620e9c37d884888ff0e9c424859d083e21421d3c47f10a6168c42583a710aa167442885d30b4a20ec2bb859b055217bc20784b709aa1334422884f109a14f46f2832b108511fe29c859b1b9d0e9e7338853074e21442cf860d10950e9e29b8573074e212c763884f07423ae429f85250e6e1aec36e855f08fe3ec2763c3a71096169c41d8e6710a614ac76343a79cce214c29b85730aee166c29883a7108e138436c87391d72213c1ed82a09f630dac1ad88469e9714fc29083a10abd3b1e7338fb110a5399e2cd859d0b461694428884b1076399c3998e4b01ee213c29484d51f79399e2d1884b0b3a214429b85730b36211c7338ec7109a213c26685291e96133a29bc59b1082418c399853710a616742d1885110963954763884c8a6f21042cd8536a0c7418c4205065896e08bc2b050639c96166c831853710a5418e2ce85a301ee2144425884f20c30c8c150505f896e395a82ec20d042608f404a465b8b2e40ec32d82c69c0314ec7004f3f8e6e1cd437686b5090a17940ce8f3ea0b7164413c50558a3e181a6f4d0550e6d243e0d68535041903de28f80f7121e414c300859b0b3a168c4aa893f12ca093c0fa85351bd11b9e3738702a0b3130c242890d0bc93e86261848292ab16742d28914921f03dc28f86010b3a2142486c6e70e3103de4868eff0ae6399c28f85a50b46166c4239053121e1db43b7890b12720aa40d6853504ee125c13c80f701ea0c7419082510056389c0fb820c921f243c12782a912aa09e2486c90d0a3e3e8442390531269415e10a8211034607dc0155053859e181a7d0c5ad121a147c29f8e830c02168c2d28fa1125e04dc4204fa1a0a63e8419190569f4314ec7d09057927204dc4255053921604dc41d490d8a3e414c30085a5121e39fc48650558dba1582829c51f0c0215cc2d1824f0b5a0aa413c8f5f05ae414c4aac1ad12a9414e7d481311bfd414628f8600a09f16941668602a09b147c825c5a50c01412629d837aa08f0c8c1f550458a6a3ef21e6c5fd0799038606f80e10bd5410e0648469031917ae2f585e90b314106084903f81c2037c2cc40ef81a203ba1c2c4ff0a1a0dfa1bec3850a0a0df281ec37906de146281dc25503f20b1a81cc0eb053a1a5432a503786720c1c0768657062940d609081dd055d40ce069814f01d940c629484e4a05f155423c502d80c210a2815c373077d40a61a483348d5713fc28683808caf1aac32b5027825a10a2812c55d1b99408e0358063077940862f684e6a03f037469e4e6d8a3e39b21bac33d0d8d0db61b683750a3140760e780330082045432043e1885216b42ea859887a70f4c1f08598a0373924321501981c6166280bc0d101d940560cb81aea02709bc07c427583ca009406d8275091606ba0ecc1d90375404624684e8800f03ac003808aa01f1004084500d8bda0aba805c077012940260418144a00f01d405c809ca00b397c801cdf50565400603c80c501293ffe0f081ae9cdb39b43004633807a) (ReplayFast.packedGroup 6 0x1c228accd1518d2056c5d24ff582663fd2621c0831885455e67e8382895b15542565155807a00ec24b5153827a04cc46e51518a660dfa8a7c3410d8d45362a786eaa297012c02684b4a2930fa43bc51478a7a12f42e0849ea28b15042b05143872e0daa8a0c43309f60ada89fc077029544f6034806709d144ee28e84c30abd3e8e1cb855e8dcf3e84373855e844f19dc36e82270ac206c47d15139896e100289bc5550bb212ba27cc5f70daa1b6c3878ed109f20aea37bc32b0dee1c72114c7010ce208a267ec5050a2e084a662c03b006e082a64ac133027a236a0a6c1b1095d009e01180270299310e072814c97df17745f74b89988633140aa8b8897ef33f45fb8c94a26b07d412782c6a26706dc7a04aed897a1c7a571caf315c612ec576513189862bc282cc51d20b144be03c8094a0bb417403b8212a25b13fc286837a8bab13342ea84ae9ceb008c73a512b896e067424846b18d621c02894cd3d0811449e83d84e71bb53d062e0853d097a127c7a085e48943151c19586f70941449672484a09dfb39bc1e18efc8b6b16d453f5123847e4486297856ca23f07c412681b7051a089c88ec6770d19416e2c4905a861b07cc186511b852a179203fce8b014201fc163411da0ce042c08e827aa233148c2d184849edf0d6c7b78eb6875f00ac02690de87530ebc1d45117827a3ea288ac1351ba1444e29781f504194446883903a9e2f06dc78b90aaa21f07ac2744de98a7e147425584c31bd144362e9860aa21712ec7674435827a3aa430c84f509e615f421a51098b4e130c81c50db8a9a026486d8e5ea20f008401281449d830d6c760510589fe162430551038b0a10ca321c6430ac1440601081f320b943fe2618f4d85ce40e47fc84aa9de33d3472f43b387663bc287ec51f0b4a16fc25584c30e6e1cd439986ed0d6a392c24285e504be180a87dd04f1dae3f12855c4b91d9d40e614b85c50bc91c36237870c87c311dc1f04f138a3e3c4a7dfc339215506e60e581b88233046481c44fd8a4213f26eec5f71bb9035606a8fbea1bf155487d4e5b8a7e396a868c1e721bd423e297908ea0870494821502183d64082246c1e5091942c609690b0a1530d84868502f83c642a21a7c1e5069d40360f5900c9fef07147fb4fa18a3a3e82587c501161d2c460a88b108e3b151c38e4e5581be34f241fc5ab1ca918762e3861c8ddf17dc3774109907620fa01fc03f02113d962ec902e8b7316e47b2462d868618b287dc5d91e752fde0b58bf69e273c4c72d50e384a6438a87cced10e5a181287bc5d30f7543d609b8430a1e71b64218471b85da1c6a878c43107770eec72f50ef89d613c4802414983ce0522876c3530aca43ae0f484e887d316dc24a43d987b20fa42cc50e98b561242356c0bf1e55123624681ae800b00d435686c7000a0c52873c0c506e6402a872cea109bd020e04280830a310dc60628370a1c7094401541d983260762870c5db19113d762fe8f5c86d70d641b550df83c6082a295c52b0df540b6032902ca1bb093c56e50dba1b605ea722c11f1c89436e3308738a1b30e6c86a50d785960ad286ac0991825434e28f904ea1a30244867c1f7010d40660f88712a02f044480b40e581ca4062866c4df1bdf14cc6f750cb84021462864c36d0129431e1a3806c86e30dc404a50c588b6051c1768446842b0d54861420b8416141c10a50c3825a1ada806c12f2019430680781aea17f030404a50bd80e6023285dc1eb00d91a5634a8658a06f0da481b50b989aa14a42b450b7868e0cba85ac07501720252859c1e51c4942c61a88469085142be03b8a5886eb01141ba50ad8026006c036427380220064036426b84e609ac2cc40078c8e001a386c70d0de21282199c5d70baa0cca855c045060e013a854c26b035d40ce0f584e480f7045c819407980f201ec28c50a787fa18aa7ffc0311ffd09062978240a14b0f1c20446b7806e030403646a3862a1a8c35b50118b3a180a7a3c06700d212a4273434f869e40426e7c45b03192d5631e866f8d2a0a720dcc043067a126c31e866f03712cc61a18f468d2f1a5c5aa815316b12ca629c8dce961f1444852462f8c5e2ca45988265161d4296109847b0421023e1b480b1011d4266130811901d526ce23a8477135e26cc25e89b09fff190432980ec965700ec01b8212962302b4586c073011511ee23a847b1ffd19ae85289b68c5f18bc588825f161918be1308263165506460c8866a81e303c43174aff8d8e18bc32480078c9e001a078c64f01e12bee57d8aff02b62c4257dc15d15f5373e2c58dce95f7057c57d508b968e11d423b908b213223ae25e84c311d5429625c89b8a14726c425d89b4a11b047484650a188ea11ec584509fa13e2b1c2618acca13f12ec25e8ac8a13b007c04a509b816608da84cc47508ee425e47a84bb11d9425627d8432a12707940d75091878610ba120c2410ad9423e11d81eb0ad1422e23a8477208b23bc47e84b911ed40ae062902a9613078c0d74b0786ba10c23cbc3530aca032c1de44ab8a7e16fc72f44018b724112084c041178a2c1c584804317da0114608810909561e5c81f84008f2f0114608804317da04242548c1d0956422c5848b070b1a16b42db903505022fec5f483d307ca30343cb8bb4a01f14d46ed4109808a30440218bed021206f401284018246)))) (q (q (ReplayFast.packedGroup 6 0x28240ae898b185e0f9c2dc50bb86a642ea21cc439112628f48cdc14723353bf61ad8efca38308fc2b751bf8b7e18528dec5b7092146ee51e8147112604d467551b987b60e128dac5770c013d6621882d71eb146ce09a8892a3573fe473751a18ba611e20e2c6c3072106460e28190a317049431242c984ae0b226eccdd91d9d461e1e18e98a0cb14b48324fff81a23ffa847c4b7207110d61718434847708ec847517b88ea45ea817c5c9235540861aa9020832f065c81750818b46420279fc59f1e7d455603184e8a27714b42b451178996395a880c1171ffd3c867908d12a1df09348c38750a1af11043db4df5860615b41528df4895b17642564e13830604cc3778e131c1941961d6856ca0330eb47fdc55322453f360f08302936312f425d89b08dfb39e437e4fa585b60aea7c5c24d05b6059415d45318a6245527b5c23f1e1716e40d6890f0cf61c1c0fb837122453b761ca836a9d0b1b842284e65849a0b6c7b54e538a820e6c2af491985b224626f8c4c311e5212e0db8e53221519e676e8678881317ec2ed8409024640fc08244f785b613da3a8c24d1e1514de22085368e2f15041cd913a8ad70c2419244839be639e47e644738b6e403a09fc13f1bd60b742e2824d08e6325480c447390a637c44ac437b8a4e148c452413f85ba17142ce837b23660b3c09f844f1bd610fc2398e010906462c80c87331c963adc09e88d289071d444254473859a0b3c16e911710c10dee2ce82dd0b8a46ec38b847323660b3c2ce85c506f60b744548fad1cca148c39b88a51c92100425b84cb10823b3c453437b88e646cc167859d05ba171429d8e011d0a08fc7c588d308da148c423918b0e6e1bb4724910122160d5c46a85511f4a15ac1bd84b709053e968d982cf108e04fc22782dd0c260ac4458809908920bbc7738c069f170b742e291169d0b23b43a8c5231f591c5e8d982cd059e216c8d982cd059e167416e85c51f5a1c5c291863110c91c5e38c87171c96374c7fd46319cae12dc2f144738b3a0b748c042d58b6e0fac1908e8482831004832890e827f0b743a88f8b1f4a0b743a884ab0e6e37ac2e2824d21ae1d843af90ef028204fc8d0886d236a23c470088ab10a614841ad900522020b5423884730c6146d616e84ab0e6a1ad42e28ec6a3430b7425587350d6a43c62e282970b42179a877cdeb2032214a86bc2dd23693e9616e87511f1646824d3cdeb134d3e2e2ce91809e3b04dc86b47518ea23c748d982cf0b3a17147d2884f05ba235c8dd88a91c0223b4236852321dd1d467c58750a1df09342fb918b20321cdc8de87349f170ac40a382dd0c260bbc7c547519e3a1d448d982cf11a11d468d982cd059e167430982b1047e33148d4908f052a17143a88861108e0a9c8c583b30e6a15bc35a8de09e3b3c746f58ac105ba171412690f111fd3c768d08deb05ba184c2e2824d056208fc8d490ef1e3a0a5472f87350e661a2c73c828d237e40640db813723713c76297823f1bd60b7430985c5049a0ac48d490ef052a397c39a87330d161ad473c828d1e3a46fe429900112953c762e29019036e04dc47c88f10aa2167c78e50f1826e39943998df321e146f6387842b220146866f582b1234146ee2938faca37323e411f9176a36f14341c151018bee15340f886eaa073168481c41a3834644028dac4ab0e6637cc2e2824d026e43c26f8c1371be243c2763c59f1d8d43d61a683eaa1e30aec27a84fb21e140061ae90f49beb0a9c1d94ad595aa46aa6d1c52f047e082c33d820d2002448a21acda31bea10d2279ced10e761a7c36c83c31cbe13cc21951b38b8a167477844f989f210ca8d5c54b1cbd4676891856909a20eca877c54d23553bc612682dd21de180c8ce8ef0a3630b2c48b51af80c60184157420583fa081428c51ad82b22dfa8d5c54b129546a617782faa34f38dc18151a5875a15ba8d1cb310961406e237901b1d9d468616e861311b604cc0a382ef19b9467e1d6846aa033153480c4fb183ea3ec27efc2971fbd3bc68778ef0a33b1c8427a8e050e5d466e09a8ce6a33307c43044377835a16e41bb820aa32f43bc77884f50c11249e14b89269e3b3c742f244f7849a17d427b519581be04328c9c52f0ad1182630482b2a2ef15448bb447f88da11fa373c4c30dcd05362aa85d90299464627f86ab07060d2c1de518f854e0a94121806d076215b28c6c12b0319462e1738feaa3130a5c899511b8d6a446a847c1e30cf6423a8c3c1b70d361a2c1465185804a050a7a7c3590abe3d3c1c551839cf23a62892d1250d993bb63778eed1d9d45de2949176a30314fc7895095836e02645f54fcda12a0aea7d0c7270e421c3c7578fcc921b130c4868fa09e6f040409a8ebf1e6e10ba729ce530459381e0db914689ef04f48c0843309f613dc7038714a3030b6c126813d09f145fe2df8eb8a2fb14fc737517b88ee137c5a350bf80ee42fa802c2e10a9a07c480251798dae08bc361856d0726363a8bbc4cb0ad145361ae914ca2eb11143075173847e0bfa8b8c50f042145be2948dda9ff73fec300516d86360c3a8b5c54b0c2945a62978210836706cc3024ac789862b1a8adc2cd22b5375609e8e0f1ba936561cb8d94a2cf0b7c87d4dd585be37528b2c5db0b31458e01d803904fd45862c88478a2bf04f47e8842ea2bb3adc46f515ba1f2) (q (ReplayFast.packedGroup 6 0x21ba533cb2d05a20b2c5334b2d920e0b3444d4b1b968e2cec2408b2c942b3cd421b909c923324644c84981942a260416689d296273cf42f24b0396262c0c0b58b1a9b2b077c0de4d6784960b341334d4d80ca018c2714d2584c2098c6924c8d86a20ef25cbc90511e612ec47d43cd8b76458c1e64af58882183a122c35104892bce28f8e7e95b314d426690e889bb136c26e806c95af37146de838718352b560808c8c95a30e5474284e19cf2392c27085771dfd2b3e2a591be959715542ec914a957f12f455bcf331a352aa61688810953700ec8594a8183b2082a3f8c7f10fde00aa52ec5912251282e17590da93730254297807892db013486342f9817646bc17c495d9c86447411648fd849a3772279c0991c050d6e55f8deb06b62bcc47e82ed09e6297247ecaf309e629744ae86d90e5623f47cf8d0d137125761ad896d14ba0bb453e895c92db23f48008a9a89e723f41678137141625b4707875086b72a0457a88fd09e61ccc73c8aa915e604d41ad4aa995022bd427987331cf2445447e4a8195ea0ba45054a7d826237e21adc43106b6377c54044f5826a2c1a115c6770459089611584f50449185e2a6861694970b6c7cb439186ba461c770839093f7056c5cb42c5813a3cac16249ab82ce301a279c6e914150aee1e184f309060aec39984f51cbd2576218835d153518767448e730c390f061e08ab6887b173421e48e58b9e43ba1e0c3c115ae377c53e46f988da148c37c8f1487830f0452589fb13560b342d2824b11ca04dc87c83c114960ae427d90f312b929f65548a7c93f723941e08a4b026e0b3c2ff814719a210fc7008acb0a46168c30187211c0a39944fd4aa986b6257436c83c11da6292a15bc1f1056d1cee13783ea8e5f0f045258ad90e5e149c53e8523159638044d582cd086a2ada397c3c11496359c56c83c114963bc456c83c114962aa427a89fb0e5e3b44396873b1bed2aa656c8aa90e42374c8ab8e5e8c2f185c567857920052b3e72f85730c2d2aa647283c120a6292a549c2dd1cb525761e08a4b15262b5c6b3895d0d3e0f04525875113f52a4e4728a930b6a26aa549ca930d3e0f045258aa91e3a2ada554c3c1210a292a549c3c1149609344fd48118a3e180a407c1eb055d1c6e2dd81d90376077413c448f993605ac601443d8a8e393a1e0c43d15960f043068ad6878327ec1e082e512b90f064728ab7026a27ec1e089ab03ea123c568867f15b2172c7d4467f8aa61c6a247c51f14121c847578135155210c221ecab713f6203c56c85cb0cfe29f44ae8fd30e6639e421e8e6315ad10f629c848f11ca04d421e480f8cfe0bb47af859120f23df456b83c1135623941688a7d15a210fc54983b71b2919fe33f8ad913f6172c47283c11356377c56b82d10a46169c30187211ba645ac549467f91ca0f044d58ddf15ae0b444fd847d1022203c1768f5f0b22165477190791c5a2b442aa895d03362b3c26f84b9036e35321e0c67f14fa380456585b5156e2b5c89a81311d6e1c841e08eaf08662aa61ae8a928cff16d433f8ad10a42343416b81f515ae0bb44ae89fb15b215348c08e8f0b461cdc56586dd02810f063908dd30e52392433f8ad11a1a0b5c12785bb078215f47308ad91c4227ec4ae90ab159d19fe68691d1049e17f456a867f156e29f489a813115520d6c7ac8d0c95ab2adc2a98ad90aa22b3c2e38a931a1a0b5c89a813106ba2b5233fcd0d0cfe47461768ad88cff455c33f8ad71652474233fcd0d05ae474423b8475159e19fc56551d19a1a44d455b82d7026238b4549835715a92aa62e385c9159e41fc55451578b9627ea21ec43106b610f453e508585b627ea523c5bb049e458c84244af896a291c2574e1d83ea3872881cbfb192e05ac67f41918086064232fc5f70cbd360e09e8d830b0a10ba84dc53b22ad38361e1813d0865197e09e835d228e1a7436b8399a2063eba0c2c2df027a0d7432f81850d3a1b5c8e84185830a02642a782df03e217dc23686770d86451c7cc822d1b1e14740e383992135197e09e835d1c1a197c73c8df323a310cc2c28e3ca39f170c2f14fa38a823e8a808ce4b1dfd3cf679e9010a39b060c22951cb9ba63a3a7d1c4c31f4547266e284691a31471e3938eb6a33b15442978cc52339471609f8882a387392c75b4ff98b7e45fc7fc8ec6a377172446542b785be0ada6b3c2cf11c935266b38bfd043e35228d9c92905ba24fa2bfcea90c3213d42bf514783e245326fac52f047e37d2892c6c31b1d41ee272856ea0c71cdc7e14f6fa24a0fca778c2dd13f53b9617391809db714fc7544ddd8202380a37bc5cd0ded374606583b895cf0e6c7724a5b8b963bc2528ceaf1c0a3772523c34903ca13a251ec51f228e418c3004a2f9dc2363a37fc11516a90eee1dd86fe944312f425c8ae6927716ac2a985d30e490f9e1f38a3c912708fc8b444c18a4e15f42b984c109c10f9e4498a2106b60f9c5238a2f12760e546c786bf1cf246cc218498b8b4a3aea392c52909aa42e439285671db617ba449c893026a374436c872b1316377c52d498b9f3e3adc4c58e0114a13746218835d145d25f63728dd11f523aa436c857309d625f21f3ca3d07ce466c44944398b6e0c8c1be907b07510f9e8dd843914b610dc22d8147147a224c51081350a4e0d6c2188f6f19761b64528872b0c0e) (ReplayFast.packedGroup 6 0x3bec3ce876700b2004402f809d077a43643c845318ece07bc3d280590022005402e809d0f2208640de879901321e2c0db8bec8433005400b805f043112ae00a805d037644da243c22716250e1e1c38c0a844f130c25d8824843315542ec8f5b08820cbc79d41ef890e16a410c859b0f3e14e459581f50faa07bc165875a83df17cc24385a9043214e459581f50faa0b84298881b1df60d6c28e850f03de3314117859b0f3e153430b87090b7a171c34e82271051086624382190a72474210cc59b09561d2410c44ab8b7e3bec2f987d30f3a185c16587588433121c29885bf0b3617cc10c84ab20da1e5430b82cb0ea512ae02e8efb00be121c29885e109d216fc2f9854d0072167c28e84c31bd2158432182e10e0a1e3435784ab0909166e2da8487843200e401d848723561f0c3eb813f1e0e20d2243c2190f46086424388350b423bec41885f3007600f43c7881f0a6a1eb424944878b3600e401d84870c7630ea243c2191df63d8c40f85a7106214743a4859b0be6153401b803b0f86172c74786170e6e1f5c37686dd077e121c2b18b8106d21f9a31dc72f0b3617cc10c803b04c218ec17887c305ce34a2397c7490b3600ec68f459b8e92166c10c803900763c2410c8efb1062166c7b1881f0a3a00e401e87750e0243e42408c5f04ca36422cdc219106a086477d88310be6166c40f872f1bd1166e77d8219106217cc01d803d0a6a16e424b84930f46166c3d6c4b71e9a1f0a3c7c5a1043243fc3e14775843217cc8e587c28e5f0b9c3e1463b807200ec691826518a1185e12590048be708646f587848957097c62b43e9859a0d9a1dfc037007607d483a436785c2185a10cc36704321c846e98e5d23a63ae21b3c2190e42374c72e917d1d1e1eb410c87211ba63974207917f0f7d086610c8e5d0a3e00ec8288eb70b3a16941b383bf1bde1e543a98f1120a61f421dfc03d0fbe16e43c7436780761f946f7881a843300f43ba82190e523e5477f90f3237e16e440d421980b2017c31d8e5d0ab20d941df80370e5e0e843ba8ba1007a36c41b3803b1a5a2cf429f87af0a3e17cc36e86eb0abe158c25b848107d2206c3bc821909551dd63978e5d0a7e1ebc8be840f0ee91ebe1d0851f0e6e1b742b18749845e3312397c63b1cba14fc30987490e5e103c3fc8efd10011d2631d87771cba167482887211ba63a3c3d7463b9cba156401c8037005a005c01d803d00ba017c3fb840b0c76107c3a48def06fa13a41c9845d23920cbc6e68d2f174e31b46da81171b7a07440568fbe8e9300f43fb841f1cba14fc01d87e50b3a43a47fc84b707d21f7a31dc40b0fee397428f853f086e1d243ee87db1d06172431d813705a21f248d5878e8fef1fdc72e853f0ffa3bf4828859d0b46201c7b188028ffb102c77f859d083e1ff23fbc7211ba6397429f840b22ae39bc3fb51578e42374c72e853f1dfa1dd63ba8e8f0f59397677d91d506b616742df877f0a9a455c72e8efea3ab3bec3bf854d22ae103c3fd8efd1009474e2df85c90f06103c3ba51579df6455c01d87e30f3a37bc29d88170a46474c3bf82e70f71474e3bf90fb0fa647460fa8b2aa2af3bec8ab461783e2185a8abc03900761ee413b82a922ad46fe2ce85a50f3d3bee2978efaa35700e401d8de78b76379a8abc5bb007200dc01d9157027e379c38387d2a2af00dc01d870706b5452e75c91298d324142789c53f05d23c4a88ec03904ed44262d591088aff38146e982e30afd442601d803d0a66125a87cc53f0ac13d8e2d6803d00763d8a799c0411e6543ce2d18efea1df207c2618830a1d316fc20587db2356178a133c2970492099a86dcacf0d323e526dbc037007a2ea46db83691b8d431e3908dd322fd2c4e25e881484c716741328263162542f602d8059007600f402e805f096e130c1f488209f1b0f0c2c38f8c9b073b4c27d8d829d83149c76050b382e2320a63ec59707d530c62c4858f07d52f6e6598bdb18f9083e29d820e984b00e401d8f0696b32d646188151184941b63e885310fad16c62ce906c8ad71f0c3d18297106914c62d8853086870d0c2b54233843e08ca84fc3d507ca166284ed1c5120516ce84e909f0b66226c2d688970b7e18641748870a13f1ccc72585b7211f3adc4484c5784c6315a2d9d08f112a16ec42c85b70b5a16cc448889711323adc39386b5221221c2847c55310e216ec42c85b70b5a16cc448889711323adc393852f047e1ad48478568a037173c80d509d8b662262842c8891cfe22326d7d03910e136b63dd8894870f36bc1c38daca007006c07c500186e610fa7ffc12d1fc311940c64fa9824a063215dc5cb049a0aea59dcb3b07b62cfa7c2c0b3030d01ee056807b1fce3e127cbc33b0c813e160a890bc8c6707ac31949b390ee04fc445466b88ee26cc3358b05098626d2718c1eb1c613df62348ee09eb303047bc466b88ee19ac4d94ddd9bba0f022b3c56721151b9e28e86e69e7b140428882108cfb071c10f867c8b17162c13d8b0e9d0b11847424f3382223ffa78ec11f1fc13bc622e8ee181923de2744c0c103193a160928ec48ed70a243b54e4f8252380e1a884289bbb11d423b909e80e701cc057808a962b034c08b80ea960b12ec25c835a96032c140b2816716012c1658a81711609291644d813514892d1e09e8f84965b299c4e18991059e))) (q (q (ReplayFast.packedGroup 6 0x16ec6f240138a42450a005c01106aa07a4775400581a203aa001c369000a192404680030016004a2b5c0d715d514c605a8f9689a334646d4816f183506ce16781b28567392c6f9824b209e13c415944ab859e399224ec01106460f2c7488e7701220e0a1f9c3c307e625c436186cc856f04cc15b4495994e305c0b58d148927329c0b88c16890f059c5e0448182ca329a1c3c13d22be3f447d3838688b3071c34182328867306c71c8caa880f055c84c427d8b7609f21dfc3fd1f210e2609081050216101c81f434b87060e041a580bf07790e1e171857d0b0a3f5430c435789a232c2039c15900e50c5e00890ba84f33a9c2144263860e0ce418b42278bfa093c83f41ef86563ff20dec06500c6139a0cac5c30a820cac25e849d0de60e2a0a6c5410dba1b0c1cb8f4e80bf1ad434585c5052e40e414684b7029901761e5814480b731640ad8b9a807b16ec13c403b8b76094c13f403987420e5c51640378d3e3b4436c872d086613bc303402d8a72082c1088017832a06ba00ac01100923bda009c03506d20cfc02740118022004c12385bb22c5004e00980170072168c29181ef002a1e2478d81f10c120b3c3b24015807a00442dd91630b2200dc01d8cc505e2182c27f850f0425004e00980171d6e00e2009c02d0f4e004c3ea85c50eda07bc3ec803d052a017400a81bb002e00e42d187290e4e392435a910b07ce378489b403d802200ec88e4039805a004401e80390b721f4202cc59d1cd900e600881ef00b6016401c8037002a00ec01e805d00be06f42dc8821198a06ec3d982770e0e08bc16c82950552443c40b91370a86166c40a42198ea23b5c6ab41bd802200f42dc8778805b46ac0084017998a00446f5803d0b72005c11f8830802f1d246f5881f0ab2017402f801309d237ac3c2854303de20e4008801500ba46ac3eb81bb0f8607c416c91371e2e20b2009cc2500230e1c30b85311bd600e401d801700263b7c1ab81bd005a00443c287710ef6147c10c87830b8231bc1318d30837b00ec01e8495220a124a008c357002a017430b80131dbe06f4113801086af185c0098edf1df6017402f86af09c5089e6d582231abd00b630b80131dbe005c1c38efb090e00b410c88290972206a10cc0130c2e3bec1ab402d8fc212e43ef40118022016404e8531007200ec5f38bb304ca3002009c3870022016404e8efb1bd6016c01d805d00be00b4157801304321fcc3f388350ad602646f790ef09d22fe210cc01300ba016c30b802d055e0864176801100b2027429882270f96249c3ea4227802e147c00982190b4e14c2009c05d00b6185c01682af0a6208641248013020a0bb416b80170022016404e8deb0f0a1e0c4aa876d0a3e0a5c16689e717f605c464b402d8a620864124861700b6004c08282ed05ae005c0088059013a3bec6f5805f083e0ef401687850ee61ddc3b685a50a3e0e6c1668ca313ce05c4609402d8c2e0bb400b83870a6237ac01687e70be61f22016c41f0a620864124861705da0b5c00b8deb005a4424113873f0fe6204c3eb8809030a207a113c5310b4a147c11387cb0f9e3aec3e642278b4a120210cc61705da005c2988deb0f861da42f987a6802f3bec10c80170f71086677d8219077e205c30b84b70956089c1ad83870fc60d5e02c8037007a017c7e4910d09fe14341c2838308b20ef200bcefb0efe185c10c84b7095620940db85cf1bd620c41df88170a4617c400a80110026005c3f8853105ae0bb43e981f107123f1210ccefb1bd620c41df88170a4600540088013002e1fc43bf86170a62016c02e805f06ae08640de833109c62094321835b0c061fec22087b9055e06dc14b8d408c0714c42d2803900761c7419586f118c234ac72582650c05190e77d861706ae0864412805d077e017c27180170662005400880130fe21dfc02c809d082a1fec1958099181d0d5e77d83bf102e00540088013002e1fc43bf854f00b2017c1de835689030b348cc43bf870e3bec3f1803b1bdd0d5e01e8037070e3bec3f18deb106217c43bf8531077e14ec3e9837f059a07c41ab86f8870f0e1c77d87ef09020e843f486170432190c77d861704321abe01d803d00ba017c7b1853509ce124a321c3870fda3bec3f7805900be0d941dc805d09c61fac25c8db689031d241c38deb0fe614c424087031c96190a240c3870ee63bec3f785431bd61fcc2938562870f3bec1c3877f072e15046f587850a4e0d6402c805f06ca0ee430b8531002a00ec02e86af0c861ca436186dd0716157c19384b7090212b40de877b09363472357c03d1b61190e293904a890300ec01e84b7090245221c3c6170a623bec6f58643106216943578395101a1c1416b8099070e11043fd871110090e1e02c805f1df60d941dc86170022027401b8017007a3d94198838706d22d42382c6431df61abc6f588310a4e14c487d87d30132185c0088059013a0bb401b803d180a0da45a746af9df6016402f83650772004404e90d48c87016402f8efb06ca0ee4008809d00760e5c321809917c9190e01c8c650a6209946cc463b8a2e0dfa30bc1ef0a623bec41987f50c2e1c9c35a87211d5e37ac0f788390b4a202c8c387ff081e1f1c41b82970b8a42f42f2461783de3bec4198deb107214c42d28aa90ec917ce28f91668b4f0b6487d459b8b9e447a298c5310f26) (ReplayFast.packedGroup 6 0x304a486c4bd158d23f605680a7169923961aa84289097325c666817117f520e66718d1102ca328a1d7c5fb0aaa020c1d7483785620b4a41ac16b18e920ce05480af169120c60688102905b32b40b58c1c905305ac654482582d6307a410c21d04422eaa40fc351205516ae202810c824714d42d58dda809f048c2144035806a013a137c5bb04de166240dc81b103e07540e38d42903f206c69981cb1ac5206e0e481d703a634d232bcd45038e3592131c65704c5205e84e8898902b048c3c947f583ae453a34ac6a905a50a7634a829c8e931fdc43446978e92057c34b474996ce2d6239dcc73196605ac5e546f58dea05d40b4817317711bd65ed816702ca2ef2374c5d50fea05945e145d599721fd45f04003867e000a123c24f048e16d444c4247849e21c4123889b100617543908dd30dd1175637a824f0baa223c2cb858d086e3adc4488def06461cea37ac24f110e093c2ea888f083e3e5444b462d863200aa2eac24f100621c4123889b0dd21cdc36e81090baa224431688950dea12dc26587fb07cd1bd612785d508022242316d1391e96380444345d5849e200c43882471136172c29183f38b463eb2123c24f10e209441238f5b07ce070408481b71ab9091e1278889048e223c37a82510b1a188c44681090baa3a642bb8ebb112a3dac891889107263adc7668d8e848f093c444810904a2093c2c883f31b5a093c12883f31eb6164426c84ff0ab2093c43883e7036e09440e0880304a6091c2c681c511161d2420a88970c5a3cc20e2c1b7065607121f9c8710882223444580990ba204041f983270656437c1f346f58212093c438880304a220542aa83e7038235522eac10910e21b5c36c8e490e563adc448853508021bd425b8ecf07ce175486f84cb112e0c9c44a859d101120562c8860a902706dc5f54705836e1c12406c72720a1202e725905090130e6c2a0835d07163b34828462d89be0d243169126900f0b6c44248039006201616f82db1079200e127887105ca042227bc5d1078613da392c5ab0e4920063bc8e2c857704f415d47ff8256032418b47fd88ea14d428c47fb9f763a3a346c0d71fd9071604c854f1c86257434684fb0389004602380108013002404547f980622bfa03dc32506ca01ea0efc1d903be1eba3fbc0ff052e0d6a3fac16721651fae01087ea8fe703ec5ef816502d62f3a3f8c14f18d9136e09a84da8fcb03943f247ef8fde223c09a8a3a8fdf04cc09e88d08fdb2e8c672815518cd1fae00f82588fd3012c0ef806c8fcf053c68c47e59ea2052a05ec0bd05fd1f4e12b81448f971f2c5bb8d0102c230ca3e5c7d302ba1f2a1cac3a1072a22e23f1c8e311460e5c459403980723f745244039807228741cd8a168fc3331c671855d19d91f7e19583908fbb0b7c17589d28fb7250c174891a8fb3172c14647d785d6242a3eac5a5059a296a3e9c9fb18a511a6171813d12f9109e0c5818909ba109c23485708d130934525813d0d111f4604c8bd28f9f06dc2a482e503e2093478087148f9b028404f802100c606ea344c4830d111c8e22a87230c0d10c609a81831bf610c23e5cc3302be2d6a2f3c2970b8a179a3e4c1bb03ba077c2f746f58dea06ea3e3c0691ed909f60f281eb04f91f0e2d187108f7f44a48be47b9881e102c1e047b392320b74173890a8f5f00f412881ba8f5b034484c4201818a08043d3c07921911e9601780af0c8113f6237832b09f90ace16682b28ae711d42d58598885b15cc30c8ea90db210b23d1c1e1007915ce3d185a90ae51e8e2b987391db63f9483b835a856b161415a45738e721cac3d18d590c323aa42b984eb0c02277a3d1c7390dd106ce09b81b28f2f0c7407a802a863f032c3cb831f07791e7e1af830e8f3b1354200476785ce1d9a15bc2cf056d1e661d691c08f2b14d40fa9135035a380482e42459f2a3b34794411984c20462008c0110489137600884dc8f2700444b64439802210e23c8c01112751c9600887248ae300442b8478f802237d216ac01105a91e36008918e875300441d443af80220eba1d9c01107651e2e00890e2829300440a447898022415a3c2c01113b1196e008865a8f070044713477f80223baa3bdc0111dc5090e00882428ef3004473b477780223a423bac0111c4900ae008802a80db004403647738bfa051a26dc54d077509ce2dd82f505e61dcc56e86f104ee164412985ef025a079426d852f0eea09cc0a1477580220144060802720ad1dce06b877302891d9e0db8766846f00bc11b477385ea01dc29780d7201208423b8d1b305ce0b844e7476d810a0d8a3b4c5fb22c91d9e21e8e73205d1d9600883511da91d6e74d817702de32123acc2db11f90be605e82f88ea708fc8ce45318a92212a022c0450a6109e60968278846702a411943cd849e0f323a4c59714b9064601981908e7f14747d143bb8b920eea2fac5f5228d180e2e886028e5f16946b3471d823e0632384c5a515511bde2a386f68e0b167451e440785b22392002c1110009034e06984068e07053c58a46f9849e00f2379c5db15e91bc62dd8f688d9b16ec7ae427f8b7609fa13dc5bb04f51abe0208caa8d0708fc88946438b76420230bc5bb1e7d182628691908c070f0c79b45a78bea3e822cfc53d1e2d04762dd811c8b37167c486457d8b4a456a1b4c5f5229903ae2cf9058811b)) (q (ReplayFast.packedGroup 6 0x3e4400e807b0602401c2c7455786aa38ea1a6c07b1b910d2e0db870c86030c0403d82f51f92007413c82f50c6a11940a3900709250c062ac830100f63d6c2ab834d0695155e180801d200e0304805827908ca124a1a5c34b04f10c0600e80c1025a107c0c642d5949a0b2c4d640ab815602dc5f8401d9f22007416a830100f615647ad834d1cae10dc8168279013e206c68c890d068d0c0603d85570602166c773846a8b370c0400e902d013d0c062ab915905aa156400e807b1eb60d3472b83008aaf0b5403d8559003a3d6c1a690b10d56155c17a8b5c86030d1c40d42d59f220c0416a807b1c6a163e48c86cb0ba90b56180812d018e3f8403d830105ea155c307858f09fe3d6c2c48635018e15643f28e35066a007461890f50622409c0a3855921ea38ec2cd8ad709220c3c0f0874b05a90d2e858834a860301ec7ad801d0ab220cc31d81bd0602027c17688b5828e24ea31dc83300f622d4176863b1dce23f240dc81b1a2d23f60a385d48c772eac745863a916b0bfc419c07b1eb600742ac90b104f211945ae895504151f961a88dd08f8f28b468b46e98dd2183a02dc05b1a0d166e56b830f117622d44f2859a8dd3155c2c88fda8c13147c29088aa87a720cc47e438382be05745b0437d822e046c628434b88ca2d72187cce718d205545d2401d80f63c947ad83350ba617ec2ac85ad084a107c1be83d3003a093c0a387e50b2e143428784ff06960f6c1bf830f191a0044374434b8a1a143c27f83830c120d2c18c86e980a2021c3c5401d80f63c941be85fb0ba616b41e985091f92007415e87c6803b01ec792837d0bf6174c2d683d3084a14247e48fbd003a0bcc82087eb014217563748b670ba9007603d85ad084a107c1be85fb0ba63c941e985971f7a15643f284230a1a143c27f8f5b0bde2c0c1ed801d1f0608423f2c0630fc92c0e28684ff07062dac30447e5a0462efa3e3c5fb0fc90f4e28483d316050df61be841f0f8d0df620f8559076e0df403d8f2509fe107c212850f031a031c108448f891e341a416c82d1a3501ee03d8147088a117c176807b214e3a2c48c43019dbe0d5471d83008c7718ec41689710aba12025bcc0a7015a2d4a5b5c3231a992c0e2cc83d1176d249e29a8b1489c7056c5c741c585ca0712240c9271a210df668a8ba51b862dac634407b8902111422f845d08ae01ec1f1837d200e421c49d434d86aa139c0f290cc80f7111422f807b200e3e4449d407b8902111422e845708be0df4598834d0ab2107c18c832316f2439427183471752346c637807b19d925b60a7815d19a9096631d87e104b2053c4b64b0196022c0a419c0b310652bae29d8aeb07b60dfa5e3c15502ae2e6a5b7cc2d02c22dba5e0c53b04212efe8dc8608977b044c08d8c96977315746d54bb789fe46da5a8c2a9007920d65a88bb702ce20d25dbcbcd02ca2efa240c4810f9b115c1eec3dd14fe10fa3e3c5a9087d15ce6098ce302e2328a240c5590ae61f1c240845f083a1f347c88e35090d1f362ac830305fe18843119067175624ec78280a10f9a008c19784b48927124c6734bb39a2a36740a98ce6975718ec3f0816510721fcc2ae8cac82db05b465d8c8502e6342a5cccb8f175215745d0416d973233740b68c7a973305a47a24b8b971631223e3c35108ba1f1c21443019dbe3c141804b8b98de15746324b8182ce30225bdd007127512062b9827909012d766e18d770aba372a49dc93b16ba2d9a240cf9109012d9e5e9816b18f52d760b38165178912062408d1496a331fc5ee8171196925b6624855d18dd1fce4b68cc6890312046734573883e1112243cb670fe6121c5ef44e396ba345212cc7e10c76053c632401d80da42b4271801d04b215ca31dce2319f50d86283863a810f0d840434b4d969a2d445cc815119a12d460a98b5096f32cc41918ea08c5b1de43168a5c96ef1e2c13d49e58b8617142e089e496e7260c1d0898896d7056c1ca4b678fe631da5aecf23185205445ae4b5b825e0aba34bc6971e192d6616582d113a12d460af8b6a969b340c5bd8159196d2d2643188e7059a223a59ec903112e0b344354aff84163cf457f4b2b80ee017258ac021035d08a61148562962707fc103851895ff04a406d9013213d2bd682480948a0b14147c948eb89fe45c21a3c559068d1f8e2fd8c42872b15643f18395073622721a3c8eb20890cd61a38334921b060c4864aeb8a760e02570c08101412b7e09e8ec0958f27f41cd89de9553324c6be82891a7126c610490ca935f15644d884c3135d29760158777061d296e86085b7035d2886510913115c120462d28810947b00848c2495586aa3b0a414c9551479206e4148c188387070c0df881a92ab02cc4aa4a3d92aa02dc0578b78945b33a40b28ca893f704bc0f182ae8e770d1c75a44c587f212d225fc4c5099212fc56f46f58e761bd24ecc58d18f91bd65ed86f5178e05dc63849d382ca05b466d4083810600aa4becbf1198e05c4648497199f62fc40b58c9092db33ec0b28c9092331d6c6048d0b02d6327a078c03101e1243648683c0816b02d448c473b8dea1cec0b7816d176d24b616d892c853f0a1c14f495d92ba371c19e8db892bb0d0419d8dbe92ab255405680b5171525565b980b119ed23f647e8bd7014a2dca49dccbb17c605c46424927982605ac6514919814e) (ReplayFast.packedGroup 6 0x274e22c8927828e0f7c5d943d9961e082c04e8927013509d606c8025161e082c1ec827514b526ee0cc81ba850726ec14180fe8d471a8c4e94aa9a1a20aba4bbc793214914e659485390cf601e212cc2591376053a4b6cdeb200124263138382805b183401647e983d630f427441559726332c0aa8c4e82a7054c8d68cba82a7054c0af8b708f67360467f815d18a10a0e1418aa919320a1c6a3466ba2f618bc33547a792da055c65d44178826105c3c1438380b60e0c5bf8161186d1dc65bc80a516fd1d2e0a98c2e8e1f2f0c07c46cb873602a2355cc6919ce055c6ce422396d635b469b822317e10d5e1ab81ba8a0f141c781435786ae0702196c0c306591a8e351815902c2308a351cb5702ae2d92142cb6f02ae05645af428395520a141418c8a865b2f1c8974307860e0ce4351832c895303143d343ff8ee2242414b87b281531c3c4bb80a887ef0ffc1fb41bd8fd212a40de441b8d561b2c0ae874a8833106c20c806c80ab015402982ae8333064c0cc4bcd96522f323a8c751137d258625e84c312c102a6387899c808702a40214bcd83ea14e447585050a312f1e0ff903c958f33545e38c58941b2b1c50646e18736115437086df1cf22f3237ec4bd20a239ac59b45b1a39e16c438c84ef0df9328e25b8327095a0f9a5efc1f522e637e485f88928ea30d6c4bf89150ea2263a2d3c3c30b4d2d661688c3905962f7c5ac8a63193a0f9a3a8c2cf18961d42485c5bf0b42452a350cbdf05a20b3c48543218d424242091c4d70642048a64ec5a123112e962e48ba4992716742d289a0991f16748284ba58b7e172c4f441519a0e2e6c0a88cd495c72e946ce816118d128865108ae295b316fc7f54985835a2b6207bc7331c9603da3c2c4b708e5127629d849c8e1f0b441678984856b0b3c4c3405f8492017a09bc137056a4502238c6290f0a1b321e2c471078a1c3a358c6b10abd323629d89b106fd320e72b88de829b14840a64c7f833a37ba009c311002531f62ce912922fd31de25b87fa98eb0b3c82a4c738b3a41ac7f44c05980a15b2638c5d1049a1c3a0a7cc591a0e053c66a4c4b9da21cb482a4c1f983e36725c8c3df1b392e261ef8dc887770b9c1dd41638e5602240b149d39722312c0aa8cc8935b26b46b6482190422e22108c21113a6342233ec0710cf931ae0e481d31a6d02965bc80a517c5319611f91928fd30d247a387e884df3cf4137820a978701a403083bc82e71bc40138b7681a7034c6318173178501ce67580731af1034e0ba8c6280e72e9c6368da11b12034c7f380728423274c1084c63980e336c0b88c9c802f23ac85c801698bf35a45ff821f1a9526ae62f81691355317e66d816f17a1274e62f89d318f129ee28f8a7a98c332ec5f181751a15317e0b48165193920964128bb098af07d44494c558d6a3b1a30bc4c30c2d2d264618f5711a126262d28f1285ab2d2416a8b49059e0b444c44367859e0d9a1bac1d706e9314e2238dc8989b04fc41e4211997205cc6414017847e14bc383821121a2005a620c2e905c621c261ec069055d30a66ce8c259a2a057c5d24c1f9a2a057463442eb900a0baa4e1c9b311950bae08482eb183d26066128c2892ef0b2c51a490993022d644bb82e112110c7e18f83b69323299c4c882cf138525de5ac8976987326ec43488ff059a2252618c0c5201530b6032915498533ed407f4c2585d203fa3eec2e50fb924b649687da983f0b9444245658aca0c0a5a5c8991696240a607cee9181d30662ce8fd8981f0bac4a04bdf90a646c44a043ab87620eac0364adb83e600aa526cadb14990e16281838518852f266758ba702aa31b25d6c0910c592d3e09f8878969747144834adb97be2b6a47ec87b027e223a410c82111fa08741108b4a91fb23f45a74821904205545d6821d04422f225d6cbcb043e32fa410c821187a087c5d64c0b976a087c6204c058aa22f9c83d4c018aa644825fccca1195a126c6474083947a009c06e808297d72f1410f8c8e97cf0d541a8856e97cb16fc2d08ec9052e3d4a5efc13f13f92c0600d8019008e01240a28b0097bb106c20c878297b728fc4ab875113e12f5e73d8e7d0c092f366e98aee899b13340914bbf81321f3a5dcc2e51d192ede5db8d1886cf147c1b347f18fe23c325dbcc6d02b62e9a5d5c51f1d792e166898ca502d630525b5cf27043a08845f64b6798ba2e7c0aa8cdc96472c8c5b3817302ea2f125b3cbd302ee31ea591cc09193e05c466e45038a06144c1bf47f18fe233aa271c4e318912c0e5818b2296c303747f640b19b4e329c0bb8c16800702c4001459b9f02166a15dc2dd05752cde28f8e528467071c11944a18b9a1282077c11101dd20c6088883088b30494744435f86be45b2021c04308b11e36296878c8c8717043214b03966e05a458e4a5787ce12e452b4a2d99ea323c0b58bec93cb0bac17187da935b2ee46d2490d81920ef247ec21f170920ce6e290251af11f962db90468ee31dc43f28a6505b2284a3f2c77112e918d680386348e97345c67c855d1a1d1c3643c813f11191b2e6238c6b0aba318a355cd691b3e15746cb463b99ca319c0a78d128c6b2e8c67281511a25166e0ec81c104a200f22c7cc55189a097c61c434d80623c620ccc02103322962180cea31a31007600e83df0699052e03b80d7029501ee1548302803b))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4458b8477108d13de4238b1b108a04241d384f710792c6e0848847027a20ec0a38b1b10aa11046754b1b821210544dccc4d10a11c1e11f87070cf626e23d7c1d90f5d2c66154882295b72dac6b6496985ee2462280c501119e170c4824965963618ea4b0c961160a259c261896892c703dc74b496192ca25844b14a4583ee2b6a2b8cc351762059c6154463828e33ac8a98a44877715c42318457083e10dc1ef8fcb1f2217fc5a18131077610cc85a8bb68ea73204181457188ae051c5a1446388ae2cfc58c8463083e10841e8841d048615c4181900d0d9a1d4c2ef4b3f88c6115c20f8421083a051c1218f91042217541778f5b167e018c04f4b439f220c02592cb2506012cfe5f38258933b28fc5518a8b157a26744ab4439988210e2496c7dd12592cee2e28fde8a3304c45d5408181021462594c10117f11ba617686e8964b3cac2194b21803e3ac258dd0870ba912a623781f11bb1032e06584a8850b032c14246a381961a8a104c0cb04110fde06583f6865b032c1964b1381963382238c0cb08e12c3e0658c8c9617032c589438581960e12041c0cb01052c06065912e8137032c04d47e381961f8a1d7c0cb075d200606588008403032c100438981960e22102c0cb04091da606587689373032c4dc4afd8196310a204c0cb08111b3606586cc80f3032c03c40e581960392135c0cb04d52bee0658fd695c3032c81f408d81960232070c0cb01c12b1e065903c8bd7032c2f540db8196036a55dc0cb16e9296e0658e2c87f7032c1fd4519819614622ccc0cb0b31282615282a7076527960a38cba93a706dc51649b1960e390450448ad8e4204d44d8481f8a3e149c454454d969e23621ddc8ad0a0220ec17588ad0c320eec372881f11ad0eee2a688db119a0eec44148ad919e241c45688dd1de624124d8ceaf212111d655d8795134907162a4832b038a04040db8474935706dc2504585826a325452144758b0a11d24cec24d0389249e44582cd10bd23f61748c18904b16fc2ce8de32229207e46c859d1e2621e2403c0e31ebd1db609a8baa8c5f032c2fe86cd19c116564128c348b17184c4f245679c6a24ea284c9df133a0a5c55045018b7e46ea272c4e5135632e40ba8be089cb26ac6844439900e226a0b7c2d702dd0d5e71b835681a704c4069411d886e10e2052d1950239022604480a4898309347d2429f822a0a7a23dce6309823ae223bc5d11f1911d62e68f6e887314cc21c429f83920a7a0a4c8fd0781032e59f80cb00a605240288fe082932c04065cb430a0211d423d89b10eda0c3c06582f708ee05241c0862e88eb140406589b105ee16541c0827a829311ec59d831108ea2c6c43240cb87be139428085950a12162c28084e501960522284c9b1047e207a272c9b10a02139423b856689cb1db42ca830f09ca080c13f414986a2052223bc47708ea14043b6823f09bd1406280812d1e7a03046e7450194b626c43b685090a0215a449389d294b71db423a847706aa40cc18149d38eda142428085692115159e3b685090a02159a4e4c053200526c622b8b428edb2d0c20f8f7086db079401e42858eda26c2104c23f041230042244209889217ec2a98285041227245d94209861e154c104836d1ff508262a985fb029644fc01d82032242082410049c9818a0dcc4dc4991828e40243144285847e054417f8285028d249e592917b0306377212cc55304b11a8e2a9852d1c561a8a37ec59d0df9242608a811b19091f5e17282df13911e9e7c780fe861f00b418787a708b242345bd47a7805a0c3c7ac814e8caf31ac32b477f97f61d4610f8d4482df31840b7816917a50db62fe8c3103ea0db2016c30f005a11241768f5f01c63fb23a5c68d183d1446610816b17690c3e187802d1bf20c3c01685111efe0bd481d871d91d6082c2828e59035d1a8e57085188cd70bb48384511861e0542272cafb15fa2c840b08b0a87ff02140a2430f87fe3dfc7538f1f1eea1dfc18782fa87ff242417e830f805a0a161768448829f053c3d3874b186d0a0e034806b055d054e4c881530d4109662b790310ad9054e1708c0f05a21f5a090c56d0ade1544272402d828e00b40a982f702a200b40a981e705e20bdc12c8121055d09660a38a5a82a719ac01680c70e3a0ffc12c8edf1d4e054c71d8511061e385c6f58283028e2b8c563843f050a2d6472b89af0ea10ffe0a3830f0a221a8c12c8ac716ce37ac1ff45118cd600b4063871d04b21442335c25905f90c3e016830f0703031c7d4430f805a096484681471c6a1bd212cc147005a0bd412c8bb3024e054c1018207061e17ec311866b06590c3e8038147088e0ff449d4259805a0bd44934153847e00b2093c2f50d2d00b6093802d04b2051c7ba8696824f00b40938f7304b2051c0a8c15302a109d62a98448805b09640a3802d070210fc18789d300c2018c12c844901f217ec17d862104e9274e12c802d070210fc0a3830f04b200b41c0843f028e3ea45a6438184b20e044e943b1876230021c0c53b060614140648e6707b60e024e9cf79060500b60168f7f06051fa605d8b2284b337ac12c4511a00e051c5914259961e09641bcc0c12319096658789d30892051c17f8bb30c4610fc8d7809104b214448508a5884b32ecc1bc83730ada0dbc2fd89b11bde1fa412c4b0f9eb20c0a52dd0070de9) (q (ReplayFast.packedGroup 6 0xb3c528872120a2167444041b3847e076c06e803905ae07b44f583c1124616740f881b310f507b607f8143082e00720f4cae11a79076e0ed801d047e03fa0edc14317b906f67cc835d0da619ca06ec23f007208bc16b80dd0b5224ac4fa841f03e216a44ef8a0d1f3219e46c740dd807208bc16b80dd1d3a24ac4ef81f11f3219cc73c8df313ea049e09e835d0731037606e8deb13f9037601c822f05ae0374278851b09d613bc70a892b13be283404c8f990cf20e3206ec22f01ba03fc093860d13b624942a78099073608a2093c0ff1256277c50681f10a863e64734856281bb03fc1178deb125628440f885430986158438086711f32277a01cc2ed007203746f589d081bb08fc48d822f139a150c06e89cf00b212dc25e83e71eb607fc25640dd939a032e207801c811b105400e40398072050c17880838ba607b41aa84250f0501e67ad8555098900e611f808305da08bc01c8e1707ce01e46ae81b7127e24f42ce84bd0a7a39b2013c567105a440c516802709360a1c1988ca080f30bb401c83e7011a110400e8078811b0bd417680830072385c1f38e35077e28b40db893f126e24f449889350b3a3aea03cc93d146228dc4d5899c80730bd417682f11eb638d401c84ad226e469c01285ab00f100e60f482f505da38d411e80390a6a44f43ba90df004a041403cca3d127500e617a82ed05e2050c041808d0bb215547ad8e350bf6032c0ed81bd069243ac093803901ba2c2c03c830b06c503762ec8f5b0bf607cc06a85ab15c2037434b85b283e707cc10283bb065e009c2434205891e440c5168481050e321c12f853083e70fe47ad4039869217ec102848b1c5e2bf42208405007220d2093c3490aaa3d6c71a82ed05ea17ec0f98127040a0fe471741278bb215547ad814305da17ec67e821306fe12241848afd148a036c093889503ff0fe400e41f38bf62c2c0ff8ac71c5e051c202848683b717642aa90df096a3d240ec81f3042617ec11e90eb1bde2c02065c5550bf60d4c87681db21be06940f980cb0425076e11e85551eb617ec1a28dd108820eec7178b311616081484d408d8bb2155471a85fb0b76025c89b84b5069243ac1038277011a00f406a82510a6a125c18481da840f025c89b85d90aaa12d41a481ad21d5076e1d7893a812f076c3d74083847e0bb404185d907ce385c31082f105ea0b5c10380970c1a137c25c8b05065a294a25cc7c70ea6206a04bc22f14c6250452f89d3097a025c38f42078106187c2ed858905da0bd42fd80d50c5629fc103408385da08bc16b849f0b9e020c7ad83e709721834531894114be28d404c8aec89730bb40418f5b09b213fc16b849f0b9e08bc70a83e7128228d45108fc6810737ac041432d897a12e452a412785ea049a041c49f0c460b5c17a82ed0286173c06a85fb0106081e44c81279766049c103832c8107297c4a085fb045e28d4041859f013214d41f38a570e3d173e1df87ba8b3f18ac51e840521bd14c65b9898c893f0bd41768e351169050e17682f50092011c0258acb02860f9c3b789d30f51050e17882ed05ea0b5c3988143093e16a43e282cf0e89127e56581430f821ed4023804900ae208c3de8e3b097a20b20a1cacb00ae08bc24f85cf059a0b3c1d881f1028620ac3d0882306b638ec2cf84011039050e11f804b008e012402b8e3b0286274c3cd414383e2012c2008143104e20640db84bb0a6233cc0b38eec8287006c00c8047068e050c55b45cf8cea173c6f587868ceb37ac41745cf83e209342e781b70a921b3c33a86730d1637cc1498e3d0096011c409449f849a2b2c02580470b52127c41787870b9e06dc2a481f10d9e19d4339868b1be60a4c71e88139f1605c45ea449f859e0ec416785d303e2204c2e781b70a921b3c33a8e51093e12dc0f6481395961d5a398c04905ea011c24746cf85fa0c0c16b8f0e8d472df45b68169173913ee570810c886b0e343619062880f1a8c2038e9d14e9101e27d8a19080e0b3c44f440789f628644ea824d05b610d4539859d080e227c4f3813514d5101e20385230a3e29b47b58a70886b107c3514407880e29c428f84fb1432264c8b38944880f264c3988a730d9e10d453b84fb14320b342ec89d514de0a5c20389448d9f264c21a8a7709f6286412586cf19111cc621a8a770aa613ec50c824b221a1b3e16b8a6b0b5e227a27dc43514ee13ec53882ed17bd15a604c82e5102513ee21a801d14ed10d644f84fb14320b3c21a8a6a89f71b3c53889d5047e14bc341819d14d225147e087370dda392427d84b71d9e4464537917714d913ee5348fc10e6e1b0c04c854b0ade15a41c98551071a29bc27d87308d9f275444f8e970e6639e488a8a6a8d47227c6f58a6b087e04d43518147088a3392351cdeb0d460bb421f89d5128a0b946d346a39bd610fc629457f85c60b342bf82b30e421ccc6fb40819c56020405044f78bae16b41e3859888ef197c46843a78db218dc367909108a6059475f410982120ec442a8477108e0ec442a8109074e3d54422883d027e103c428447790a616a44dc43b189ee2124421883b02120e9c1d8884f0736211c0a3813d1d76338c4298ddf076d0ec623b883b028e37ac42985db0f7613dc42488430bf60e9c3a083fd082210341218f3910821a8c1d8818d127511de084883d049a17dc1d388450202) (ReplayFast.packedGroup 6 0xd641cb838c82b3152c04c843480d305644df861b00d21bec1e0406980d2051c4c7886b0266113c0f64159934a2454034898f05be25fc034898f049a16bc435406990d605641878fcb10d60f040c189c100d21b7c229415982b22454176899b01321bcc4d08edf136e0cac2a383911349056643589c1134a04d448a8ead0e6639e4583899a80d3374c765405980ca01a40358058823f162c49641179a162e0466e4103863a2912078c0bb1f5103be767903910cd03b636b873715dd02d6174887a816718d44b240ab8baa03542b840899972334c0ae815f18562db406a90070ba9015e7b38ff10bb62b8202ac1e908063e42026cf7f0e39012e1278b50808b1524254400d823e0354082825304f5001613180ec800300045fd8049178a014400d8019001a02540028c0300962f8c089815d176a305c79a804500ad012e0008bfb00962fb40248bc505ee0bcc0168c0916d61daa002cc0300a600045fd804d1822012c5f68049178a006c00280f90e862ed4132825d17d20ca402a874509660a243ab849b1db20422002c00d00022fec0258bed00922f1400d825b0e8a0a2460482f105e600b45f180b30226015c5da80050caa24ec3548837227d015e12d800117f60134608804b17da09c4077819117d101161b980b4801b00345f18b5300022fec0258bed00922f14029801b008a03e45da815b0e86300c1328be9065218343b182cd0e8e3ec43a282f105123022022c00117f60aa412d8049178a00345f1811316a602240258bed1806057c3a2875d05120a2c60482f1005a071c105819d035a09c43aa8bb501d6001c77a400d96a600045fd801b001a2ed479a827105ee082a006c00117f6012c17b82f3180600b40b08b6b0e81000602b8001176a01245e28045009600e4418811517da072414e400181e20114025804900722fb40e48bc5022a01346088051003200fc04a80ef06ca045c32c86b302060004006863d062a02ac6068be306e202d208bc0570096012401c8bed03922f1408a866e81e3015c025804900722fb40e48bc5009a304400c803f16a600bc07780f10dfe02bc01682f518061d140ac820517a503c601780570096012401c8bed03922f1408a803f01122d52077c33907c6303202bc05701e1011602280ef01e32ed41308c0281df011402bc25b139101160248bc518360fb40258bed00a6015c07780450d260a7c2f0842908ae305a022c04d1822304c19d804b009200e439e8bc518362fb40e48115007e01143208be308be1ec41ce87aa81df012c0248bc518360fb45f6805308ba380c2f0829f0d1e193c0778bb507be305a055c1250182063421b8c16811f401c0a8402d811e33ec0b98117005a25f405d8f78805b35e46bb808f19f63bc40478cfb1ae621340e58d710676023c67d817319220f7c6248111220e045c7bf814700822cbc5f880ab02ee35b470d90c5057a35943788d6b09ee06ec01680f11a6d072e6bb808f19f605cc648884d17e205dc6b683f9218905ce7f883fd1af1045e08b808f19f5045e6bc845b1aed023e0c082250fe625c404790070ad6138a047cd77030208944b88243044a32440c087f312e235e42b58c4901a21ab46b9824100fa081c020808f1af605cc880408f844a06043f989710ad631240478181044a25c43f98c911af21ab46b9807d040e045c06890170c9e19940c3844f025e17b439d83db1ae240dc6b7417383a2072c68f81d91a6d023e6b28181044a1fcc4b8828d192235e43568d73048201f410380470082045c8038b8f1aee0f7c62481731ad61eb4329864b203a190468f865703ae064c6bd848d011e35ba146c02f0487401c5c7424186760cfc6b88d6f04530fe45984225877e35e2103c0a30139045e0898117192203546244205828a201c0a340f184c2072407841ff8a8612f43588e0683e7062c0c4806c83b70ed412041ab809224ea0a1c94d05ca278204bc5d30aa6322401390648107220c48388cd117a1d9c47c4059820a25da01ccbed050e2f12013c14305e2020c6f581db0356016401c82f105da0bd411782d703e604f40ff8973004e469c04b8a3d122e0a5c666402783560b5c17a82ed05e200e402c81db03fe25cc71a820512d6009c3118553086625bc80f8557157d009e0d582d705ea0bb41788143007201640ed81ff040a1edc1038026842708241d8402792d638d420683bf004d081e208840d0486155a102c5db00f107fe11781f30bb609340f88faf0d3a1a6c33b868b1f3207fc10281b700f22a62102c24d045e07cc7d7869b0d1607c434e86771f3207fc55085c5027a0a4c112816b028e32ba0ffcaa10b8a06c404b8509051907ce1268959151e07c47cc86731be6325471e41ed861e33aa0edcf91093d06ce04c875883570b5c17a82f1007201640d581b3047e0b34167884703e208bc71a88d703b6025c46c851f116200fc2a181f101323e645fd8be317da19cc31c8299050e37cc3858bc50dde45142b180d5027213241cf91011769076e4d289970b3a3e64405867283670bb417a8e351a0e300c0b3814719a906ae01c8059049a0b5c2d783b101bb09340f88dd70aee04f45288e3d0e421a7c30086d909de3b4a02cc03905e20b5c06e81db036608fc11780ff035624844f985430be625e404b8059096e12f489b89ee835706ac494859d1d76247a0d5c1f10356))) (q (q (ReplayFast.packedGroup 6 0xacc43182a9047e46a2093c2190782167456c861d0e6612dc25d8e4b1dfe049a025c8e910f6012c431824902120ba42e5814d1fa61cd43458e43081e230a025c87b0096437420781d901aa0424461844715aa05360d881b7099e2382093cc831145023604681ff06b2049c04681ff1bd6004c0ac814d120a16742a0852120a21ca435d86dd06d61cfc2af83110f0a23ca0acc41f002607fc1ac808d02b2049c2f883590a8214844748f3908a215d437186eb0d861b7417041599bd6004c0ff808d029b241c1ac812782b20422009c0cb002637ac481839503fe02341d88127119611041e088d91e52138435f41278be20d642a08521024e23dc27e832b07161b0435e8e510e0210f410b8562824f17642aa814d0dae18fc46c40138762004c2ce81ff0132056c80886be80270e546f581ff06b2023404c815b0d7e39e46f980130432110446d8195024e17642aa8dfd1131004e35e87010d7e1ae46f581ff0a82023429087170abe23c425b801308e50e561b28559072e0edc1ca4397881600720cac8f9032a23321cac08d1b890b8610d810883ff0c7417088bb011a07fc4598e4d1f2907fe0ff82e1117616741ca8441115e1c4445841ff83fe0e5645f847b116107fe17088bb011a14847ad8109116e07fc43a42e1916211ec06588be811b0d941ca839705c222fc0468441003902361cb82e1117e042443a8f5b116e10d41b283950e0a023445d42e1886a0e5c17088bb0b3a3bfc1cb82e1218e22ea170c39705c222bc1b28415072910d61cb831d9bd622f2170c3970a7e3bf445842199bd6239a0d4cb6316a605ac5bf409b83ca07ca04bc07b012e170c2a98c65096e31ca04bc07b012e16942d180691ed623ba04bc605110209342e885a711b101ee44582e1119e37ac466831d119201ec04d88cb10ee154c63284b7012e217c81c82970e32392c3428f951e2a1cbc2038c7f1189025e2a98c65096e448c11f88cb10ee17142ce8f6b118a025c78a830322361c9a04dc31d11920b84467807b0aa637ac46685fb1116249c2dd852f18ca08fc05f91231ed6025c18182a72066026c08585d90fc624ea04bc87707520bec08482d701ba230203dc09705c2233c18e88c90aa637ac4668d3b004e06a4493807b1ef2032489141a991160b844678deb119a0c744648d3b05ae21dc1268b471181025e18e88c91bd6233417088cf111606a404b8219119506a617088cf063a23242a98deb119a17ec49381db017e406414f8707035207ca10cc8770212086480c840687d3115c6d3409785b2025c46288c1080e168c56f431d85c2007446742e1886a114c464888b119a0b84296823f138638fc45788c70a96171c30a87331c960fa418e885e87d323343ce8eb711890b86466840702120fa446285a308a6232444582e10a5e08fc4d988cb1c7e387c46343e98a4e114c464888b07d213544e143e982120fa4200885e863b1f5443b419185be0d7409e865f0b0215d42bd858309f105062dc81ad02820c7482d85150321114e6f588cd0a3e22bc73f88c0886b26cc2d488ca884f0f2c12b8598880b467c2358f21186218ea0e5c8590396222a07bc0f71266042448d8603126909d608489350427051c09a919b08ae33aa07bc0f71bd6250207bc40b126e084c49e851f01ee167449a86010e521c8436e8dd322fe250c498859d10121bf46518b36842724d410989370a6e250c13a80f6842710144a18935084e3adc1098aaf0e55084e2ed844f01ee17840c082130f75109e49c8427125e2b444984427880a250c21387270d6a03dc2ce91171cae0f9c25b85c10bc5109e07b8f951fd224bc2ff8e010d420ec2202c0f7126a09d6412810881ef24fc20f893f0b522504202894304ea24f421380f71db509d649f840505de24fc21385a9128210144a18da912363b243998e4b04ea3adc49c44278fb61016202841f126d1016227840508333dc487b44178d7e15dc8c14405819624f21fecfed0f950a26048828887f332cc0ab8c3286a726bc03440bf98ca0d4c891409b817e026a1e6cc131fde041c745883886c716cc53f889884eb09d422385d706c50eee2ce85b08207009c2b640018002040a0c8c001032107ce00081f2876b00041e643b3800229121d7c00114110eae00083ba875300043ff439f800210621cec00108e10e660008bac872300041d5438d800229721b9c0010c590dc6000880086c7000439243458002109a197c0010f2d0cb600086328653000424e431780021d9218ac0012185002e000800a8617000418b4309800238c217bc00109b90bd60008a46823b000408e42d980021e4214fc0010f1d0a76000878c853300041d4429380020eca146c0010f150a2e00086b6842b000410a428980021e220f4c0010cb506ae000878280db00043bd405380021de2028c0010eed00ae000802a80930004036404781ca264200dc4b70802258200cc39b0e45000678f805300a200040c681aa800307a4000845b003600640238049028a124a000c01900360514000427185da183a131c17718f1097622f84651b91091e2ef86cc848716fc8cb424185b20372112c21f0059081e2918f2e8003011c0248001195605c467541e99e3e06ae02381aa83a317146394103820616e20c8c5bb03ee064452241cb848e2bea0c8c0db16ed05ce79482df0d7e37cc71e415b8a82) (ReplayFast.packedGroup 6 0x28841a983ff85a200c21fcc2c10de2082c7d888eb03ea45a414084af09be00c45d4816118dd0f3e07683470e920bac08483cf110224143fd88f6879f0a5c441888521fa21f21a3c347212e0d6a160c20b1f6207d40cb82c1058e0bcc77c83cd9d1610ca1a1c34f068612c21dfc8eb05da0b0e8b08f5e81b3189c79a80d905850ede01390e0815702243f380aa8413115c10443b184c203b21cac38b1d4e3dfc18a8ae28717117c6e440af816e02bc5d04389832204221c0d03911090dae2ed907884e304f47f480ef9c1e1c847578d8281db042442e886103be21bc6f5886d01da3a0442d40ed90c221740ef886f1bd621b4579886901da39fc724852310ca41840348acf0e6a395c88b86b5096e03ba0efc27110d237ac436851f03be217430981090702012c430819110b2107c1b5438190ba042404c8869089e0e6c1e68ee7088a306a1acc3c30d1109c6430885d03be217c2a9835d10ae09c443385d91dbe41e416b810906b22162138c4a1036e04220efc5db1bd621b4084827110d241e442c885703be0374430427182122174138804b1bd621b41cd88611d76105c6c7427190ba176c29b844110d204244308deb04e221b442c851f03210dae437836b20d2219a1b5c85710de01a46f582ed10da167441d9133052a0a32077c0ef10ad0d660c8851b03e204f41e18e0d22f206f219fd035099a3652139c2a9047e0c0c1468273068a005c17786f1049e04941638ec50a0d0c2e3a8802c802f005c1a2823f1dc2300200bc4250aa608fc1818c012326005c062830a823308fc2a984b7232503460688118866317dc63842fd85e225a200bc2a9002d099e2d0826680af17ec02b42fb8bfa2f32170c55318c90ace2fe8426851b0bec0d882fc802f08fc00b426f850e330a01cc03917f509b62118425009108a64388857059a220a10ccdf1120906c60d88f7a840b01dc10241f3883a07ca10bc1470d55077e084880505ca21c20e6c135026629020d8c189032b10740d540df820a042c1e780df0ed10446803811082b30a3457d41119fde2d3202dc135026628fa018c1590362341c0ca844f03be326c5c88c59022200c4020848f02ca016c66a8c81005a073433381b11a0e077c64d816519aa08646cc8da106760cfc6c982291b2107360e381cd1a9e076469341b1836205666d082171b32077c64d8b9118b20444018815904da04b44268c031b3a373c8838f7f018e00b41ed8d91067e06ec0218d4e84db05640ef8e8b091d05660ef8c9b19aa056466a81df193605c47f78c0280b72e44803805a842f085c7708d06842f085c66a81df02ca326a10cc6ad03be123a10bcda10d5a077c778848e83ff119c76241df877e36820d8c4651b39065605680a71736401c601415b80a645420acc1651a0d00f61528fcd007905362018afa8293179435a86c080f319a47c24059809617ec2ed8079029237ac1e38059029a056c18786cd15f6094412987d70fde333c0ca8c2702c2057466c8b6907f2401c0ac4195999e03540ca8cb30dea057c8038b68832b0e040ca415b80b241ba0a6c5db078e051c366830f20dd0166176814702920f1c0258deb0bb617ec0138059061e2bec0a68fef02b6065622c826e82b70c3c2fd85db15f6094c12886ab02b33dfc7538315087e104439d83db1d8a0dcc043c361010d053618785bb06060e241368b7b0d2d01662ed8027028e0f1c6f585fb029a0b542dd8afb0812094c02c8f5b08220cc40828023014217547bf828b11d61eda0a6c1470fde334a0a4c4190b52012c0a4813501962ad20a4c14901962b4a0a4c0cb156a01e40258a91160e1b6c76882b714920bb42768edf210627e456681c1177101e603c895b024e176c0258953128e04d458386db1da241e449184ab126d01e6093851f00f2176c025895301ee04d417683b5128e26c4488407980f2049e6f5895e80f3012c099851f059e254c4a3835d1c220b6c491404b824e223c08481f10432012c471814d10f61304768872d00f2323c1e04079829a049c447810903e205240ac887b09821a74724815b0bb616ec15485ef03be12dc03c8ecf11c1056e09387ef118622cc093888f10f62014084824d020207c42794149824e223c10c804b11c6147c474853f02b221ec0a48a9305521cdc39986dd1c9605048ae415990c6086402588e3024e37ac16a88110e423814447887b1f1205363f781278432012c471812711d205346868863131221ea0a6c87b024e23a42e5804b11c614fc10c82d71cbe1ccc725814d209a218a0a6c12711d2012c471853f10f6172c16b8e5f0e66392c10c879522b9049e17681270ba621ec7cd8df921063ddc08485550f9222cc745856911c1049e43d83c10b8a086402588e30a3e049c1278f611a1a1e5408488e905ae237c2a186171cbd049e10c83c10b3a012c471887b10c60a5c084913311c2049c474855505da3d7c6fc825707fe0b9472c805f238e237a093c04b11c60f0410c80b58b3a3b92025c1090432049c470804b11d23b7c013917711be148c23680b5111e11dc4594127816a223c43d88b3177e234205ac04b20e623a2025c04b016a0f0409388631fca1cd435a90f110f5049e1e0814d111e08640848127044e2d22093c87b11c206dc093404b829a223c309804a829b0ac40a485e105c60ac430982190f72230c2e486190e66)) (q (ReplayFast.packedGroup 6 0x414439486dd0d86147c1cd8e87043616041b44267913a023445c426580ee006a131c0290042056212cc8bf11f60cac46740c9a35e03242b2424785de0a32119c13d14a21c8482885770af23a7c21742058786170c237858703dd07fe18781831a0907ee35a8687207244ac13341f9859e3fd20f9ce8b0221079e7458bd8806f181430385770af213c401b82b883bb148c47640d381a6318c1318bd0825f04bc2f688e4819b3fe4066415f813228c207ac8a1011a235a066c0cd007b27b401e89cb027a03d450380c514023fec4ed8925072628bc583403d93da00f450380f590fa04d43728fc3124900f601e89e3018a0dac500403d81ea27dc0628a01007a14ac502403d818a280401e8a0702be005c501415f8b3a0314500803d140e057c4eb871113d9057e0629019140105361d3872a818b03144fb89ed13b60d741cd843110f903d64f683c30da221f2062c0c51d3a2812062c0c5140e053417680f5139505364f680c5140e1bcc76f89e313fe276c37b84bd083e280a07ac031059e21f2062c0c510fa16d4502876d13d9031606280cd9bd62812062c87d12f61c243908eaf222a27b201ec52b140a27b420f8a03104a21f2001cb19000608fc2b7824f0b762f9c01e812907aa031403180cd1c420962066c03d07be372412785fd0b760fec22640c580920c241b6403d847e2f9c58c824f0006141c163856f0b7617f413d827d025e3be4024803d205a0fec1e6403d800608fc283867f0816093c2b7827d17ce09ec097804904fe2c64163844d081617f423583d1086e3a2c73a8247019a15441424011854e0a940244003849e000c56e8351049e000c13d812f04fe078c02480c900220a4c2dd85fd08520fec0a6843280070d4412785bb0bfa04a40ee81e707be00f402482930192031472783e301ea0fec0a683f720fe07cc163859b1746366c689815f000507ce28b81fb03f20e3201ec24f208600f20eec1dd062d079e8218b1883bb079c3d1419985d606c40c582f303320a940f94199967206648038109044607744dd4199841623ac868810903b20f64111416f98ba0994694415784460422047c08f127504ae17b856e822f05bc08b40d982560bcc06c820502ad064e0d8804c82af0b0406c82f30362048c0a3415388c23b12091d0830e39036606c900701b20b0414582f30362064c091867b0531048e0d882f302ae048c6fc815282af0364060815705820a2c0d88199055e134c844419381b203040ab832d05e607fc1408193067e2c8a0ffc12305e637e40d881ff02a700c40a98adb0d4107fe17980d90182055c19683a905820a2c1bc81ff1f92443426b84570a1a06bc0108af483ff0b0415741578246036411982c106f206c40ff80c106f20bcc6fc815682470b04306812282af00c461c8157142a2d7214cd10d0505055e61c8b8b02ae1f820ffc0c103fe0a6404a801f01f21aaa119c0d906f206c4119856f234a0a4c0f18da2846703641bc8345101d048e06c8379018210ec1898b150129036617d823305e606c406c80310416076435081230176088a17dc12301760b04157823305e606c40188df90d42082c47581d9221a054c410412385820abc11982f30362012417d8123006223ac6fc910d02a62d9a091cf350246417a17dc1b104150b06160806303c63dfc17d8313836217e4119843b0a720252160c03103ba3dfc0f1806305e643440d890bf215e401c21d81f505810bee15581dd05e606c45548df9200e00c4160c2230d4108ce2d48aa8842b23ac8c983a9224507a66928d2104ca35fa0e3cc45187e087c5d74075863210dc1f5404d803603040fa804d00ea0bcc6fc8d0d13f642ba03ac01b018207d40e38a59215e01d41638e551ffe124a0e3c12d003603040fa85fd038e44d4163900703b23ffc2c6859116261aac0768109006200b460582611b11071e00d90bf025a3a240f491a501823ffc7be81d91c8a071a0f4c1e50429071e41980ff022b32946ad82871b09013620f8f590035000e6ad8d75174619f40e38c150d5a000a00dc01b00863ec408a820a8037006c02191110099006e20f801a822b0c0c8888b088227018c38e404380362e2486e401b85820c0c7d881f5178245a41df82c103d2164416381130de20bec10581d901aa0d1c475884d005a195c00d85df06863a545d38cab1aba306c6da802f022a087c021891d0626249200dc25b0bba137c00d81151d2a38a4349868106a608cc6ae4353807e2d4c60e84bf0f490d1e74a80fe803732b45f5801a85f70b0408986f107be361a089c1f503d2164416382c107ae0bea001cca5174636cc6898dc10226000a17dc2c106060bec064835285f707d40f48591058e0b04181820b1f620a04426802d068e00c420183bf11d60bec7dc8dc908ca09e217dcfb103ea45a417d83f9079e2e640b08b8a86a707d48b48bc1077201ac1a94403841607941a9d1110e390d1e5ca8d45080619f45fd41e986a60d1c16081f51f62082c0f483d7a3160c0a0f4d03b058e07a40d7858d00ce18ba1a9c6cd068e0f5c6e4434784163ec447581f522d20b043788281095e137c1a98d8b068e100e0188b9502c231421a9c2c10de23ec417d81f522d20efc105828111d612bc1e7835307f30d6c07f87f7137a428c4da87fb12250d4e16086f104163ec447581f522d20a0425782fb07f2) (ReplayFast.packedGroup 6 0x7e61e089cf05ca28cc35e86710a860264723416382ba068c1cb8163078107de1ff806882c7058c03441f3859e00c20d1c15d0a860f8c1a9813303460f0470983f88347068c04c83f8834707c4260869d0cee0b7c11681b706d214943ac80b282c7060c2ac851f05a2459c00c8a3282bb0d4411781a302ba079c7b082ed07820c3c0348df9077e060c7cf82d10262058a0d1c92906a203dc1678c4b1cc900ee1178d01044208745ec8cf1200e2a02000ca550a6a243c2dc81ad1c02068c0fb8001065e00ea0f3c2ed01610716178802c82bb25d41a889631251045e2dd80548167232c059835b022e00c208cc16d0059045e1f582cf05a228e40348f61038902ce08b83c107d602cc16881f300d102ce55280b314720fac6ea895081670fac08c8181022e0f041d5823f0006324c0598aa5026a3b0420390650aa61132059c0b31f9e101208cc11707820fac08c838b02ba079c1d580b282bb3fbc5ff4119889a045c1e080b10232115c543838b02ba2a9208cc95107d61eec3358a3903f22a1a08bc11712a100661ad851f0031045e1f581170e42381415b8a390e5618dc6e98fc3156641cc1ad8ae7150d045e1f5811914720b7c08b857d00d104661f581191f3e01a208cc11907d507ce0f98181150e08ac559895111960fac0fc8a39226a04c45d28a0a84572a1c0f980a511960fac05882ed05ae0bcc7f78a3913d225441c582cf03e212ac2a78bbb17e61a74143822a83e7113c13a88cb07d60eac17f828115660bb451c838b03e60b3c5fe4281950e152c46580a507d627a470487331be612ac51c824f00fe125213ac3c111960fac11f835b02da0716559876d154905b601380b082333adc3ca8aaa822f0fac1678eb71fc62aac700840681631bcc0588c89022e041c7458fef02d902c605884611dbe1bcc1f280fe8163118476f86f3023219ac30784570502071405888b8838b02640e2827511e90a0608480b1826a07cc0588ce71e3a0a020e2c099038a232413ac1f3182d07160e280fe8233118413a894914620b7c08c42758de63b7c230835d08d609d44b3894f0b9a0f0c1958e0d0daa26541f7446b8de63b7c230854f013211ac16f813d18123a2c66e446b81ee0f9c0af8a310fbe28da233cd0d01b11186379801c822f1bcc08b866b028d0b2677c82c91d610fa62cb82570f3e00aa1f2caa312ae2a2c0e28abc87bf0cfc07f8313065a07146f64117822e3fc459143bb85fe2134111438b92a2026454342818502045a1c0c4ed1aa10b9e1768f5e83f70e044824169920a0db42d18c55101902d64e28887016a0f9c50b80c7145205a40fd82d113060b9c3998e4b0716100463b80f685cf031c7e08a2883f7031c5148a1707be05a20a6c5b703f502d60638a2901ee0b9c0a68a23016a289444380c7145205a472d87331c961c241dd898287bf2f5c50d43bb82d226141c540b581ee053451180c7145202d40b4414d818e28a407b82e70b96285c2a581691cbe1ccc725814d09960e2a0a6c0c7145203dc17385cb142e152c0b48e5f0e66392c1c585510a5216dc8b791bd03b22fbc8d1411987d236a2063c0c7080e046450e814d138a286c50b83bb07ce3d6c76f845701ee02640ae88868777071407b414d94460f7c1f28a24823305a41ef8a25018e101c50d8119029a288a08cc3df144a031c2038169143604641dd43df802e0f7a063c0c7081e2892063c3e5144614dc06343e5872e05a42ce8a1b143a3aec50b43df8196288a1c5ceb7143d07be1e18e990daa26541dd8ffd03de328a063ca1b07ba466c44340658716019409286c507be0e2c06083e5018e11845a08afe88c3107c1ef85d318a505c66758cab02e2306a1c5cfff07163de222ec0d90331040e2a98102862f04a418b445b81aa121a22cc2fb049a382a114cdeb0451020e6f5808288a337ac5a5443f9bd6161221ecdeb165910ee6f58816886b37ac304442f9bd61a82054cdeb0151109e6f58a0c884b37ac52644239bd630e216acdeb05a910866f58a66883b37ac64a44199bd61d7a20bcdeb146910266f58a88880737ac48143f99bd62a821f5cdeb15610f8e6f58a6287b337ac56943d79bd6236a1eacdeb11050f3e6f588f8879b37ac45543b99bd623fa1d4cdeb0ec10e9e6f58ac4871b37ac521436d9bd6241a1b5cdeb13bd0da66f58af086a737ac50843519bd625ca1a3cdeb15f10d166f58a94868737ac4a5433f9bd62ab2196cdeb15390c4e6f5896e861337ac57b42fb9bd6297a17ccdeb151d0bde6f58ac082d337ac513410d9bd623c207dc257005502f60b484e5042202f407d85bb01be018404f40fb89ca401c3518169017a3edc12d821101aa1a5c21c8d0919b6316c38186530c962c4205ec4e5017a3f2417c809e817b1394803821101aa1a5c07d82f7017a2c0c2728211058a027400f87eb09ee043217bcdeb02120bac07682f9058a2cb41148b3d16763bbc56c41699b1a334c0b48d048583401c71a88ea857337ac3658c38854f37ac205843e854b049422c8fb322d10a660e0910718c50a4e0838e8b042107a60f4858e832b10840ca415d85ae08fc27a813503e61b6c5e78663028e05ec5fe818102ba0c0c0018627175d0a1622b827d08be0a06018827f8e96309213ec27d08ae0446088849284fb115c06a86aa807b3adc01e414d8b3a170c0a690508437)))) (q (q (ReplayFast.packedGroup 6 0x50608f8b38827707ac096835500160a2c10a41398d2a1932098c8290d5a0f4a08cc2a901b1040e146845d05fd03160b780308137117c02640819c6e40ec177407b9cf2392c8da8e98801f003c03d40798a3e14740864069802604241b6823311b9003e040800f00f201a4480809b02ba0fb42808e0102d223ca04dc09b00f3003c034836d010224142ce83ed0a02004c11f8079117e042446e83c306ba221445f854f03e20db42fb824d018a15448bb906511e60dec23f40c5917e153c47d82590695026e034800f12020204482836d002603b421e90d30e4e026c10c8535029a221204dc00f00d20db400980ed21a61c9c35a81fb0103107c03cc00f00d20fb4223846280d301a400983d505760f5a034c5c9001e004c034807901da08a412585a50872465a03cc06900f20204139887f1c0203142d187be810301e4034887304e621fc29f8efd10f101a603c80130faa03b404d8273103e0204454806911ae1f0c476408180f2004c3ea80ed05520b742e4853f1cc21cdc39a87330dba392c0a080811d6e234a040c3c31dfa0204452409b80f2004c3ea80ed04e60b742e48e010136040c1f988ec8137004c2e482dd1cc21ccc7258eb70135041e29d830d051200aa04dc0130faa03b4700846911a5020623685a3066101e6009807908d2153203cc451001f04c4009800f07aa093416d810903e20f5c20e83210e29003e0848081020e012c0b6855320ca004c007887910e6149c0c88874801f012c0b6855320ca020c00982df0bf6052409e813b02721d343a788d90b3a04640078fc501da02fc17081db0e0e026c14f400f8202174412682df0bee1a6c34f868b078a1984525828f036a087c14d800f00f205f20a4c1f109821d6434d868b044a292a083c0810096004c16f81f101fe235c09e83590eb2087c08c409787ba124a040c107002617ec1f688b90106154c04b8875059a0404076823f0a5e0294186802d01020d5c5f541078132113c1f68147088a306c0838fef0601040e28f81dc8107040c00b823f0212103c2978e3f0105040e00b8013021210e4139805f8afa03b2009c05f0026107c025405f8026012c1b18103112a225c02f803082070d8c009804b1112040c44d888d1d0205e405a41038ab20d8c44b859d0026012c29b816300f6221c388888c802705fc44d83630206225c0d181490b4a168c076889105b222540098e010169068e1b1851f0a46225416c889082932224081889706c622347a181cc820722241b18103110e091407b410382061714438410391120d8c2ce888d1d762254296817f1136154c0f7807b0bb617ec0e58c8910e20edc0848103052e44ec1c984b70292363a0bfc3630346225c2df888902fe436c44341a391120d8c0fc88870a4e07dc0d1854b0c2a1cdc39986bb1c963b748798311054222420fcc17f03ef17240e6c40f00f5068e1b188950a3e42120bfc3631112152c30a87331c96223475b8af3112222548308897039a07dc07687331c961cd435a817f034507de3998e4b06c6380484741cd8c26223421c842c8347224472b84b71b5d05fe75b836282f3107c44b85bf111245ac39b87350d6a1bb421b8363083e225c2ce83ad224608fc318912d0ade224418884b7040d058e44a901900950336049804880bf017c44480cd072e226a066caf31119017e1cb815d00be03b42f08e01019a221447985c502d1033609f80cc82bb023405a855904ce10d41c480f482630fb400e405f80be0b3409883e702ba242c210415d91120574292804b131622320aec8890b4201ec28f8f431119017e09883cf06c6057416b816308420f54084805f03e21a6c20e84c082c7178421d415d8bc211441b180b1009604240a3831d083a0b7c04c8bcb07363b9c66b413184b604c412d85a11e8204240db822882630a5c1144069930a151420040439c6a401c105403b8002236401d80690002100c2d281090086086c45d4043807601a400088810806169408483c103ce3b94482403b8002220411780010086042468682d71ec2241472d87371c921e5401d88ef215623dc113844a80773d8448282311a1a0b5c89a81310f2a096c1588e5b0e6a1ccc39c868b1c9619842e5844f080623bc78a82d30c8a199401d8a0b117500ee0c380fd023605fc10f8290800305e40fb800102c6057401d817903460732021c043009a401c18191351df210ca0e6c51f0782060c0e6803105a201a43ca8ae90b463adc394872b0dda18dc22a879515d208bc2ae83a1090a2a140ce8e1c839b0b943b691810b4a168c23a417982c6057401d8001068e172c0bc9135026207341e0818314160fe20e6c00102f2068e11781a3050a44d40219007203e10ca0bcc001045e05e40d182850157006c80380ab16c210ca0d1c285009905e61e0830f009a3aaa0b1c15d00760b94000822f03ce3d8417683c1061e01340c18d08807700040ae822f06a6058c0f38f6105da0f04187806903060134168803a82c70d4c509876d13e500060ae800102c605e41a98367142505e609981f10a8613043898ed1068e1cb463a416387c629943b68a40800308bc0d181f302c605e43908eb7000105e60d183970782060c0ae81f3139e0b9432e81f9016607340bc41f98d7a058c0ae81a303e6273c1cb83c10bf6150c2ed826303f2087c0db83e721be28cc193839b071d) (q (ReplayFast.packedGroup 6 0x12dc0ce85b70082107c03880a7015a02dc2e980c1141e27745eb89f0818301042d2824904d21a1c3938f9c816f035c06d82b30bf6003c221805b163902b66f781a506460e64387815a814f395c25b80491c0220fc0388041059a0b4446b88b901461bdc46440a38c220f9c040c2ed016d01c64cf89a3136a1bdc4cc406d9bde069c19185330b6e0e140ad850304a60f2c57080e68093103c03885fd078e37bc72b81e5064614cc2db840d0822255402485dd0b3201b47c180931f6101c62078e571c02108c1ad84b70082074407f40418772382c196804105ca0c4a020c2f7008213d436d866307b2060c09a817b01320c4a020c40b1c1601c4184804105da3b7c1ef407187720c4c17482f709b60cfa020c33f05f603fc16d845905ee04f41908e3d0625009607f804105ca00947f7809a808302c44ad8041129100960588f65004a03fc0388d5300822a5c4a440719522256c84a8acc804b385c70c81c1037e082c012908300ce401c3d38105053101061cd8f650082468423c82c30bb603fc1ad87a707be2cd42ce80710132301c7f7829280e30d6c4b380f7129e0934102895680830e6c28782c1008218a40388d8d180e0264189891305a20422038c39b0082143c31480ff01620b9405189131f920424168819303fd0106160804101ee057c3d38c0680830b043d38d8d180e02641898039859e0422019d07321c2003a017c0070519009e37882ee80132fdc1308594800f38d40198009004e06c4003802f05de015480f81fd1fe500be59381670ee62c7a003c0090066078411e8007102a3042003c0df006607645f681c904062d4c0d88771047e2f8c08d80c3006200bc5da8261000e1a3c01f87f905460cf419c85e1183a0d3c606402f81aa002601981e10186037c01882f1036208f41018081008205ac71a80710ee206a441681d903ae2424516803901a203040048c1102521e4a004c02f06ea06e4324800880e30204020816b036200cc06f80c300620bc471a81d9145a00e40e480d1014e0302020c1b1010200cc10180df12120784061803116fe38d4017877117c601c404586490ca21eb461b80411a36029e1aa80c4808301043fa83171a2102060d880df12123214061803304062d8c056823d164a38d45e280710116191c3328187089e009c22440338186037c01882f1036208e411f811f05621be4040803f024e04b408d80a70066048c1d88c3a824703540b58c86806700c4019825f039e0b4c35286910cda1b1c151812303423fdc19b85e1098e063c23e84e9234e357a096c03117d2097c16986a50cda048c7fb818f234e2fb2093c03119de097c16986a50cda048c7fb818f234e33d2040c11f05e21be4158823d0186037c01880270362320404e90070102007c0378127025a097c076412d99de02b45c14127824e33bc65e81651a7a321a093c25f05a61a94353866d0c963fdc0458b868247097c0e7819e823f009c17740c38362030c08ac151029e401c06a893a81870654640802705e206c408a83830186080c11c8277023e2d840d88432823f0c3c1cf8446822b06c40138c8101aa03f6224843281bf0bc40d880df0f66035407e40df85e2037c5ca81b119fe401c5fd8167199a0bc40d880fd01be2d845ca40df85e2009c06f844f0892362207ecc9719fe440c0b28c811999037e17881b119fe02b407e80df030d03f61be80d51779037e3328647161a022c666807119022fea062c129035503062888c36816f103c2e980b122e9028e21382e50626049c1cd8342813702f4043cc8105fd019605d8f67003e027202ecd49038e09845fa8d3f043e3582014c26117161fda005c06504ba06c4005812d010e003c378809b1d8a06347538f7f014602ec060871d0212003c2fe85ad1f2200a40108255207601742f5859907c2070c19981bf12ba00b45f58f331815026e12e8278810f09742228065010e0f441ca408780ca04b412e8ec5031a02ec060827901363e4406290b7016e1abc2f080a31efe002c04391070376037c6c281d3022a37046338dbb06760d3206fc1b10136097413c812d031a02ec7bf80651d8a030406290b7010e441c00586f107b60f7406f82bd0245037e1b081b10b5a17f400580650de217ac860820e810f09743f683db07ba0d8404382c704aa0fa2062c25d025a063406080651cea2f2204dc147013502de0d88c47171a05846b4409b84ba04b40c680c100ca2f22008c28718f1002e00584650362062c17980b108ba0664008841300ca026c10b400b9dc202dc13c800b025a3ecc05b806505e60aa4155811904da02ec076815705d60764062400b816e00741798edf001604b47d9856f1fde0cd47f88f8101fe088c4b38b29129d02de09d82a90b7604b47d9800b05e6037c07e80b71dbe3e047f78222816f1f7405b40fd85ea3edc7c083ba816f04b47d9802d0ade2ce46d28dab135a015405b834103aa03fc64f80411f6600b407e8e89046e2e7a06fc02d0b7615bc06f811f167236946d589ad00aa02dc1a081d501fe1df43c08c9f01fa08d208fc5bb023e17f47db824f07f60fdc4268ad7123e0ba40a140df8b7604b42fd8edf20de176c30580df07ea3fbc27f826b092225846d58cad02ee307209dcf79081e46ba005c1eb06aa04b414585ed025e002c179813b20420abc1138edf0bba0f1c0a0826b0415) (ReplayFast.packedGroup 6 0x2a406182d501ee2c1c36b9125085d048614284488187001406180ef0112115c5d940c381860b54002811b01de0604090843d0dc202a2090c0cb03da0012061c0c3023f00140778cea8237046c15a89a682370b44165838c81df04cc09a843f05a2261a061c00508ae1aac846811080bf03bc82a4005802603b4125811b0106001402f85a5059a030c2bf82711209030e46c811f11b9017e08e80058236004c076824b001e02040258109000a106420e83a907ae0c741ea8173013206141e687cf021a030c1e740058236004c084800505ae017a08fc2e3048504761eb8013070e0db208dc11b0816003a08dc1470096004c0768031059a107418e8109073602646718ee717a501fe1278afa80870fec2234037800e401c7f7807f00863ec40cb80108067156401b40298ab200a2002c033000900662ac8018821f09cc002408381060012082d07d000903fe78580048007000c00240c98192001207dc2a5000903de2ac82b881eb048400240f384120012074c12b0009039e2ac80f481c70edc0024017802e001205fc0bf00090386170800481bf1e6400240dd9046001206dcb19000903461d78004819f08fc00240cd980a0012063c507000903162ac890c8187445c00240c18ab230b205bcc57000902d64498004815b0e4400240a7a2420012052c6830009028e7fd8004812341cc00240859ed60012040c537000901ee11d800480eb0a740024071a2ee001202dc559224d014e719800480a3154c002404f8a5e0012024c5590779011e839803781020bb40f380370212011c7db830f0dd1011e01b810901020bb40f3866b0c1e17f418785bb008d011612a80fa80830e6c03d8ea4806f020401b82ed05ce3b7c6fc819b051a18ac74582fd077500de002866b05da0ed40f3860f061e3b7c0768037079e0f5464e8402806f00dc43c88d50e0a236201bc04b209a262c39488b7117639247038874805f17dc0224025879201d2002c037000a009402787211d5e00bc0488900806f00dc1768a7d005e0094020803701020d6c7f487211d5e2c1c45c8025008200dc040835b1fd21cac31b81e7239a012201bc02f00a6021401b805100e2016a042c02f00a60094002804f14c21c847578e05130204da02dc0250c0e010201bc02f027a009401b804080a700940178041112a04f401bc0ef006d014602085230a4e014c0634049808200bc012804900b2181c4568aa6804b01442fd8041004a0b34167802f0562077c00785db15f603fc40180dd021101460208025059e016a012c02501462254176908301020d6c0f3804b05ce37e40848257014a051447a80850aaa296c02840a581fe0b9424c81b703820e02051c02500b70014480402580b601041688005005e028c4de81e701020bb418789a9004a26641ae8430814700bc00280411ec21e545728eb70e423abc048c4f5153d016e017842301fe016c038c7211d5e13d4518405b805e04d40208eb714a6016c20080f71dfe39c425b859d0dae0d6c72489851d9e028a002c07101fe00bc0208ec90e66398c72588a91d6e0014476407181fe172c174802f1f560102027c0411e2a3f8c027405b94a6001405a4053800a294a027ca83000a2b92017c9f100b6014c0178aa300e20d6c561844717ca3acc05289a2805f01c41ad80410b3a27c4017804f0e4e1ad43908e050bce268c7b08bda805f01040488a3f0cd60bb41ce802e80b7235c0538a3f13e2014c551895703e2016c0d98a8a814f01044f881e71586029c76480050e66470c55c40a7808229e429381e7158601c44f888fd06b501c67c38041014e01c44d18f9f11ad01c60298aa3014e013c2278071088e27c408080a5195501c6020808100e228fa053c44f0b5a014c55189f10e42374c7648ac30bf6174c27d84451d65014e02989f1014e235c05b80ad08160bb418790831eca2af40e08e9312ad02de0298081015b010405389a311ae0b444f88ac31d921a6402740a780a60f1c02086cd044e093c2de85db0bae2af44ab8ac306b63f4c32187951571014e51f805301230104038c2cf11ad014e02787211c0a235c51f8041095627c2028c041021222e412288a8809f010478a8fe31572001453c40498082148c53d8005159100be4d182d111ad00460178302800b16dc2998def064601c40d280ad086e00141e583c900a2014c1d9809106fe0c7c5e04005809201c405684371bde06947008e5703ca0c8c299800504da024c0088e671f061c740078147088a1fc2008cdef1cae079403885b7000a09b404985e9107e02b421b8049025e0694289805301c20394159800f1c32111402d80ff02aa004466040059cae0c8c0388355009202b421b8def034a11f44aa902711ca043c02784a30bb2129c053844300a60dbc6368dbd1b6a2edc0678004809f01c405684371cae16dc02488e517860d54027902d204e37bc4aa81a51c0202dc57580a70122142c2aa84a50b32110c04e837301c6175205bc4370a26014c1b780e50566003c18787f0814f380452d80a6815b37bc0d283290fc901c672b835500e1029e211803080e337bc72b81e500e204a4066811c80e3395c6f781e500e2139c0d280491c020c8c2db80a7016e014c05684a501f20dc45e18423001e2c3c1878b32814f395c6f781e509ce129c05680f3085101c60248e57107e40a40748e011bde))) (q (q (ReplayFast.packedGroup 6 0x22c446c82451142028c05f8f7d00ea037201ec13d14a209046738721054e0ddc01e4041808e00be0208019005e23ec46e80cf00e223cc23685231d6e1ca40018013021217d445f402f808200640678003000a03fc020800300261264482859d11ba17c44798b970a460424442802f1dda0934215901a8083011402088fa808b006402781048083042444281b711ba22fc250840f119d006602480410032114c0078033008a111c1ea88790a320082024c019001e00cc02088cf110a011622380210c563aca020c0190077003c01cc41f000500662078018803b17f42eb807e8033000c009801900d2153400c8069002611a400e40198032001401c808d002600741f681090a8608cc073887911620e6c04c8e010e0a234c38b86e70e020c1c35e838e803b0f5c01d8033063a0074009403b881e000c228401d827a0072014cc290006052a00dc14700350076014801d0073102c02c40298066051c1ae839b0862338c0848ee70fa100960128033000a04f420583450bb600cc2fd85bb15f6094418e814706d6060c16d89e519ba015c1798f7f18f633340dd826e804b102400c836b027a0f0c2e1824d02020b6c24186c907e1006601480250066051c0108441078200ec01c88d9151a060c1678018807304f4119803900bd00ee28f8a41002628cc0c18040805300cc0148147088a0082014c025006600a452081f3001d00a60198213001d00960148555074e0fe401d90d7004900ee1d383f906ba00cc1f1813d01660f0c70686d70d8600ec05882d706a207c40c881bd0ab6363a01dc3f9074e009601283c0805300a41d34037828e0082014c36907f20d4401983e301321f3c1a9402586ba0e6c21884028047011c04080b10bf6051c002800f004216ec22b862109f60442010c01b0362008c17980a90046008400d800d0009008e00d802119d60194029402182e23fbc00dcb4500361754004840b1f21006e00d840b0011006e8038021000a3e4410880070035008608b83008013008400285bb00122d1402a4021802a00248ca8dfe801b0bcc006400986023df41808023001203c40b84009801200141808f7f1d4e008417981b110660c5413d859100163de420780bb018201b404b402386023a9c7bf8315060206c405340218602034c146801f81764632004c009002b103c00140098012001c00a85d5200e006a00ac009000e0bcc0b8900701e201ca004c0bd01a60b14030810b0fd1000e0048003003e0c3c00a81f5000e08f41628036803f005400381b10136134200ac00300120054187801e802b002400a801f809a02aa00ac285001300ec003801f0012444401040098046007c01d8007000607d42fe8009016e14141058fb1222205140d7808901ae2c2403381d9000e0092004c023003e00ec0038015000607d4004806300ce025452c862503b2078c0f280df004b0c0c0038109000603b40268153006200a4061400980062d6c88881bb00461a345b0803b000e042400180ed004a01340048c5e804b000c01d8007002a008c346845700ed008e00f803b000e005400181f5058e40ec2c68257008a00840118025009202548d7809e8093095c2cb858d000607d429d83710126083480a835f0636403c2528a9b0692016c0c480c6804b018c033809501f20092011c1f5058e095c81d800300361c74105845700ce43440ec80f900dd008600190070226027200fc03b000e005400181f50046008400f8049058e0174803801b17821c747d8845700d6019c19280f913b10176024801f000e011c001805d013e1174758893a813f07d416380030bfa027c22b80a8813f16442c680771576116a03bc0ed00de07640f4405d8a0a433a024c01f0042001c084800301da099403e807708ae1c74105806721a2076407c805c8077005400181f51bf23d7c3e9807d006f011c081828d03620b2448c40158096000c0238109002a00dc8d782830092027c86c831d117e31f445d4037808e0424025828d0022001c01b8ea7018a00b486c803b063a31f445f40158212000c07681f5014a02d40ec9007002a022e0678031005a004407d8c0b04c21dfa00ac1f5016a401c0528047000646bc14181e306f2005407e4079a2b242345c2406f81da01740844043964a10cc05c801a8007093c888871b226a07d43148007008e096c15880030de2004405480d70d1a3a14426814500de00c401680af0242042416986a70c96022c5c3821f16a5000e89a8e7503ea18a4003825b05620bcc77c803100060514083806f04ca01f403b81310f9a06a461481390115000e0fa862905e6000c0e2803b226a3be414a804705ae093c3ca85bb0bfa035c0728de70b7a0674075804311e601e460c810c808700c413f8383200e10cc22b8042818f02944fd801081870c2c5fd4017800a033c0278ea71efe031c0648379002e09dc13d81ad0b2603d4061820081933df406780a791d6029a063c0cf024a03ec76280c680f7013c0678085002201ec06880cc8143042404c82f318363a2c0508b21060102a60268010811323ac10587fd212500160a3800480a736a40ba8c1a800b00c400280a90112036408f8053061e005e00b824680a7013c0678053018701441234089800a030c07780888187001405481210146014400b80e11dce004405f80c903d600545d980f30ba902a600280ef0236) (ReplayFast.packedGroup 4 0x51c0174007800e103c0054007807600cc017800f057a001c86e85fd09ee111c0138bb712da2cac2f5841a8077051c065802e804f45648038026805f3cb4010402780f22d845c2402387ba044200ec01d006e0164222401d8782109400e8a4f104a28ea00ec3c103e6109200cc36b059e271a00ac08f0011004e00180130042011c12e8448802709747538f7f2222003c1798007008e004c01383150e39004e8c5801d0015003e001800f00120464146400f9a1a37e400780091ebe095c146862707f9003e16b8df905ae003c04382d700263be414640138eb6003e007800905ae119a007c2d705190026004841907520064007800500260f5c00a80230096021418e8109030a043200ac009023a003e0018019001e024422484150899003e0048019019e02a402682ff01420c72004c03b005e184c00a84470012003c00c862b019e07d405480b506f2010a01dc03b002b00bc01e801508d2004a01ec02f007a012c20a88d90e1a00f40258415000500f643c803d002600bc76487331c961cd434582e9089e0064067804f000607d405b80a5021e041480381d9021203b404585a504920a5415582ad1dfe1f640db88a7012602b4074403d805e0064158813f01062362017c019005e008c028804b008200140418013001e038c0a38109007a)) (q (ReplayFast.packedGroup 3 0x2c0038457083e00a2006c00b0026051a005c00104fa001e0058007006e008473a910701ae00ac03e80130865002e06a8007806e004c010901f08662c9405c83828003002c00f8033000a006c00680070062051c0118365004a18840d8802d00023a9c179801d0bf63fbc0628445007e212c2b981d3074a0e6c1d18019002a42a414d82cf02b228ac1828319026a00d466f4025806600da00dc01f006600142dd800b003600cc0a3401b80ae006a00fc00b0026048401b401b851a007c591400b8016048401981470229005620b802505f1002e00380030035001e00580110016001c154908d0c4e0052005c0cb0026) (ReplayFast.packedGroup 2 0x240018005008e0002002c0130007051c003400180060004003800f057e001400880cf1d1602d477c82ad001611245c2400b800e000487380e901260f72002c0390002001406d800100f60012003c021050a04540008007226a005a003c01300090006000800708ae003460f8001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24452 : (runProg 6 (evenMask 217) (s24452,get4 s24452 0) p24452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6591 := (m.poolC false [30, 46] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h87 h91 h94 h96 h103 h106 h108 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24452 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4622 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1108 86),(R Z5495 u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 Z2224 108),(R Z6999 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z214 65),(R (R Z4810 u78 78) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1340 u94 94),Z5702,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2576,(R Z7198 u46 46),Z2576,Z2576⟩,Z3548⟩,⟨⟨(R u15 Z512 15),(R Z4900 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6034,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u117 Z2738 117),(R Z7444 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3826⟩,⟨⟨Z758,(R Z5326 u91 91),Z758,Z758⟩,⟨Z1974,(R Z6796 u94 94),Z1974,Z1974⟩,⟨(R u57 Z2926 57),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4239 u87 87)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,Z5527,Z1137,Z1137⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z7052 u64 64) u128 128),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3256⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4841 u78 78) u109 109),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1419 u32 32),(R Z5750 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2639,(R (R Z7277 u64 64) u128 128),Z2639,Z2639⟩,Z3596⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5214 u87 87) u91 91) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u106 Z1752 106),(R Z6310 u94 94),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2756 53),(R Z7518 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3873⟩,⟨⟨(R Z890 u22 22),Z5387,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z2044,(R (R Z6873 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4304⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4772 u78 78) u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1224 86),(R Z5563 u109 109),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2433,(R (R Z7106 u64 64) u128 128),Z2433,Z2433⟩,Z3355⟩,⟨⟨(R u68 Z371 68),(R (R Z4868 u78 78) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1495 u94 94),(R Z5833 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2675,(R Z7329 u47 47),Z2675,Z2675⟩,Z3683⟩,⟨⟨Z619,(R Z5233 u87 87),Z619,Z619⟩,⟨(R u4 Z1837 4),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),(R Z7585 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5416,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2083,(R Z6913 u46 46),Z2083,Z2083⟩,⟨(R u57 Z3001 57),(R (R Z7837 u46 46) u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4791 u78 78) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1300,Z5583,Z1300,Z1300⟩,⟨Z2489,Z7156,Z2489,Z2489⟩,Z3465⟩,⟨⟨(R u65 Z428 65),(R Z4884 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1568,Z5855,Z1568,Z1568⟩,⟨Z2714,(R (R Z7382 u64 64) u128 128),Z2714,Z2714⟩,Z3759⟩,⟨⟨Z669,(R Z5298 u87 87),Z669,Z669⟩,⟨(R u117 Z1907 117),(R (R Z6747 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),(R Z7639 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4043 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5463 u91 91) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6943 u47 47),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3052,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4642 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1121 86),(R Z5499 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2241,(R (R Z7008 u64 64) u128 128),Z2241,Z2241⟩,(R Z3183 u46 46)⟩,⟨⟨Z228,(R (R Z4815 u78 78) u103 103),Z228,Z228⟩,⟨Z1358,(R Z5723 u103 103),Z1358,Z1358⟩,⟨Z2600,Z7216,Z2600,Z2600⟩,Z3574⟩,⟨⟨(R Z543 u91 91),(R (R Z5193 u87 87) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1689 65),(R (R Z6100 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),(R Z7458 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3830⟩,⟨⟨(R u96 Z803 96),Z5333,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1990,Z6820,Z1990,Z1990⟩,⟨(R u121 Z2930 121),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4698,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1153,Z5531,Z1153,Z1153⟩,⟨(R u108 Z2293 108),(R Z7064 u46 46),(R u108 Z2293 108),(R u108 Z2293 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u4 Z340 4),(R Z4845 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1433 96),Z5799,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2649,(R Z7290 u47 47),Z2649,Z2649⟩,Z3603⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R Z5219 u87 87) u91 91),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1773,Z6358,Z1773,Z1773⟩,⟨(R u117 Z2780 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3877⟩,⟨⟨(R u86 Z901 86),Z5399,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z2067,(R (R Z6883 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u121 Z2973 121),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4777 u78 78) u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1239 57),Z5568,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R Z7117 u64 64) u128 128),(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,Z3375⟩,⟨⟨(R u68 Z378 68),(R Z4872 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1499,Z5839,Z1499,Z1499⟩,⟨Z2683,(R Z7343 u94 94),Z2683,Z2683⟩,Z3718⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z5264 u87 87) u103 103),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1854 68),Z6716,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),(R (R Z7593 u46 46) u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4002 u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z5424 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6919,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3011 57),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4374⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4795 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1313,(R Z5654 u103 103),Z1313,Z1313⟩,⟨(R u108 Z2498 108),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3472⟩,⟨⟨Z440,(R Z4888 u78 78),Z440,Z440⟩,⟨(R u15 Z1572 15),Z5861,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2718,(R Z7395 u47 47),Z2718,Z2718⟩,Z3776⟩,⟨⟨(R u15 Z708 15),(R Z5304 u87 87),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1937,Z6770,Z1937,Z1937⟩,⟨(R Z2907 u128 128),(R (R Z7649 u47 47) u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨(R u68 Z1015 68),(R Z5478 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2182 106),(R (R Z6958 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u108 Z3086 108),(R Z4526 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4664,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5506 u91 91),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z7021 u64 64) u128 128),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u86 Z264 86),(R Z4820 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1366,(R Z5734 u103 103),Z1366,Z1366⟩,⟨Z2608,(R (R Z7237 u64 64) u128 128),Z2608,Z2608⟩,Z3583⟩,⟨⟨(R u4 Z548 4),(R Z5201 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1712,(R Z6130 u94 94),Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3839⟩,⟨⟨(R u1 Z814 1),Z5339,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2003 u47 47),(R Z6829 u94 94),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2938 121),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4270 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4714,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1192,(R Z5538 u103 103),Z1192,Z1192⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7072 u94 94),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3325⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4851 u78 78) u103 103) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z5814,Z1447,Z1447⟩,⟨Z2662,(R Z7297 u94 94),Z2662,Z2662⟩,Z3635⟩,⟨⟨Z599,(R (R Z5224 u87 87) u103 103),Z599,Z599⟩,⟨(R Z1814 u103 103),(R Z6494 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2784 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3881⟩,⟨⟨Z917,Z5404,Z917,Z917⟩,⟨Z2072,(R Z6898 u47 47),Z2072,Z2072⟩,⟨(R u121 Z2977 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4781 u78 78) u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),Z5572,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R Z7127 u64 64) u128 128),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,Z3415⟩,⟨⟨(R u1 Z389 1),(R (R Z4876 u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1519,Z5847,Z1519,Z1519⟩,⟨Z2699,(R (R Z7358 u46 46) u94 94),Z2699,Z2699⟩,Z3733⟩,⟨⟨Z654,(R Z5282 u87 87),Z654,Z654⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z6728 u47 47),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u117 Z2833 117),(R Z7601 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u4 Z986 4),(R Z5429 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6929 u47 47),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u57 Z3015 57),Z4398⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4799 u78 78) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1328,Z5676,Z1328,Z1328⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7173,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3536⟩,⟨⟨(R Z466 u42 42),(R Z4892 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1637 96),Z5866,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2725 53),(R Z7413 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3786⟩,⟨⟨(R u15 Z716 15),(R Z5309 u87 87),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1963,(R (R Z6778 u64 64) u128 128),Z1963,Z1963⟩,⟨(R Z2911 u128 128),(R (R Z7672 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4206 u87 87)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5484 u91 91) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6981 u64 64) u128 128),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4540 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,Z5523,Z1131,Z1131⟩,⟨(R u108 Z2276 108),(R Z7034 u47 47),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u15 Z301 15),(R Z4824 u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1403,(R Z5745 u103 103),Z1403,Z1403⟩,⟨Z2613,(R Z7248 u94 94),Z2613,Z2613⟩,Z3591⟩,⟨⟨(R u4 Z560 4),(R Z5207 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u106 Z1743 106),(R (R Z6230 u64 64) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2752 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R Z5369 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2035,(R (R Z6844 u46 46) u94 94),Z2035,Z2035⟩,⟨(R u121 Z2945 121),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4730,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5556,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2386 106),(R Z7091 u46 46),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3339⟩,⟨⟨(R u68 Z361 68),(R (R Z4855 u78 78) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1472,(R Z5824 u109 109),Z1472,Z1472⟩,⟨Z2667,(R Z7304 u47 47),Z2667,Z2667⟩,Z3672⟩,⟨⟨(R u15 Z611 15),(R Z5229 u87 87),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u4 Z1822 4),(R (R Z6600 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7578 u94 94),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3885⟩,⟨⟨Z941,Z5412,Z941,Z941⟩,⟨(R Z2079 u103 103),Z6902,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2981 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4785 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1282 u91 91),Z5577,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2482,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2482,Z2482⟩,Z3428⟩,⟨⟨(R u65 Z421 65),(R (R Z4880 u78 78) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1564,Z5851,Z1564,Z1564⟩,⟨Z2707,(R Z7366 u46 46),Z2707,Z2707⟩,Z3739⟩,⟨⟨Z660,(R (R Z5290 u87 87) u109 109),Z660,Z660⟩,⟨(R u53 Z1874 53),(R Z6738 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2859,(R (R Z7622 u64 64) u128 128),Z2859,Z2859⟩,(R Z4034 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z5450 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2171 106),(R Z6936 u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z3036 121),Z4418⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1336 u94 94),(R Z5683 u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7185 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3542⟩,⟨⟨(R Z487 u78 78),(R Z4896 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5872,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u53 Z2732 53),(R Z7431 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3801⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z5319 u91 91) u109 109),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1970,Z6787,Z1970,Z1970⟩,⟨(R u57 Z2918 57),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4230 u87 87)⟩,⟨⟨(R u117 Z1067 117),(R Z5490 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 Z2220 108),Z6990,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u121 (R u117 Z3136 117) 121),Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4626 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1114 86),(R Z5496 u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u108 Z2225 108),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z218 65),(R (R Z4811 u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1346,Z5704,Z1346,Z1346⟩,⟨Z2581,(R Z7199 u47 47),Z2581,Z2581⟩,Z3550⟩,⟨⟨Z517,(R Z4901 u78 78),Z517,Z517⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6038,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u117 Z2739 117),(R (R Z7449 u46 46) u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3827⟩,⟨⟨(R u15 Z762 15),Z5328,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1975,(R (R Z6805 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u57 Z2927 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4242 u87 87)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z5528,Z1146,Z1146⟩,⟨(R u108 (R u106 Z2282 106) 108),Z7057,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3257⟩,⟨⟨Z334,(R Z4842 u78 78),Z334,Z334⟩,⟨(R Z1420 u32 32),(R Z5792 u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2644,(R (R Z7282 u64 64) u128 128),Z2644,Z2644⟩,Z3599⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R (R Z5215 u87 87) u91 91),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨(R u106 Z1755 106),(R Z6340 u47 47),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2758 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3874⟩,⟨⟨(R u86 Z895 86),(R Z5393 u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z2047,(R (R Z6878 u46 46) u47 47),Z2047,Z2047⟩,⟨(R u57 Z2951 57),(R (R Z7781 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4773 u78 78) u87 87) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1226 96),(R Z5564 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2448 u103 103) u109 109),Z7109,(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,Z3357⟩,⟨⟨(R u68 Z372 68),(R Z4869 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1496 u94 94),(R Z5834 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2677,(R (R Z7331 u64 64) u128 128),Z2677,Z2677⟩,Z3684⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5234 u87 87),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),Z7586,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z3988 u78 78)⟩,⟨⟨Z970,Z5417,Z970,Z970⟩,⟨(R u57 Z2095 57),(R Z6914 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4792 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1302,Z5584,Z1302,Z1302⟩,⟨(R u108 Z2491 108),(R Z7160 u47 47),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3467⟩,⟨⟨(R u65 Z430 65),(R Z4885 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u15 Z1569 15),Z5858,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2715,(R (R Z7387 u64 64) u128 128),Z2715,Z2715⟩,Z3761⟩,⟨⟨(R Z676 u46 46),(R Z5299 u87 87),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z6763 u64 64) u128 128),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R Z2883 u64 64),Z7641,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4044 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z5475 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6945 u64 64) u128 128),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R (R Z3073 u44 44) u64 64),Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4646 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5503 u91 91),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7013 u47 47),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z249 u22 22),(R Z4817 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1361,(R (R Z5728 u103 103) u109 109),Z1361,Z1361⟩,⟨Z2601,(R Z7217 u94 94),Z2601,Z2601⟩,Z3575⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5194 u87 87),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1698 65),Z6110,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2743 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3832⟩,⟨⟨(R u96 Z804 96),Z5335,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1998 u47 47),Z6823,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2932 121),(R (R Z7732 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4700,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R (R Z5534 u103 103) u109 109),Z1154,Z1154⟩,⟨Z2313,(R Z7065 u47 47),Z2313,Z2313⟩,(R Z3261 u128 128)⟩,⟨⟨(R u4 Z341 4),(R Z4847 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1438 96),Z5804,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2659,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2659,Z2659⟩,Z3613⟩,⟨⟨(R u68 Z589 68),(R (R Z5220 u87 87) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1782,(R Z6362 u94 94),Z1782,Z1782⟩,⟨(R u117 Z2781 117),Z7550,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3878⟩,⟨⟨(R u86 Z903 86),Z5400,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2068,Z6888,Z2068,Z2068⟩,⟨(R u121 Z2974 121),(R (R Z7796 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4328 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4778 u78 78) u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1242 57),Z5569,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7118 u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3376⟩,⟨⟨(R u68 Z379 68),(R Z4873 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1506,Z5840,Z1506,Z1506⟩,⟨Z2693,(R Z7350 u47 47),Z2693,Z2693⟩,Z3719⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5266 u87 87) u103 103),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1857 68),Z6718,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),(R (R Z7594 u47 47) u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4008 u78 78) u103 103)⟩,⟨⟨(R u4 Z980 4),(R Z5425 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6923,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3012 57),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4378 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4796 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1316,(R Z5672 u109 109),Z1316,Z1316⟩,⟨(R Z2504 u128 128),(R Z7170 u47 47),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3489⟩,⟨⟨Z461,(R Z4889 u78 78),Z461,Z461⟩,⟨(R u15 Z1573 15),Z5863,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2721 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3778⟩,⟨⟨(R u15 Z710 15),(R Z5305 u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1945 u46 46),(R Z6775 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2908,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2908,Z2908⟩,(R (R Z4196 u87 87) u91 91)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5481 u91 91) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2187 106),Z6962,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u108 Z3092 108),(R Z4530 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5507 u91 91),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u108 Z2273 108),(R (R Z7026 u64 64) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3211⟩,⟨⟨(R u86 Z270 86),(R Z4821 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1367,(R Z5735 u103 103),Z1367,Z1367⟩,⟨Z2609,(R Z7238 u94 94),Z2609,Z2609⟩,Z3585⟩,⟨⟨(R u4 Z551 4),(R Z5204 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1724,Z6170,Z1724,Z1724⟩,⟨(R u117 Z2749 117),(R (R Z7483 u46 46) u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3840⟩,⟨⟨(R u65 Z840 65),Z5354,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2030,(R Z6836 u47 47),Z2030,Z2030⟩,⟨(R u121 Z2941 121),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4718,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5539 u103 103),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2320 u46 46),Z7073,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3331⟩,⟨⟨(R u4 Z351 4),(R (R Z4852 u78 78) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1469,Z5815,Z1469,Z1469⟩,⟨Z2663,Z7298,Z2663,Z2663⟩,Z3639⟩,⟨⟨(R u15 Z602 15),(R Z5226 u87 87),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1815,(R (R Z6560 u47 47) u94 94),Z1815,Z1815⟩,⟨(R u117 Z2785 117),Z7567,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3882⟩,⟨⟨Z924,Z5405,Z924,Z924⟩,⟨Z2073,Z6899,Z2073,Z2073⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7812 u46 46) u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4782 u78 78) u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),Z5573,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z7128 u94 94),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,Z3417⟩,⟨⟨(R u1 Z392 1),(R (R Z4877 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1521 u22 22) u32 32),Z5848,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2700,(R (R Z7359 u47 47) u94 94),Z2700,Z2700⟩,Z3735⟩,⟨⟨Z655,(R (R Z5285 u87 87) u109 109),Z655,Z655⟩,⟨(R u68 Z1863 68),(R (R Z6730 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2834 117),(R Z7602 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z5430 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6931 u64 64) u128 128),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u121 Z3026 121),Z4406⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4801 u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1329,Z5677,Z1329,Z1329⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7179,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3538⟩,⟨⟨(R u106 Z470 106),(R Z4893 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1638 96),Z5869,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2728 53),Z7421,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3787⟩,⟨⟨(R u15 Z717 15),(R Z5310 u87 87),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1965,Z6781,Z1965,Z1965⟩,⟨(R u57 Z2914 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4210 u87 87) u103 103)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5485 u91 91) u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2215 u47 47),(R Z6982 u94 94),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4546 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1132,(R Z5524 u109 109),Z1132,Z1132⟩,⟨(R u108 Z2278 108),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4825 u78 78),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1404,(R Z5747 u103 103),Z1404,Z1404⟩,⟨Z2623,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2623,Z2623⟩,Z3593⟩,⟨⟨(R u4 Z563 4),(R (R Z5208 u87 87) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1744,Z6234,Z1744,Z1744⟩,⟨Z2753,(R (R Z7488 u64 64) u128 128),Z2753,Z2753⟩,Z3860⟩,⟨⟨(R u65 Z851 65),(R Z5370 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2038,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2038,Z2038⟩,⟨Z2946,(R (R (R Z7763 u46 46) u47 47) u94 94),Z2946,Z2946⟩,Z4296⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4768 u78 78) u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1221 86),(R Z5559 u109 109),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2388,(R (R Z7094 u64 64) u128 128),Z2388,Z2388⟩,Z3341⟩,⟨⟨(R u68 Z365 68),(R (R Z4856 u78 78) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1473,(R Z5825 u109 109),Z1473,Z1473⟩,⟨Z2668,(R (R Z7306 u64 64) u128 128),Z2668,Z2668⟩,Z3675⟩,⟨⟨(R u15 Z613 15),(R Z5230 u87 87),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u4 Z1825 4),(R (R Z6626 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7581,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3886⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5413,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z2080 u103 103),(R Z6907 u94 94),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7827 u46 46) u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R Z4355 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4787 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1288,Z5579,Z1288,Z1288⟩,⟨Z2484,(R Z7142 u47 47),Z2484,Z2484⟩,Z3456⟩,⟨⟨(R u65 Z422 65),(R (R Z4881 u78 78) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u15 Z1565 15),Z5852,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2709,(R Z7367 u47 47),Z2709,Z2709⟩,Z3741⟩,⟨⟨Z663,(R Z5294 u87 87),Z663,Z663⟩,⟨(R u53 Z1879 53),Z6739,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2875,(R (R Z7627 u46 46) u47 47),Z2875,Z2875⟩,(R Z4038 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5458 u91 91) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6937,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u121 Z3037 121),Z4478⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4806 u78 78) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1337 u94 94),Z5689,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3543⟩,⟨⟨Z493,(R Z4897 u78 78),Z493,Z493⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5958,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u53 Z2735 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3803⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5321 u91 91),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1971,(R Z6789 u46 46),Z1971,Z1971⟩,⟨(R u57 Z2920 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4234 u87 87)⟩,⟨⟨(R u117 Z1069 117),(R Z5491 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u108 Z2221 108),(R (R Z6991 u64 64) u128 128),(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u121 (R u117 Z3142 117) 121),Z4606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4634 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z1115 86),(R Z5497 u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2233,Z7001,Z2233,Z2233⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u65 Z219 65),(R (R Z4812 u78 78) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1347,Z5706,Z1347,Z1347⟩,⟨Z2582,(R (R Z7201 u64 64) u128 128),Z2582,Z2582⟩,Z3564⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4902 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1659,Z6042,Z1659,Z1659⟩,⟨(R u117 Z2740 117),(R (R Z7450 u47 47) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3828⟩,⟨⟨(R u15 Z765 15),(R Z5329 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1976,Z6809,Z1976,Z1976⟩,⟨(R u57 Z2928 57),(R (R Z7727 u46 46) u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1150,Z5529,Z1150,Z1150⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z7058 u94 94),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z335 4),(R Z4843 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1431 96),(R Z5793 u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2645,(R (R Z7287 u46 46) u47 47),Z2645,Z2645⟩,Z3601⟩,⟨⟨(R u68 Z583 68),(R (R Z5216 u87 87) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1761,(R (R Z6346 u64 64) u128 128),Z1761,Z1761⟩,⟨(R u53 Z2759 53),(R (R Z7527 u46 46) u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3875⟩,⟨⟨(R u86 Z897 86),(R Z5394 u109 109),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2050,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2050,Z2050⟩,⟨(R u57 Z2953 57),(R (R Z7786 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4310⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4775 u78 78) u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1228 96),(R Z5565 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z7114 u46 46),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3359⟩,⟨⟨(R u68 Z373 68),(R Z4870 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1497 u94 94),(R Z5835 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2678,Z7334,Z2678,Z2678⟩,Z3686⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5249 u87 87),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1851 68),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u4 Z973 4),(R Z5419 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2097 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3003 57),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4793 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1305,Z5585,Z1305,Z1305⟩,⟨(R u108 Z2493 108),(R (R Z7162 u64 64) u128 128),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3470⟩,⟨⟨(R u65 Z431 65),(R Z4886 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1570 15),Z5859,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2716,(R (R Z7392 u46 46) u47 47),Z2716,Z2716⟩,Z3762⟩,⟨⟨(R u15 Z706 15),(R Z5300 u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1924,Z6768,Z1924,Z1924⟩,⟨Z2904,(R (R Z7642 u64 64) u128 128),Z2904,Z2904⟩,(R Z4046 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z5476 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6953,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R Z3074 u64 64),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4658,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5504 u91 91),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z7015 u64 64) u128 128),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z250,(R (R Z4818 u78 78) u109 109),Z250,Z250⟩,⟨Z1363,(R (R Z5729 u103 103) u109 109),Z1363,Z1363⟩,⟨Z2602,(R Z7224 u47 47),Z2602,Z2602⟩,Z3577⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5197 u87 87) u103 103),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1700 65),Z6114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3835⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5336,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z2001 u47 47),(R Z6826 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2934 121),(R (R Z7738 u47 47) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4258⟩⟩,⟨⟨⟨Z35,Z4702,Z35,Z35⟩,⟨Z1155,(R Z5535 u103 103),Z1155,Z1155⟩,⟨(R (R Z2316 u46 46) u47 47),Z7066,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3263⟩,⟨⟨(R u4 Z345 4),(R Z4848 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1439 96),Z5812,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2660,(R (R Z7292 u64 64) u128 128),Z2660,Z2660⟩,Z3620⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R (R Z5221 u87 87) u91 91),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1789,(R (R Z6398 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u117 Z2782 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3879⟩,⟨⟨(R u86 Z908 86),Z5401,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2070,Z6892,Z2070,Z2070⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7800 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4779 u78 78) u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),(R Z7124 u46 46),(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,Z3378⟩,⟨⟨Z384,(R Z4874 u78 78),Z384,Z384⟩,⟨Z1507,Z5843,Z1507,Z1507⟩,⟨Z2694,(R (R Z7352 u64 64) u128 128),Z2694,Z2694⟩,Z3721⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5267 u87 87) u103 103),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6719,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u53 Z2821 53),(R Z7595 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4017 u78 78) u109 109)⟩,⟨⟨(R u4 Z982 4),(R Z5427 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2123 121),Z6926,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4797 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1317,Z5674,Z1317,Z1317⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3491⟩,⟨⟨(R Z462 u42 42),(R Z4890 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1583 96),Z5864,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2722 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3780⟩,⟨⟨(R u15 Z711 15),(R Z5307 u87 87),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1954,(R Z6776 u47 47),Z1954,Z1954⟩,⟨(R Z2909 u128 128),(R (R Z7659 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4198 u87 87)⟩,⟨⟨Z1018,(R (R Z5482 u91 91) u109 109),Z1018,Z1018⟩,⟨Z2189,(R (R Z6970 u64 64) u128 128),Z2189,Z2189⟩,(R u108 Z3098 108),(R Z4534 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5508 u91 91),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u108 Z2274 108),(R (R Z7031 u46 46) u47 47),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z276 u78 78),(R Z4822 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1394,(R Z5736 u103 103),Z1394,Z1394⟩,⟨Z2610,(R Z7245 u47 47),Z2610,Z2610⟩,Z3586⟩,⟨⟨(R u4 Z554 4),(R Z5205 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1734 u42 42),Z6174,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2750 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3854⟩,⟨⟨(R u65 Z843 65),Z5360,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2032,(R (R Z6838 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u121 Z2943 121),(R (R Z7755 u46 46) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4290⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4722,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1207 u32 32),(R Z5540 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2321 u47 47),(R Z7079 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3335⟩,⟨⟨(R u4 Z352 4),(R (R Z4853 u78 78) u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1470,(R Z5819 u109 109),Z1470,Z1470⟩,⟨Z2665,Z7301,Z2665,Z2665⟩,Z3641⟩,⟨⟨(R u15 Z603 15),(R (R Z5227 u87 87) u109 109),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R Z1816 u103 103),(R Z6591 u47 47),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7576,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3883⟩,⟨⟨Z928,Z5408,Z928,Z928⟩,⟨Z2076,(R (R Z6900 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u121 Z2979 121),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4783 u78 78) u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1279 121),Z5574,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7133 u46 46) u94 94),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3418⟩,⟨⟨(R u65 Z415 65),(R (R Z4878 u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1526 u22 22) u32 32),Z5849,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2703,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2703,Z2703⟩,Z3737⟩,⟨⟨Z657,(R (R Z5286 u87 87) u109 109),Z657,Z657⟩,⟨(R u108 (R u68 Z1864 68) 108),Z6732,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R u117 Z2843 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4028 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z5445 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6933,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u121 Z3027 121),Z4410⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1334,Z5678,Z1334,Z1334⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7182,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3539⟩,⟨⟨(R u106 Z476 106),(R Z4894 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1640 96),Z5870,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u53 Z2729 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩,⟨⟨(R u15 Z719 15),(R Z5311 u87 87),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1966,(R Z6783 u94 94),Z1966,Z1966⟩,⟨(R u57 Z2916 57),(R (R Z7682 u46 46) u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4218 u87 87)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5486 u91 91) u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u108 Z2216 108),(R Z6988 u46 46),(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4550 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,Z5525,Z1134,Z1134⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z7036 u64 64) u128 128),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4838 u78 78) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1415 u32 32),(R Z5748 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2634,(R Z7262 u47 47),Z2634,Z2634⟩,Z3594⟩,⟨⟨(R u68 Z574 68),(R (R Z5210 u87 87) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u106 Z1746 106),(R Z6284 u47 47),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2754 53),Z7495,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3861⟩,⟨⟨Z864,(R Z5371 u103 103),Z864,Z864⟩,⟨Z2039,(R Z6853 u47 47),Z2039,Z2039⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4298⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5561 u109 109),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u106 Z2391 106),Z7098,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3352⟩,⟨⟨(R u68 Z366 68),(R (R Z4857 u78 78) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1485,(R Z5828 u109 109),Z1485,Z1485⟩,⟨Z2671,(R (R Z7319 u64 64) u128 128),Z2671,Z2671⟩,Z3680⟩,⟨⟨(R u15 Z615 15),(R Z5231 u87 87),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1828 4),(R (R Z6669 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),Z7582,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3914 u91 91)⟩,⟨⟨(R Z967 u91 91),Z5414,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2081 u103 103),Z6908,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2999,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2999,Z2999⟩,(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4788 u78 78) u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1294,Z5581,Z1294,Z1294⟩,⟨(R u108 Z2485 108),(R (R Z7144 u64 64) u128 128),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3460⟩,⟨⟨(R u65 Z424 65),(R (R Z4882 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,Z5853,Z1566,Z1566⟩,⟨Z2710,(R (R Z7369 u64 64) u128 128),Z2710,Z2710⟩,Z3756⟩,⟨⟨Z664,(R Z5295 u87 87),Z664,Z664⟩,⟨(R u53 Z1885 53),(R Z6744 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2878,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2878,Z2878⟩,(R Z4040 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5460 u91 91) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6940,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u121 Z3039 121),(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4807 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1338,Z5690,Z1338,Z1338⟩,⟨Z2560,Z7193,Z2560,Z2560⟩,Z3546⟩,⟨⟨(R u15 Z499 15),(R Z4898 u78 78),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5970,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u53 Z2736 53),(R Z7441 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3806⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z5323 u91 91),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1972,(R Z6790 u47 47),Z1972,Z1972⟩,⟨(R u57 Z2921 57),(R Z7688 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4237 u87 87)⟩,⟨⟨(R u86 Z1103 86),(R Z5492 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u108 Z2222 108),(R (R Z6997 u46 46) u94 94),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u121 (R u117 Z3149 117) 121),Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4638 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1118 86),(R Z5498 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2234,(R Z7006 u47 47),Z2234,Z2234⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z225,(R Z4814 u78 78),Z225,Z225⟩,⟨Z1349,(R Z5722 u103 103),Z1349,Z1349⟩,⟨Z2585,(R (R Z7214 u64 64) u128 128),Z2585,Z2585⟩,Z3566⟩,⟨⟨(R Z541 u79 79),(R Z4903 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z6098 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2741 117),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3829⟩,⟨⟨(R Z784 u32 32),(R Z5332 u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1984,(R (R Z6817 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u57 Z2929 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1151,Z5530,Z1151,Z1151⟩,⟨(R u108 Z2285 108),Z7059,(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z339 4),(R Z4844 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1432 96),Z5798,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2647,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2647,Z2647⟩,Z3602⟩,⟨⟨(R u68 Z586 68),(R (R Z5218 u87 87) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1765,(R (R Z6348 u64 64) u128 128),Z1765,Z1765⟩,⟨(R u53 Z2761 53),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3876⟩,⟨⟨Z899,(R Z5395 u109 109),Z899,Z899⟩,⟨Z2055,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2055,Z2055⟩,⟨(R u57 Z2955 57),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,Z5567,Z1235,Z1235⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z7115 u47 47),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3373⟩,⟨⟨(R u68 Z377 68),(R Z4871 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1498 u94 94),Z5838,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2680,(R (R Z7342 u64 64) u128 128),Z2680,Z2680⟩,Z3691⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z5261 u87 87) u103 103),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z6710 u64 64) u128 128),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u53 Z2818 53),(R Z7588 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z3996 u78 78)⟩,⟨⟨(R u4 Z976 4),(R (R Z5420 u91 91) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6917,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3010 57),(R (R Z7842 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4794 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1310,Z5586,Z1310,Z1310⟩,⟨Z2495,(R (R Z7167 u46 46) u47 47),Z2495,Z2495⟩,Z3471⟩,⟨⟨Z436,(R Z4887 u78 78),Z436,Z436⟩,⟨Z1571,Z5860,Z1571,Z1571⟩,⟨Z2717,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2717,Z2717⟩,Z3763⟩,⟨⟨(R u15 Z707 15),(R Z5303 u87 87),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1931,(R Z6769 u94 94),Z1931,Z1931⟩,⟨(R Z2906 u128 128),(R (R Z7648 u46 46) u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4190 u87 87)⟩,⟨⟨(R u68 Z1013 68),(R Z5477 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2180 106),Z6957,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R Z3075 u44 44) u64 64),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4662,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1125 86),(R Z5505 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7020,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z254 u22 22),(R Z4819 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1364,(R (R Z5730 u103 103) u109 109),Z1364,Z1364⟩,⟨Z2607,(R (R Z7226 u64 64) u128 128),Z2607,Z2607⟩,Z3582⟩,⟨⟨Z546,(R (R Z5200 u87 87) u109 109),Z546,Z546⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨(R u117 Z2745 117),(R Z7476 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3837⟩,⟨⟨Z811,Z5337,Z811,Z811⟩,⟨(R Z2002 u47 47),(R (R Z6828 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2937 121),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4266⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4704,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1182,(R Z5537 u103 103),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7067 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3323⟩,⟨⟨(R u4 Z346 4),(R (R Z4850 u78 78) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1444 u91 91),Z5813,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2661,Z7294,Z2661,Z2661⟩,Z3633⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R Z5223 u87 87),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨(R Z1813 u103 103),(R (R Z6492 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3880⟩,⟨⟨Z914,Z5403,Z914,Z914⟩,⟨Z2071,(R Z6897 u46 46),Z2071,Z2071⟩,⟨(R u121 Z2976 121),(R Z7805 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4780 u78 78) u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),Z5571,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2454,(R Z7125 u47 47),Z2454,Z2454⟩,Z3413⟩,⟨⟨Z387,(R Z4875 u78 78),Z387,Z387⟩,⟨Z1510,Z5844,Z1510,Z1510⟩,⟨Z2697,(R Z7353 u94 94),Z2697,Z2697⟩,Z3722⟩,⟨⟨Z653,(R Z5281 u87 87),Z653,Z653⟩,⟨(R u68 Z1860 68),Z6722,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2822 53),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4019 u78 78) u109 109)⟩,⟨⟨(R u4 Z984 4),(R Z5428 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2125 121),(R Z6928 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3014 57),Z4394⟩⟩,⟨⟨⟨Z175,(R Z4798 u78 78),Z175,Z175⟩,⟨Z1322,Z5675,Z1322,Z1322⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩,⟨⟨(R Z464 u42 42),(R Z4891 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5865,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u53 Z2724 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3784⟩,⟨⟨(R u15 Z713 15),(R Z5308 u87 87),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1959,Z6777,Z1959,Z1959⟩,⟨(R Z2910 u128 128),(R (R Z7666 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4200 u87 87)⟩,⟨⟨Z1023,(R (R Z5483 u91 91) u109 109),Z1023,Z1023⟩,⟨(R (R Z2210 u44 44) u47 47),Z6975,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R Z3100 u128 128),(R Z4538 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4678,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,(R Z5521 u103 103),Z1130,Z1130⟩,⟨(R u108 Z2275 108),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z281,(R Z4823 u78 78),Z281,Z281⟩,⟨Z1398,(R Z5743 u103 103),Z1398,Z1398⟩,⟨Z2611,(R (R Z7247 u64 64) u128 128),Z2611,Z2611⟩,Z3589⟩,⟨⟨(R u4 Z557 4),(R Z5206 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1736 u42 42),(R (R Z6229 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2751 117),(R Z7486 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3858⟩,⟨⟨(R u65 Z845 65),(R (R Z5365 u103 103) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2033,(R Z6839 u94 94),Z2033,Z2033⟩,⟨(R u121 Z2944 121),(R (R Z7756 u47 47) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4291⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4726,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5555,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2385 106),(R (R Z7081 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3337⟩,⟨⟨(R u4 Z353 4),(R (R Z4854 u78 78) u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1471,(R Z5820 u109 109),Z1471,Z1471⟩,⟨Z2666,(R Z7303 u46 46),Z2666,Z2666⟩,Z3644⟩,⟨⟨Z609,(R Z5228 u87 87),Z609,Z609⟩,⟨Z1818,(R Z6592 u47 47),Z1818,Z1818⟩,⟨(R u117 Z2787 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3884⟩,⟨⟨Z935,Z5409,Z935,Z935⟩,⟨(R Z2077 u103 103),Z6901,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7817 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4353 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4784 u78 78) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1280 121),Z5575,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2481 108),(R Z7135 u94 94),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3420⟩,⟨⟨(R u65 Z418 65),(R (R Z4879 u78 78) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z5850,Z1553,Z1553⟩,⟨Z2706,Z7364,Z2706,Z2706⟩,Z3738⟩,⟨⟨Z658,(R (R Z5288 u87 87) u109 109),Z658,Z658⟩,⟨Z1871,Z6737,Z1871,Z1871⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z7617 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u4 Z990 4),(R Z5448 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2169 106),Z6934,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z3028 121),Z4414⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4804 u78 78) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1335 u94 94),Z5679,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7184 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3540⟩,⟨⟨(R u106 Z482 106),(R Z4895 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1649 96),Z5871,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2731 53),Z7428,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3791⟩,⟨⟨(R u15 Z722 15),(R Z5313 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1968,Z6784,Z1968,Z1968⟩,⟨(R u57 Z2917 57),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4226 u87 87)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z5488 u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u108 Z2217 108),(R Z6989 u47 47),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4590 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,Z5526,Z1135,Z1135⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z7050 u47 47),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3255⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4840 u78 78),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1418,(R Z5749 u103 103),Z1418,Z1418⟩,⟨Z2635,(R (R Z7264 u64 64) u128 128),Z2635,Z2635⟩,Z3595⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1750,(R (R Z6292 u64 64) u128 128),Z1750,Z1750⟩,⟨(R u53 Z2755 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3868⟩,⟨⟨(R Z885 u22 22),Z5386,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2040,(R (R Z6855 u64 64) u128 128),Z2040,Z2040⟩,⟨(R u57 Z2948 57),(R (R Z7766 u47 47) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4302⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4770 u78 78) u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5562 u109 109),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z7103 u46 46),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3353⟩,⟨⟨(R u68 Z367 68),(R (R Z4858 u78 78) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1487,(R Z5832 u109 109),Z1487,Z1487⟩,⟨Z2672,Z7323,Z2672,Z2672⟩,Z3682⟩,⟨⟨Z618,(R Z5232 u87 87),Z618,Z618⟩,⟨(R u4 Z1831 4),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2808 53),(R Z7584 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3967⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z5415,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2082,Z6911,Z2082,Z2082⟩,⟨(R u57 Z3000 57),(R (R Z7832 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4790 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1299,Z5582,Z1299,Z1299⟩,⟨(R u108 Z2487 108),(R (R Z7151 u64 64) u128 128),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3462⟩,⟨⟨(R u65 Z427 65),(R Z4883 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u15 Z1567 15),Z5854,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2713,(R (R Z7376 u64 64) u128 128),Z2713,Z2713⟩,Z3758⟩,⟨⟨Z666,(R Z5296 u87 87),Z666,Z666⟩,⟨(R u117 Z1903 117),Z6746,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2880 u64 64),(R (R Z7632 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4041 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5462 u91 91) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6942 u46 46),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R Z3050 u91 91),Z4490⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4809 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1339 u94 94),Z5698,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2574,Z7196,Z2574,Z2574⟩,Z3547⟩,⟨⟨(R u15 Z500 15),(R Z4899 u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5990 u94 94),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u117 Z2737 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3823⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5324 u91 91),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1973,(R (R Z6792 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u57 Z2922 57),(R (R Z7693 u46 46) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4238 u87 87)⟩,⟨⟨(R u86 Z1105 86),(R Z5494 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u108 Z2223 108),(R (R Z6998 u47 47) u94 94),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3158,Z4618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24452 ok24452)
