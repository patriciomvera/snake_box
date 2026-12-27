import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38828 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 999881586956828694) (lf 90117)) (node (lf 11342766245) (lf 16107217008) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 1008908577555300406) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 1022401787874983958) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1646745) (lf 3457383) (lf 828759092217905184) (lf 1646745)) (node (lf 12550824099) (lf 1144052852877934716) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 131953878499386) (lf 1761367) (lf 1761367)) (node (lf 7449927727) (lf 1022439173015715888) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 138547391594540) (lf 8191210143922015158310) (lf 10182836929063844724740)) (node (lf 105015911211163) (lf 1144034160575987756) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961290) (lf 131955757547606) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549861) (lf 6493920523659648335884) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228128783) (lf 125353251864630) (lf 8560262135479863541828) (lf 4228128783)) (node (lf 127008023044291) (lf 1080990361923141678) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944728738600517712) (lf 9371972933313251541088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529086) (lf 90169483231246) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3277117) (lf 855766396733718550) (lf 1335431)) (node (lf 12550758563) (lf 1035945571099918422) (lf 12550758563) (lf 12550758563)) (node (lf 14966939847) (lf 14630469686) (lf 14966939847) (lf 14966939847)) (node (lf 893003) (lf 124804905009178) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3473779) (lf 972891874627551264) (lf 13624369291)) (node (lf 101716973625493) (lf 981883680853491756) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 9371954898024021098554) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074417) (lf 124809334456380) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117657945956486) (lf 119855693643822) (lf 108863462883376) (lf 117657945956486)) (node (lf 4228341815) (lf 981883680853491758) (lf 4228341815) (lf 4228341815)) (node (lf 53332555817037) (lf 139653010145376) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712130791) (lf 7010510422517748121612) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297089471455625232) (lf 12483354682) (lf 120960238452816) (lf 1297089471455625232)) (node (lf 14564270279) (lf 7896044232040197341236) (lf 14564270279) (lf 14564270279)) (node (lf 1892579) (lf 9372081023002843512934) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 8191327224318187470862) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3260753) (lf 8191345243114743496726) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 1035951068658057312) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396644407632368042000) (lf 1026940568519524406) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056431) (lf 124808529051680) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 3539325) (lf 8191147092427720228900) (lf 1140973581)) (node (lf 34638307581975) (lf 981886979388424236) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 126457528238156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974931) (lf 1044959921408114758) (lf 974931) (lf 974931))) (node (node (lf 12416393365) (lf 837768495663366196) (lf 122058139484216) (lf 12416393365)) (node (lf 12752191664) (lf 981886979388424238) (lf 12752191664) (lf 12752191664)) (node (lf 53332690034775) (lf 8265123247394833252438) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905641107641) (lf 120955675049996) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88253503491431971867082756) (lf 13690830853) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 131953475846196) (lf 14698520779) (lf 14698520779)) (node (lf 8707908163813707907236) (lf 1022431474018287628) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277077) (lf 7231871355800711905300) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598041) (lf 3473755) (lf 7674674281662374150170) (lf 598041)) (node (lf 11216124826914795094032) (lf 1144039658738401380) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556881) (lf 1135043453861691446) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315693613) (lf 1044959919126413348) (lf 7315693613) (lf 7315693613))) (node (node (lf 936845489248256140) (lf 9060139052) (lf 118758262374436) (lf 936845489248256140)) (node (lf 12416622745) (lf 15301640236) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 8855446073854818779212) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056403) (lf 1044959922884509788) (lf 2056403) (lf 2056403))) (node (node (lf 10403094669) (lf 1135006071070359604) (lf 14764703804) (lf 10403094669)) (node (lf 125907840344261) (lf 15033172014) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070935) (lf 8412724223781565628506) (lf 14967070935) (lf 14967070935)) (node (lf 2056379) (lf 7010456380421731205134) (lf 2056379) (lf 2056379))) (node (node (lf 92370185240710) (lf 14362001415) (lf 92370185240710) (lf 92370185240710)) (node (lf 51132458639373) (lf 9298167918430513791028) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908841) (lf 1044959917650018318) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 122055723565076) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548871) (lf 3211577) (lf 738672806287671318) (lf 548871)) (node (lf 11879653541) (lf 16643981319) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 1144016568389681206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899593) (lf 1022413882503069718) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739467) (lf 3441003) (lf 12348489760) (lf 1006739467)) (node (lf 31339638579237) (lf 112155286683692) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 8265105217603160948794) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974511) (lf 124806918275128) (lf 1974511) (lf 1974511))) (node (node (lf 10268876947) (lf 98964972404782) (lf 118758396592166) (lf 10268876947)) (node (lf 1126002723126591642) (lf 1144039658134208556) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825607806998102042) (lf 123159932829786) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023543) (lf 6789077436038792790028) (lf 2023543) (lf 2023543))) (node (node (lf 4228079639) (lf 131950321729590) (lf 114362497499206) (lf 4228079639)) (node (lf 4899528773) (lf 1144046255204073518) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212121) (lf 9298194966416557129828) (lf 123710025212121) (lf 123710025212121)) (node (lf 140204310257855) (lf 101164599672846) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597579) (lf 3195205) (lf 7969849206241004863510) (lf 1597579)) (node (lf 26941055131661) (lf 1135024762902249558) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978771065159878) (lf 16643981366) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909387) (lf 1022438072027676698) (lf 909387) (lf 909387))) (node (node (lf 9887797105876965343236) (lf 3408249) (lf 990910671452045344) (lf 9887797105876965343236)) (node (lf 828761849185206420) (lf 1144013269854748716) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415255) (lf 9371972912422530613306) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057660081) (lf 2056252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797335) (lf 125353251864622) (lf 120958090969136) (lf 2214797335)) (node (lf 8523341883) (lf 112155286749230) (lf 8523341883) (lf 8523341883)) (node (lf 123709890977997) (lf 138553766936676) (lf 123709890977997) (lf 123709890977997)) (node (lf 16577781975) (lf 8191147079233580695564) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422855203) (lf 1008908577555300357) (lf 120960775323736) (lf 3422855203)) (node (lf 15638012101) (lf 8855274923874838855732) (lf 15638012101) (lf 15638012101)) (node (lf 57731139018789) (lf 1022395190134030348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 8560289127390813863950) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3424599) (lf 127553416003606) (lf 188423)) (node (lf 34637904994319) (lf 1144037459715145824) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432137) (lf 1135026961187029046) (lf 14027432137) (lf 14027432137)) (node (lf 1859755) (lf 127558583386144) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 3441023) (lf 8560118002699601379364) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 1144016568389681196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769431) (lf 139651667968076) (lf 66526963769431) (lf 66526963769431)) (node (lf 679987) (lf 1022438075651555408) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 12080701492) (lf 999903577189630012) (lf 1269787)) (node (lf 5570601027) (lf 1116994970222805038) (lf 5570601027) (lf 5570601027)) (node (lf 6510338135) (lf 9298140915524447191126) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521802424) (lf 81373390077966) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810740302977712260) (lf 981896877879017548) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663115) (lf 8043744285419708792884) (lf 1663115) (lf 1663115)) (node (lf 57731273252903) (lf 1044959917515800588) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490079) (lf 101165002326036) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187975) (lf 3375457) (lf 7969849208440028119066) (lf 1187975)) (node (lf 131953274978448) (lf 1135033558861054054) (lf 131953274978448) (lf 131953274978448)) (node (lf 8855446076609772716176) (lf 7896125300132025040954) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177957) (lf 1022418281623388198) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570256915) (lf 112159112134700) (lf 8560081975002093977638) (lf 5570256915)) (node (lf 16711622825) (lf 16912449580) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 9150611993433217990732) (lf 136904298930329) (lf 136904298930329)) (node (lf 1728691) (lf 14898978910) (lf 1728691) (lf 1728691))) (node (node (lf 10335977612) (lf 102263641554998) (lf 8117504245614475083838) (lf 10335977612)) (node (lf 1026932878448541828) (lf 16643981358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1144037465621479638) (lf 8855464095949909688410) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020088513050675347548) (lf 84671925010446) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 126455045701766) (lf 14630469639) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114897932) (lf 9298185932829023305780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454243881) (lf 124804502126612) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408175) (lf 693636810013884438) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 7969741119849947774998) (lf 548883)) (node (lf 15637815465) (lf 16912449543) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 1008918473160097846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063176) (lf 1022435872735952918) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3375473) (lf 491552) (lf 9597722763)) (node (lf 33538661720085) (lf 131948911902764) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 9371909862027747311674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 1022435875017654328) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 9060139054) (lf 8560118009296671146032) (lf 1237015)) (node (lf 68723570860077) (lf 1144046255204073516) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245066907) (lf 136354072559706) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147447) (lf 792710503452639244) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375858203) (lf 138547391594550) (lf 120959567364166) (lf 6375858203)) (node (lf 5436416069) (lf 837768490630168628) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976714764496) (lf 9298276031209849946212) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443547838) (lf 8117423154432903200782) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 107762206408726) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1035947770123173978) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065127054) (lf 1008923970718318646) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 614443) (lf 124805575901216) (lf 614443) (lf 614443))) (node (node (lf 13758505101) (lf 3187075) (lf 14764703776) (lf 13758505101)) (node (lf 1098977826827436180) (lf 119852807667756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068487) (lf 9372026955618059157562) (lf 135804653068487) (lf 135804653068487)) (node (lf 8892402629997261095088) (lf 1022431477776384068) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 131950455947310) (lf 990893079265771576) (lf 3825410069)) (node (lf 8523341871) (lf 123151745204270) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 138553901154406) (lf 14832853197) (lf 14832853197)) (node (lf 13872496543863466164312) (lf 9395732492) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476983971) (lf 1035930177802911802) (lf 127558113624156) (lf 11476983971)) (node (lf 8560262142083443769540) (lf 112162266251316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 134706081112293) (lf 124803965255692) (lf 134706081112293) (lf 134706081112293)) (node (lf 3244301) (lf 7969669061156398088212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3211609) (lf 972862187813208090) (lf 1237127)) (node (lf 91277957943850287122137102) (lf 1080989262411497479) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206729) (lf 1144037459110920246) (lf 15101206729) (lf 15101206729)) (node (lf 9224444023323630321834) (lf 1022408385884373028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436088337) (lf 9060139013) (lf 990882084149493796) (lf 5436088337)) (node (lf 66524279136281) (lf 1026932871938015276) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769417) (lf 8265123241897275113548) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007267) (lf 16846028880) (lf 2007267) (lf 2007267))) (node (node (lf 12550627475) (lf 1008905281503756340) (lf 13153894460) (lf 12550627475)) (node (lf 14161600707) (lf 981896874993221678) (lf 14161600707) (lf 14161600707)) (node (lf 8523604059) (lf 9150593984532266614870) (lf 8523604059) (lf 8523604059)) (node (lf 2056315) (lf 7010438366023221690382) (lf 2056315) (lf 2056315))) (node (node (lf 1026919682362613892) (lf 1026932871938015239) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388921925) (lf 9371909858729212428340) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608413863) (lf 1022401787338113038) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 7305793440084505690132) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187973) (lf 3375461) (lf 114359544709146) (lf 1187973)) (node (lf 3959873587) (lf 1135039056419192944) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 8855355991966666555450) (lf 6107586627) (lf 6107586627)) (node (lf 15906676941) (lf 1022438072832983078) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 360455) (lf 101166210285606) (lf 14161191059)) (node (lf 34638710399003) (lf 1035945568885194796) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117012018962432152) (lf 9371981929517390020684) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131109) (lf 15571116136) (lf 8121131109) (lf 8121131109))) (node (node (lf 14765162636) (lf 1089590) (lf 120959030493246) (lf 14765162636)) (node (lf 12027664485213765386246) (lf 1008923970718318638) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332690051105) (lf 9371981937213971415130) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852565098911132447113276) (lf 855761998686978062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825541159) (lf 15033171975) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849485) (lf 9298194940028278063156) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500738601) (lf 124804502355988) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211569) (lf 8191048005539336503318) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 7674674279463350894614) (lf 1335429)) (node (lf 3959791659) (lf 17046683655) (lf 3959791659) (lf 3959791659)) (node (lf 16040730823) (lf 1117004865827602486) (lf 16040730823) (lf 16040730823)) (node (lf 9150666052579047833768) (lf 16845553686) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403045515) (lf 3482023) (lf 999903577189629984) (lf 10403045515)) (node (lf 93091568025196665124454420) (lf 98959670804524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 9150566947541339553850) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510992432) (lf 124807723647036) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517546404981246148614) (lf 1089582) (lf 11811651632) (lf 84023517546404981246148614)) (node (lf 1423205656064114732) (lf 98959670804526) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9224371956933029609626) (lf 126458870415456) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798679) (lf 7674584201973245181964) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858191) (lf 139647037456438) (lf 8191327260602071187536) (lf 6375858191)) (node (lf 7047094345) (lf 1135006070465806388) (lf 7047094345) (lf 7047094345)) (node (lf 123709823844560) (lf 9298240003512342544486) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195139) (lf 8117459183229922230286) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3457357) (lf 8117504223624242528278) (lf 303109)) (node (lf 90671650296583557193433100) (lf 1117012563415990362) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192781) (lf 1117010363385823286) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 124806918242336) (lf 2056429) (lf 2056429))) (node (node (lf 3154239499) (lf 3416479) (lf 747687702123823140) (lf 3154239499)) (node (lf 34638441930791) (lf 139646432886828) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 117661435084876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974965) (lf 16845930564) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 138547525812270) (lf 108863999754296) (lf 5973155865)) (node (lf 12752191664) (lf 139646432886830) (lf 12752191664) (lf 12752191664)) (node (lf 16980386013) (lf 139654083887216) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 108861046964236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 1116994971095728186) (lf 1351717) (lf 1351717)) (node (lf 6107521091) (lf 119858847760436) (lf 6107521091) (lf 6107521091)) (node (lf 134705812644005) (lf 1022418279878557708) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162383) (lf 972858889278324756) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598023) (lf 3342681) (lf 10335027226) (lf 598023)) (node (lf 62125695688749) (lf 1117018060974129252) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 1135033558256894006) (lf 16174948497) (lf 16174948497)) (node (lf 7584194637) (lf 1022424878559035428) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 119855827861509) (lf 104464611000356) (lf 14026940559)) (node (lf 94300641405253634983526424) (lf 1144026463994478636) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297584074776) (lf 9298140910026889052236) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023651) (lf 14496325720) (lf 2023651) (lf 2023651))) (node (node (lf 14698373275) (lf 1035926879268028468) (lf 13959299132) (lf 14698373275)) (node (lf 55530505183301) (lf 1080976068271767598) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202833862875) (lf 9298194958719975735382) (lf 140202833862875) (lf 140202833862875)) (node (lf 1007675) (lf 8559964868217642598414) (lf 1007675) (lf 1007675))) (node (node (lf 30239724199971) (lf 1135019265344110668) (lf 30239724199971) (lf 30239724199971)) (node (lf 51132458688525) (lf 8855419039062914973748) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870068535266394278) (lf 1022413881966198798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260709) (lf 114359142055956) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253521) (lf 3539301) (lf 122056126218266) (lf 1253521)) (node (lf 3959840787) (lf 1135043454465704056) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 119859250413626) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 124806381404208) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 126452763508780) (lf 11140562982) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 1026940568519524396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398278219) (lf 119861129461846) (lf 51133398278219) (lf 51133398278219)) (node (lf 7852564533) (lf 6493893502061884063756) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375612443) (lf 119855693643830) (lf 108864805060676) (lf 6375612443)) (node (lf 15503794375) (lf 1026940568519524398) (lf 15503794375) (lf 15503794375)) (node (lf 53332555800657) (lf 9372063002007264231514) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105000063196) (lf 999877188910317582) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 7046766629) (lf 15301927012) (lf 7046766629) (lf 7046766629)) (node (lf 130306960662733) (lf 9372080995515052818484) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835916005) (lf 1022438071625023508) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 82467398877206) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 1044917583901622294) (lf 548869)) (node (lf 11879653543) (lf 16107044871) (lf 11879653543) (lf 11879653543)) (node (lf 130305886822541) (lf 1026922976333217846) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 124804636344342) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1646761) (lf 3539303) (lf 936845484885409824) (lf 1646761)) (node (lf 12550824083) (lf 98959536537644) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 136351925076026) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523735087) (lf 1044959919931719728) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243006692703223812) (lf 138547525812268) (lf 104464745218086) (lf 1243006692703223812)) (node (lf 1126004372998078634) (lf 1135030259721961516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608357357961242) (lf 136353804124246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549813) (lf 8191020978444014092300) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375612431) (lf 125353386082358) (lf 120959433146436) (lf 6375612431)) (node (lf 15503909063) (lf 1135033558256893998) (lf 15503909063) (lf 15503909063)) (node (lf 12986944728738600517664) (lf 8855473106447699329120) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14093884496544902398014) (lf 91268994875406) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597575) (lf 3309885) (lf 972859988790181910) (lf 1597575)) (node (lf 12550758539) (lf 1080981567239487574) (lf 12550758539) (lf 12550758539)) (node (lf 14966939791) (lf 15033172022) (lf 14966939791) (lf 14966939791)) (node (lf 892971) (lf 1022421579353014298) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3506547) (lf 990906273405468704) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 1008905279020367916) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 8855464078357723643962) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 124809468690492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117657878806662) (lf 119855827861550) (lf 114361021104176) (lf 117657878806662)) (node (lf 69823216705591) (lf 1135006070465789998) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725987057755) (lf 126459138850916) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130775) (lf 7231871351402665394188) (lf 16712130775) (lf 16712130775))) (node (node (lf 1335331) (lf 963872583764852794) (lf 122059750096976) (lf 1335331)) (node (lf 15638012103) (lf 8043618184630142189620) (lf 15638012103) (lf 15638012103)) (node (lf 1859779) (lf 9298276037806919712880) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 118756785979406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3342673) (lf 120956346138646) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 1080987064797626464) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716465226405969936) (lf 1035947767908483126) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958091) (lf 124809065988128) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 3359103) (lf 8560081973902582349860) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 1008908577555300396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 131955086458956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974899) (lf 15235334214) (lf 974899) (lf 974899))) (node (node (lf 14563877013) (lf 918833288956182580) (lf 127555697705016) (lf 14563877013)) (node (lf 1507504) (lf 1008908577555300398) (lf 1507504) (lf 1507504)) (node (lf 69825498701915) (lf 8412697199984778100822) (lf 69825498701915) (lf 69825498701915)) (node (lf 136904835801273) (lf 122055186694156) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414891845003001860) (lf 13691297868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 136351522422836) (lf 13758980235) (lf 13758980235)) (node (lf 9003056068993060733092) (lf 1022435872064864268) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293461) (lf 91269397528596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598057) (lf 3490139) (lf 101165404979226) (lf 598057)) (node (lf 11216124826914660876304) (lf 1080990363332509798) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579089) (lf 1144050653250650166) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389501005) (lf 15235055652) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 102263507337260) (lf 122056797306916) (lf 1204243)) (node (lf 16711622837) (lf 15435874348) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 9371954907919625748556) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056371) (lf 15235514460) (lf 2056371) (lf 2056371))) (node (node (lf 14832328853) (lf 1144013270325116980) (lf 14898937916) (lf 14832328853)) (node (lf 918844288368394372) (lf 15301640238) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140202699612375) (lf 9298167939321234718810) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 7969687072256372719630) (lf 2072701) (lf 2072701))) (node (node (lf 1035920284480454790) (lf 14362402902) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947140) (lf 8486529193584326639668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243941) (lf 15234875406) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 127553281785876) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3227961) (lf 90170020102166) (lf 155659)) (node (lf 12416524453) (lf 16644104312) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 13690830902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899561) (lf 124804636573718) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812045835) (lf 3457387) (lf 104457765879840) (lf 1812045835)) (node (lf 33538930286629) (lf 376876) (lf 33538930286629) (lf 33538930286629)) (node (lf 47834326425623) (lf 8412679170193105797178) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718439) (lf 1022424879901212728) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925139) (lf 3624255493) (lf 120957419880486) (lf 12147925139)) (node (lf 9224227823600260169882) (lf 1080990361923141676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350227) (lf 125358956118106) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523817079) (lf 8191029985643268849676) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375563287) (lf 131950455947318) (lf 8560262136579375169606) (lf 6375563287)) (node (lf 5436416071) (lf 1135043453861691438) (lf 5436416071) (lf 5436416071)) (node (lf 123710025212113) (lf 9371981942711529554020) (lf 123710025212113) (lf 123710025212113)) (node (lf 140203773386943) (lf 855761998687207438) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3227973) (lf 8117423158830949711894) (lf 1335443)) (node (lf 33538124898341) (lf 1144031962157006934) (lf 33538124898341) (lf 33538124898341)) (node (lf 999913480043151502) (lf 16912449590) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909355) (lf 1044959918455324698) (lf 909355) (lf 909355))) (node (node (lf 9887797121270128132100) (lf 3424633) (lf 999917870841004064) (lf 9887797121270128132100)) (node (lf 1098979476296319140) (lf 102258474139692) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976631495) (lf 8855473085556978401338) (lf 122609976631495) (lf 122609976631495)) (node (lf 132506789224625) (lf 1022431477373730878) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 126452763508782) (lf 122057602613296) (lf 3825410071)) (node (lf 4228309039) (lf 442414) (lf 4228309039) (lf 4228309039)) (node (lf 139103322218715) (lf 139653278580836) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 96766418878476) (lf 2039929) (lf 2039929))) (node (node (lf 11208532131) (lf 1008908580038639674) (lf 122060286967896) (lf 11208532131)) (node (lf 14564335817) (lf 9150422829054728552500) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280644) (lf 1022398488668962828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 122055320911886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3490135) (lf 828746997589868570) (lf 319495)) (node (lf 34637770711055) (lf 1035953267547095140) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206733) (lf 1144034160575987766) (lf 15101206733) (lf 15101206733)) (node (lf 2056395) (lf 811040) (lf 2056395) (lf 2056395))) (node (node (lf 3288473613) (lf 3473791) (lf 101166076067876) (lf 3288473613)) (node (lf 1515577) (lf 13690830892) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 8412679180088710447180) (lf 53332287348761) (lf 53332287348761)) (node (lf 111830139851395718072385586) (lf 1022439175163199568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6107127827) (lf 963869285229969460) (lf 1044939574134423612) (lf 6107127827)) (node (lf 13356277955) (lf 1135009369000722478) (lf 13356277955) (lf 13356277955)) (node (lf 8523620447) (lf 9371927891819419615318) (lf 8523620447) (lf 8523620447)) (node (lf 9187586568371679461560) (lf 5682272792713718054926) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1026913085091496068) (lf 981896878013235276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504387) (lf 8265105214304626065460) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798918) (lf 15234859020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 999880487445430292) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253511) (lf 3408225) (lf 8191210137324945391642) (lf 1253511)) (node (lf 1466419) (lf 1135033558995271782) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8043699252721969889338) (lf 1728595) (lf 1728595)) (node (lf 16980517101) (lf 124805710315558) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 112155286667271) (lf 96768163708966) (lf 10134659219)) (node (lf 16711622809) (lf 17046683692) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570696) (lf 9371972922318135263308) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9224480056518695862450) (lf 15235530846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120956615032972) (lf 112159112134710) (lf 114361960628286) (lf 120956615032972)) (node (lf 1026932878649892996) (lf 16912449582) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1843297) (lf 9371972930014716657754) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 747675606019473422) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1384489) (lf 14630838362) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 9371972909123995729972) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500755017) (lf 1022407285298987028) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440943) (lf 7010456384819777716246) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8191102048734865047574) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 16912539772) (lf 15637881001) (lf 15637881001)) (node (lf 14027415751) (lf 1026932871938015286) (lf 14027415751) (lf 14027415751)) (node (lf 9150666052579048063144) (lf 1022439171270885398) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403029131) (lf 3408241) (lf 936853181466918944) (lf 10403029131)) (node (lf 93091568025198314593337380) (lf 136347495284780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 8265123232001670463546) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129722499121) (lf 1044959920468590648) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691192343) (lf 102263507337262) (lf 101166881374256) (lf 3691192343)) (node (lf 68723570810925) (lf 1135043453861691436) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245001371) (lf 138553095848026) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800679) (lf 936825693675978764) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228046863) (lf 138546787041287) (lf 122059079008326) (lf 4228046863)) (node (lf 5973286981) (lf 12080037940) (lf 5973286981) (lf 5973286981)) (node (lf 123709958095064) (lf 9372063007504822370404) (lf 123709958095064) (lf 123709958095064)) (node (lf 1148555359906676926) (lf 8191210130727875624974) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1089541) (lf 3211591) (lf 8117459187627968741398) (lf 1089541)) (node (lf 33538393350157) (lf 1080983766262743130) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071978770662473870) (lf 1026938369496236086) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 109412288176133264657432618) (lf 124805710135328) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918813498284261508) (lf 3219847) (lf 1044957166320730144) (lf 918813498284261508)) (node (lf 1098979476296204436) (lf 123151745204268) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976533143) (lf 9298276008120105762874) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919390896) (lf 1022438074846249028) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893717) (lf 136348368306222) (lf 999900278654730296) (lf 5972893717)) (node (lf 17114325179) (lf 125351036895278) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 139653412798566) (lf 16980353243) (lf 16980353243)) (node (lf 13872496543863466164280) (lf 8191210129628363997196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013854883) (lf 1035930177937129530) (lf 127558247841886) (lf 12013854883)) (node (lf 1663051) (lf 8043699249423435006004) (lf 1663051) (lf 1663051)) (node (lf 130307766132933) (lf 1022407284762116108) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260685) (lf 82473304375316) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3227993) (lf 990876586591125530) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 1080989263955099748) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948553) (lf 1117018059967332406) (lf 16174948553) (lf 16174948553)) (node (lf 1941613) (lf 1022413883442593828) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 8925921287) (lf 999889283538452516) (lf 5436219409)) (node (lf 66524279119913) (lf 1035940071326973996) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769369) (lf 8412697194487219961932) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007251) (lf 1022438076188426328) (lf 2007251) (lf 2007251))) (node (node (lf 14698111123) (lf 1026919680013271092) (lf 999907975236206652) (lf 14698111123)) (node (lf 8338874188302428700867) (lf 1008918473160097838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523604055) (lf 9298167937122211463254) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 7969669057857863204878) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 1035940073407561804) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 8265123228703135580212) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407143297191) (lf 124804099473422) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178789) (lf 8191237155624174780436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253509) (lf 3391845) (lf 118757591285786) (lf 1253509)) (node (lf 3691405347) (lf 1135039056553410672) (lf 3691405347) (lf 3691405347)) (node (lf 6107586579) (lf 9298077849736501100602) (lf 6107586579) (lf 6107586579)) (node (lf 16980484301) (lf 1044959919260631078) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 1105964) (lf 855775192826740774) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 1080981565829988396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843141784) (lf 9298239989218691383372) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131061) (lf 16846225512) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214813719) (lf 442375) (lf 122058542137406) (lf 2214813719)) (node (lf 12027736542807803314182) (lf 1080981565829988398) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332690018385) (lf 9298239996915272777818) (lf 53332690018385) (lf 53332690018385)) (node (lf 1139548161054703836) (lf 936826793187606542) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7046766631) (lf 15033491552) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301381) (lf 9371981916323250487348) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642313) (lf 1022421578950361108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244337) (lf 8559982887014198624278) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7969822184643240591382) (lf 1597573)) (node (lf 3959808043) (lf 17046757502) (lf 3959808043) (lf 3959808043)) (node (lf 14027382927) (lf 1135019264605519926) (lf 14027382927) (lf 14027382927)) (node (lf 9150666052578913616040) (lf 124804904779802) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476787339) (lf 3359091) (lf 12751192096) (lf 11476787339)) (node (lf 101716973740197) (lf 837768490630152236) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 9298140900131284402234) (lf 119311441748167) (lf 119311441748167)) (node (lf 111225344864161882050265136) (lf 124807857881148) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118207768879251) (lf 1105966) (lf 104465416306736) (lf 118207768879251)) (node (lf 1423205656064065580) (lf 837768490630152238) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9224362949183415074970) (lf 131956428636256) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986798647) (lf 8191093036038052151308) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960982613844508694) (lf 918836587491065914) (lf 8560262142076933308496) (lf 10551960982613844508694)) (node (lf 7047159881) (lf 1144013269854765108) (lf 7047159881) (lf 7047159881)) (node (lf 827491) (lf 9372026979807314968678) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 108861181181966) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3490125) (lf 114359276273686) (lf 565253)) (node (lf 90673421238059478307651620) (lf 1135026961791287386) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395921) (lf 1135024762163740726) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941707) (lf 15234203680) (lf 1941707) (lf 1941707))) (node (node (lf 9961448974183116652550) (lf 3441021) (lf 7010510435711887654948) (lf 9961448974183116652550)) (node (lf 34638441930775) (lf 918836583665713196) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 119860458373196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958563) (lf 1022431477910601798) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 139646903238702) (lf 114361557975096) (lf 10268893333)) (node (lf 12752191664) (lf 918836583665713198) (lf 12752191664) (lf 12752191664)) (node (lf 16980353229) (lf 138555109113976) (lf 16980353229) (lf 16980353229)) (node (lf 136905775325369) (lf 114358605185036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 55528357404707) (lf 1135009369605242938) (lf 55528357404707) (lf 55528357404707)) (node (lf 6107521035) (lf 123157382692916) (lf 6107521035) (lf 6107521035)) (node (lf 128108474179749) (lf 124803965485068) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 9932374036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335889) (lf 3359067) (lf 90170288537626) (lf 335889)) (node (lf 62125695688745) (lf 1135032459349426276) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085556937) (lf 1144040757645852726) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194605) (lf 1022431475628900388) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 8925855788) (lf 108862657576996) (lf 11879456909)) (node (lf 11511308765289750265880) (lf 14362001452) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900407449987383320) (lf 9371927886321861476428) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023635) (lf 15235481688) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 1035926879402246196) (lf 999917870841004092) (lf 120409073868947)) (node (lf 11953832472922519257092) (lf 1135019264605519918) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101321431) (lf 9298239994716249522262) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 82472901722126) (lf 2072827) (lf 2072827))) (node (node (lf 56628540203047) (lf 1144026464464650316) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140421) (lf 9298140896832749518900) (lf 51132727140421) (lf 51132727140421)) (node (lf 8781695141208057757862) (lf 124804099702798) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309861) (lf 118757188632596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384593) (lf 3359079) (lf 127553684439066) (lf 1384593)) (node (lf 12550840499) (lf 1135043453861691399) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 123157785346106) (lf 14698569923) (lf 14698569923)) (node (lf 8523751535) (lf 1022431476434206768) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 126452897726508) (lf 7231979452087373643814) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 1035947767908483116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398212635) (lf 123159664394326) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980582645) (lf 7010402336126691033100) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214780943) (lf 119855827861558) (lf 7969930296323065118788) (lf 2214780943)) (node (lf 127008023060679) (lf 1135026961187029038) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332555800609) (lf 9372081016405773746266) (lf 53332555800609) (lf 53332555800609)) (node (lf 1139548161054703836) (lf 1044913185855111182) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825606697) (lf 15436128358) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 918836583665713206) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803303) (lf 1044959918052671508) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473717) (lf 855766396733489174) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 10066591766) (lf 90119)) (node (lf 12416524455) (lf 16107233392) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629901) (lf 1116994970222805046) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 1022407285433204758) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767374980) (lf 3359083) (lf 11811553312) (lf 7379454317793767374980)) (node (lf 837768498751226002) (lf 3624255532) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775721031) (lf 138550948364346) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194343) (lf 15235153968) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836929063844724740) (lf 139646903238700) (lf 107763280150566) (lf 10182836929063844724740)) (node (lf 1126004372998078618) (lf 1144037459110920236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608357357895706) (lf 138552827412566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547829) (lf 81373255860236) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375858209) (lf 126452763508790) (lf 122058944790596) (lf 6375858209)) (node (lf 8486466154191170060422) (lf 1144040757645852718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600452128) (lf 9371981940512506298464) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14093884496544365527102) (lf 96766553096206) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204363) (lf 3350935) (lf 999881586957058070) (lf 1204363)) (node (lf 102266058326154) (lf 1080981567373705302) (lf 102266058326154) (lf 102266058326154)) (node (lf 14966907023) (lf 15301640246) (lf 14966907023) (lf 14966907023)) (node (lf 909411) (lf 1022431474957811738) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 3252619) (lf 999913472794427424) (lf 1155085)) (node (lf 134702591025301) (lf 1026919677798285356) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 9150611983537613340730) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 127558583386172) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 123154228576302) (lf 118759067680816) (lf 1253401)) (node (lf 4228341807) (lf 1144013269854748718) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605901) (lf 131956697071716) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114783975) (lf 91268860657676) (lf 17114783975) (lf 17114783975))) (node (node (lf 2617548835) (lf 981886982274367546) (lf 127557308317776) (lf 2617548835)) (node (lf 14027399365) (lf 8264979113515059462196) (lf 14027399365) (lf 14027399365)) (node (lf 1859747) (lf 9372081028500401651824) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 8191345238716696985614) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3359063) (lf 8560289131788860375062) (lf 1105927)) (node (lf 34637904994343) (lf 1080987064931844192) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716473473078722576) (lf 1080983764853276726) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958059) (lf 124809334456352) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 3383707) (lf 96768029491236) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 1026922976333217836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 136353133035596) (lf 1777753) (lf 1777753)) (node (lf 811091) (lf 16845946950) (lf 811091) (lf 811091))) (node (node (lf 14564139161) (lf 12080685108) (lf 936853181466918972) (lf 14564139161)) (node (lf 1597507) (lf 1026922976333217838) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 8855419057754612645974) (lf 6510338139) (lf 6510338139)) (node (lf 1121531563521933528) (lf 127552744914956) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 125906229436579) (lf 13690830855) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663171) (lf 138550545711156) (lf 1663171) (lf 1663171)) (node (lf 9003074083391570215076) (lf 1022438071088152588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326229) (lf 96766955749396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869320014184452) (lf 3539291) (lf 855768595756974106) (lf 79791760605869320014184452)) (node (lf 16174686377) (lf 1080990363466727526) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353737) (lf 1144052852273938486) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389500973) (lf 16845668388) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 102258474057735) (lf 127554355527716) (lf 1543675923)) (node (lf 136901614280873) (lf 16107044908) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043033) (lf 8486529206778466173004) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859795) (lf 16846127196) (lf 1859795) (lf 1859795))) (node (node (lf 14832328845) (lf 1144013270459334708) (lf 15570108476) (lf 14832328845)) (node (lf 8412634141899923931268) (lf 15435874350) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587355) (lf 9371954915616207143002) (lf 17114587355) (lf 17114587355)) (node (lf 68727329235005) (lf 8117261024846317568014) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1035920284480454790) (lf 14630469637) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344237589254090412032012) (lf 8855464075059188760628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500755045) (lf 16845488142) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 693636808134836246) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 747680005542428694) (lf 286731)) (node (lf 15637749925) (lf 16912449541) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 963882476215304246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 1022425977131155478) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2885787659) (lf 3539307) (lf 120952453562400) (lf 2885787659)) (node (lf 33538930286613) (lf 117653515911212) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641372183) (lf 8855401027962940342330) (lf 52232641372183) (lf 52232641372183)) (node (lf 1958119) (lf 1022425979412856888) (lf 1958119) (lf 1958119))) (node (node (lf 12147957909) (lf 8925921326) (lf 122056931524646) (lf 12147957909)) (node (lf 33539064504365) (lf 1135033558256893996) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350219) (lf 126458467762266) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147495) (lf 82472767504396) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228079631) (lf 136348368306230) (lf 118760544075846) (lf 4228079631)) (node (lf 5973286983) (lf 1144050653250650158) (lf 5973286983) (lf 5973286983)) (node (lf 123710025179345) (lf 9298240002412830916708) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443678942) (lf 9529950222) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3260741) (lf 8191210135125922136086) (lf 1597587)) (node (lf 33538124898317) (lf 1008926172358901850) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071971074081079438) (lf 17046683702) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 811083) (lf 15234973722) (lf 811083) (lf 811083))) (node (node (lf 9887797121270329483268) (lf 3449251) (lf 14496235552) (lf 9887797121270329483268)) (node (lf 1098979476296319124) (lf 112155286749228) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976631447) (lf 9150666026733141884986) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919587536) (lf 1022435875420307518) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972893719) (lf 126452897726510) (lf 127555160834096) (lf 5972893719)) (node (lf 69823216672815) (lf 117653515976750) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305051) (lf 131956831289446) (lf 15101305051) (lf 15101305051)) (node (lf 66528305946681) (lf 101164465455116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11476967587) (lf 1026922978548154426) (lf 127557845188696) (lf 11476967587)) (node (lf 15638077641) (lf 9297996781644673400884) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076773038304280612) (lf 1022399588180606988) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 127552879132686) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3539287) (lf 84666422132762) (lf 581639)) (node (lf 91277957943850287122169894) (lf 1035953267681312868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948557) (lf 1035951066443415606) (lf 16174948557) (lf 16174948557)) (node (lf 2056363) (lf 1859616) (lf 2056363) (lf 2056363))) (node (node (lf 5435957261) (lf 3506559) (lf 855774093315112996) (lf 5435957261)) (node (lf 66524279136309) (lf 981896874993221676) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 8855401037858544992332) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023669) (lf 1044959922079203408) (lf 2023669) (lf 2023669))) (node (node (lf 6107127819) (lf 981883683739484212) (lf 12751192124) (lf 6107127819)) (node (lf 13624713411) (lf 1144016568389681198) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 8486511197877514797142) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531562716496056) (lf 675618011578810382) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8412526037914533249156) (lf 1008918475643289676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504331) (lf 8486466143189543338036) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798886) (lf 16845471756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 9932603412) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384583) (lf 3490145) (lf 104463939911706) (lf 1384583)) (node (lf 3691421747) (lf 1144040758115811430) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 8265060181606887161914) (lf 6107619411) (lf 6107619411)) (node (lf 16175177933) (lf 1022425978204897318) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 360453) (lf 7010591501604692099110) (lf 10403094675)) (node (lf 1116994424494424216) (lf 981902372551442476) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1008925627905540248) (lf 8855473095452583051340) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007157) (lf 14899175518) (lf 2007157) (lf 2007157))) (node (node (lf 14765211796) (lf 112159246352438) (lf 8117540274411494113342) (lf 14765211796)) (node (lf 1630279) (lf 17046683694) (lf 1630279) (lf 1630279)) (node (lf 53332690051161) (lf 9150621008329054142554) (lf 53332690051161) (lf 53332690051161)) (node (lf 14020088513050675216444) (lf 792711602964267022) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2751782949) (lf 15033171973) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 8855473082258443518004) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642341) (lf 1022413882368851988) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 7969687076654419230742) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 91269531746326) (lf 1138821)) (node (lf 1400875) (lf 17046683653) (lf 1400875) (lf 1400875)) (node (lf 14966989003) (lf 1035940071326974006) (lf 14966989003) (lf 14966989003)) (node (lf 8855486620552901755048) (lf 1044959918186889238) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476770955) (lf 3441009) (lf 972881979022753824) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 138546786975788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 8412697184591615311930) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129454063665) (lf 15235219512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447000599) (lf 102263641554990) (lf 990888681219260464) (lf 47832447000599)) (node (lf 1423171021246464044) (lf 1144050653250650156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956933029675210) (lf 139652607492186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800663) (lf 9395503116) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375530511) (lf 138547525812278) (lf 127556637229126) (lf 6375530511)) (node (lf 7047028805) (lf 963869282075590708) (lf 7047028805) (lf 7047028805)) (node (lf 123709958095056) (lf 9372081021903331885156) (lf 123709958095056) (lf 123709958095056)) (node (lf 9408965512754617893054) (lf 104463134605326) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 106501) (lf 3260743) (lf 8191246163922941165590) (lf 106501)) (node (lf 33538124849165) (lf 1080983766396960858) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 1035945568885194806) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 96763667415072) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3375485) (lf 14898937888) (lf 1171471)) (node (lf 31339772796967) (lf 136347495350316) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068439) (lf 9372062984415078187066) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367650955440) (lf 1044959921273897028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825475609) (lf 136348502523950) (lf 12348522552) (lf 3825475609)) (node (lf 17047216314) (lf 136347495350318) (lf 17047216314) (lf 17047216314)) (node (lf 139103322218701) (lf 136355548954736) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872496543863466033208) (lf 104463000387596) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013887651) (lf 1080966174076698682) (lf 12013887651) (lf 12013887651)) (node (lf 6107537483) (lf 8855355988668131672116) (lf 6107537483) (lf 6107537483)) (node (lf 130307766132901) (lf 1022408384273760268) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293453) (lf 84672327663636) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3277145) (lf 999883785980084250) (lf 1630343)) (node (lf 1450033) (lf 1117018060839911524) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 1144039658134208566) (lf 16175079633) (lf 16175079633)) (node (lf 7584194661) (lf 1022418281489170468) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 112159246352389) (lf 11006345252) (lf 9731956877)) (node (lf 66524279119897) (lf 1080976068271767596) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691792317210438467608) (lf 8486484170782192386124) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007219) (lf 1022439175700070488) (lf 2007219) (lf 2007219))) (node (node (lf 12550627467) (lf 1026919677798285319) (lf 13288128572) (lf 12550627467)) (node (lf 1613893) (lf 1026932871938015278) (lf 1613893) (lf 1613893)) (node (lf 123710025195735) (lf 9371954913417183887446) (lf 123710025195735) (lf 123710025195735)) (node (lf 1040507) (lf 8117243010447808053262) (lf 1040507) (lf 1040507))) (node (node (lf 30239724216359) (lf 1035940073541779532) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688581) (lf 8412697181293080428596) (lf 51132458688581) (lf 51132458688581)) (node (lf 135805189808295) (lf 1022407284896333838) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195173) (lf 8560172037099036901396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384581) (lf 3424613) (lf 120956614574106) (lf 1384581)) (node (lf 3691405331) (lf 1144046255808168048) (lf 3691405331) (lf 3691405331)) (node (lf 14698602707) (lf 9371864826031473524794) (lf 14698602707) (lf 14698602707)) (node (lf 1135039063399366860) (lf 15235072038) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12013723795) (lf 125353251864620) (lf 882796790993616934) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1117010363385823276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454455960) (lf 9372026965513663807564) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389566565) (lf 639588115048153100) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214813711) (lf 1105974) (lf 127556100358206) (lf 2214813711)) (node (lf 98531217821732469624815622) (lf 1117010363385823278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018337) (lf 9372026973210245202010) (lf 53332690018337) (lf 53332690018337)) (node (lf 139105000128748) (lf 972855590743441422) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 3288670245) (lf 15301910628) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323589) (lf 9150666023434607001652) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642281) (lf 1022431474555158548) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309873) (lf 84672461881366) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 8117396137233185439766) (lf 1138823)) (node (lf 3959775267) (lf 981902375571374166) (lf 3959775267) (lf 3959775267)) (node (lf 16040845521) (lf 1144026463994478646) (lf 16040845521) (lf 16040845521)) (node (lf 909421) (lf 1022408385213284378) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 3391859) (lf 13153894432) (lf 13624270987)) (node (lf 101716973740181) (lf 918833285130780716) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 8855446063959214129210) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510795824) (lf 124808529051708) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83573018345606) (lf 117656670355502) (lf 107763951239216) (lf 83573018345606)) (node (lf 1564735) (lf 12080021550) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 136354475212896) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986667575) (lf 90169349013516) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830169) (lf 918836587625283642) (lf 118761215164496) (lf 6509830169)) (node (lf 13490512069) (lf 7527109350565335220276) (lf 13490512069) (lf 13490512069)) (node (lf 843875) (lf 9298276032309361573990) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 8117504219226196017166) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3211601) (lf 8191327228716233981974) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 1135026961925505114) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62127843418129) (lf 1144031961552699446) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941675) (lf 124807723647008) (lf 1941675) (lf 1941675))) (node (node (lf 79174434898054) (lf 3473789) (lf 91270471270436) (lf 79174434898054)) (node (lf 31339772698647) (lf 12482723884) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 123158993305676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958547) (lf 1022435875957178438) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 139647037456430) (lf 118759604551736) (lf 12416393367)) (node (lf 1556664) (lf 12482723886) (lf 1556664) (lf 1556664)) (node (lf 1135030266232520908) (lf 139654620758136) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136905641238745) (lf 118756651761676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 55528357437477) (lf 1144016568860000314) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679563) (lf 125356405981236) (lf 1679563) (lf 1679563)) (node (lf 9003074085041039229124) (lf 1022421578413490188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195157) (lf 90169885884436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3391835) (lf 91269800181786) (lf 598033)) (node (lf 62125695688721) (lf 1135032459483644004) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178579145) (lf 1135039055815114806) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389501029) (lf 1022435873675477028) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 98964972404780) (lf 114360215797796) (lf 14026940557)) (node (lf 11511308765289616048152) (lf 14630469676) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 8412724216084984234060) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023603) (lf 16846094424) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868939) (lf 1080962875541815348) (lf 14496235580) (lf 120409073868939)) (node (lf 11953940559313576148996) (lf 14362001454) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140202833862871) (lf 9298276023513268551766) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089211) (lf 693632410088325134) (lf 2089211) (lf 2089211))) (node (node (lf 88858040197222780681601030) (lf 1144026464598868044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 9371927873127721943092) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076843046387410583718) (lf 1022431474152505358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 120956211920916) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646737) (lf 3408231) (lf 11006148640) (lf 1646737)) (node (lf 12148170915) (lf 1144050653854679160) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 125356808634426) (lf 14698569875) (lf 14698569875)) (node (lf 7584210991) (lf 1022435874480783408) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 131950321729580) (lf 7969849215037097885734) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 1080983764853276716) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 125358687682646) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712114405) (lf 7674485122781442850828) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228128791) (lf 123154228576310) (lf 8560226106682844512324) (lf 4228128791)) (node (lf 14430036163) (lf 1144037459110920238) (lf 14430036163) (lf 14430036163)) (node (lf 53332555735073) (lf 8486529217773582450784) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089087) (lf 9529720846) (lf 2089087) (lf 2089087))) (node (node (lf 7046832169) (lf 15436144742) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 12482723894) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404873) (lf 15234924564) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359031) (lf 972859988789952534) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 6125057705276382412822) (lf 155655)) (node (lf 15637749927) (lf 16644087928) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 1135009369000722486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388457) (lf 1022408384944848918) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1138699) (lf 3391851) (lf 936849882931986464) (lf 1138699)) (node (lf 1482805) (lf 102258474074156) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 139650460008506) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114734831) (lf 16845766704) (lf 17114734831) (lf 17114734831))) (node (node (lf 1243022086067363844) (lf 139647037456428) (lf 108862791794726) (lf 1243022086067363844)) (node (lf 1126004372998013082) (lf 1135032458745249836) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584816600607743361050) (lf 139652339056726) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1135043461982748852) (lf 6124994649384040972300) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1812127759) (lf 126452897726518) (lf 127556503011396) (lf 1812127759)) (node (lf 1646665) (lf 1135039055815114798) (lf 1646665) (lf 1646665)) (node (lf 12986944728738332016672) (lf 9372081019704308629600) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 115457101795695841518534718) (lf 7010591488410552565774) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3547567) (lf 10066821142) (lf 1335435)) (node (lf 26941055131685) (lf 1135024762768031830) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845455) (lf 16107044918) (lf 16040845455) (lf 16040845455)) (node (lf 1007727) (lf 1022435873004388378) (lf 1007727) (lf 1007727))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 13959299104) (lf 9887652990688889487364)) (node (lf 134702322458773) (lf 1135006070465789996) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 9298185936127558189114) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 1859644) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910037) (lf 123154362794030) (lf 8191345257408394657840) (lf 1677910037)) (node (lf 69823216705583) (lf 102258474139694) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725987057741) (lf 136354743648356) (lf 68725987057741) (lf 68725987057741)) (node (lf 17114783959) (lf 7674638245168773726220) (lf 17114783959) (lf 17114783959))) (node (node (lf 2885984291) (lf 981886982408585274) (lf 8191345279398627213400) (lf 2885984291)) (node (lf 14564270277) (lf 8412553066105004310580) (lf 14564270277) (lf 14564270277)) (node (lf 1876069) (lf 9372081032898448162936) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 120955809267726) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3408215) (lf 122055857782806) (lf 122887)) (node (lf 26941189316623) (lf 1135030260460388448) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 1117012562409111606) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859787) (lf 124809468690464) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 3408255) (lf 828752495416639524) (lf 5435957263)) (node (lf 93696104703966975552176150) (lf 1135009369000722476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 138552156323916) (lf 53332287348809) (lf 53332287348809)) (node (lf 811059) (lf 1022435876628267088) (lf 811059) (lf 811059))) (node (node (lf 972878684850667668) (lf 12080021511) (lf 972881979022753852) (lf 972878684850667668)) (node (lf 4765294659) (lf 1080966172666970158) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 9150566962934502342742) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 6124985643284297842702) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125906229469349) (lf 13691314252) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794251) (lf 139650057355316) (lf 1794251) (lf 1794251)) (node (lf 1892455) (lf 1022439170599796748) (lf 1892455) (lf 1892455)) (node (lf 3211543) (lf 8191183112428646236180) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1106053) (lf 3318163) (lf 10335256602) (lf 1106053)) (node (lf 16174686353) (lf 1117019160485757030) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 112162668904506) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315497005) (lf 1022413883576811558) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 112155286667269) (lf 6789194543922755797030) (lf 1812111379)) (node (lf 136901614280857) (lf 16643981356) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930377) (lf 8855464088253328293964) (lf 136904298930377) (lf 136904298930377)) (node (lf 1859763) (lf 1044959923018727518) (lf 1859763) (lf 1859763))) (node (node (lf 14832279693) (lf 102263507337270) (lf 7969930293024530235454) (lf 14832279693)) (node (lf 1026930679425286276) (lf 16107044910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114587351) (lf 8486529214475047567450) (lf 17114587351) (lf 17114587351)) (node (lf 68726792364093) (lf 8191048001141289992206) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 126455112851590) (lf 14630821978) (lf 126455112851590) (lf 126455112851590)) (node (lf 100344827939109294114947084) (lf 9150611980239078457396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642343) (lf 1022399588717477908) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 6789095455934860443670) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 7305658333195195957270) (lf 548875)) (node (lf 12416589993) (lf 16912523388) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 981896874993221686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 1022431474689376278) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5033271307) (lf 3285391) (lf 122052099407904) (lf 5033271307)) (node (lf 31339638464533) (lf 119852807602220) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 9298122885732774887482) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089199) (lf 1022431476971077688) (lf 2089199) (lf 2089199))) (node (node (lf 810731505810817156) (lf 3624255495) (lf 127554489745446) (lf 810731505810817156)) (node (lf 68723570860085) (lf 1144040757645852716) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350171) (lf 131956025983066) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147479) (lf 84671790792716) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375563279) (lf 136348502523958) (lf 8191345269503022563398) (lf 6375563279)) (node (lf 7047028807) (lf 1144052852273938478) (lf 7047028807) (lf 7047028807)) (node (lf 123709890961617) (lf 9372026978707803340900) (lf 123709890961617) (lf 123709890961617)) (node (lf 1148555360443678910) (lf 7969849201842958352398) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597603) (lf 3342661) (lf 104463671476246) (lf 1597603)) (node (lf 33538393350181) (lf 1035947769988956250) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065159822) (lf 981902372551442486) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 811051) (lf 16845586458) (lf 811051) (lf 811051))) (node (node (lf 13758472331) (lf 3473785) (lf 999920069864292384) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 442412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 9298239979323086733370) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 16845881406) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797333) (lf 131950321729582) (lf 972878680487854136) (lf 2214797333)) (node (lf 8523341879) (lf 119852807667758) (lf 8523341879) (lf 8523341879)) (node (lf 139103053766861) (lf 136354877866086) (lf 139103053766861) (lf 139103053766861)) (node (lf 66527500640313) (lf 999876089398919180) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013838499) (lf 1026922978682372154) (lf 122060555403356) (lf 12013838499)) (node (lf 15638143177) (lf 9371783757939645825076) (lf 15638143177) (lf 15638143177)) (node (lf 107598678076771388835266596) (lf 1022401787203895308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 6124994653782087483412) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3178841) (lf 855768595756744730) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 1080989263820882020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432081) (lf 1135030259721961526) (lf 14027432081) (lf 14027432081)) (node (lf 1663147) (lf 2056224) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 3539327) (lf 882795691481989156) (lf 3288604689)) (node (lf 66524279136297) (lf 1008918473160097836) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882073) (lf 9298122895628379537484) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056437) (lf 15235416144) (lf 2056437) (lf 2056437))) (node (node (lf 6107389979) (lf 981883683873701940) (lf 1044942872669356092) (lf 6107389979)) (node (lf 14161584323) (lf 13690830894) (lf 14161584323) (lf 14161584323)) (node (lf 6376087639) (lf 8855446079352376918102) (lf 6376087639) (lf 6376087639)) (node (lf 1121530463204868280) (lf 6789077437138304417806) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1026919682161262724) (lf 1008918475777507404) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 9298122882434240004148) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 1022399588314824718) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 104463537258516) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646727) (lf 3514795) (lf 107762474844186) (lf 1646727)) (node (lf 3959857203) (lf 1144040758250029158) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 8412634134196832010298) (lf 5839151171) (lf 5839151171)) (node (lf 16980484325) (lf 1022431475763118118) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 1089580) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 1531963) (lf 1008923970718318636) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 9150621000632472748108) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389599349) (lf 16846143582) (lf 8389599349) (lf 8389599349))) (node (node (lf 14765211788) (lf 442373) (lf 118760007204926) (lf 14765211788)) (node (lf 56630687899719) (lf 981902372551442478) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690051153) (lf 9298194960918998990938) (lf 53332690051153) (lf 53332690051153)) (node (lf 14020088513050138345532) (lf 828740400520101902) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3288670247) (lf 15033475168) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 9150620987438333214772) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738633) (lf 1022418280415428628) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522863) (lf 8117261029244364079126) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 96767089967126) (lf 1204357)) (node (lf 3154485291) (lf 17046741118) (lf 3154485291) (lf 3154485291)) (node (lf 14966988999) (lf 1080976068271767606) (lf 14966988999) (lf 14966988999)) (node (lf 9150634525732254580904) (lf 15234940950) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624254603) (lf 3457393) (lf 990896377800671264) (lf 13624254603)) (node (lf 93091568007182266614972436) (lf 139646432821292) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038389123694614) (lf 8855419042361449857082) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510992464) (lf 16845832248) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5838921751) (lf 112159246352430) (lf 999895880608219184) (lf 5838921751)) (node (lf 1423205656064114740) (lf 1144052852273938476) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9224371956933029675162) (lf 125359358771296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800631) (lf 6125057699778824273932) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858199) (lf 139646903238710) (lf 8117540284307098763344) (lf 6375858199)) (node (lf 5973352521) (lf 981883680853508148) (lf 5973352521) (lf 5973352521)) (node (lf 123709958062288) (lf 9150666050922397696102) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162371) (lf 107761669537806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3342663) (lf 108861718052886) (lf 172037)) (node (lf 59927477723173) (lf 1117012563281772634) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843418185) (lf 1080981565829988406) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941731) (lf 124806381305888) (lf 1941731) (lf 1941731))) (node (node (lf 3154255887) (lf 3391869) (lf 15570108448) (lf 3154255887)) (node (lf 31339772796951) (lf 138546787041324) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 9372080998813587701818) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085497268139327664) (lf 15235317828) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972959257) (lf 138547391594542) (lf 104465953177656) (lf 5972959257)) (node (lf 12819308721) (lf 138546787041326) (lf 12819308721) (lf 12819308721)) (node (lf 15101305037) (lf 138554572243056) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456473) (lf 107761535320076) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8338730055520019054755) (lf 1080966174210916410) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996939) (lf 117659824472116) (lf 5167996939) (lf 5167996939)) (node (lf 134705812644037) (lf 1022413881831981068) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326221) (lf 747678904554356756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204807) (lf 3293529) (lf 1044919782924877850) (lf 204807)) (node (lf 26941189365777) (lf 1117018059967332359) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206673) (lf 1117019159478976566) (lf 15101206673) (lf 15101206673)) (node (lf 8389533805) (lf 124805576097828) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 1105925) (lf 8191210142822503530532) (lf 11879456911)) (node (lf 11511025036863824265240) (lf 1135019264605519916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691900403601495359512) (lf 8855419052257054507084) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056439) (lf 1044959922616074328) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 1026919680147488820) (lf 999913472794427452) (lf 14698111115)) (node (lf 55530505150531) (lf 1035940071326973998) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321435) (lf 9150621006130030886998) (lf 15101321435) (lf 15101321435)) (node (lf 1007707) (lf 8191029986742780477454) (lf 1007707) (lf 1007707))) (node (node (lf 56628540153895) (lf 1135019265209892940) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 8486484157588052852788) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394310) (lf 1022408384407977998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 108861583835156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646725) (lf 3457381) (lf 8560289133987883630618) (lf 1646725)) (node (lf 3959840803) (lf 1135043453861691397) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 117660227125306) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 16845684774) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 125353386082348) (lf 972868784883204134) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 1135024762163740716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 9372081008709192351820) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 6124958620587021942796) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228128795) (lf 117656670355510) (lf 8117459212916736180292) (lf 4228128795)) (node (lf 14430052551) (lf 1135024762163740718) (lf 14430052551) (lf 14430052551)) (node (lf 53332689952801) (lf 9298276025712291807322) (lf 53332689952801) (lf 53332689952801)) (node (lf 139105000128732) (lf 990869989521358862) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3825541157) (lf 15301640199) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 9372026952319524274228) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404901) (lf 1022435872601735188) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375413) (lf 828744798566613014) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3244349) (lf 101165136543766) (lf 1204359)) (node (lf 3959775243) (lf 1008923973335646294) (lf 3959775243) (lf 3959775243)) (node (lf 14966988943) (lf 14362001462) (lf 14966988943) (lf 14966988943)) (node (lf 893027) (lf 1022413882771505178) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 3424627) (lf 13288128544) (lf 11476885643)) (node (lf 99517816152213) (lf 12080021548) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 9298167921729048674362) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312604388730732592) (lf 124809065988156) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963853893275631750) (lf 117656804573230) (lf 8117459201921619902512) (lf 963853893275631750)) (node (lf 34638576148527) (lf 963869282075574318) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 138553498501216) (lf 1810525) (lf 1810525)) (node (lf 17114800375) (lf 747674507984289804) (lf 17114800375) (lf 17114800375))) (node (node (lf 6509830161) (lf 12483338298) (lf 8191345275000580702288) (lf 6509830161)) (node (lf 14027399367) (lf 102266661453876) (lf 14027399367) (lf 14027399367)) (node (lf 1876195) (lf 9372063008604333998182) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 114358739402766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3244369) (lf 118757322850326) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 1144034161180262490) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 1008926169741606966) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958115) (lf 124807857881120) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 3506557) (lf 6789194542823244169252) (lf 1187857)) (node (lf 30239992635415) (lf 963872580610506796) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 125358016593996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958515) (lf 1022439174492110918) (lf 958515) (lf 958515))) (node (node (lf 14563877015) (lf 98964972421172) (lf 120958627840056) (lf 14563877015)) (node (lf 1556656) (lf 963872580610506798) (lf 1556656) (lf 1556656)) (node (lf 1826911) (lf 139654889193596) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 8191345237617185357836) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894341157) (lf 1144016568994218042) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 126455917625396) (lf 13758980291) (lf 13758980291)) (node (lf 9003074085041039229092) (lf 1022425976460066828) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227925) (lf 7010510426915794632724) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335897) (lf 3440987) (lf 96767358402586) (lf 335897)) (node (lf 11215841098488869093392) (lf 1144039658604183652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353741) (lf 1144046255204073526) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315693645) (lf 1022438072698765348) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 8925921324) (lf 8191327236412815376420) (lf 14027202705)) (node (lf 12416622761) (lf 15033172012) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930391) (lf 8486511192379956658252) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056419) (lf 1022439175968505948) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 1116991672560844852) (lf 999920069864292412) (lf 981886983751221386)) (node (lf 125907840311491) (lf 14630469678) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114603743) (lf 9372081014206750490710) (lf 17114603743) (lf 17114603743)) (node (lf 2056411) (lf 6789095451536813932558) (lf 2056411) (lf 2056411))) (node (node (lf 88859811120682653817520134) (lf 14362386518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140365) (lf 8412724202890844700724) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870067985174806694) (lf 1022435872199081998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375405) (lf 8560289130689348747284) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384601) (lf 3424615) (lf 11140382752) (lf 1384601)) (node (lf 12148170899) (lf 1144052852743716988) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 126456320278586) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735143) (lf 1022438073504071728) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 136348368306220) (lf 8117423167627042734118) (lf 1220629)) (node (lf 105015911276699) (lf 1135026961187029036) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 126458199326806) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114357) (lf 78074720927756) (lf 16712114357) (lf 16712114357))) (node (node (lf 6375612439) (lf 123154362794038) (lf 114362363281476) (lf 6375612439)) (node (lf 15503777987) (lf 1144039658134208558) (lf 15503777987) (lf 15503777987)) (node (lf 53332287299617) (lf 8855464099248444571744) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544902529118) (lf 6125057700878335901710) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046897705) (lf 16107044869) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629957) (lf 981886979388424246) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404841) (lf 16845537300) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408183) (lf 990874387567869974) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p38828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c3c1a14aa5954a2fa2990c6e30dae1d84367931f0c063aa417587491d2e050c1568dff051a2fa45d38aa586222a9298fc6d70d9e1d140a28746958b0c4c562531d935e26b4987531b8faa1e9298cd1db0ffd1ea63d48103111e1f02925c0652496215298bc7a7114a20fa3ebc8a50fad4c5652f8a6101094c4e06c8084a6230514042530f84ce0994042530d84320c4417b530b85ee4c04284530983ea0702983c75f0d1e0f1c3ca86db0a294c161418281251d4c0e3ab8271029e47b428193019036209c43252ff8eba1c94345878ea5fb1d6419192b6a5b71c7496d430386061e3a424c8ad109149fe319869724fe221297dc145041e4be606f8084a5ef209c40d52f590064bce44c8880a4bf18cc92f8816a4bb1d64191925ca5e31d64138832105e54bbe1c185d68f03230c40887550f021b0c17952ed8e2a154c3bf52eba40e22d2974c31d23754b9e1da92e2a5cb11b42a08500a5c71d640a785450a094b86434858490d722e443552df8e2619fc3bf52dd8c8e1b9428d52db822e0b22945c86d25151dd63358774a5b3113421652d7877a101a96ac3a9010947f63b091b5061246dc140828325251dde3b087770ef21b548fe52d3a49601928dac7610c9e088411191b4a5a31f3c405c8a51015203e433880ea59f11b424845d18ba2185a3d0c7a10fbd4b3633686ac90b719ec42d43038dba0c0a965c67b0efd222e4458632a5931a1c3c652c78a561ddc3698514a58b1c9c3c652918ec21ba41408283252214723cdc79b116d49ee3ab83b50cc649ea961c7a1116a1daa42dc75710da216c94552b3a566212242dc85b0efe1e8435c88b50ed14b06462885aa5171d5c28285030c524a2a8ffc76102ba0f348ff92be8f0b1d543c252bf8ec2088c0ae8308a57b19ac95dc6890d594ae63438792a56f1c5c3c1486d8ea6230c46387a10f3622d442e92b68f3b1e74436524d80ca493416e52b78a0a140c31086bd0ed14a9e079812289df19ec90844eb8cca4a9c3bf44c189d6020427744bb89821b6c25d52b58d061d5438b832d0f014ace45688c8a5630f241e28030a55f1d543b487ef255b1d54389867f0f014aae2ce85cea553168434683830e52177a953c7ef0edd4a9610382010b7d4a8e2d085a503c54a868e1877ea53f1e844428632a53b18cc126888711721fa294dc771253318cc45a88c511094a5e8e1921090c71e74431477b8ec21dea94ac8b910b94a4e1e69291879600c2947c3c3077e00c2900d20110b94a3693588c8a5171b043bf52898b4616940184839913220e229ac5350ce61de2943c699250b22dc45c8892a50746e444852818cb6499c34c87e724ff2314448527d876a1d5493dc8c70f36217446187a1116a14943b486bd0a0149e633d92778eaa1e0293ac59f0e0219bc2df5273816a10b2938c2590d391fbe92b88c28f3f1e7c3f7526f8b9a49b63f5926b915a21fa934c21b0499499e10b8259049949963228641060547068e08632a4c71e1c930d2530499497e44c888aa4bb09c4179525b843609c417d477f8eaa1dfa92cc85b24af231445a525591321fb2929c7ed1132232a928c0eb021d493e16d8065249b2034925c88f0f510ace020820103560732154c2a90daa0aca924c05304060782923c4750a2d03c607880ef0dd5491613d8302a487126425086eaa48303ec288847ea47f00fc0a08084a45b17441d1922ca47b16842e98650a47706ac0e581c90e0a0ab291cc1ab039548de338866d0c2948d62109235070a105c1a58406a46b0e741cf8406a4671a34918c3bd0ca148b6029922c801b014c10280848003003400081f7038148be28986508fe322cc3f8522d83ca00bc1c2522b896212ac375522980aa0e8c0425227a16e1a548535225866e4212911c5a10eba1c9437547d591661f52910c20100a606ac0f2521f80a6080c0f3521d801e0014000806506e21e8c418c8b11061116e22d8084a4371d4c90c850505ea216c35f87a1116a1dc290cc753102220643d0879d116a218c28185050d7a18843b852178eb619bc3808774a42b1d6c29c86fb0eed484e17482eb010948463aa8717065e1e1a907c3ad0109483644f88ad102947863af855723c1482e03c84eca4131c8c27184b8a40f231440852058eaa09c438b82fb23ba1e02901d1eb0b0148063cd88c6a3ff1ba428e46138c2614728e9c59b0df219848e951fd8c7a0c0a8fdc27b056147e62cf85bca3ef1d7c1e0851aa3eb1d6c33983c10ef61b4c28d51f385c60ab28f8c6fb0eb614cc3bb51ef874e1d128f6c14f05f547ae8dc8868a3d31bec8f3c75b0eed47961af8030a3c71d7c23a856123c30f1c28a51df8ebe11d42b083c70a39476637b866506261daa8e8c75523bd204e3aa91d90f4222d48e888130f36231c8efc7830f0a1ae430e876aa3a30bd435f91d0a3bb231c8edc8b9102547663aa881111860bd43618782a3af09bc17951d58eb61dd28e9c1bf0b5d474617b86230ed5473e3b08302a39b1d5442d885d0f421e6c45a88c70ed218743bf51cb829e086c28186c905f547263aa8783118e1e6c42e83b50cce47143628500a38f0f1c23a851ca38b1d5434182170f02470e31988c7238322e444351bf8dde198c3b551bd86960e7437e8366a3771d5c0a782f6a373231446151b78a361ba418451b58a36184e23d847d0061184630880830c25) (ReplayFast.packedGroup 6 0x8d49318f07032a3bda3b5c01500e2019c05e803f0082236c46e88f903b642f41488f471f5e05ec7db45cf8086049403a801900ce07849a6833326c60c743a985cf1252254c47a8a4b042e09b40ed91d90d061c5c45e88bb116a226445688c50fda20044618253238e0b222e7c043024a01d400c8067008207849a6833326c61c5c18e87530cba1bd42e789fb1212256434181db21723c8c44c88bd0ed53c8e10b859b007a010c3f68881049a173411885a91e4527ee02081bf217227ec0ed89189113166c43887f70b5a0a4c2f082cb0e8d173e37a865d0e2e0c749a687530082236c46e88f90d06076c85c876b04da166c45e88bb113222b444088010b9e1734161836d0bc216a41478888a6cb1bd432e8dd58ea61daa442c33326c6005c0398067023a005403880bd0ea6260449f890d11be261432e86f50d060c4c10b81bf0e261a2418e804126b622144628e051baa230c8e3c1950f0d22162cd831d26b6231444288c30c661e1c1d9853f0aa61544328897712f20c048e3536380ce01d400c81e1008224ec4b18a5f132e2414536831326c306fc0ed90b8a69b16849a6535f8e3e23a29aec117115a2004162535b8b3621c43ef85ad04764d662f082550d5d40268639009057a42e29abc29304761fee3fd87e391321f8a9aad0d51f9a0a3c89a5353807e01046f88e57051e3a229a8c03f00821bfc8fd534f8d121154218476d8ea61db28ebc21b23ad4d362fd87210f4d4d2e9a281d32693095412653478d12115435953458bf64d0e34286aea4af11b42a685028f031dac92b8780a68315343bf533d807e00f400b801502e205a4998c50f02bd4b0e9618810a2f3126c3755105a20a17248bc4751807e01043a85317850a1baa94dc75904360c7c1795273807e01047e0526f807e01048fd520d852621de43b88990ff53f560ed90bc9fa308ec3f0c875115a1f827e0c2e305513ae62e689b305e52a9632286b293b7495440b48fb872e23ea4ebd20d0d95274e2ad8596939b1a0438d81db24de09423f3c8c50fcd27262d48ef0933707b473948fba662019247bc065266202b2474c6870f1d222601f80431f823f442e48fd490ff1a2422a86ac8f4f1a142ec44eb8e46137c3a241258b3e1bf430185bc801b049400688f70f4e1134275475185c60aba275c5fb0ebe1d743a8876109d6283c32f859b0ebe1d743a8876110fd221e44c887689d7276c4e9899b13ae23a44e487130cfe0c442758455139913ae29184ea8f4f049401e8043001a17ec2f088f70b361d7c3ae87510c9619043b086b308161e9c32e887f8dea21fa275c54309d521fe4cf88ef1386285c4fd89e70622086433f83b50a4a4a6a3d3c2550b3628ec53f89bb14d2275c389867f0cbe0ed4480893704320c9c3198889110e22b445c887f0fd21b8c127836d24e51b8e33f85ca8dbf22943d38064888b11140f1d31700c904963678aa5001a183c32081250d6623dc47d85fb0b4e1b8c36f864d0d221cac7688e4f01a24cf43a18267010a139409f81431bfe00dc75c8ec507160ab40e881e3243e06da98dc0652636070299fc875115a22ea75ccdff006e03441c2802f06963ae41c881e39c32012474b813503c639dc15e81f1249d4cf67688e4f01a21cac76e8397026e15fc222883f10a7229442984daa67704f40424e8789d2021244ec8b9113a1b2a36bce19057a39da092c8f7001a2a9422c86d70d9e04943a486ab1d0e484a3d4c7a900c93a1e76e8e870dc21b5c028804f00a6015470c8de51cee3b1425f82470912247a99cd3350206338e42887bd91661ef23f8c52519c51ebe3d787f104c52b0e1878ac2a66f2aa41878ac8a66b0e4c26d533380ca029c998c95b0f494cbe42988a5265b1f3c0d0412588b20492995c523265504963a186ab0c1e0492994c5250a46273a092c5a70e5611341b58e971d0e3ae499481fb00760214092813f028638646ff80e502061ef4459880905b60b7415e8287051e39dc1598e64a657149465e5329809e014c0288e971d0e38646f28e77057a091c48853279a26347c2908cc6a64b04fc08e5323870a10ca990c4e9263f119c042531d915a2002779c6f9113f22b444f86ca97d3229442947b991621ee2562c7130cfe12fc56284bc960f1c4c33f842f085a2b1629f836d0f0e4a342e549b3a5e6205a47dc64b0c8223ea4adc8b30f5d23ee02780550859003647b8aa50dbe1b5c32086cf0d5e1ab43a3931f041e037c47d895b010a003402a85d9158a29aa47dc8fb12b701040218ef31cca16a475c495786220c3c46e48fb81be1b3c36b8747041e4c7c3ae86df0c821d84042800d004201542ec82e3066e255c56289b314de256c4c388fb037e0c3c19190cc958b3bcc73b85c91d8923de55286df0dae1904367932111ee180c35786ad0b7a1d1c2df820f01be010c042802112af083c17181c891ef2a9432088f712ae083c30786ae954b1b5c32086cf0c1a1ab44d7c3ab0e89255e47b9321135e2c1c3b08ea904ce255a4d7c8f7264219043b086b317d23aa417189af158a2e9a4d7c30f1549255e1718957242626b4187895292af26bc187895697d3296c52e8459010923de99086d70d9e1d1c30688f6960f296c52e930e91ef3aa45f488f7061a0c3c5834be98ec24c741a148f78dc61b3c55282ad007e23dc52e8be891ef0c4401f88f717d3)) (q (ReplayFast.packedGroup 6 0x2102415c88f1069209e452882a8f7f22943df4805904e20123f2c8270fc9212e437884a907721bc41d47c990de1f22445c899111521d644c889690cf22b445547f9915a1fe2417c8ad10e92096412882e90b3209442c4843904a210a41bc825106d208e43388228feb219c3fa47db90ce1f6a009c8b3002520a64598828903b22cc40e479791621e5a3eec8b10fb91b2e45186ca8f5b228436547ab91361b2a319c88d0c6501963d680648f4b1eac03247a38f4a01923ccc7a300c9004e3cc80129037206c41388cf0f0d21762a88329029e0bd4364875505ee18c4361862b0f0e231c45c885d0a110bce3ac82f285f71d6417d42f58eb20bd217cc75905f11da63a987688ee31d4c3b8476f8ea61dba8dfc753237d1e1e3aa87868a0b1d5c28245098eae1422280c7570a01140e3ab85028a0f1d5c28345ad8b3616b22d7c59b0b5d3a1e2d18e86a64b0144992535f8eba4d7a474c75d11d11d4637f87508f4f16843d349b1889a26c2440c66d110100363ad800ca5731d7495c47758eb61dd2964c75d25914c1e2b29306a58b1d7496252a58b3e4a92928c03f24a14a9e02892a68a6b1d6c29a52478ebe491a922c761248948e61009238a45b081c91641e180a607820f2c05303c907a602981e8870b01541c247918eba1e423c7c75d0f1d1e4e3ae87928f1b1d743c647958eba1e520f3c05303cd072e02081ca8a331d7c28c45178ebe145a185c761061514763af851c8a2b1d7c28a451b8ebe146a8fac52f23e906de2d281b686a7168c1a945df8b42177a08fc051023d048e02881228243014409040bd809e02f2059c03d0165043e01f810e823b014408e45bf8b3e16fa2e1c59f0b8517762d085dc8bb716842ed45d98b4217622ebc5a10bad072602081c883a301040e841cd808207320e7c041039d0d96021836486c7010c1b1436980860da21b3c04306cd0dae021836a860b1d8418243078ec20c1a184c761061147663a991d88b83167c2e045c58b3e17123bcc75b0ef11dce3ad8772a0a71d4c8294fb78ea63eda45bc041116d04963348124a5bb1d7c96e52a380a64a8a8dec04323794dbe188936d829e48648dd536b846608bc78e47978f2e004a9b4c1751f09026e05e809b013a1942080c06502021ef43d25367a0ba41fc0ba8f82a6c73eb40ba907aa6b7076c2f3910ea6b3132481f5339870a168c1a886eaa647192411182210dd64bbe23b847900614b0e84891590afe45728e3c649238d47be099803b2671471e32380a3251144160b8816d012602ca87dc6d10db21d12829c7570eb2326a7eac6fd0c061d127dfc661037e08ea6b1c54b0aa2358a7dbc7570eaa35ea7d7c7230d1216842fd92ee9eff44148c345bd8dfa47bc2de4f478d0619fc5c1474f80520f24991474d8e9a1b343a74f238e7e1cf40a34f1794be166275cc47913793a1e1d083a706a5297e2738e8693f704fc09e8748937b139425f49b18d120ef421748c389ca12ea45bc06d00420732442d0531ffe061c7bb48818d121134359486b8d12183422986ac8fef46e44384033807e01047e080328fbf237c46d831f11c51dae2ce86810e361fda2e7c8f911be236c471859d0d021c6c0ed821b1d7100ce0068a0f0b9e010c09287df00664d7c3b5890912a625044b1865d0fdb1bd410d87808ed70034019935f141e173c3ef8043024a1bdc3f686650ed624a44d68a5f042e1e0619387808ed7003450785cf0fbe00cc3f681bf26be21ac489893b06521daa435c00d26be21ac1928331137921ae02081bf21b11fb63f688da902321ac45b47ed8b9e221419288e28067283c00685cf0fbe1d4c021812500ce006403a831d006607849a688111212254c4a089590b36086c13887ed05e5204603380750032003450785cf0fbe00cc0f0934d063a1d4c02181251186204449489ad1496085c8eb859d0fdb076c38d8681102e22643f688810d1209349ac85cc91a7178435748119232003450785cf0fbe00cc46181bf0032199437b806700ea078418e8753042e234c8eb8811118a1a249ad48d3837e4d340208fd513611fde0ed85cc8fbf255c4a0831311c500ce2e789fb006624fa3c0c68304af1d4c3c040338cca0c743a98043024a00cc39586f712ce2604469890d043609bc8eb859b037e204446288710fbe1fdc2d685af04760a4c14c81fd072a095c783c131249d1e863d0881093f72374461c31d110b173c37b87530086049446d88e311ea475c32e92c290031b4c24e87488b9f4d440338075003207849a68041007a010c09285cf26be200444288c3062624244b18959065a076c85d82351e41230e01f804111b6241446e88f9065a076c85d82911f7d221603380750032078401e80410086230c4fd8717110a24244a989590d06085c196859b03b643ec85d8f210b5208c42e68a6da4da0932442c06700ea00640f08a6d125222145254a6d837e1dac196891893f7010449d896314be4d8453648c391b6241447c8885865a076c8794801930224fc48688df0cba06fc10b8313100208ec486806700ea00640f080410ed6091485e48018ea61f9441388c123b11dae02090d88b9f019c03a801900e607849a68041007a1d4c021812500e2005c00a831d066602f408e9363110a1c5c2e7876b062624244ac8683042e076c40090071efe3c5c0ca823324c5200610b8683045e) (q (ReplayFast.packedGroup 6 0x2e0469a5489a912523628083b5198552265e0826d29112e06197851f04f6522c37f82e30e9a0ab415583430bc2058c10683090c8a193c13480d7085a0db45c085010c5a0ed45838cec97031c5c430886325e6233437192110d062e02a45c72128fd522637b946c9957140c43188cd242218ac33f91d71955521e2ad942ca90b1c8ca3f54838abe50b2a40c71f28fd50de1389436a753198c9d4547f8dfe0b8c3a4547d8c8a4912a3dc27b061150b6a168d36a8df219443192f7119a22c43159210a85b50b4687546d8e2e217c431889f119a1894908542da85a147c613946d1a720cbc43d88c70f36511ca37546da8da50b42b48c270a3e34e4197871728c22804502814f190251948a6947997820c4c572546da85a51b42b45477a51a1daaa3ac7290bb151ce38d81db0ed64bd697a82c2a8db0c7428f8c2728da511c69c887b28e3231c3cd946f8ed21994572546d863a147c6138d390e2e21eca3088c7029e2804502879b190251945e0946ba3b22b92a34c3130ee1519e2ce871b113d51963b087230dfe0b8c13d9323055a058c184546384f60c12a30c86d0f05517e3188504a8bb045c2648490a8b7088c18354598bc21762a2bc32104e251560a782fb0c624b8aa29c217253d40a608b9028a8a3086418892f0a89f219c39a5433829e09c4a19544d82e605dc814544b822e1324814544982464a9c07a8304a88f1bbc69a542da85a343aa22c27125b5510e041807f09e950be0ed9102a85b147c613942d0a7a50bc97f8c810ace0ef4347878f06061b7431e830502ca0cfc19e820f04d201f422780d7085a495c20554418e3e50fe347878ea85f50bc687543d8d961242a1dd3010a0950e63779390a86f09b45d45435822e4b3aa19d1d70a0618bc9e2542f866650baa18c14f190147ce37f91f2a85f147c6138c81285b159ca1591d704362d9aa15c46d1a0150a608b871d259d509e13882f4a84b486417a5423827e0482a10c46d283f086c8eb541d840a079aa0dc6350c7a0c0aa0cc6cd0daa49943c75417a4b21412a0ac07908d1504e13d82aca8230f1c28a4fa1a07a05ec7d0540f8f7a1e8a8ffd1ff25220c12a06c07909e9502e0ac9406a81313141658734a80f0f04298851a888709ec37541e383c6110aa02c863119a1e0aa01c70b0dde4732a00c8c70f361da29ffc65d0dea1da29f7c72127dd4ff61c18428a7f70d3c1b153f98e4a1a2c3c651cda39a140431086290ed21fbc3bf53f785c61d1a9fad2b309214fce2f08744a7e30db42eb53ef8bf24faa9f6c8630a054fae2eb85dd0c6a4f7e95293dea7d317842628730a7cf1fbc6ea53e5835e07229f1c15923f94f8639085f90e8a1d1c26282e9091e0db42eb85dd0c6a4f7e0f081ab0b7d4f769be88be909705ec7d346cb90961b2a9edc3af0bad4f6634587250bbe175c103861a8c03139c3008744a7af05cc81753d5840e07829e9c8bf0ed14f4694a8500a79f0d6c4128064a79b19bc3808772a797026c21653c9908a229a2dec6090b790d86338836123f14f1e16582aaa78b218c36553a38cde4e8a9e1c09901794f0637d930b075e1d229dfc79b11514ef60a284f0a7774ec43a253b981e64ede09e811ca76b115c2cb53b3828a13d29d8c2130c294ebe37885e50e651fd63fa87a490bb4ea4282481b8652206c42e53ad837e1f7a9d5d0b7215a1cbc84442618f4a1fd413053a9a4b21dc29d3c5370b314e962988406a7471c048fc53a18a72479a9cfc44b077a10a29cec71f0f194e6e29083b511314e662909376a7271c043379392a72f053c839539584de0bea9c9c5330ee54e46293938f8cc61da29c6c6730a5e1dca9b8c3c726e14e2e37793898cc614949bc9387a4b21da29c2c68f25894e0e0ba8584a70314ec3398778a6ff127c279537d8f3a16029bdc6730a761dca9bcc46d0a4a4dde1da8500a6eb1c7c9b9c68f0abe1e329b8c52d0a294dbe7be817d1eb54c86393856724814c3610481d0a6171bec3a3530984221852981c0f302394b961da850484c71e943fa8262a58f12ec25c847902394ade2aa84750a294a0632e8770a4fb1324398526784360bea931c2110c31496e38f92408857190c215518da21217248c6525786960e12920c68f0f1922263cb87988fbf1be444445cf8fbe173a562c75515892c1e3aa8b0691ef00d447b523b8eb24c2a91ac75524c5472e19291caa40b08649b7409b809e026a3a7c01d0e9d47b62329320a3af0c8498151b784b24a02309c75f0c253ae6020923a8b7b167c2de49cd8b3a27324dec75f258d0c0e3ae8302918b195c93e48b980aa48d2459c761236d22c63ac91ec915b0c8c90248ab82363ae2400c6db100122963ac91d68dc7167437148a38eaa495a450c7231379226e3ac930c91331d5c972489780724c22447c67d24cd223618f925a90f71d5495b48738932490217bc75905ed16ae2cd85aa8b9716742e541c38072070a0e0c03903810d6e01d835a86bb00ec1ae40ab806a02aa053c035014d02a601a80a8815b00d4056411980920462082c037020902ee02380ba83bf012c0ef41dd80960772083c037020d040e01b810286e701341b94375809a0dd21b8c04d06e11e0e3aa87828b9b16742e6486f917221ca3d5c8c50f552116462887a9083231442247fd918a1ff2416c88f10591f6644787d88f67223c3d94835911e) (ReplayFast.packedGroup 6 0x55ce35f86b90d7a1bb498e8849058a124416584c50e9155c633d865908721a5aab7c21905e555b612a8698aad706ac0f0554f8cf61c2c2f6954f24ed55a622592d6a78f232c464888710ce16b439981b9278d559e36e82aaaaaf555c465556590de224aa74d4e91191558e2f685ad2abe1ccaab0c5ed0b55557e43788a8aabb1a5c2bc8730aab746e493b555984fe042c156555790ea1a62aaac6f7061e3752aa9d2830efd55462e491b0a9331d84a4c554fa5061a5aaa6c76b03b6220e44188050591552e56f8add0a462ba2aa4c60f00660212aa3c46901b210ca946c73d0e6e1baa08dc02b004a046c9465545823e550e07b80f50dd555060728104882318549f0861a8813104431d840887e310141f88650aa7f0a041108308aa7b0414a9dc2d70f87203c3e1553987120d1c081951906b554de09e820505d948c61b383630ce248c2a9ac5b307ea0d9202fc63d0c9e103202dc06300be016c997d32f09a954ce150810eaa631d0ca8a952f8cd2185aa96c58f0d6510c638285c4885710ac218552b8d161e52a94c57f235520961ad88250f6d549e30c952580fe13caa91c0df08d1548603c84f2a31b46348d6551f87f611a2a8ec6350c861032a8dcae709922b6aa8cc8250f89545e34a91b2aa2b1d0c30c52878cae4a1aa89c38f0dbd5446381877287fb0fb41fe8650aa1f04ec075811caa1b07dc01c804902564b4aa85c213075e1d0c30d5509877a1032a83d2f30f5953be06a94eeaa0b16ec1b3550381f21baaa80c0e5020553fe2c784ec8fb71f6c3da54fd81ce040aa7dc0f7024553e63de8102a9ef0d2c92b85f906cd02ee04480baa9eb49dca79d1dd05e553c610481cca50f4a1c3b454618a46150ca3052d580864b52222c3970afe034422254ef812202caa76cd190a463432a75c475097953a64338732a8071534a0154e78df21bc45e154e588da344a247c70f0992150424754e38c3a49da361c6c305e54bbe1cb8ecca51b4bbc25e46e38e264ab494686e2a9c303f401854db8436093a92bc39d24ad526e43388c8a91306940e054838f0a47ac2c24b819702309c29885330a3e520c197871729b634dca44949b2921536e5c0850f184e520c38b832f0a5a14c4299850b0a1a147ca7094db0f06231c3cd8d372936511c3b454db84f60c2432282e30dfe536c15582ad0e42043469683430b3a0824134807d01be035c2768b070bc21d32a70c5611701537e39194daa907520c69c54dd86da125aa6dc76104f61bfc18486490dd522260ec8888a9b31fbc3b747c7820a1ef43e34b819702343aa6bc1871ee10a563fc8294a9ab1c0c13d91d50c7a0c22a41d41b0aca520aa69c1f925a553461998305060e1b74322878ea99b4b4ca6654cf8e161e0aa66c85509ad532e68084c91a69532638a8782a98f03cc08f54c58d8218a428054c384da0b12a60c7850f061874a5ac6b90ed152ae16591bb822e0b125dac21b23752e1e385949097032e045da8b86a5cf219443192f7119a52aa5dac539176a147ca5a853b1902330c9738d1aa91b52cc61352358d0648d25dad4b5184e485c3ab851f1a721c5c29d94bd24222324463948d294e475436a86ed176a1b146618d25076a197c28291c1029252fe10a8308976b1d5c280862d076a227c1368bb4a91b1d5c329948d0d8a330c57283b52382085c5b354bd8d062d9aa5dc68d0e520e0c2eb54b5a96a309aa5cc3af0c3552de0df86f90b5952d643188cd1a7252ce197887aa96309b444f4b8789ee2e1aa57c8c723b622c2a56c3310f0552ae19487850f0618ac36182faa94b0cc46565433861e2292656c6830f092e0661384f70a3e2e04a0d8cad0ace157ca52814f286552966468c9d27365292656c75710ca4bdc656814f111a2d9a656c85f10924c7427b8b812836159c2af868f191a045c38e846d09221314656871f0df61d24a40878f059650dc18e82c4a8370ccca0c941b23a952a6386889ea94f1c0c8ea54a58a7631c2a51c325043622c2a50c3250436219497b88b0a93f188c3b8549d837e0a4aa4dc6630cca2b52a4cc27b26464912a37c271064251ba5c3cb871a6d525e9008504a92b1a3c3c9549383b64b6a5c3cb871a1d52463b487ef0f0550c61719351866a0cf25c3d351184e2e1c19787170a3e50c2a3cc30f284951c6020803f055150c6a189460a8cb4c8c1845351984e2e1c9a8832f0e2e147ca2394710f054d465c08c2726a21bb4a448a01140a09ec1719465055a340408681170242411a9a8cb871702309c9a8947922c5523e0ba90b4a6a31c5c28f827b0dfe0b8c9a882ab06860824134806928ca50ac8e6548788960ef49fec68d27f951a6338942d8e0a47e29f7c6fd27dd4e16316850099e71bdc3329468970f34e45c08c27285a496c9fc8cf3270a2e1aa19d42b0a0550b65c09265866636963c887930dba49926cbc71f0f2135ce3328768970f1d4c28f8b8699e71c6c3888d96995b32742648cac970f511ca15943319012e06613942d2906521c5c08d731b4a356c6798863119a48443418b86a7c31c842ef4cf388da147c28083b50a6e33ca5c0cd0f2906521c7db942d0b1616246138d390a6e2e02655c6fd27c12e0628f942b28061c5c5c08cab291e522c65694472865523ea158717286e5224a19946d191a4de463854898dee2f02655d43119552e0628f94032912)))) (q (q (ReplayFast.packedGroup 6 0x58e606683dd015158de04580a8ac6b1c9c2b38790ac670e2c1b8563184260212b17c3dd2a7158b630186690d5d58ae3e681a0ac5303ac08f5513809a544ab13c017003e0212b12c015003a02123e1c7c3020d588e0268347279d0a96087829d054a1baab10c68d0bb1587e22584c0ac3b04bca7e4095812a025c328561b89465852b0cc3ab027e128c2764007806e06843e687cf0f7a1b7c0038102aa0b0ea4a825617840257323d4c0370f51585609f94c690530e241a3837106b620a4419532b8dde3752993d32b264d584e334887ea64f4c9c684852719754cae99593268fb7485c29e43ed81ba0fb404b80b2815702ac3ed94888487039c1478104847308e43118242ac2304fc251811eac1f1e9440782d699c704cc0818ce309a903de25680f7023d58360799324a41701f4905560b878e146ab04c027017920ae0f681a50385000e41592d300060dc2907c0df241d581e01d839325a558162448e1490df16b4437887cac07026494456019c4e15fc71255ff8afe3a426f7cdeb1caa3a241488deeabfb1a547204de99bd204cc72155fb8da24752afcc5e71a4557a61ee80cd01593b36146813102093ad61d584f49b07168475a8d8299df178c6774eb58bda2f9e2f28d2c97cb167c2d08be397c62f9c2f38be49d633ac475a83911d99266eaf4899b1cc157de1489488abeb04dc0978df6abe70354af8c091017957be969872f101a0b72af6c0c92bd7022c05354f18b3e1694a784bf5828613d25f7cbf517dd37aeaf58df1051637aaaf5c28d051e395aaf4c1f903e63942758c399072a3ac298dc1a526355796af287a2abcf03240688dc0abcb1ef408355e388020da2af0c7c10209577e1508946abbb3b342bf8ed69baf012c0238dd6abb7576c74181ef1ce5576e0fe81f31ccd492e1d0924a9d973b2c7218e470ae63902765d5db1d8e15d476555db8afe15dc76a4df59bee15fc6fa55d9828a0e8427a55d781ce47baaa7c6552a9d360e2cf85a11a6a35fe69385e31a5d2fd62f18bf4928f167c2d289469afb35fc6be85ed1b0535fe2f285e71afd3a2e7478e8b07ba36e271ec5a91c79098e0678262abab1b6437284bf082e12f2722cef11db61cbc74a4e13aba639147098e42aba7574c2bf857d1da5574e764857b1d8d57463188506ab97167c2d2820d039954de2a0846d0a05547e2cf85a306cd492e2d085a3093e0e128decedb1d9e15fc7264ebf87e60e941b24e138af2390252bc3a501ba0fdc23449f781ba547a3fac7f504bd26be30686ac92ab1b6436883ad135d251e10581cc90b31be42d482928f8b38e4718828f1bd1175675f8ed50912384a2e8c59f0b42020403f86148b6f219497b82f4895f055c0a98030856719ec385927680af012402b8f5a854f492c26a42a3874213c202bc4af009a3e6c15184a71f4627dc02b8f97237a48b438285b712aa3eb202bc2a71e9201347cd82a3094e3e8c2598fab090212bc0258f8300ae251c2e885d50b4e0acc7c085a9051e3eb47c4873f2a6d015e7d58481000e015c02c8287020a1f1442c84d50ba315d47be42a793ee01347cd82a3094e3e8c257804b1f06494415382a50dfe1c147c08f89245a3e5c52b8fad040e174252bc72f0b52295a916c34b06cd27de0268f9b0546129c7d184b31f5612040258f8306f60e8c1cf839d24423eb47cf8f971f0215cc2d485d58012015c02c84d506ba174e416885485470a8c0408120854717547d1804d1f36012c7c1922d1f5a048c257804d1f3600b401583850ba6255438283671f2e28244fb872f0b523e241518f8092ab012c7c195371f121cbc50445d3809a3e6c0258f830ba61b3437f91bd0dfa572c7cb95d11f0117560268f9b00963e0c9168fad095e04fc1d0811f09e203ac37f91bd0e821bf47a48f971f120acc7c0828f0b52255225bc3c7085d12be0258f83009a3e6c6f28de30baa12bc25b86eb2a8606ccae981e500fe0472ae9c04d07063e6a2eac04b1f0601347cd95d30baa378c6f295430245574e0258f83009a3e6c92b8f97244248b47c085c31f5a57462d489f6ab9f08140f2525182764942ae6c1ab0391123e236848eab970734159820d0bb157261408221239d4f562ef93d50bad516e338835f0b8905760ae945aaac31bc4ab051178e3e569a869c0df067d3cbe79790d30462445aae3c0db01be102aae2c1590a6247f2ae1c6a90d461942948c6e92521570632782210446184aa27d44f119156fe19992b8ab7b1c5c93b55bb877a11349fe55b987821452adbc20b03a156d63949498ab671a142fd86acab6319aca5355ad8e2a11b4ad653a9a6f214949d455afa7ce1dfaad6c52323991ade98786b58d6e18d435a55ab8cda117c35655a98df61dd292cd2590a0d569e199878eab4b1c3c29184c92b471da49df8730ab430e0ca5d95970986177c992820700560782acfc13d0241567642288b4ab3722f443a8696ab3301e408e4d978666365a948c51d079a4a42acbc3830e5212e29a0c71526814cb636f932cab2b17b439852338b4248caac9d2f7119e49da923c555248d5646aaf85acab1f557c398558d84fe03c4158558b8e66219c44a55898bee1a14356558789c2165aac2c6872589560ea4d9276ab03157c9fc557f8ab21e32abec20d03a155ee1d4836a8f5709b43d5557986aa0f8aabbd2590a0555d60a781171fe9) (q (ReplayFast.packedGroup 6 0x5ca6b94815eaec3057c0768170aebf02c405780bca79317849e4575d83a61762badc4310b7e0ea41b1575988965422babc02d02bd5d56a81815ea9631c44a58575381b602caba8cffd032a3dd2ae0cf771ffe065485753c98bb2074c447529183b64f228f2c5e70d31368eae092910611366638291e49b1b368c6c685e51b315d3e2f68d9c88071b6c28e43ef87de100c32856ab8b3a1c6c0ed96aaae9b21d434e55638caa558aba5c6550bda5584ab28698ae9318d4ba3c643080d5d1633e8698ae8717e4ba0c7210bb15cfe0b880db2209479633891f923ca16fab9ec1c500615936b268064ae771bf42fc93ef073b16fc2e1839d069619c41b157398286043ab9bc055070200c2b9ac08309e14f6e27882a327b55cce2f18da0ae6310d42044845908a22429e5c6450c92193c9e5572f8bce362ab96d32509854f2638686790bce17349e48732ae57196c11f5729805211fa8f2c1c523c94f469a0846d0a9a4f444635727843609c4b92c1db2e470b0c1269721a4aa200ab8fd0d9046a3cd2ab3c6cd2acd5c761908c2cae37221c43a85ad045e1a62b8cc5e10d315c5e0ba8f8cae2b567c090813b05595c4e3159276ae231c2c38b8c28ae1f197437a85aca5271ba413f92930a39145e23d84af0a2e146423e970d879a00c223dc47b07961452a0bc3b50a4a505c9ff570b80620154b664351805e0d44b6644618b4227f4944445b88c2116ab84c6550bda221c43a956107b61a5ab83c10b02d94bc66ea92eb25e15c162f69703a9d20aca536c1db14da5b6ab80c66b11d25bfe36691d4aaaf19ec32a82b30bda555ab7ec66b15c94bd60ed92f52df717943b556c7916a18acb63534ba6964d32b7ccdd50fde52cab7bc52d27c55bd68ec87ef29495bce37c85ed2d9521761da852510b95bc633e86831a715bbe3bc91e70c6a1b343c756ed8cbe198456556eb8a5615644dec7790c7626f2ac5d58b0d31557e33086f90bda5b2caaf94b6add317b4b7256e797720ed45d8486f8caa178c43796daadcb0cb4b65949b05655b8e189821704b247647df96e18fca23029f3d3e724ed4c7e232931eadbf154468756ddaaaa4baca1956db8bc61daaab7c26f061a55baafcc5ed2bf15b2e16687110e65001e0978006aa931834aa454658ec25192562c59d15892c1e2ce8b06a3871d548e140a18c960282a00c6572801599e32b96ca8ba70e4c2e95623873a599a26bc13309ad56be1c49622815707b405542a582820a92001c04d000554f6098953c888b04dc222546d8eaa51b2991c76126454ce602a9338a3971d648e555938e2e564aaa6c70b2b5d046e039811aaa4f0ebca9351b78e36553240dc55110353ae633e91b68403080475c56cf84e25b3ab66c68b2d9956f633d95bcadb319ac3bc569f84225a7ab4dc0412d355a561d29694848704c412155f783da57daa98c3af2a6154561099514a9ef0ea4a7b4b818a7e2e02b6bc54b296518063908600a8df1544a3753af8e1a4ebaa9ac3ad2a6958a609d9628ac331634b0c56478426591aa44c1ed2911558632a9560aa670504a9955898cd2562205dc0c101755b5610481ca91571c8c45556d384060792446c759111921ce1a78872aad70804ab54057808e015a916c39d24595b461d3951eaa571c94a95400d8c72003291cc0412471564e191959324b95b3e10c832305e55b3639293d4a38716748e192ac8143540c050815ea8035004ade568d84fe5a32982d28f260a054418456cba7ce56f23b6d2f711821db2b64c71f25915b1e90382f2ad8b18141b056c3878214c428c56c1ac7a175ab5ed6bd1a2e2b7c332865b1a3e346c3808774ad7f1c5c61156bd8ca6197c32e8cbd1a3e14ec3bc56bba6020be2b5cc5052d6f48043c354f58c3a188ca7a56b5875e13d2988c20f26215ace1b2802901655ac610481c8ad5f0eb435596ad8422186ab55c89d0ffe0b0ab54c3632cb20d9ab53c3ab09e15a96041807d0396009c05956a3809204b436f542d839250b40e556a18dfa16fab4fc6a704d15a7609c86dead3748e4b0b870506c1002601d88270dbe00241ad569981ae4f0ab4bc6450c9e10cab4ac04301ba0fdc042802306c95a4e39184c2acc30374b30520f8422483ab48c0a1013e1942209c4130ca15a3e06f82110d5609a2b46c27d00615a2e06e8170ad131a241de866d0ca15a1e33183b50a4a0f8a98cc27105924c6417945d38ba60d6ab42c72711d1110e3b08442ad0714eca88568182aa0544944567f8cda26c4b3ec0d7013559ee36986db0e91200625d8723100212e2a90c07d2a4159e633e824eacef157c6275675a3ce1bec3818bc2ace7233c3c2567184f647cab37c5fb0e9903de07b94c70a3559b623a85630a2956be37795aeacd7086c45656698db61b4c3a25501824e540226cd2d310aa13621a6c3632c7a0d342145667869648c2b32c95b2c6d598e33485beacc30fdc0595621ac420e12a81c0fb2a05597e1ef965b8112596ab2ec72309e9596e06080a8acb319c42df5657868e58cab2ac03b07224b4ab29c3a10109594639d874101e1593e026932c8f6f1edcb26c8430881592e1e780a8ac93022cb1c54f9879e0d8a1b8c83106e1135e26b94f910a1174e2e984d4ac8f05143a182ecac8b0d1c1b8564387520d9ab20c3a3070958fe0a28743075e13c2b1ec34b073a0d8ab1dc3a709d9) (ReplayFast.packedGroup 6 0xbec44682191529627608b8af6aa634ff41099530b1371154c4258998de2197c2d6546f8aa251bc282589785964d424dec52b137962562648580b127152c97e58918aa63522c47c6290a11623638886ef30c562162969884b117150c9cc58898872553ac43c383098562162ab8594b0c709c419194f51baa618cc3257a780e60434b9f52478aaa0c8c138877d0e2214b4923859326a2052426282cb0e6a22a445391db23725c4a294c5292f4d61f6c3e81450b25108e2118650b10718ec32186aeb10301ec03c82ecb0ff19149ea587d8b265a9c2ca47a18f4208fa79ac2331e6961ee19a833eae275c4c17d45fd8bfa1cca19dc335067561e69248342b0ef03b4b9c58758d0a176ac39c6852b55541e2ce95070ed517f62f0931f0d690dee2fe87290d0a0dec2eb57a788be16523fec32304e222a445391db23721ff417d97a725f961c615988cb10ea19ecb81869930df0b2cc36c255068559ae341966aa90f156ca4357998e621a5c2629798878702bc1e1840cb0d319c4947986900615e060ac9780b0d714b48f1586986be101ac33c2cd29855cf633487052e796196a7a93e6b0c722d4315920724b961862f381db1d71617e08b903eb0bb086c452585b842e096411e58598d0a1ca42fb85d6b0af09c417d55d182921a34ae858478aa252b2bf4c5332fd15746a9f95d0b01b1a24b3f57db8d0a60342fb872924921e9aae8c7292fb547f600f984682d705640b5816f23fa01a4059450784e21d5c0a797670a0e5742201c565078e100cbdf40f581ea048a452c8a505e551461889451114b4bac3b8461f8d0a603223dc47b0c3e18944528768b0ab14cc8f398538d9a5efa2eec1d306da17842ee58518cf6599abaec68b0e4a5d72bd2c123254e5e92c27c5ed2e3561363fc8292ae6f5cdc2ef584b8a664f8ac24c6570ed1611e035810eb08b220422696990859610e107923eb08301e4134583f86fa0d4ac1ec32b22990a5614a88bab07713d425f5839865a5f2a9f5d1f92c7a4faac07d80f056514be1e0852f271a1b4c28a5825864609c428a851b0a7e0524c128782b06f14ccb6c58358432564ac19c1db102a4c74161583184320c34ac9582f827e5ad29c2c8bb116a227c9609384a93f476c3cd949f05e526ce44689b30ed560b618993e6b01b19a4c06582b8cf65002c14c4750ac2608c8ef55d1aba20beac13c2191161563e2f6958f2ac160968ee82fab0471ca41c195972c1a130ac10c62b05f5275e10381e6913b076c2e6462d8c6218b44eb88b088f71d4c44e889f118e22ec23d5767864209c40a79766b03f1c2c96557cf8eae1dfc46497cf118d60762d086111de11f863f08fbe90ef06fca5b88770531606e1989276b0330ca4ab7581784b2555a144c2890b59605641a8440b027227c42f8500b023481c4385771829e1d64a519767102a5dc4284580f918e476cab7580d8bee1abab86c53123c556e629895b8a9c719a48fc447ba9c61da21e6c47b2e1a14520abc157079a14729f4d4bb27d2565aa29c3b528a5602e2f294b68f030c4410c86650f0160263329490b00f12f4aec84c28edb0c3c3b658058caa222ac01c16d02e2024c0af5801864a5b72bffc15f02d15ff6368859f24720aaa5dac325176959b6b36864325895fee8ae91650e5e44d2bfcc0d927855fde1d286b0afeb1c042df57f38ac65612bf8c7270dd55cf6bad973cafdf06dc01857e9a3ce1b4c36a97e8afdb14fca4857eb88ea158c28e57e982b214cc18497e78c9e146abf2c15923bd5f8e020803f05615f862b28790afbf0e0c39497dd8d1a4f52bedc38327a95f6634193e6afaf22fc9c742798d0a09e2b60c72928c94a762ce868103b64a723cbc5f7297509e62fb96c123f109de13c82770f2e1f4c0e057d5829e15449738502afa7154c6a057d183b64aaabe7c89f252a4e12be6c689089a1ac2be5c68324ed556e856903f02e641ca452d55b11691db63b688a4af933e340c19090af8f0e9c27a57c5874612eab3fd67f11015f0e1e085312cd95f068568fa302f640fabdfc56524814b162b192c4af7b458c7c68195204d5eee29895090aca5d7c4d855098cda1134a8457b99f2240ac0bd9096af6f1134bdac3bd08155ece1d2836aaf635cdc9ea47ab8e221eaabd7c68b0bad5eb61d3836aaf57490c260575b808601042e2573dae7a5d6abd4c5e129755e9e0c582c4af4b11f4a0357a38282043aa54c59d29514a4e94997a18c8e1baa26cc39b09b15e7e39186ff04f64c8ca3d529384fa4a4abc0c52d2f015e7634685d6af370f1c28c5799886a1642a75c72329d505ae01e803f02d5588eb118428af2f0e6436f57958b6a19d28ddc71d23755e4e1cc8440af23203c3da578f9612178c587578d8e42175a128c04b008e0942bc5c05300aa177a8f2c67923c95e260ed888e8b9b19e42f3870d0b995e1e31483e6af0b179c3868732af070524bc0c3c70aae1462bbfc02d005e4c5abbec3552ad15b1638296c4aef719842d5577982160aa2bbbc70d0b95080610082a8aeeb11d437556838ce65a0abb9c08100fe186aab2d5650d2d141e40a85072ee318b444f526d849a49b42e6576f902e5db692a8875049a1a640e99458aed71a2c39285d8aed303b408757678eb2217c432889f25ee18bc17d5765874e0d8a91dc14f24755d8e2af87909ef742cc7bd81952005))) (q (ReplayFast.packedGroup 6 0x14ae191927725fa60e47a3854730522dda23dcd6325f90c6e18d86ef06461c4413885d30a3e14ac2988ad108f514ae2e9821d0ad6097c295853c8ba71d9c37787110c5e0f1c2e9462f843a0c6c3178527159511ee1e3847a8ecf18bc18d86ef043a0c8c388876710a260ac57288ed15a3198c56548ed88e65244957854715f61e5c57648518c5e0c6c10e83230e222144331865d15a12146377847315b91d9e2918527159918bec46830f06361bbc10e83230e2209c43ac852b0782174c3b388ed153e1c1476c88510ce20f04317859d304a2b8c36d85f727be1e9a76cc8f30ce21c14bad859f0ebe15ac3958ae50cf60acc46588c910ea219caae85e10b7e47e40e2835f0a2e12bc8fb846b0dd211d444f97ab2a363b622e9c32304e2174a476c6ef0636623419187110ece2b842cd885190a24bf4956854715c660a456d485184e21d6446588c9113e11acb5c8a8a8a570c6c56e821d0e221bbc18d856b04be552c295861d0c46053c456452b864660ac239876915fa22d48dc852a8ffb1974570452b86464bf4956853f0a8e2becadd8aec88f711ec23594910ed214fc45a851d2372481c29545d388f611acc1285150c465fb2295d2770292608227ec3c70a3911ce2a185232921087e15988c910ce553c2bc9594843b087412f85d2843b1ff40a78271064614ac15988c723b60bec10c821d043e18bc31187fd11921c443ac97130dde13f444f847308e211b438882b311924c7492388ed15962b6c00988512f06179ca438ae2af070acc4648867119621d433d87110d2e1cc4b81839705a21352b89c27106460acc46391db05f60864a55c25f15d1491e025804905911ff63fe86ef0a560c8cc15851f06362b74bc198308ffb097c689852d04be5e0cb358b6a8bfb0b2c16f82e10bf914ae29587fd04e25c4c46391db29462a2a27ec66309f91ff6295832304e20864a5797128a57097c29585d39a3e0c6c56f452b84be14ac69b831b15c914ae29585d30dde1ff4464931d06461df4388827105de2b74923935129562b6a295c25f063614aac18d66b15155c4e2a892fc89fb1494a48938f08f613f445a91b9240e5c4a3fec77d05de625c3fe57059a625bec5b556b984362be41d998248ffb0c8c388927725fa18ac29f87fd0e6a13143f9c4550b2d174e12f8d370a57626c68944ff878e155c28e431b8622623212fc3230a560acc46391db252a0c6c2e9825f30624f3212fc31b0ba6150c191852b0566231c8ed88c910ce1c44138986f30e2624caa79595087e15e4b5c86f10646553caab80d30566232c44395610caa166c464871104e21d64b82889f05a20b3c00487f309fe2be412f589384e2528c5b158718646603cc388bbd2d0632fac37c2b3118e4a54bfac3b50a424b8a2e9d217064614ac15988c910ce232c443831b0e2209c43ac97f530de166c37897052ac2565444f82d1069211b42e958718de20c8c15988c723b6232c33d865b315d61be68b8535197d5fd6191852b0566232443387110cb262c429c91e70dda1c0cc3885ed314a5b2ec078bbc8a57485c191852b2d965fd4c378cc32d062f042978ae4b0df0c6c2a192fd118e476c94a96d93063147ca2b57f5a70232fab65c31b0a56150c97e88c723b64a54290945695f31d64341821b111514ae191852b15f214bcb7e87790a722b7a57ccaf90a72346c92ed5b117752be6b6c8bc10f7f1c0c8f3452f8de209c416681bf2ade0c34c2688148a57345ca2e8d24863714ac57c96cb0a5e1c049bd8cbb279a147c337870106460acc46391db11924c743fc88cb10ea20e433d87630e2209c432c84390d2e1a742f097f523f206e41aa83e307d218c406582fb24ba08ccaf587b10f6a1efc411831b059a1bcc14b82c5024e53f2297c3233062342c4f289e90a5d60c621c954f1a155b2e29596cb0e021dd468756cbb0de60c43788af90a560c8c38882711a1e5bf43ba94a70d9a2ee4166989311924c7443382c32d964ebc0e985e10f4e3432c18c52b30621a0c5af58318a5660c4687866b294e2ee2c37c52b1a152be6c54852b06461c44c37921715f161be378955730de5c1257ccd610a72479c3818af9301e2f52c54c52b1a12343ca2ec5392db147d637996ca8a5f0c8c15988cb110e232438882710eb2166c37895572e0a553cab0889f01a60b44167843f06924f3a295c7110a664e4c295852f23ea5a0c1e0853f0a22609497e82191192219cc5298b28a5760dc9c985330a560c8cc59867b056662c446588c9109262d40a498ad0c76194c28d8519315211ac23a853f3156629c388945d19f962b60a4853323be62b2c5ac3230566231c8ed827105f60864c5458b3b06e4e4c299852b0e2209c43ac8d1b1a4a166c378854b25fa232444f846b2c1614acc1b8d1b0a964bf446391db029222345b358ad8566232443387112a221dccc5686ed059a5bcc39a84c919f962c619182b3118e476c465867b1a2e5af456f86f1315f613cb6755958de25652c56cbb131122ef2c55c2192d9e564c97b867b119e624c68d58a99596622457058a78de2613a295c7110a56485c4de96d90ef2479c29f863b0da61c0c97e9825119208644338ae5314b2b84b798a9eb147142431888b0ae8f19b422f83af074e5d1cad558a18c3e4882b5cc2fb0c5618c4b5c553188aa165c1a193470d6a18eca98589f84e2) (q (ReplayFast.packedGroup 6 0x14dc216856909660df4a705807889a0ef434489b108525d7c91697b6ae5b1bfc36986cd05c20474c0347c781ca049c3e344b98da61b34b9684b8b1d314b42ca571b86622da29e4c8c50bba1bfc37686cd31be197469a8c290cf62da419692b52cce232c92a92f32db634bc573868d27925c6ab5bc67b0f09231646286ff2d6e3472c73c21731cb0964b3c48c5b1be23142ee86ff0daa1b34c7297e10f2258d4688853f1a06148c23693ff116a4b042818149029e0c1464158e58dfe177432e86ed0666320c5b48c2904364bc4c71c31115cd638610c831125e150f63ac8271022e1c74a1e58df8dfe1c0c69d58dd8a9e4de2b5bd8cb118b1bfc69e45dd8bba1c1437f8d268bbb5adc38298dd1a5630945b192b5118e1e6c0748c7d065a1c4437686d30bba345c9c88cbf15c21994239940b1a15177638285dd1a4a5adcc6e8d2b184a2d8c95a88c70f36232442486ed0da611545708d730a3e478468585510b321654262855b285233f22eed6b70e0a63746958c2516c64ad44648849119621d49799255065a1a0c38886ed0da61b3432b982b113a147c69198df1a2e47846858551118a32fca438ae119fa0964447811708da125c2ee8698b1bf5adc376870516c630941968657256a231c3cd80e918fa1c4436984732722342ca058cbeb1bb506438296b718fa2d8c10d86ed184a6374692865725e20c4457058dd8d9a1c145b18c250e221bb447492c9063a0ccc63e827131ba5efc68558dd8a7e5dc4236932119f9636e96092072395606e341981aa7d31bb436993e8b1b30e8c106861aab431a34ad058d78d4e19420b5d40b02d563560ed98d38656440ac68c6d326e1633e2c18581026a0344b0758cd8d9a4902abfc6872afd632e3669372a6e3155c9b858c9916a46e41948782b18f1c3432b85e72b45567632b85cd2b3a1da2b5bc7050e0634a2451c54d2d6e228aa0cc333283153a638594e9303d57e63ec882097cf34945f38d349aff57e46bf58c59a6e34ec2f68d289b23179c2f18d908b7b1bf42de58c38c061ad22dec6870e3e16f28f5d1eb0f0563062b291aab17f1c7cbdf575583023e9a9e9c68f08514bb633d92eca73310a49c3c3a107094bee33185210d821ae49c393988b7b19a4301962d1faa16f435692fb0e8d4a2eb48975490db21b494594610f0a218c35c861d27a562f61198f40b17703ccc5cc09902bd62de2ad9628ac630eb4b1858b59f5605ec82358b38a8e1c5496552d7886a4b5ac58c79b27fd62be29193feb15b15a42145233a46662ae10198a98362078298dc1ed26356296090811d0e46550ac51c6fb0ee5627e1de9897889a101a9e2c757273611b49e2584d99e60c4c0df984d1175624e2a79388a59b113434492ccaf0f5e1c34b57d790c65f5ac46d70f267e4ffac43c0e50f5161d61da888aa4eb49d4b0b85d8b0171984c05581d8b3e6072bfec6e72ff956b62a195ac823701ac08d57b78cda5edaa5bc661296d54561d79514a78f1bc49e358718cb210e441c8875307208cc34f586f80f6186ac1cc3b50a420f9a906c661296e06fc90658338cda1abac18c12f0f5160962f28d8eb04309c4c198766afef086c92f8766afdb1b6c92057af876e18d48f386cd0f1956ae39297ae877f117c20684092a3a0efcb2195aa85f70c7417d57ab829205a2bc1c1452e6b5cd41765713861a2c5ab5dc26906855ae62258594ab77045c8175585b0fa0d0aa08c565282155e60d881e8aabb1c94bdf551184120d0aa55c53927994e9e22f93a6a8a319cca88540d86420beaa03c271064205cc17d53fd822e410a9efc66f2eb54bf60bf9042a5371994a285247a45a175a76cc5f70b81333e2aa8475078e478cacb858f27f92bee03e940c95f319e434b4aed84325aea56bd3ff2b3a5bea568c3550bc24e8a444c3210a0d1d9e138929a8c5f14e43df452b8aba561223dc21b05e511be3949886876f14e43bc431b9a12132467c425fa3b64a54c51421d822e3412074c25f043a15ac18d80e9076e11ea1e5c68908590ede12f80e904e20c8c46391db0c5e086418d88b11a2503a618d821d04be1c4429583230636097c46391db313e1d6413888c907961bc4388859b113e03a42358149263a491c466879d10ce232c10e94070c5e086433083c723be609428e851f0a7e3414264846f0e6a1cc42c08b6b198e283416882cf0bde10ec57c83b711124b6a1e5c3230636097c46391db313e05243af821d0ad61cac17783cb0a62501cb6192dd0da61ba423a97ab15ae34121e5c3230636097c46391db313e05244658875043a15ac39582ef0c5e08648ef84c115a21a2418d825f07961a0c5b543cb86460c6c12f871111964bcc10e8d050a8e2dac3b38d310ed6076c2f0923504aa0f2a3b3c31b04be34a42fb88c723b6232c92a831b04be0c8c5b583cb0ece0954b1e824d03a661d2568cad71ab619ec5688cce95af1df4264833522dd2b463338d5b16ee10e493848518872196434e462f863652aa1e5c31b04be34a43348cc704e20c8c46391db05f60524466879d043a1c4442883cb0d62147c21a862e91db19ec34b43cb864634a43b388510cd2609435883cb074a0d8a428cd290ece19a4bfb93fa8c5f18bc46391db119620e457487670cce55e23b3cd2915d219a4ab791f90e0a2f12317c3b30a3a14fc2c084c923be34122e9c65915ad) (ReplayFast.packedGroup 6 0x18c417d554d8a7e15142a48cbb0dc632e2a5ec703198d512e0ad86cd19921a2cad353f18bda19f412c9286999f140c236963519711b8ea5d9597199e60bc23744ff86520c449f344b994060b5a0b5d1b92569056e0b5854b118a05ac38585dd02b612e49f494bd1a12308495a88cb11924bcc43396fb09f24fc225cc15b02d615445af415b918a05ac2ee815b18462d8495a8553119633ec97998292df634620adc8c502b605ac38585dd0da6154c25c8b5d3036512c8f044b9918a056c2ee865d02d614fc38586ed0da6478427f98230a3e4ffc45a91b930362cac5b2832f255d056e0b5853f118a17743818a0f1426347c5b58c2b01d20cb464294bd1a26368c0ad85531a0a333c37184b8a97b15440b554878aa2342210fc21f18f5512e463851f31614fc62a88d0ca7d315442a98cf88dc734c41b685e50dc54b463448428a57f31e42918c7aa48f0904065823a940717c40fb970e8403178410049ffae124f4244bc3092a7e61fa2c1c52d0b0517f628f858382b25f9ca3d44f98ab64fa21b9c4c5086a166213ac13503424b4416b41e381d2309a0b5c16b118a03a40f18aae843f03a4611416b83c605ac55e42018d0a4fc20f1c16b03c6087c63d821f040109ce2fe83428403231410085dd0cba05ac38586ed0da64dc463c827304ea1dfc465927b309e319cab48c8084eb19ec640956917fa319c93d94b284e7177432e86ed2df22ff210fc8c504021774385831131924d92100c16b0e06321438188c5035303a4615416b82d623142ee87050dfe1c0c5748661035234dcc62981f0cf6232c43a869904b22daa0d4c5dd0e0605ac574866103c6347c462870b0eaa166c5b58683295a085c465888b2ad2284c5078cc7076a5bdc689416bb1de23142ee865d05de078c38582870dda05ac56f8a8b294a0cc434188cb11924f9c44392f310ea2abcb7d8ae304022b7418a881f0fae149456588c50bba197438587550b360a1c3769569290e2b9456d85ed0d3211b4b87889f0352225a100c8ef11e65bda0b5c6d50da6080495f851f02d5080628f88c50bba197438186ed04024c9c10f8525169e1a0ca52954d11962324c2788491816330c22a85990b2a13142ad94291971087e3819327118a177432e870b0b361c1437686cd16be32ec34194a50662553446591c5110e4bccc278c2107a60f5468796fb0b561a2422a8d0d0bc2491c8bf4201918a177432e81e30dda08046848b5f0d065294aa688cb309e55a468742018a3e23142ee865d03c61c2c2cd82010cda087c19891c507661134baf421faad22d82100c8c50bba19740f1870b043a1dfcaa682011195087633d94bc84034bcc46285dd0cba1c2c3aa859b0dda1dfcc2788c91a362d9c4ff8a0310920cc48e28c2709f20ee41dd96fb113e34b41398275290e004c6808833286a045c2668373092d078ea2581e30402148c36a821d063a0cc4182815916bd08762938523118a15ac38585dd0e061b4c10f85832816087468745838a3e4c9c4e189c727c50876462870b0f06232c97985dd0cba147c2cd87050e061b4c36886cf0d9a19b4a05954b16be47141d98c212df653b4342865104424f54916989684031c0c0f188c50bba1c2c5b58331043e34dca5288cb25e6512c61597050d0a23244248a13141e147c2b5859b0da21b3c36693e3264e19b45748661238a0ecc32882210439078ec77870315d2512c3668703118a1c2cc778b6b294a232442488cb25e617746159705043a00ac34698f10dda1b5436981e3098a13246828383097e177c9db811d021a08020f1d4a5119a1e74464886706622834508870b293616042c187350e6203440ce82cf0bde078c0ac91c91a250876346821d185563c6462944b31de1c0c5b594a511964bcc2ee8c2b2e0a2324424870b0daa1b34184953f0c8a08769ea836d0706341410e84c9092963be462870b0bba1bb432e949131db0cc4c6fc32f1655526e385981f29365652a25c8c531be52cc463879b11964bcc074832f0ad61c2c3be85dd0dfe1c0c37686d3190a1974a1c93ff08e6319c28f8c7923ee054c59e83352df631fcc1484c118ee048ca2558df8bba637c463879b31da4d945fe8311155d63b63818c2ab1bf2314b96c70b0f0635461948bfc918b637c2ee88c51aa2197437f86ed2e5a5be4614586386521b0abbdc54b294935466a898df0dfe4f226a8d8df1aa223142ee86ff0da62da4b9694a5118e1e6c9ff85232ef63442b96c8c50a96354217bc32505ed35b60a981632e5a0aa26a8c6ff1aa235b469e58478622618aab4c45f0cda1c1436886cf2d12220413393cb0a6e48b4ab44d6d8dfe34746b686ff31a2344437f8b692e22611ac71c217238135b637f8d1d31be1774463879b26ca4ffc6b698e2aebf5d7c20358e38dfe344437f8a071416637cb7b93c9b1c6320a6b6c51f31be4f2437f98ed0cda117c5b4859515ce14fcbaf95689a8f351ca5d8d6c8d871e143c1862b0d8535466a886ff30a63442bbdc527281633126a8d3210dfe2b9c9e486cd2ef61bfcc658d5131be63c490298eeb1e3148c68e58ef8dfe4f2436698eb190535462a2854f1aa163b62928cc4b1d70ccc474577b863a23a2bafc44d077a1a2433685dd0e0a1bb436886cf06aa48b4216967d0d621784a5287f72ef5538622683bd0d1219b436a86d32f6e101c0b381652ebe))))) (q (q (q (ReplayFast.packedGroup 6 0xf441ab85dd05f606ec00988c5050e1bb436688e925920c7429f815b0e220adc63d8b6104e25dc4236843ba64233ea15bc53f0ea6148c9ff88b52582481c15b856708750ade45d886710921c44264846d259e1cd415b93848877515c63b415b984625cc4b7852302b6159c60f43d185f610ec2ee865d0dda0f445af821b18424bc425cc31115b910ee00981bb0d9a0536bdf8c7882970bec46283570bba06ec0a58c7b16c217b432e814d11261e6c9b2827786222b7a0a6c67d0d32096456f414b8dda177446281bb05f60d5c1e8814b257e2cf49f88abc82970f4417d83570bba1c0c0a593ff26ca0c44aa5414b8dda1c0c2ee88c505f60d5c1e885ed00260a1c36688bd117622d44339207029a09dc5af8a8b02961a3c10c831125d21e5213bc8750bda197433e869904ee0964aa542778bda221cb87928703ea558401d865d0ea6166c10d93f111162b7447883b9077609dca5143d1b0a6004a1bcc46d029e142217dc2fb06af632c00942fb80266334381801305f6159468942fb8e0614fc68f801305f61c0c27b81bb190a23142ee859b0dda5394264943d18550bee2b38d0483775064009415ba7fe22fc3ce88bb10ce21242a2865d0e1e569426485ef0be250d4c6787348297159c5ae401382b62bac0ad85dd0e0634fc32e86ed06ae004c64383110375004e0ad87031a7e052c69c801319921774369940b1a2a0bec45e93ff0a4655a469042fb82b6004c66486d3281617743818d3f0cba286c50b82fb0e0a1bb436886cf110e16ac1aa9689300e088c11094e08297056c0a58357842e2db20a5c6ed0e061774462815b05f609cc348814b0026332469f86d306ae0c44643940b1a2a2db49f896f10a3e148cba5977d1a410d5e32e9365117a221c3f188750b565cac34f8355014a10d4bda427384b22db20a5c15b0bba1c0c69f865d0dda052c6438311043206ee9788c2c8297056c3818d3f118a004c664866d1a7218f42ee865d05f61bb4369940b28f6491468a815102aa0c745b693f12de2096475c851f0a465d2c34c81d31a420d5444a844b105e219c204970f029605840dc87d28297056c0098cc90cda18f431a8a1b142e1c1437f86d50d9a17642ef837906fe186c10697ee8027056c3818d3f118a1bb43698013029622a43cd938f237e149468a8583034f321c1888aea8297069c45a815b0296341c00987031a7e1b4c0dd41a7918a1bb417d815b0296341c3878731098a004c0d383cf1436285c3818d3f271e147c1398ccf0b3106ee96098dd26e234520a5c0130ad617740ad87031a7e197417d88c5050e1bb4240814b1a661c349d78731027213140dd93ff117a221c2d5835909aa215c40784b915ae2db20ddc51f0a4a34542aa8592829713e4009c3cf0bba056c3818d3f05f6231437f86ed0da634849c888bd1176221c433989903720f4421d814d1a0e052c0098d14829b1c3c93e414b8dc6478a009c65d272222f444385ab06ae0d64c4c88bb10ce286450a854525f6505c39887330296053409c8a030f462bac0dd80128dc714f42b091df0dc6058c3e9cd3305520b2c9d743d1918a0bec2ee86ed02b61c0c69f8d21272222f44439899037220e4293865d0da60f44c1c83e71a2a0ecc3e991e10ac235b48ef51e19a42341c2a493dc8fa7478c28a853f27b90f462ee815b0e0634fc17d86ed1a424e4445e8887118a62641e891e10fa644628f0c15b1a42231417d85dd0dda056c3818d3f272222f444398990e0a1bfc8f096af15d608d48b251e18bba056c3818d3f05f61bb49c888bd110e2314c4c91590fa708d457543d1918a0bec2ee86ed02b61c0c69f8d21272222f444383d13131069e2ee815b0e0634fc32e82fb118a1bb469c81a71a424e442938439117a221c41c887531321a7cbc383d184622baa0d3c5dd02b61c0c69f8d3923c2147c9ff88bd1176219c0d396f116d9069e0ad85dd118a1c0c69f865d10ea0bec37688870b560d64c4c92f30ea6286450a859b050e1a6434b80d303ea0f4444581a70fa61f5441887a32a9a341cb2b84f92eee34caaa6c70f099e1cc28f0c15b0e0634fc4628d390bba1b4c8f08d150a4a4ffc45a92c11176219c45e88750cba0bec376954d1a0e156c27c8d330e1a19e4bcc554db1ba345227cc15b118a13e43888c2ca97b14dcb5c41a783ea089c0d381c0a74b06b4112448f878219b49d242fb918a17742f6815b1a72177424786ed118a056ca5e954d2aba0bec2f094bb3126341aaaec5e51a6555362ee88c50bca056c699954d02b6634468a554d8d9a1a142f085d706da2314a5e848f05f6056c6909439117e1e7445d88671092149c50c8a150bba17c42f785e1050e1bb4a5d8d070e1e13242a48735319e045c24a544b8c9e101a247c5dd118a17b40ad8d392a9a512c0ad8d150bba52f446285e50bc2056c3668d331a421a142eb852306da4ffc45d8849091e52ec683554d8bc25534c39815b118a17742f68d38aa9b177446285e502b617b4ab48d9aa897177446285e502b634cc36685e12f3a23142ee85ed02b634e4382922d28954f766908d0709924f749ff54bd82b61c0c69f544b878e19b422693a4a56f14b495b42fb82b60bec6644ccf84ca5e9c98f42fb85f6632c65e42fba97a512c2ee86ff0e061b4c2b58c672a9a55749938cbb27fe053c45a92c1240e140c9718ccf0d92) (q (ReplayFast.packedGroup 6 0xc3c5a698cb0611317e99b8cb72e262fe21e8c7fb127a317c1d486e707a22c145a64c5f8da20ea437382ab31260bbc19d4b858b421fec5c24bafaa1e2c225bfc6372bf52c2670582bd1cd51fee2d08ad70b4216940f48e7487530ea47788da1075218fc2cf86370b422dfc65487fb0d5e5e9c6cd8c5f05c6076c4a38b091ca11fee6548b7f0596192437385a104aa0cdc8e78d850ff6366c62f8cb10e361a0418f97268ff7083c6ca814505da1b9c3248337239e0954368863723aa0ea4165863f0b3e1ab4133803307564c3c98a8a81120e2ebc3fd4d85841e36540a283a90c7e1b9c2cf86370b421b4417197e32f4e1ab413383ab261e61cc98a4ca996fe36540a283a90c7e1b9c31b86d11952083c6c282e32fc65e9c3568267075624f40424d85841e36540a282ed17121b4431b91d51b2a0ea431f86ad04ce00cc1d5893d242532a65bf8637075218fc3578b8896ff1a445bf8d9305c6608c2cf86d10c6e47546c286490dce16846cf8337239e3a9c18796af1951367e6cf9775062639e2bbac2591b3d2dfe2cf85a1170a2e242f18b7e9b2b0ea436886d90e8a36547784e3faeea38fabd3cd930b3e168469a98251b354bbe977839b07323b1a977d2ef1dad3afe2cf85a31d7d5dd671985c91c91363e6c78ef09b4316842d295ce9b2b167c2d098531a55363e73a85c91d85362e4cc8a6f03b624f26c2c59f0b42365258bcef11d6e16a47314b159bfa575c7164b0fabae387a584cd8f2fce2fda582c6490dce613a56bcd3303b630b21d4c3a905c6572c58283a905c6572c2d085a5042607942cf8b091cea398c0ed8ad716fd2c262cf8c5507520b8cae58b9b1cc606fc55c4b058b3e16846c58bf32f4e2c3a56bcb25037e2a5a1d4c5a10b3e184410997750c2e020417695b1075e0ea42d281e5059618fc32486e70c6e1b44359879504aa0cdc15891bd239e2c142cc851f0a6e059c56b8cc91d32396458482351b4231945c781db1b692c2674c8311190d2b5e2cf85a1162e2c545848b0f152e2b5c55c4b059a3a2c146c28ca116fa3144386827104321a040ed831f2e4560463f28240937f52dcc08956e8ff725943fd89beb1c70ebcc6858d984265dd2c68c211199d396672d8db307ba396299bd337175f0c4c1888bae8753167c2d082130751633e31f86370d653a666dd8e9907ba3a721d4c3a90c2d5e862cf85a32a3e0da429b97a0b19b1fc46c358cb927624f4b404e019c0237440bd8e1ab1930ebc66758c784064a8ac62c5a10b4a09940f258b18db21b443a458978d560d0ac49c59f0b4a5b52c47c5a10b46129c1c2587f8a4e3322564d1d92aaa2b22c39ca6f0bca29f2c29cd330bca34f2c27d681061138f671e8e30ae6714846bd4d95ae663652c11c59f0b42608ac1cc26f2ade08640bb82f8b05f1b9c36882ac99b700e40fb932c8fe3336c29187f099b735942938cdaae5f16942d1972e9cbb0a3c72e582397d6178c5f9580784de0c3c14958059cc63a141188dcaafdf081c951578f8b3e168403e807b0c29364e2d08d92ae5f12bc96e4d9f8b3e1684bc74d939b2617b42f18d9e9b27167c2d0972f1b255fae34a8e84abfb3924afe8e36afcf06fc58857a7837e398a3fdc26f0df208640df8fbf0ff60a4a759ce5f0b523acabd0c6470b3e18dc2d183a5081a0da2bcec54f27515e662f2981caf0f1d241d79308ac0703ccb01577d875e1852bbbc26d05855dd61d68cceaebf18f432286aea933004cbf19498ae9734e469e85ed1a554c4e1d59312ae4342c48d08577235d5c3e85891a90afe4682b84c57d0af646721a6c3a906995c162a28504a80711b4a01559b8cc61bbc2f3959b271d5bee306860f01095be67d3904302f642c2b7bc6ef318d5b3e393847509854ba61e392e8ad8f01bc03584eca5b31a2402a804f077a4b62b57c5e318fd594e34587252f1556d6035806f09e1569e344863b082a1ab2ab4c3a1075610a2aaec5fb2f19553633298e2a9eb08140f044c380a201542614509865252b48ee926688330ee428444138832104aa79c0552ca5538606d80df00bd52562a2854b1af14b6e96d972104a551160a48402a87b04f4a635435866650662af94949107220c95548c58d022312a0bc31104320c9ca02c68304ad470e33f82190cce470a9f8c20f04d14f76332982ca75f14949c7531b8642511297dc1751f254ba63478432a59f0e7c1c252bf8d7e375294cc11726314a4e3af97a10a3949f6009875f08ea158c39392932fd549de1869674a3c31c4c3c351cd8db614443c651bf8cca638275cc71b304135b62cd980487d3166c32e929926c90bde10d82f687cb0fa431083e4999f16842cf861682d705ac45a425784ae333c35f94f2999f49dc35c825694070c44b6749738cae37524b7c65f0dea14943b848c5863e1d9c0ed89db0499215e10982ec8fa7004cab581e1040a0aaa3cac20d03950c2e140822106151c16813817b1f191c0e36087868dff46e4960846d0a9a623c9a046e388da153438a91cc86071a1c19983028be3024c01845dda80a14122c1c75f2ee913e6a7a98652d8e37521e8c013008200fc1574357802609ecbf195b485f7071415bd2390bbe63642ec41bb866658d20adcf89203e05ec844414b80964c6a009c3d102960d5c17d81bb0bba004c68d8c810a464ffc45a92c1240e15148e58b668027) (ReplayFast.packedGroup 6 0x4f7e39085fb0e8923f637a939091f323f49a688f8a6a700fc01e8170a66f0ed429293d0a62f06fcc46485990b2474a977c6c1259548762f38a4a9de7166c77946cb88da1b2ca1450c18466430287dc6530cba195cbad8a4e9d7f195c3b74aed84de053c57692e290bb198c42e4eb7831e061c8004e919ef2062c7a64e8fa09e535c7fd4e8d82b205a22dbc14f0b6e140a740c47f262d26ae9b989aa9cbb00fc01e81689cab26b46e489ba9c4b26046e489909c1b17842e189f49c13197433288f49bef1bbcad24df592f225341668a369bc726444b082cd14f10f4633283d08fc352dc18687e09bbb195c9574dc98e024f7a6e3c32904de0c3cc324dbf818e595227fc66509fd36ce38d95069b5f03a45cf4dad9c9a316e06480c31bba579c6d48c5b1b5a107c0bf8dc698b703246ee8c5b2bce370c6e480c31b52631c6da841b1b7e17246d9804f2c0636ba6d9c08b0b3e16840208db3149536be6ee80c9018636a4af38daf083e05e46e34db38b5236ca6eec0c31bc6024405f80bc9b870eb49a94c5b819e5dd462d80d11cf6370c0bf841f1d01370e7049337083e387c0bc8e809b730e2c9694dab871e4b4a6bec1070f7a58aa045ceb72da23adc706808a890f167c2d295db2daa266a045c48703d6022c2cf85a5039643ea243cedb1d6e35f475f91bd090d2c26b3287a2890f3adc2cf85a32d5e35f475b8ebf25de022cb2581051c9a04dc1658eb71d7e010c2cf85a32a3e0da403784012bce121c3d1806512b6210c2208ebb1b8258dc71280a92cb648746ee84892c06383a243c037007200d4bd38daa820b3684736408b9d6e35f42cf85a3020a022c24395e31b911d2e07387a8890f3adc6be810501161b64368874b1c9a3afc2cf85a306d210046e18dc11b721cbc2bf85371a3904162cf85a503d604140ff81f903963952082c1eb0b42169474981f103ca39ca045c08b1c9a5c4c75b8d7d1d7e4bbc0828e4d019200d475b859f245a593c76041059d6e35f475f81050116393406480352e264bbc243964f1d1904160458e4d019200d436c86d10e965c4c75b8d7d0b3e168c0828df51bee0da491683cf1d7a544c3d88b089beb1cbc68e8eb70b3e168c29b8368820b022c72680a50db21b443a597131d6e35f475f92ef090e041439797a11a3904160828ebc81173934b898eb71afa3afc977859f2bba57fc6fa808b1d2204149168ebc820b07fc72680c9006a3adc02695130f6200d43d187bd0b3e16942d1951f06d2020c1e780a9001604140e58e5c8117393475b8d7d1d7e5774aff8df5019200d4b8992ef008615fc74781ff0116592c75d804d0f461ef431f86472a02383c02896030859592e2438eb68117393475b8d7d1d7e0324b00808b090e3aea045c08b006a167c2d195130f62592aaffce4d019200d4b898eb71afa3afc2cf85a306d248b41e781632c02022c05487b12bfe544c75e857f1d7557febcc81ff2bfd389e0fe81f503f63984aef8e929bbf084c96a4b098152596c0458ddf1612389abd3cdb32bbe36e2bccc1ff03f23a3caef8e5aaf0f167c2d085ed0bce29326beceb70b3e168cb218d7ca84b0e349964d7d9d6e50946be5775819e03246db55d3826e04a47084e6d809a012c7364d7d9afa393287dcda1133535f6ae9863f0c6e166487d8d1d0d5a35f47785713826e581609a8e90a54707ac951899a9c5734642f28d1697df38ac0b98e1497db3b5cb028ec097cb16845f28bef170a17b45f6564bac960da25f7c5a117de2f92b57c3cf06d15a7631f859f0c6e168430898d10d651fb633083110fd957ee0939886ab9718fc323842ca6a7167c2d09352a9db0e34b4e5425874a547a9a9c6ab261138362cf85a32c851dc618887708bab3bc4bf58ece890f167c91644858baa4d4c24284871c194d4e75e848d1c214cde02880f30be14b3e323863f085d1ede3db965aa50b1b64372805100aa12fa744d4ed1a61382e31b86d10ee537ae6be8d1c9bb30eac5fa4dcf875613ca6bec59f0b4235f2584c04f1611367e2d085a3259d17c62d285a3007a17c26cdc08b0196029a6cac58d09d9364e1d184289b0b1b9c36882ad29e104060728100996f0e1cc688eb0995308d4a444c5b8186033c6ec4c558c7e18dcc6297ef0d5d2c2e33d867f16152e162f285e31a692ae65c2817302ea373a4cbc699250a25ca1d4c6d90da21d1c3a481432df507360e683a9068507360e6899713320ea436c86e70b3e16943688ab90e8e1d245d782110c1a099c04281cb02860aac6f78b9a95731b4431b91d518ca167c1d486e70b4a3a9c62a82651572072c18982ab173531562d08c5b0b3e3154bcc8c62975f1b642cf85a10da25e1c3a34b859c06061c6e94b09807e16942d1809901da00c23fdc14f0a8a148ca1243d1843222920e6c7fb170a0f441d48e89161207345d7935316092ebe1d48baf1d122c244b18b04975f1b9c74485a10da20aac1569221175d07361d486e70da232a470581cd2a1e0ab20e6c1cd164932a61d48e890b42169415e8ca8839b16842d281cd195307a473541cd87523a2416682870b3e169415e8e0b1952047403f813b039a37aa654c28707523a2436c859f0b4216942d186d101d603cc6f58e212b96073475280830b923a6c1c2988f23be1d2c6bc814f19692c26028805316110f461e887fb16fe19243738b8f164a))) (q (ReplayFast.packedGroup 6 0x5c08f8075003207840f286f7127611b449f892b124a24244be493f8b9e24bc48489889257241400d80770cae24ac45e88b510ea4b0428083b30c524a1c34e85e1086a5884216493b924224244bc492bb092241629189e691f31a3c01f88f9120a378c494c71f0f1d241601f893703ca0c7419989911bc626ec136871f24b6086cbdf93210a7e28ec513846d11621c7408b97712ae6205247cc03f0b9e29c401f893700e6005c47c85650ace289c08f89051322242619595ba920b00fc51d8017002a0ccc4c889bb02be55d247cc03f126e19f43478793063a0ccc4c889bb11f24fe453448f98e365c9a0f2c905129623e44a881e5121200fc4b0806712c6152434797bf0f1e2534199852308da24fca0f8940920b019c990896291f30794033937312c507962e7895d1212019c4b1801900ea01dc392871f03ca25644af861926b624fa46ed56f037e481c3ef48a580ce24ec2f085e52ed624aa2e7c03f00ce010c4528125006618d433685cf12c6258446e895312865b2488b86f5127e25042af929b0a4e25422e7c03f006618d403385cf11f229fc4809117061a26ea47cc0671f820c4c47191171209173e01f80330cda010c092801900ea07849a685cf1322243446f898112d626143a982170d020f522e7c075003207849a68043024a010401f85cf126e240452d936114d1173e1368075003207849a6803f006618d4021812500821a4403387531252241446d88f911ea445c0ed85cf217216a487a492980ea00640f0803f006618d4021812500ce01cc038803d008201dc4fa9315149624a488b81db135a3c7c85c823111892296503807300ea2294176893f11ba242401f896100ce258c01e8041128a255c4a0833306565c7a4a2c075003207840398017226a43e415e811d204d229603a807305da383403a807305da44d416689708a170c94452403f8f0200fc00997e324de529c36e8635267a1e3201fc94500e6010403a82870a1600fc72e90d5051e0bb489a4e5d8a160a1ca83403f8a160a1c039803f00ea50147e6450b850e1e04a0d8017002a1c7c37d91d50c6a1e348f386370eb6006414286eb0a16057c72e4e0d9db23832462c21b11893c064e1921c9cab19f4bb74dc98df2527250bc21b0432236a500c70f2789270e2f685e514c522b633586870d5d1e0650b806791de24643c080671b92395450088ad037e270a72ac95d04b223726e4c78100ce01c403a8269007a01046e488dd1c4b4314b328f2a9b9301c43c0807504d200fc02090c51f8a0a4488c48ad80e201d41348dc90082293c47a895304b2431488c803f007a08d41488f0080cf1e0448c868300ce00fc020926f05520b2c456870b1caa262471288df0de219542f682592b1539563c0891900ce0cb407489b511c6605c72a48ad807e49bc93989190d0600f447f898d1372085cbd588acaccb08d488c55e784b2240253cc04100865d6c2e186532e311e063c088ef007a29e4af382311e61579e47787811387270c53cc03d00824daa3c0c78114f22804ad495b12a0f01cc03a94059db20bb47064ed9807e0104145828d1f79383601f804121960a447e44a79940256c44a24a0180ce283a3f6c52131161b048e44781923223bc10b869100ce1e043f68a012a0e296c76c8a6900ce29e438589610d0626446f1832d04da5c92500c0670fda1e044b088ef13eb06fc4e1c04121a91fb63c088ef0082372486a89f5037e25123c0d5b1123223bc10b868300ce49bc4c8959313750fa618787ec80cf0fa4706806713865014af3878104b228044b355e7a80a270c1f48e0d122657ec48654059232270c4b883e91c1a019c33d832d2cce238c0748fc111fd383637686f52bce27d2500c3e900ce195c33d803d00864ad419688cb305621d428f97310d39270e48c806724de23bc32b867b12e2251438b832d2f4125de2f0928687d324641988a0124de270c1f489450dee25dc4f3966513dd25de03386570cf600642929337255e60ac4bb97df1309280648c899f00ce195c19396dd128a25c493980e9140d1fb6193940487d3019c33d83e90cae010402188cb118e21d43cd89c308724e4447e86970dda38321f4d77b12310f6629384392341019e0338a0087ab0c4c331859b037e0f648e983d519e622f43f187ed11150f561ea83e1302218ca1ecc3130cc621c443c882f253e1f9445d824107b233ca033d7990cc6010c033977507d204944a28a07123223bc189870b0d064f9c196897087d32464477806713ea0fa4189894487d3085c34197990eaa4d941f488bd110e5cf41eb91d312895cf69b288b523724ad445e87e32f32085c3318241037e24fa3f6c3d70481019ebcc83cf00ce49bc48c88ef13ea1fb44cf406780ce005c00a801b2e795f9e3858734af335e64500555d8d0a5572a02c21b28095e9e1888256af431bdcc165799807a010cbdb89c2aeeb1bdc4a24ed98cd23b627e0c03f00823f044ab51fb802647ea76cc04100863b62b89c01914465f7c5314a4b808604949a68a4aa4df004c93756af84da3bca3f7d2cb0fde6122a00c67b065e5002b32c03f007a14b40b8564f8dfa170ab25d2072372152cc315603919657fe43a88eca7ef004c9fb55fb8e2e611aaf3c041008619c42e255e38cf61a62aeeccf3267e474aa89c1d32699541e0218a5b024a29c2a6bc0492bf5) (q (ReplayFast.packedGroup 6 0x1a402a806d04d223cc32d8259111e447c2e48698924b27cc8f18925125727ac2918a12924b013c02a891d00de0144035892492431bec035805500a201bc4904925b1461dcc490c6cd0da660ea48ec6350c7610b248cc0e5024e54e2489c6cd0da612fa486c04f00a240e47ce817b0b0924168fb815913412406197832912d123fe09b81350e6923e602a805108ea5a4a47ac579214923be9668881089a19b41de86890b461684045964106aa10b4bdb95c72be112f600a92cd110208442268689077a26c4214967f01ae0e8c91486d10dca1b6466784e513f612f246fc0f32b324f0a211c42708450abe00982ae91b7128ca1148a58026494244cc13d023a048425a954290f3022c6de83dd1d5521de213967c8ff70ca436086c9295e1e0a3f2c66d269a168400693452b6662ac1de95c28bff17fc9a147e18466366a3efc01524251ea600a96308f4300d4584435d868e0e241ae4799834a20ac2f281de8f270e4401d80d1026a1e8a3c8c03501821e623c0c143021e004ca9983a709e258fc39d96a9069e0a923a8c0c901a23cea2e7c07d00f618622e1c6ef1a21142e37786f71785141e11a80aa89170324b1b44318e1e1324aca42f990ce4c7438882cd23ea0b0c2f0975c855710e49cd8541258221a4c4a42939a5606fc37c8661050e28641378219061a0a4ca5b87e110ee48344388879026207ec90387e505f2491c12080e729fa1ea43e083870f6658dc1e7835906d6433cabe914e85270a4c69586611a7e0bbc50c8ac9061a086413781bf0df2198445e88bb116a221c3f187f9240e474c11d9247300e0a6417c839503f604c43a542938bc20c3469581bf050e0a4cba598530cd61a14357826503a24352149c30d043209bc3ac8d2b037e198437d8c2d05261c2439187211a0e34cc5b68767063e2b5c3408817102a4c649798ef309164aaa149c26f0fbe481c3b38b6c849709b41668dc883cb004c15541af8072534a03bc6fb0bc2178c3a2872118fd01d6bef8ad680e70054042931104221d1a038c01501be483c988874680cf19a430196a080870054028933a8083004c19b82a9055a08240d781ca807f08643d08766806734e4ad88bc6803300ec1ee8391279d005600a8013003209acbf14019807e00cc37a865d0086010400c890d0436142c00c8043007e0c4446f4019808600fc47783110031010628f93528033010c019803f26ca22d490380671176219c02082cb00ea00640f086f50ece1c44452873280cf079449987671319010e125899e808351c400a40338496267c48c803f002a0104021850700ce10c447a831113021d9c40b92f710ea23040398a550066293c33e825900e101ce995803e80cf23bc283801524e6019a038c0150ea21b7417180130d3217843a34067807e0c4448c801900ea07842e1889300ce01c418f876725ee23046ea86ef05262952038c9810cd22622033c0150026019c039807100ea01dc348867d04b21a6453c85e1262a2954bb58f008b8700fc8ed879b0ece3754377898c8a0f00fc00a80410086194c2188e088527010402180150026170c2f084310cd200fc35f86ef08f634d440b85f925e626243b58a62849749bc00a403f807e283a019c03f006507969398014807b3eb48ba824b221d006e37b830f30b9005e37b9848802b1e040f2803f002a005c49b89330dee00fc49b868f0a0e24a200bc0150b9e006c0f2803f04b2240432b80170d1e1e4c49440178cae1a3c00b98011371005e88b88fe802b173c00d8015007e1fea00ac79103ca006c0398017002a0cccb1a88db023e247418991d911761fe40f286f30e5601cc01e807505da243413682cd022e0a4c1188f08802b173c00a8071017a1e4400d825906661cac0f28073003201d40f082ed11be0b34195889891c7195cc0047918b9e006c01f87910ff7579c49b47918b9e195c0f286f300361fec3c88913061e285c97847918cae1fec12c879111c51fee486980112cd1e4618f96dc8b9f1fec2e787911a6a00fc538892f003607940398071002a006403a80bd03c22624176826d059a1c4444c8333136a0c3ca199821102a4d74b8948999f0e091c87647fb8b9e24bc19589888f231a3c3c8831d12511e4634789290b9e4dd4521871f007e29c40f28333131226d4a1b97bf061e1fec519401b83ca173c47c801b063a1e444978333131226d4a1b830f118a298c392937314861fecbdf8a328f2323e40f286f700361e4428386570f270c74b6e871f0dee1d4c347833326421e34bdf89ab12ce268c29f89a504da1c74291846d270a1da2283d3750e3e0c74492833326425efc4868913123a248438e852308da141a3c8c8f90cae006c0f287911232195c18e86f72dba19f400c8075066607844b382cd0e224a44ac58c7f0bc25daa3c8c31d12665b7419989b880371a3c00d855f0f25006e02080430f221b3438f80770b9e01d439286190b86006cb1a838511f243ec0f286f70d1e22642b29307078e147c2148769086a22f445d887510ce241469a8989149e270c8fa49058d3a1a7c33e8f01126522662e789ef03ca1bdc4828899124228cc6fa8a3712f24a44517489993de079437b85cf0ed222d496088991a6a288c52789c32b4922660f286f7113235fc94348998c5219f444c891c8f231a3c00a8071017a1e4429f97e12ec658d447c89df00e6) (ReplayFast.packedGroup 6 0x1d1a30ec543119a5adc5c1861d0e2e309a5c1c8cd117e150c29194c08c3b2e0c30e914f119a150c88f4b83995a453c2a188cd22362e0a88fc78310f61c5488f4cad8a862334656461da29e150c46694cf0c3a46d4630461d8a862334a6788bf0a4618728a7c66b18ba1de286bc6fb0bf64d14ad9978b26161d141d5814500e1317662e914f0a862334b5b95a9238d3cce799823521ad471e6138717043a1e1a8a7c543119a5c443c14c5d8a862334a678c5d0a3e22fc30ec7830f0a21ec35c861d0ed2318262ec51f0a862334b5b88bf229e46d48e387830f0a1ae430e8769223e31728e3c543119a53228dac543119a21ea8a7c543119a21ec2a188cd0f0a147c46688bf0a8618748a794b50f05453e2a188cd2236316288fcfaf1875446e33f91e08f1b18d43c651058272583a87dc9b12be6542287ac3b5275e149492c50ed877a19cc29d8406a1b7025405950d988520eb4aa350cf875a11a285cc3bd2b8e035c92b842ca14b0964ba250398eae61d27e7c33326bd3f06199947d222d3e7632b94d931653e1e30186ac9c1b196c70643e5806a00ec1f24f39a1ca436c2e490bc9e6b3c3479e84891e7126b638f957e8b5f19742d789ac9e3f154c08b93f51d713c6606d82689e2f03c4b9c460b8dfa137c39187450e92182c1758f17276a270a78bc72309be4b1a784c6032c253c06165874c9db319a42ad845510fe4d1c302958713e93ae62a992109d571d0c1a14e5d85c60d0a1f2c43907c916be99f803900761bd42d74e0d806a00e4c2d4e09abee0a443ec8df58f82259a1d4c28d2a79005600a83a89bc700549894dbf802a5a02582c015160936f600a972e9b730054b7d4da3802a49f26cdc01529e5366600a91fe8b7b00542de46b7802a1ada56bc0152f612b2600a973694ff0054c344a79802a368a538c01530950f3600a83cc94db0054b604a69802a5e7a531c0151b31297e00a973e88b7005422d4517802a145a230c01508c1297600a970a94b7005498f4a55802a4c12527c0152d19292e00a9310948700549f14a3b802a5712257c015095d28de00a920e94670054a324a2f802a4c8a513c0152209288e00a91c6942f005478b4a0f802a297a503c01523d927ee00a91b493eb005498749ef802a4ac24f3c015251d277e00a92888c27005430949c3802a48a2018c0150061021600a8084937708cc1178f1893735e4416e49b59e6208c486a49ad8dea4a024d5c75d2fe1269600a83ab25f1268e9b78193030240124d0c55b2a61252e1de894a933f1984c534701809a1c024cec32b29250f563a983d4803709bc00d4991809a53b24c6c27b293126263a9954c829700e40a548a38e2a228a4c2c6f73099250e3268942855714841554981808e36fa3b8c6650ee125f62a7942892f31bbcace4971863e3ae24b5c5392f5d259e093954092c7039c766496187125912238c0d701791066238841892bf11dcc1f495d8aca4ba24acc0132825110e009844292af004caac42b180260ac2156c01305591c1e009870692a7158cb6749518282050c3a6494d80264f1a4a5c689308925161929770877f19b41df49438c7a4f2a4a0c6f32dc924fe33c8a6c92771c6c97a492f80265c52492d51f2461243639495a0920b1be490649038de2563a3b6c6f70ed909e633482788f571bcc3d548f38de652c2459c6f12ac51dee38597028ecb1bccb7440a18c8e028200cc03b2b5d003e009958c800b0f7400487b10152001400780188e0303446dc448b87ba122a311c623229a485c9c0870121b25c7c117911b2ea600945cf828b052244dcbd18fce8e0307440e7807b0412009c88d80b31e69188e8a692172b921ddc0e7971f02ca0c1418386d50c7a475227fc4ff213642d40cc8f7c89ff13fc8b981811f5513fe0c281831f290d9e3cd91db04de555431182f282d705ac9c74257809e0154215877b0ad20f1c2168689140a27cc02a804f08561dec2b483c7123a22cc2038a1b085a191433b82570eca13fc011806f06ce284c38089249167013c02a8a1b08561dec2b483c7085a191433b82570eca14fc96f88cb09fe21d4011806f06c6271c21c86590d2e17842f18a13274627e227fc71311e613fc4d0815911651d9602a804f08561dec2b483c7085a1a344fe42578ef60154027842b0ad20f1c216868d13fa27cc02a804f085614fc50d891d04ae1ae496588cd0f3a1d944e384390a4e24323b2c6ed0ee6284a12bc6b900aa013c215853f14364b2c46588750fc61bb43bd8569078e10b434486770c8a247420680a5124a095c49c89030cb6085c12c823d0d3206e42f085e30b7e297212bc6b90a7e4b2c46586570dee241448d894911e60cc4a3d8217125e26843b28256920b1afc35c853f0292144448285091235249602a804f08561dec9c685688ef71dec3fdd1e313d51dee4f989250ef614844e3477b924a27cc50d804f00aa10ac29f877b0ff60ed449689a08ef7249450d804f00aa2474215853f12761dec4e38a1324f624fa3bdc6fb0ef524fea598974927727cc037806b09ea5c3a49bd2df2966261a425d0b1009e01444259042926705d47aa492d829e4b9c97147fb933a053cbea92e728be1fea3fbd81f0fee5582492c92500aa013c1de842d0d1a19dc96c8a1b085614fc502893311964b7c3c28331125924ce4fe891b066224be48d887524aa)))) (q (q (ReplayFast.packedGroup 6 0x479c28f91db2ade4a542999457159916ae36588cb0b5609b45568bfb110e56a437d91d5242e305c59486351826200c2e58c148b571b2c46592f3119256a42fc8acf15aa2aec0198755242e2ab457087170df23bcc2d587210cdd16ae2358033155a1c5c37d91d50ca618dc31a92172b522b54570867b11924c74465887525e6221c3ad86eb0c460b2c162893f03a616ac2ec866f95a65b6c54445ab95c2239c56a88eb0bc2542c2d586990d2e0d240f780d3087e19bc09693ce8cdf45bc17f907302e642b2311c6fb23aa194cad48ad5006619ec465887526161784c3686988bf31eb436585f90cde232498e88cb24aa221c1438b5318fe30540198717242e188c67294b716ae178412c8217261659e491282cb02f60b125a9c6cb0cde232c92a88870b96485c609978916a91eb62fc866f0e461b2c464931d1196221c90b8cc10b96335c609466fab52330a2fcc6cb11924c7446588872b521bec39085f90f5a31c46738033296e475460b85e10c6a4c2c2ec82cb03a624fa2fcc7210df619bc2fc93ea8f5b196c39086cb11961bec3d68c6f006619ec8ea863516aa096410b976c8f5b1c8436588c9263a232c92a88870df652dc2f091d5261618d416585d903a6223c3d68b29127f1c5c16147ad80662cea365c2872b522b2c668803316a624fc390868d24ea2d6463a8c7118de4904bdf93210b361be429f8c6b18d21d5c236928917f61c7436587ad00ef13144438077296d2d66143868d24ea1c84ad486fb04de0c34ab7920725f2339c67592410a7e4c84bdf956f10321f2443188151092481c186826f0df6196c9d68c0d19a62d54665811712fa19f4938814f0afe066a49fccd1159624fc1378b58927f00ccad48c7118fe2cec12c8217183a2fec49f8c6e96b3334456595a90df60c34ab7920716b233c4676871f0cb64eb460e8ce496b32b2cab78815263a3344ad48cdd19ea4c845ac8ccd133a305a66ecacb2ade20644318815263a481c1868cd10cb6337c66e8c0c99bf4ba42f189be99bb1bec38f9321275a307466bcccb133a2d5260ec6fb25cd303618686fb183a1c7c92097bf26424eb429f8c0f181a304c0a7846d279a147c2814b5399a200cc56595a919c231b432d826f061a55bc9038b5319ba096466f88c51821334656595a919a209bc186956f240e335c670865b19ba4ab466f4cdd850e1bec390868d275a49d466e4cd7aade481c186826f050e56a437d91f125ea335c2a1911b1a5a1c84346927519ce4be633093aca4eb1c8493a52f5861a19ecc1a92f899a347c466895a925ea1c5c97ccc17181e150cb5b52f5ab5249e46614cd1ab523384636867b18221c5c3c392f50aa2334297ac9cf14e14ba690b8ceaa5cf19bc8ea52758bf249d2938c65b2ade205c43a9270a58f55cc4a252bd8bc23c0242cc26f137e55bc2f08817102a1d3444387f905962162958cff102f63d9a955c08300fe13b2601c66720712d1660181db16894a3e12a98c2a5132fec1368b9ca5032e8c1368bfea4fb2e7c1368bfca3f70cc45434b1b86622c6a477c31d067d12f625e88ef3019470634484b694eb152cb5b48138652204a436c3290a96053c4364a6184fa072a524c46708ca1f7c3a686ab06812596171833c920f07ec99648118b0a20443b748f383fa0a9a2e5c5e3296d120e387926b10ce52a42e584830e6100ce019927c9167072c16f951080eb1a04be8403391e6506c69e89070f7e53540b18959059647ec0dc92170e2201d4a0d8033116634aa483c07528362f1a479c72b00ea59d4a0d8bc704f653540b191f28f571bc441788670b5a1ccc0dc82cb03c901d690b80748d3f277453a84391491186e16687110e69081632c84390d3d01d630d941b1a2a506c61687ab00ea1bec8ea86530c6a4decad4941b15d633241da81bf1a721d5c37c859b16da259410b96f110de21c48e08d33296e1fa4390820490071c844439255296e081610294588f57506c69542058f56081410387468f57074c0f0888f063a572203ac0752836186c68a4075a83634ac93e941b1a7a1c4453086f90b3609b43ab807511e61eac3d6885f10e24a04a5b8d070bc25d2c95e844d08aa33249cd8d2080eb2984a0d927d1a7a0b3413689070a3e11b468392811006218445785390a76348466483b500ea5bcc69c87750daa0c240a4970480eb2db469e871104420cac03a82c2a503221ca5b85e12976614a93ed41b1859241e4838a61a8362baa483d41b1a56506c69e89072db2506c5308d38a3d3127c2604a618bda52dc43886610b365b64a0d87790ce625963ab8cc916da5bc4a294907adb2186ca0d8d751af217b4a5b8887115e5bcc625461ba83625941438a710a6647a49c9983700de01b40358907116e298453a8a7d1332186c17681bf0bda0b348645273a54a07824b2d41b02b229c4a6a8964a4df0964ba688caa4b30204a0a5231a0760f7478652299e2a42741ee90a6a43b24743594af98cb210e457c5213863e006a907caa106222e8a906d4e71a4d47fe0f2827d03c13b360728ecca3db1c2c2a1877e86cf0c3c1b349ff876a19ec9a089ff11951896314862530252096b1c83dd104936660ac8d98a3c3167c37e86eaa38f18742a193eca36b150c30e87830f0a218ca62514f828658ea88fc16523c532b610481e48c3b150c466861d0f052e0e39085f90dfa) (q (ReplayFast.packedGroup 6 0x23761da939d0a7e053c28246cb80ee1e7c2ec80a30b961bec8ea8653242e1b2c13788dd0e3e2a22365c5d90df2166c03b85ab0146485c54886cb17fa49f45a68a9da64231da548c6fb1622479a03bc79f0b5617642e586fb23ce147cad48a91153a320403b8b118a7231ea54ec79f1522485c63e40778a8610e4b5b8b0b00ee232a548c5cb0bb255bc40b82190b561bec8ea8653242e56a454893a1076a1d5c68b8d1b0cf635b2548d56f25ee233c40c886304de150cc4596b72856349439188dc8f3f172c2d5879f0aa256a442cc3b50df6475432991e70a3e2abc29c871710b214045728adf183a4b2c21c872311962c2c43a84c527e623b242cc86318ba2b7a3cfcabd0b560ed42ec86fb23aa18d48f3851f2b5209bc3cf8b11273a2a4429f94a3029e50ea3cfc5ab076a17643cf867d15151e7e137921715c2166c37d91d50ca61d5c545821b24be528a2ecc0a3153e028c2ec8bb88c6749bcb6b45d98b56028c37d91d50ca6485cad48757076a18cc0198bc10cf62ef45c985d9163918ce05195a9178218cc05186fb27422eea319c0a3173e16ac1da87570146172c90b82190c6619ec2a18bbd2d6e35b446546338146485c5de86fb0b5610e41da87570146172c8ea8653163a166c10c82590cfa18cc94f879f1122093434d81d30bc2178c5e3976b177d17662cd82170aa24a5a2d5c0a30b961bec9bd9215153912ee0e8957d05d21d32208c6fb274216ac0518bbb097616ac0a480a30b961bec8f3851f26f621642a1861d10c6104225dc5ab0976131405185cb0df6475431b91e70a3e4decad4875b17a62ecc5ec84390bb22c2c0198c1717b92c2e90196b68bb316ac0518bd30df6475431a853f273a152c5ee45ab8df6479c8ea86350bb216ac29f939d0a72521c60445ab8bb21bec8f385390b964dec2d58adf0292147cad48d09076a1414432886325ee2334ab78d1b184631ec27780328bb3216405192170a9617640e882e92a212b6e13788dd861a23722ecc5d922c61bec8f385d90976058c90b937b2f5a0594ad490e305160a447e38f031fa6542c5998fde8bb321643be86fb26f615ac90b84bb2f5a475431d86372b521d6c56d85690e46138c24f895f2486540c17f828102aa1764018804f12392b6e42c877d0ad6305437d856b10b21df425d91d50c6e1d6ca818adb248615a256dc0a31147057c013828490b3028c37d91d50c6e1d6c0198c17181112ee90a84bb0df64dec2e5921711462b6c2d58add1a16342442c8b0b18f1305e38f93212a06057c01480271d012c2e29f85cb0df6475432991e72b5200cca0d856917021c8c21c96b70e8a232c2f095fe95b7028c5dc48a3a42a12ec29f814901462c2c54f86fb23ce147c45183b50a0a218c90b8ae10b961be456d861d15bd2b6e37d91e70a3e228c1da8505006630249908c1d155e2b6c55e871d2ecd2c2e90a86fb097614fc0a48b0b0bc21d1438f8c158e4615a2585c6fb23ce147c58583b50a0a218444388630146172c90b8c150c3a345ca5b8bba982b1bec8f3851f16160ed4282886525ee218444380a30b96485c0198c15296e55bc63e4c15972622cc5cf4b0b8146172c37d937b153b16ac5d848b38432615a451c0a30b961bec9bd85ab153912ee37d93a1097622cc0a492170df6475431a939d01461b2c2e586fb23aa18ec31a91e70a3e4decad48c1521b21d14391872116162b744518c1d238e2bba60ac6fb242e56a460a8add182e30762368ada982f172c37d91e70a3e471c56f4c158e460e0c1bb93ba981b115c228808496b318ec31a804f00aa10ca25dc5cb1166485c05182e903a21bec8f3816516b2475431a939d2b5214e49dc84bb1812239c5be4c098146300690b86cb80662a2225dc72309761b2c3a2838327612df62a897d296b32d6419b8f3322912d667978b59045e08d47944b59a1823c6a5a9d30124cd21661868858959354a48d148b38df6475431d8635242e479cad487490e9a1c7c39187210a720d0c98483a3075a62b2208d6e70a0a2ee2051c2e30df6475431e863b0c6a485c8f395a90a72255c45981e52ace0aa413e947f27824c2c0b1810d02ce13b41a1987904224c242088ac91386035c05148b385c61bec8f38539242e56a45a982ad021a0d0c459930b0e9a1c8c56a84ec9167485c37d82e316a622cc0178343041248e44ab91f123aa18dc31a95a90eb62d6494683af08fe126c2084b5985c61bec8f3921716a60ab41a1810d1166008451b802f23e214e48ea863b0c6a5204a42948b2c8262b25abc271304d2d4e36e827d0f2a4c2a5a6c71d27892cce11a8b278b522b8256ac07d010609a2569d05f20e21a5483d45d9a1a611a22e5c31d0df6475431a92170bb225942e54a89978e2bac1498c8691d70cbc6a848e78a9615242a28d4a8d971c8c36547ad8aee15d48ce46cbaf8a1d122ecc75b0df6475431b863d11de0c744b285d9060e5a6419e82eb314a268a311c32f06622c622ecc6fb23aa18d418e8929242e188c33785d88c470c744948622864f0c9c6508c51063e2df2193c32716860cb46004327864e0c8c5984623a1aa188c337c32b064a0cc460446238bf20c8458c8a85037e2cca2fccb4d065e2c9a2ecc5d906420cbc5a645d996322a141868b268b9724a40e881cf05d20824ae4833a8b571b2c46391db0b5655bc5568acf0df6) (ReplayFast.packedGroup 6 0x42ce31b8647080d103e31b8647081d29861568a610551277e37386e513bd415e52782aca007400c859818b20ad30d638787110e1a30d290acb9d08722e921c2c68f2ad20e127d4c17f1f5142fe04190be855f09f4157511180fa01e427850c3875e186485fc07f09e13fbe3818fee869f0e9c1a796a8a033406486190bf03f244428fcc14505d947c60419524a38f08442ec50458d1e41128e1d24b2b9543a609a924c99cb17b42f38ce4a1af195437895912b2941deb13962502bd4116aa393d28ba7195c32d85d29b233644ba78d888e9704bc3a54f13804e43a277ecefd1e250e161c293d2a033430c80c4ff38d22168430895fc9dfb033c77e4f139dfa034c0658f129d0700a4bab4c578bc617b462b4e799cf205cc0bc90449cf33fcc0bf9076874310ac1d090d69ca7022c6db8e791d062ccc729513b87424dfa60bc3bd0859305660b8c14a1df0894874c02b02bd439e31e944a93bf03f44ef50d98b465dfa826c18920993d2e0c18f4aa1af1a3c217842b078a0e12807c0d107324cb27f6c03b01a2403a747c0491fd930567478c151eba064c7f250d382e605f40bf906aa193084471250c383fa07d40fd907b219106ae0e4802f0356588280cd07b20314306b488030a10700a41c2507b83d6573466f501983ee07fc861500f87224cb23e1c22f15c11e4614687c2817702ec3c84fed809a012c8074fdf80a6080c0424fd388da22227e3c42522413dce8f986dd28fd3db68428f8502f6405a7b2d08502e6405a564c9a31f2a426c0bd902e8f5b1eb45644f51806e57926aac1ff1aa93ca67f6817d20d13c9e0688f28904b0e4441245d9809e17623dcd625016502ee3dc80ba982f305460b818102fa3d2a59cc32116710b6615e82d89e233c448d2838f23113c461cc838b23293bf677e80c901a23c9a77ecf11019a420a77ccef91eda03047884ef59dfa3d4406680c71de93d4678980c11ee53bf606480d101863bf27a6d0591efa061c8024f37a67210b2799cf9f02f640ea797c04f01aa0212794c0c31f3d3c7e8b8857d22d536061d28d809df303240618ef89e3715f489149978cae1bbc4cb4f038d961e1a6c0c0dd1b013ade15e960e9d2341c48538173207529763ae868b2d222972740c4392d0d1f0e09887c305b9389630c9653010919d633a90da964f07d447b423184622c9a062c0c501963bd26f1c0250165046607281189b6741240bd8fac9b57060c0bd90449b035894b304d7d82e640626b5c5a50c6e1b9ca1682ae9acf01346d54d65825e35f26b0c3872c1d35561cd95ee9aa3037423447938f7a1e4a6a5c4b3024533d64ab811c820f04c4a9d810699e319b4c4f4ced8dfa47e2675c4891441338631b864708150a7e009829f0dd5337e66f8ce103fa07bc8774ce199be439c0f9911099bf07c40ff81fb21d1337687881ef2225336e0d5924887fb0ff405945138ca2144c9454cd7aa320d72668c4ad29f5333609a8cda999707fcbcb4ca18b160fe492c4c758e2a3c7a638c729097d31a62a1949723d9317616681db127d314616882c5025a1cd260ec3b52475305e7f5904f02f63d8260acc15031a05dc0c48f4c982b3a3c0ba81731ea120ee604883b02e605e47ab4c09981220ec7484c099eba3f940ca9054801747bc005801110492f4e5e98c091e820f6c79b4c0987ba0f7c8c14bd3a2fe3cec1f091a0800b0e4400249b59c4a4dac4da4bb3aed631fa4f3c04f29de02444f3835300612df606d93f094930c4410c8665257e0bca503c71d08da1494444492d8a8a14841da892c868329242328467140e1f7c132834096f3137c4e94ad18cb221d441c83e315a21a5a5a6c72121ad2c46236854f0a052b6e10c97a695231994a0b48e784320c44ac948dda8ee4ad2437c04f1bc521662dd9238907705d475b480380fe61023f6c02b004a08923cfcab3022e2bba381c111110a05cc0bd8f648df740e446546cb8e2e1c4c38a8c348d3715fc838463384b2231226dc39709b5182e2bf8fd88bb3035c04245cb91ce2df46aa854f1ac916ae844913d0afe44ea208c5bb2af90f5e1de868d085906d60da8225004a0a12149c55b0c15090602982070109028e1368db280ef47c4ad48077242e09046b485ab242a358421c80a30bb2172c37d91d50ca618d41498c952ade205c92a887507ae35ac38f8b79188219f412c888f2f121a6c0e994591acd0f5e05185cb0bb2485c03b824105263254ab792f7119e56a46b4921514ea3582149d5a900ee485c1208d690b5648546b0843901461bec8ea8653006619ec620863316f1090605180770bb216ac2e586fb23aa194c90b95a9048231e40198d0f037e1be431a8c2116be21bc95a84111a1909060df830d043255bc56d88170e3e1c8444387e323a609041eb829323863432208c8031195028e56e807780ee00cc2a895a900ee00cc05185ab0b962162051c6cb0b36104437d91d500ee028c90b953f039e00cc2d583b50eae17642e5865323ce147cad481bf0f3e1c0c29c8b61043a2d9c30e84392d6e20ec1f390d5119608b46b64703876a1a0c10b903910c2232c38185008f3f01dc2a880328d9701dc37d80330b56172c8f3921715c2485c29c85511a2e18745b188630fd901de90b86cb18fa1e7c2e585d92ade206443186cb00ee16ac1da86fb23aa18d48f3851f242e14e446e92e31b01))) (q (ReplayFast.packedGroup 6 0x15b42b890ac9e4303a469c4efb8c76190c3594ef79a6e149c6614deb9bd66072216c689089a10b44404cb18e1648d2124c3291961091677d824504923bda77dcf211df5370604583e107b63702825cd110a423312824c63f0c6e5a7435650378a960ca4ab791dd299d40ae20f8f4c87fb03741fe4fe7a06e41242e490149f233c4c74180f321813d7e7f38f5f02f6412a7aacf5502fa05ec7c84f55a05606047aa53999eb6091c80a517787160e448bb538d875e0eac35a538581160e541c48ec08edb0c943b6537f8e161bccb6b82cd289d4dbe3798bc491f3143c47c536b8ac65b22216d67d08594da697b9672a6cb013c02a842aa2174644aa8910aa6c71bdc5dd536187d61aca9aec66d2f994d6e1728084a6a709c41378b96a68b0c9400d4cb186622d1a5c4ccb1064a2e22958c5231a1d2fbe5f78e489ee3363c5264933809e24ca7a5d7211e96429c2b891a29e9715bc2be90b490b7195c42d418f831e3dc2604d1df0a7920ee41d8c09256205fc7a54e0b9c164b3e9678ee2832b0654982d30531694d0e37793e6a5fb46bc97e90b0a59f36f499351c38dde4a1a002c0cd00091e06b6887808f6f0e2c3db50c3a83a430a41dc1491075447e353979490db148c4364b5786422d5a852d11f23bd2d363358b4c9b47196c852495fa3864b3a08cc1270231254e4a98da2878b0f144af53418cfa5db2038c3ab00e14b6e19592da8f3307cc3cc47a181921e823dbc0cd0f6d371e37b8dc6a67f19e4acd4ad78e522b5a52ac64f14a94cf68d790b102f241d2995cfa7216205d483a4fa5ab824cac7d2533b98fe178c6535339a0fe40540bd8f82a65705fc0c18f54a6474c9c771531fa6261f7a98acb6116d6148c5af5033809a40ca320c6410c9610ca989c92b13e5461e3778972a0f7347410f8d20a03341ec80c4fefa30e3fbc88e4f21848e3c82987c3bd2e9210a2984c3af0e6e13c2983d1a32a2e44aa672d5650b591e36672878ca56749e494195e29f4b3e94857817b208149c60ac8568a3cf1c543bf92b30929430eab581e904fa0792801c2ff06693ffe10483c89e0f00dc7834ff58cf61b2c7bdd5530d391d3e32a865b15c10f2653081d0814302849fc874f0286496c34791112d4e13c41d09569079202f2677cce920b240140c590b499d33fd40b98179208d1e366778ce88ef3479c3bc86cd0f1938060b08f4c8e9f508c3a78f7b0a6e3ffc34890c301b638027bdc74f1ffe02849fc869124b64c3a3a7c0a12612400c9848fff2186036c05093f90d221a3c7bd8595075653bc3a780b29ef7490436c93f924e23dea982c18302fe3d6a861cfff0d224c24982930701424fe4348816521862b4a988c1651e994c1698493052c3e1a44984930524e20284ac2530581423ffc98493f90d221654a9395f326094c3e98795f307414c1e1fd930e9fff4c247ff930701423ffc9849003ad7213027ffcfff20065a640b4500381424fe4984869107424c3c0b84fff8d224c247ff927101424c3cac24fff81424fe49848fa9a4821b64347875d074244447d44f7baa423ffa6d5cdab1ef5065680290b5032a3df273cce79200549c61d59270a61f0eac2c79270a5d307dc0f890bc9df34ba488340c5818a3be2985c12f026a3f227facff502fe41e2984c0a124b51c163829090a60f14dc2604db39b6642da050c55f0982157c0504f119e223c9c9965305a08a36cc7b686951e653aee045932d1fda0e2475d52f9828a13b2700d2ab04d1028605083ab0d224aac9058e00a5eb030c0648efea5d30af481b40a18d2202843a192ab24165aea973c5112e5119d61a8847e8143510490592ab0aca0ccc3c5871f0cea1d7434880a10e825aea91bd24d02e102863a380a1028a366c216969931721754a814f339e66429a33ac55f0ce945fe8449005057a41fa7f7c69522fd19d634892ab241619d41d58e0189da0514b5d4675a4164aac34882690cea1a3c260871f2556508c905875d1fde3d345698425017a026c1d7802727aa48da55ccab91c01031606780c4a55b04a409a901ea52f412480b8695207549be16082bd226d0ae681790150572407a33ac67524dd3d963178de3021d19d63ae86910e3e01dc956858d0b12139c274816f2be64ba47b292e701b601b4107929700e62ebc3c586fd0ce94ba638f87430e7a0d0c039801d2ea54b9eaf986911e323d9295fc2e303c94ab6a11856500ee14f4993816f2be61c0a94fc74701e20a9294bc33f067a036c52550c981b64322516c9cf13b2148451e49cf939e291c2928a2ca51b1e2c328528b9f3e41c40c3903a80e7036c0394ad3a08a2b4c0b98e91110a1a548245275a4ea4164802818921353d167958f450d2a3cea93ad27520da05f47fa527582ee4f5a7f1cfe31f8949be2af84c09ecb41149378f650d2a4d8a938d25909e53f8e7f186951fb13e560ba8f94a36346848948695236149be8228ad302ea3e7a7b2d36915a53d367b28f4ca44f0eac2344fef8d2216842cf977d0ba93d967b28f6902f63fd27b2c17502e63d6a499c0d700e516de23685b6910b3d9482f47039fde1c0c4998884a08b489c8424fff8d1e1d741d0809b017a18ec0149569270e41127d4c09b017a18ec01493989eef3ffc0c98f769eb30f1c1de853c9b5736ac7d48f58a4bf024c059524d8a1e14f291dd0b302ce3382819c0492065) (q (ReplayFast.packedGroup 6 0x2be62f38af88c371bcc30d52a18eaa1a0c10b92a08fdf1c2c37787ee84e709cc5754f878cd23e1a1b0c6fd0c120d82672c65519c9120e2f38482a7d735741668c3aa1eb052487a53e78e3a5aba9f1c6ef30914f4eb47874ca6a734440748c20a5cf196c12c8217047d4a0e941981ea1af17b486b4d9180264b9a6c6cd911b194bee3778730a5cf42a43a452bd827a5512958ca0f0e8906a60d48d3aa4031c2cbe542f985f220528c5c6f518f9211642291e485f309b417c4483913a21146d142b5af0a0ad4241515f908a1a5a163d76b03a60b1a8add33f18fd455e3469740a2a71b743a45133a402446a7e8c661037e4b3444085e104aa3f44a5b485d8dee2172897c60300ce3ff43a651278bda52da877d2bd2d55433e2f092cca12f179c4cb4bdf8dee1bd45ef44078c86101a84ac0c72c99423e3469742a0d7088414081b68177011c05d46438c76190c356506980260ab482bc6dd0e8d414634a9194a05b1b4c36d87469f1f569c1e546ff9f1e1bfc84c4fe58316413c0cb8fe4a04b53d4c3c4963806e503c4b1502183e207ec8755001a5ea03047be4ce181160d5467040fb81f64b9a7fec20b03913fee373989305613dd643885271d0734142648d3a90e321c465c409f813e43ba63bcc83099231da6e9d2b11a6d1ebe70d818d1ba50a265db84c9178506261449051212a06247fe47ad92b23a0c82b45738ae61eba34dc69b20b115ce3d685728f5f1eb4856420d841a0f22303c0cb03f61eba302c6070c0a02120d6c1ad2da9054e0a9909502a641440c68f749fe354fc17e822301fa00c27e5c6a90d4659f27c9d0590aea41e23d7c2330f5e1f8279bc6890bf63cda7c7c6ff20013cfe79f8a129ecf4f0c2154f63a2c262f48944f3f8a4e271a794c975022e278a76fc3950712462a76aced502ee4bea76ad06b03023d9a37fc6ff21a63fc40c28fea9d47037c35590ce9c8f1cfc39c86ea8ae742d42b990a68317062c0c88ffa913f5d4c01396b090e313246624813a0b23df40c6909a8f3f1a8c89746ff82ee05cc816447d81b6436a144d44d1e51054e0a9906902ea3e3a0a9c17703023d8a02fd17302fa411a003c05f000e2c140a986d10c6e1dcc2e585691d463b7c63d954b0622347a0a9c00700be172c2b48edf1c8e15ec76a405f9b7a001e0a9935308fa017c0a9800700ee34743cf80330e161d5452196d9279a05246848d1b19f65af468b846d303e166c37890210bda1bfc46482ff29d22534438889f05122eea3cfc1531eee001e40980071486172a003c47d000e017e0b6816f2c5257cc41d400788fa054c003805f02c23cfcb14904122be1e7c84b82332d32449a02fc1712be64a9c7d240079026290c0038161264e11f4b1481550ec20ef47c984092a3a017cb114f93889e02f40ca44db9f2640b40bd9098800f11f40a993e327a6456c8478fcb000e455c67d92a7204a5ef4244841b22a5001e09b80d1072e35940d080070f9a1f3c3de8be92a02136c81282d3287a44ca9f1c171102611f44ac95f3287a06529e9c8131486054caa58d1f06262eea409c47d10264f4cbcd85caa7a711f48b1815327a5204e0a4815310264d4e690855319f54a069a99280a7af17b44a652718652603a810c6f10bda19ecc0f94e911960b2c43a956d06713dde03b907a9eab3d547bb97b897c31bdca004ba584d60ab2001c0030fa12b0e3a687490dfa55ea23ec47d148615a223ed2710ad2582c23e815320f62b0c0b64b03a11640840b9906495871b6cb3d947f05d6043a1d6c3ad1aa1204e68f8c7b15be0c444094aa395462c0c1898ac295472f845d2831115452c0e581830d193d49c6938814902a631ec6908b612cd6308a409cd1f18f6204c69053d39a3e09dc63d53cfa7024d6a9e5c31b1a214eb609a812920354d468d4904309124642800d055031240028b3c6ef185144be354939ca1ef114c22c923ea12f58a47d2415382a615a42b75093ac065ada0a9c1532141408e03e986e97131b2c3bf451bb13a2ada28cc6f7178d09261248b88811f459c84b85790af6424a046c08f011a222a0a9c1530a36146406f9023041e112491f8b7d02e1408e5219350967344bc87b82bd20451466521987a82a70f1c0a98519083e05b4b148f4c82a7146c92c8153275a15bc20f811f159117e659c85f8a78f152c2a48d06a78b61fc69f4d55827235529e0c0dd24bd4eee5b484c916b94ed637a86f717794eb65218334a6b72b54a91451b94864284226851aa3bb0c441898b9e8a37146c85047fd8cca1ff28b4c651012a4e928b3d09722ce15f484a451ba3ba05bc06e875f078e1a2428d847d21b61aa48b48342a3f7114c22c87df312e1d328eed0a102a64d448b4c45308b2289c0a0923f05be043a58dd0a306522c6c18991faa12f45b48b4857f212d428e19490a2970f1bbc5c350a386622d2a771cee31db615ec726456d8ada428a8cfc10f144d465e68384c91a794286850970e8adf15bc8ee50afa3b61e6c52450a985ce4d6a851d0a3233e15d42bb9196a14742a48578573214523d66dc87448adb15b447a446388c6117404253a3835a0824a16519fa33e15fc8d351dda16246a42ba91aea18345bc2bd909aa1435c248568579214d23d69d188f5215515be86091dc8adb15b42b8856f21414e8e2bd857d23314e7606e90daa3bb42d42bd91aaa183) (ReplayFast.packedGroup 6 0x1d0c10589470f8618dc4aa808b06aa42cc20780dd0756628c4dd92f923c64c7a4ddc00b0e863684aed85a10b4615ac26f9387020a4e143cace4d139237f2105c34312aa082c1fd800b0e86367a105c95501160d543738795041648ec156420b8f2a255400587430416022c1aa86e724760ac23cac34312aa022c1aa923b128e002c3a185d5319e2554670859f0a6e02bc058816513760ba49f9879514a526eeb63942313bd1f0e04583550b3e3a8473f8ee11cbe3acc3e142318dce167c0f28e5324a208c44dd869517dd23e629e8da911f205a24aac00b0db218fc31b86d11b6e2b3c35787472bbe36fc58a83ab1aa225526dfcdb70db21b4456787470016022c01d85a10b4615ac26f9387270a04146d095db1c9a316c99681292c52385a6dbcdb7162a05b49e081709b6f2b3c00586d90da21d1c58a83ab0c6e18fc357858f1aa2367a6d4c5a50b4614f42578168962b2b3c36c86d10e8e2c546cfc20b12a92c5600594ef12bd2b3e755800a9393022c01d8c5b025e4cb23c9c5f10487022c7268ecf1cc637f47168e9503ee1e4c121495581160d542cf944a8f2b022c4e48e628017002cc5845f1b18e39b2131d60102e64944707857f1c21002e00581411bb6002c13186d90b3e1684368874512aa084c9d890f700a2013c55c450785c62a8a131c00b2bbe050458a808b06aa18dc2d085a50b46098c0769769050e573c2f890b31c26628c0b089f31b7a00c499380871d92397c6e28ea11ce20f7428345f18016058c13145d18116167ca2c426381160d54323863704c6102c00595df162a46f42e88e411c6236c471d83dd046a2b3a2e8c00b2bbe18dc36891d50c921b9c18491bd1d8e2c54045803b18b60b8c6d08aa31cd637c472b804b03da4cb2131c00b162a022c1aa863702ce42cc96e98a326450986770857b1dad002e1308ee30ba2002c58a81710b3e1b6436887450b4225549d88dc3110217c2130c2611c9908c6045859f1b76395c1188ea484c3167c36c86d10e8a1684005895527621a446e18c5b0ba205946f4808b007616943ca8e851d4e0bac6d08e751ca24c0c02595d51b3e36dc1308263048e08ccbfc8da88ba305b4005816907f60374a7780b3004a4edc55c400b962a022c1aa8ec7001642cc70985d10be251c46e08cbc8be3022c4f98dbd0e5618dc2f898a301c64c9c6fc8ed28ba3002c96e808b06aa42cc58a872b1c5201dc993400b962a174403b800b1d9649340b28ce080170b8c03b8165001627cc6df8aa28ba32c5431f86490dce174419b8309237a24a41938eac961f12cc090420b81160d5431b85a5041650b22e8ce05319e3b1c39586d90da21d148de82130ba25e3ca3f8da11386251c0828b0f1bd9381662d8e4101a638da6edc2e32ed12c5636c86d10e922c5436c859f0c6e1684368874512aa370c9a393b09b6f3af40454b158db21b4458a87488f6f022c1aa8e991d3a36ec6ed87b71d352c5658a8db702c616626dbce43162a15ac17195df1d8e16842d292511b5a04b4ae794531cf638cc6db83371c0a05f40b98e229c0b38140f68e069cf7022c01d87a3265a256c7208e1b2c9236c2721cb1502ce1662719ce3103da38ca70fce6303da39d26dbc08b0076068499687cd1ca2256c6db8e7b0916387a6f8ce3b026e3a7a58ac56b162a5192005cec70e56022c74f8e9d1b76002c6f84df9a3de37e258ac59902ca1cac2b5808b162a3b6a6f6cde90e56022c01d92d3265a215499a8e42961f022c7288e7d161e37b2096d5d30259380e70196051c853b1e045839107263b1a6f4d5f51bd151c6395808b1da63b246fc800b1b8951960458edb07261cac0458edb1d9e37f40058dcaa8bf320457292051a1d3ab6395808b1d5a37ccaeb8e22a8b338c471d8db116663922701c139026e38e2096ce43025a380aa29c04b0092381a72dce6f03da396a728c1f503de3942a27c06f00d211a2715ce2b1a3951362608006a8972c5cc028ae0a87b1584b14543b8c7e18dca1d86ae999f01bc0368ccea877636435954378cda50a6344841f2cfa1acaa02c4b5095a110a8b5d16b0afe45ba9b0c6a131ad4a3674883972ab50aee132846285730ae415d9404a45f04ac09a9004a09b13040a389f48c0b19b49b08650874b099c322863d13ea181435683a529c540862318aa4835306a464242afa74a0abc11241b18c7a06c42ff4ff98ebe48ba66ed02119b9204e409818102ee3da27fbc76106024a327f4cfb302f63d227b7cb35165a13245984f5f8d12194420a86b29e9f3d7c7a78f6f030e3fda7a7c17502e63d3a581cb031fd241347fc469b8d3641ca937d10324de40ba041c08101060bb27f4c17d02ee3fa2a0fd4cb1a35505e35a952f0d653af61c483931d790d8e0178362a82b5edc1de9257085947e68f891f8a82748b4bda4c71870631c2a07c70b2b061cd28c0d18123391fd60fa87f49acf07cc6b35405858243c29fad81d1bde2f928cdd2f520023c528c0c695235945f6341824e8bff17fc0f04aa58c7a2a928bcc5930ade41ea2ffc5ff03d1431e0ff81f9218d03f623c828301f938a60458df91c52575c76944a5894a45e28bdd18122fa466c1ca917aa3030e5c8c04fb9826204d47dc518187220e648c0517d87260e6c8be53f389ca138c04253ed872e0a9a5a6c685169918ce6598b131a6a2e2c63086331b39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x638c6e18ecb081e2eea096c177000a18fc31b8181025a002c2cf85a1048618420c0c63f0c6e1acc0058deb1dd63b3c2bb8e4c82ef060413181770462059c0b18dc311f253c44ab83dc846305dc0c08d8504c6370c00288f90c6e1b448ea816507f6107cba98025046214f20bbc18104c6370c32486d9030218fc19b878f04c6111c6e18417270a17c4002817702d2143c2b493b92ba905de6e1859f0b4a5b540b283fb0b463154a77899b02ee3932131c6370da24754105c1813126022c1aa800503022c1424584872476058c0b3840b0016082c60484c08417174437381e504c63a94863820a84c7098c551448788163614c1784868c0f0094ba9440b80161b9c2cf85a131c61844c6891bd0d2231541d18607312617c40b381e51546102a303c6e71b0a0ab46f78bba89172c140c080050916192431f86370d5a17562cf85a52daa168e778800b01160d54373859f0b422c5c158840f17c5122e00586d90b3e1684c718611237a0cdc474907a881738ec62d840a890f002c31f86371085111e06f83ab14950f7620f8a2284876364c4b41318262258a118cab9214a048a0bbcde9011600ec62d87a302ee1ef46f9961d1c45060631f8637025a002c2d0859f0c2250ec31f8637312e1aca0bbc7af02ee06046e8412d8d5e20d2002c005020b04146e1863710fe20d2082c637268e20d2002c10519c218fc002800b0116167c31b85a1025a638c3568ef11d9e372c6c183dd0f1904b6082863f000a002c2cf86370b4254b43088d9f068504160b380050c6e18fc00586e70b3e169408296d531c60ac435693f5000a04142cf85a52daa1b9c158800b31c63a9c06d808b06aa32dc2b5820f028a366c2f88e630c7e18dc356800b254637f414889c917ca3922082c0050c6e18fc2b5800b01160d542cf85a10b4a54b43088eb1068614dca7795cf090e375c3ca4005848600140b18105025a111c11898930ba108c60968c5b0461111eaef88f8825b002cc6883a30be216842cf8611312631543488ec70ad6543c6d6812d1cf638cc62d808b06aa39ec22381a11cb21f340f6895b1b6a38742458e6e88173b1c04583551d3237c422342319c063b1c2b58597316e631c20594531cf5082e2e8808b06aa167c74c8df10b4627441054105800a2c140b182430a7215ac005859f12aa17540828db11c76386c7f98e370c0e38e2082ce031c0a3b1c0d087cd12b6041411897fd19be39ec0258db51cce1f8470e42319c0618dc31f86b11c0a3b1c005859f0b42169492881cf20322fbc3d08e7b1b1a2f94118830f11c917564aa859f2bbe394c71386370c7e1ac4702856b0baa543c3d0cec70016167c0968bef1cf6360c5284005848614e458281690f4200140e6c63f0c6e257a002cde91d8e15ac00586d90c7e167c2d0861131a21a44b4c8c5507463bd46eb8ffb31261edc2238005066e1e3c43c8b1b0399257e3568835801620d4c0e47a18f42367c4aac00b0c7e167c31b85a10d661842002cde91d8e002c045859f0b425a7430883a30d2231542f889551c8236c4719800492ab022c1aa8c5b088e39646668e8a90871ab49fa48358016167c2d08d7f12a9090e29b816702ca167c2d085a5106a5b54a7788432da6375c12148438ad653bc2cf85a52daa37a47638da11bae022c01d8e4d1c3e316c99648358b2e2c143d0833f29de2ae4acf855d06691e363c68ce6888f210c71981a10fa220d42238e5a9087022c01d8065265a210c2238e4092ab002c2cf85a117cd1e86005863f0b3e18dc2d086b30c2217547228d348f27273c51693290a4e272a1e8c31107a1121624289e28b47022c72b85a91d49102e20581ff03e639a2205ce9303e239ca105c08b1d4a36ec71083950f4104160458e9d1b76122c710401583ee43a2005c20b0db21b4408287471b860054005804f12bd005610586d90da204143a38dc312aa102c00a808b06aa42cc705440b8dce624c0f2401584161b6436881050e8e370c5d7863723aa002c04583550c8e168cae3840b002a552409f80af02ca277a2d1c20b29e2255436c86d1020a1d1c6e1863723aa002c2d085a50b4626ec27281430a7a4e1c25787929377082c36c86d1020a1d1c00583af13ea2eba4aac20b0db21b44082874700160ebc5d784e913e90416105800b0db21b440a28743041e0414aef895501be36840388d9b01160d542cf85a1162e3dc24aac2e30da218dc8ea810512aa26ec0458355216647f496749bb80161d0c08295df0da2051410586d909be139c499962911f2058455c4955820a002c3a18649abbe059c47c410585c618dc005820b041e051404583550c8e041432495c721660eac43780438086251e19b8ac88c93041452f820a820b082c107800b028a022c1aa86470c921b9c31b81052b8e251c1d583fb2c4e589419b91cf0a625ffa4a3c00b0416083c04583550c8e18dcae387430c7e1ab413448f98116167c7538ef11b962ccc73141058c6e1b4400591d50416083c0a281050756037c2c792f90f7223e2082c20b29e218dc368800b23aa1d0c31f86ad1b42266c5be85d1020a23e4b638da8820b316c005874301160d54758803b0b42168c2b584df270e041475d89c90252508c6f347c38756163ca91440f9d4e37f41488e6284170d0c171800b12aa022c1aa820b21660eac20780dd0f8647f43ef47c38016) (ReplayFast.packedGroup 6 0x285469e8649271e22ec45a88672582637468385a31a661ca440097a90c4d2006009827b088628cc23590f48ba72f8c2e9852d0a6e14e428f8be1160a2f9c2a885370a72147c5fa8c2716ce1c5c197826d295a2e0446588c90b2e4bcc98e873310022eba5fac3b5039a2dac61583310e2e09b4a5688cb1192231c979931d252a1ccc28295d1175d2f9e2a88be6960b2f849f48b0497c3331c5d88cc317c2302a582cbe717de073437b8c2728562c149bb4bef96d630ac6828717295a11b44638beda52a4dda5f3cbc1039a2f125f1cbe70ab62f8a5bccb790ab6200622b845107061f7c4004be78ba614b429c8fb70a6e2f9669f8cc9178e30b468386f731ba09b4236854f0e3a217ca338ef3109234cc6558d2a97c7165c5eb82eb05d230325ebd3d306852c1e69f8cc9178e341c57586f706265e722e9c7610a5a14e47db853704f63dcca3f896529160b8c72e8163021a559c18e874d04aa0c2488f85e1146e0854322864f1146165c29f85d3160e2ebe6988cc1039a34b22e9cb810ba62dfe6648b6d185a34cc1da929c96674d4c63c4b1b891634d258bc85f0e3e55ca363c67d0d8d2c562af8596960b09b4a364adb8a7e1fca56cc2cb0ef51b1e10d94a30d8e40e2567d3c303292ae637a8d2694bb4cfc6994a59aff20652529c337239d29460a7921a800b00147fc4a4d800a50a2516c0052809288e0028ff693f300149b04605800a18124efc005282927460029436939f00147af44a5800a12924e5c005257911f6002847c9393001472349bb800a3f2a14fc005053d1e7e002879e885b001421649ab800a4e724cdc00522d1258e0028f9087fb00141fe495f800a4a7a4aac00514b9144e0028512925f001486d48f9800a3c5a44cc005113121de002887687df00141f74423800a108a479c0051355104e00284128b0700142c148e5800a629245cc0052d21228e002967c90f30014b444443800a110a04ac0050129216e0029502854b00141524843800a594241ac0052b85204e0029542801f001400743f1800a0fc204dc005013503c600280f08fc3001491547c5800a490a328c0050ca11bae00286ea8f6f01e406c812103291ebe32b88ec8f4319943318ad88f2b0b7c1708a5a8f1b0b7c1708c0c8e671dac0ed85e11e0224fa373c53f0a3e2e04a009849116a46e4c0f8c468dcb343c5dc8be118411b660ed933886eb0d1c1ba46d186565e22357c259049d1ab62e18b5f15ba0cc4c0446498dde34f2323d13331b918fe35c98488bab18f432286ac8987130c2ea4637822e076c8064627985a34f48fa8bc68c4b0cbcade45ff8cc60cbc5c345f18e6623cc39a45d59abe153c6bd44858f065294a6784848ba30cbc59745a59aea31140748c968b471bbcc2488bb10ce22f443a86572dee25e499f91e52f0a012c0f7843d0b450ad637798491176219c3a986790bce0ad44bc45a382724fb22d0c55110b5167e5cb81db17ad130e2a898908917309c7908c80890f121cba8818302fe3d4a243cfa12155062e37f818b1fca434c7f544858e2a2dd20ccc70b0e65063e0c28fe4831b063c0c68191030a06647ae418d831e3b5482a818d1ef1063e2428487031e413a243c17903063d82242ced52131118636a9152889f0c74409440fa49217fa205cf8f085505de136817681eb03d449741b1b15606c20c5c17903150f760529000869f09c4a06400b8256002a16cc58f1bb1098e09c8fb884c30e4c76f4243826e4eb2118c6ef26dd082e369834e839b149493d92cb0d720ed436097d70a0106f602b8f1083031c446284105820a5f3a0bbc32d18b904b622790b8820b189c312408b81f2228a00cc66515b5002e0f882d8800b002c04583550b3e16842d2800500da014c02a8ccf003238fc7248a4d039638f200cc00502ee00140058ccf00a23854027817b1bc1001608280050016022c1aa859f0c6e169400c812d21660eac5fa81bd288613d40c0942d028a39246b58e3d0f8a2ef20dec005025a022c1aa801921660eac1e78105001618dc2d281bd288613d42f0942d028a35ac6f78cf117c906f6005808b288613d40c0813f1bf638540bf89191dce492c76041818016632200cc005020a002c2d0859f00323b8c715401983020014082808b0076167c31b85a11dc2392476b8c5b04c20e4c09b8d1713e236f46848b7f1a3e4c9c292954b037a0a9c00c854f09023b0445c8ee6837b167c2d281eb037a072c7304181800a002c04583550b3e16843088cf1025b00147058105820a04b20bbc01f003a002c2cf8461141617944fc412d839a04b400598e312a904b600281050b310016002812d001601ac03784f5000a4a140058ccf00aa014c02885a11db6385c6c78ceb1d8504b6002805500a2002c36c86e5025a130cada8484825b002c0028ccf00aa0144037859f0b12162c8249285025a278c5f697871b062962096d2850016333c02a80510b3e16845128a5314ca2e145f640058c6e1b448ea8177030204b4002800b041637646e1800b0462090c10790f68463002c1188dea848739141188d1c830306040bb812d0486624c47c4243801618fc3238dc31b266342118ceeb1c9a15d476d41818dce1b4437281770db20594949800503020fec5bf853c830300140bb812d0462167c2d296d5030218fc31b86ac8463167c2d296d50baa060637382b10016)) (q (ReplayFast.packedGroup 6 0x3752477c0130e460b8ca3f874709ca36e2400c4550dfe20044e9887f89ba13844fa480193421bfa3c6c6ef2b450e861d786432ad10e16b4c8342813b1ad4b1f834280530e8405e8029013a0e1237fc3410c8e44442c494230dcb2b3c67746b784364db21a0c6b70322137c29686ff068213a427385890dca14dca1180a10ea61d8c3c68be51a291e860bf93068f1b0b8c13d8e5d2ce207940b182090bb220ea372c6b70322137c29686ff098a1d8c28f85370dca1e3465c8a1519f11b9633d86e48f1b19eca0086bd18e91bfe29686b7032216241a08d9709be13146138d0f1a0234e410e942b18e91b966058c21266e307a1a0d3750a5a1adc0c884df0b12147c37f86e51a2a0d042a78d068dcb508c28f819519de05240b198b90b4203e48f986e48dff147c35b819109be14b41248d390dfe517a399cf1302d11bfe2a885531a8919be8b9909b02fe40ba2fcc66f0bf1063e9fd91e083171bfc0c7818a8d6f191c27484e70b1e27d475586b68c8f0644051816b88aa2c52051c539014605ac69f45ff83a64d346b7416b8146064429685370a72147c6898cc718560ed438b8adb0bfe0cbc5b58bef0d0652b446588c9118e4bcc98e929526ee141423586c50d9205240b58d3b0c8e2f14a3d821518062ba2323c32f0b4605dc0888c711a6105ae22a88010e6634c2051c647014605ac32481910a3e1e843c686e70b2e14fc29b8cc90ab64e24683478d985a1e3464347a182d614dc61680a31a7a064432385390a3e2f1c166826d178e2bac58389851db234aa3c6d29b15d51b9e232879512b20d0c08689f48d5b11544e946478a5a34540b5c0a30a6e0644296851f2e22191c35694030dde11542cb855b183e2d740b58cb88d5b2b9c6628b690cca1544a568683042e232c4639039252a1b149bb464795b61ab22e8c3310ba1162e331865d19a50a4e8ee8abd061e2a7a051c52d0a6e147c051829328621e343134341990e5c7432342938146064419a82930682165a149c52d0a6e14e428f858b0525191e643920515d50a4e006864727be59bc2fd934d0e421b4c17486b503c2009c0158f132ea60a4a323c53f1f6e1b9c47587a1240a31fc59e864718cd1e865658ae30c8e2a2a373c7a10dcd1e36332866315991b2ea4892af0e2e310a051c1910a6e11544008597014614fc2968f090ab61e3418e8d15197630845af8d0d1a162b74365868303b6085c1ea923510fe2ee2400d66f0bf61c8435a83371001028e0c8852d0a723edc29b851f0145200619f833d04ca099c1758db925621b542ea91ce8c8f1a0c1da859d2236232c46488c725e64c7494a898926ee200455740a38a7e3c242ad878d063a191c6648cb9169e302c6608acb197e1b2c23681db042e1bd40519235176221fe12a8e5c8f1b0cfc19e826705d636e443f863d14a61b5436e87448c8f198c1da86470f1a1a0c78188cb1192231c979931d252a4de49bb8c1f19fe200636487328f1b30b45758d3317ca085c3c6464796da2d943238b5c8f1b397412a929c8ef7302c0748c668dcf321c6168b6d0dce0c7c10d948b05c60d0c12a8b7e8dcf30b45b69213178d0a4e152816883230a4c0c885390a5a344a313cc7916be4d145dc4191852606442968d0e83230a4c0c893210a5a147c9ba8d11184233e415a95811a190a4e0c882930a6e14e428f8cc726ea34ec9908c2b0e223414236854f022e4ddc42f931d109225f4a1a8c8504e20c84444872d05890a4e0c886e70526309c99094470a6e189c6808c81140e330a313c33317023692149c19126420644373877b0a6e147c32b855f26e656042cb84350c4e0a4c28588010f1a30a2400d33f177e31fc3b68b648f1b320c5038d028c4f1b743c695670686189c156477b8666534419f94492d322b22373d37503210a4e6338bb11816484c5a741918a7214b41498d13052614b46878801052614b428f86e70ef6170cc2488b5237222f443a86570cf64bb4477853f0b2e10d434b85e1127e0c740c88185032e13fc82c98bb200924fec2488b523720acc6ee8d4691df607cb5b832919311deea1886e48dcf2004149852d0a3e23bc2e1851f3092195c37394010b2e10d43bd870b188d23be61086e5065e5004312948b0d7e232c4648b5f1a1a4bcc98e873290030a4c2968d14814709b487780a28ba70ca42a897d5029e0ed436085dc8b471c44c3342938a6e14e428f85a30526174c66385d3076a17fe6428c2b029e51ba2e9c5d31986319c0a785a08ba715442e942938a6e332429c8d3f0b46147c69c8c87185a17fc29f854f0b2e341c21a82930c9234f43888a5d111211acacb429388a2115c3918d9105262a222ffc14f076a141443292f7111a2db22e9c1cd24f652322d1c52d0a6e14e42b5851f0ba6168c40085fe8ef719ec45e88b510ea46e434e927904aa23ba2ffcbe10ef634dcb6f8c270bfe34d23bdc55117c20ed433d93d117ce5c440e6877f185628345088d3b11920b34136832f04624c74433940f127e1dec16281810bba0e6c0f985e1022205cc0a482a7275649d45b5825d24492006b88821d10021dfc4638a330f36331c66293e3198528ce10e877f146649ec69b4a33839a2dac19891c915d128569f48d05039a34022d1c5d30a7214dc2b5851f0b45200613d853f0b2e1e341a1895903ca189e08682091819168e69f8cc91a72) (q (ReplayFast.packedGroup 6 0x21044b1816902da02541fd83f10b560abc1668bac90835fccbd247e984ce543c51387e92fe6143c09186078c0e05a23f4cac718e6199c5a582172a1e095464d9053076a4a7463f87e902d25d4c01380251a965b323f4d2a71e2612ccb6647e18d0e1d743359381125e60dc4b181688b3b0ccc6418333066e167463f87e10fd25efcac093f90d161d6456a93f9242e1d74b5693d92ed6108420b820330f255acc558f1323fe48f47a7928b0ce60b3440dd21517511fa665793210142323c08b93592b02327a3f0c3330b3a31fc9fc868b0eb25efc3c3cf4d27f21d74789809f2d9a4094bb5842113f11d6606b80bd084a009c9ea459d86662cf40ed85c7243e095418e86d9016a5a644e692410bc2109483f8fe70b2305cc82e41878666014402780532ca6061c63f89150db225a20c3c337063a16440c3875900ee16744ca4759aca6061c4c3804f00a201b4037898f0b3a265490b8617130617946d9459d862223820c3d65313fa246c10d82710e36076c340848f0fd61fa498e91db0592499c029804f280e061c7b5459180a2013c38244f9898a4bea258c4b1241e0c4c1878ac08963326c57f830d17b512ae32385908477199449f96e10475123e19e8343063a4d2200dc3491a42006c63d941b076510ee347911687672b7c68f843b07662eea21dc01b18f60d246908333069234845b092ff1a32430cc6a8c2287830cac87943b38626006c63d83491a420ccc5b0983d18450d265b083310d06006c63d89f3069229c403b8d1d290e1c2c3c388cb15be0ecc90b8d1687672d8410b888700ee347400d8c7b13e629c468496bd0b3640e465e853b28a25b645dd91271a350d2656f83491a362d84198868313e6006c63d83b30a3e290c68485510f0a232c43a92550fc6347c0e696bd042e0964b7a888f1b461abc34e8bbb016e5e4c13d883f107a1f5c4ad965b25ce08f40dc882b257e267c68e43b38692346c68f8adf18462d8412c83312d7a1c5c31294012566232c37785e124aa3474447978903a6455c68c43499a3e006c63d8b6106621a0cb5e89f30692147c1d9853d02b229e4611853f24222e1c4638d1d0f362b7c28f801b18f627cc6798bbb04f651ec8f9863d021a21ac4fa8e5c8767006c63d8b6106621df43b096bd13e628ec3368d090aa22e1c68e83bd089a4b3425e842d2b6617842b484b1093e12cc2558ac51a310d2668f8b6106621a0c3be801b18f65af44f98a431a1215441e08149184648442a6932715be0ecc1a483131776004c13d848e878327cc00d8c7b148634242a8877d07822eec009827b0876231c94a848f197a4c9c972448f93e6006c63d8a430ec243ec2b487e1077a1134a8495f3079510ee5b086832422308a1e0c9f3003631ec5218d090aa2347c5b096f515bd0ece5b082170cda006c63d87611196231c92a934b1a3216744c483b30d121134678842d1f0e48b21a4cd1d0e164d0a13bc44d0cda0f04ad984bd085a123c2b092568037006c69082771a36308c33d82ef20f601dc68f88e715bd006e5b0843b0926347461182771a360c8456f98611a321c9427c93f90a7e2b7c10c84931846006c5dd846d23ae0d2428f87bf1a3d17362498d1d18460c8413882771a36179c4d991b70b9a045c67d45cd80362eec0a4814f12a63422249c2771a36006c5dd82f9a9024c8405042d58142520213bc2d51a424c8417c801b177603d413b849289f35efc6844493984633ec08b902685ab124c00d8bbb1cba124c611832305f209545b08adf0d060c4450189db05a9124e3be82ef20f50be668f801b24b90b5646292692a26346200dc2f91a42006c67d8715065209bc14384f905aa347a00dc2f905de006c24944f985f20bbc7bb401b80360be4690832904de0a1c16ad363061e13e200dc01b1a320b5468d82f91a421c2c7d78d1c85ab0be469096bf05f2348433d82ef1b8e124a00dc48105f2348419496bd13da27c433f87130036346c93c8dc71196232468f92f310ea219c03b8d1d0de6179c2e691e52f0a23b439881ef01a60b549f6401b8eb234245b082f91a420ca4b5e91e3306e147c00d8d1e8eb30be469087130cfe0bbc40d830f09273ddc68f42f9a642308c67d832105f234646118adf061a1c645b042f985f2346c611868725fe0c745b087591a124b1467d84930ffe476ca1998371a3d1d6617c8d1b16c2086c97f831d184609bc4588815263a10ec249c1172636168c0e9934d1a390be6b5e82f900ee347c5b096dd05f2110618e944085f311046118d1d16c209bc16682f91a32179ca3942f99a3a0be4ab78ade88830c8461143498622199410c8d1d0dde4bc461141158eb25fda082d21715c1002603b8cb91816331438a8009198656c43ba96d9306e2ec4376851f197609b42368104801300242648115197a14e43df8bb12abe2b2a08ac1151979002638a8009022a32f42a392cb1192212465f939312fa32ea08ac539279a32fa004c67b0e2a240c32a85ed21ae526caca8547115e229c43a884111da1a641c880d303ea110441f882700120d6c08a8349068e124a566c70b27ae0aca52ec32d0e2e5f62519c54b06520c3cb258367116a231c8e8454d82de05b4af9950f0e0504162a681048e33086c38c81db253128562cd85ed24fd28462f69570940f05d47d149d3aad647fa14ac6f723b20c4c14a493f8cca) (ReplayFast.packedGroup 6 0x308a0dac76304ce099415783b282d710c40558763000a061c19b83330ad64c840b58c2704ce09941a88aaf062206d430692cd0a7a4c9c8b041b5955e0c442b5871f25921d744fa84f92586050c28892cd10f20ef44e8873d036a3cda288c7630a7a297a27cc763083e47ec20a9619089a20d429e9327013e1c0a0b5c71f04aa0284a4087490e9a1bb42f08bd702d510c62b2925b0aca02ac002818708624fe499097bf078e1b6c28a86ff189a173459844318aca061c19b856b26421a3cbdf8403078e1b6c1c292a7085e10cc28a839f2b72058c826952282d74284961851f061e4a1c33e8b18815710c40b597f304ce02aa0b5c43104ce13e42b5852b28ba59dc22a816b2b0200a227cc00508620c7461595b12702308400d851110ca4bdc27c8b2a8a235fd460544f98436053c9ca8b92886310c403b8c2a8863309c0c3843107474c842af83a28863006c613831d066e0014218865509f2309c18e8337000a10c432d8ab68863309c2189321014213e46308c3b099215248d590ad0aca31240a79073070a4a9c7d1817b26b113e699080a1242e314c61984c90a9246ac2b28c4105564e046094431984e095427c8b3718c219f42f68699112a219c2189321187513e69908c270a2230e42a48b350cfa1d7412a84f90d3221442f08c5718325dac339923289f32cd410d82551126224494a91db0fce536c05a84f9188e053c8e593950a3e59d2288c5a7184e17b4288890b121e4c845968f6f01421c3c8ae91ad215a44f486b96ad026a067c14581f71ac114462f686f104aa19f434c889511262244417886723b61f9c2d681b904aa19f4a6d80b50862086c99084f9185e053ca51939504d607945ca44f98d1e159405580df096d0016199800517f90d462de871f06a10fc63a4874d0dda25da1d1c0a105f5053629586ff012b11542af8594800b0254002833706664dd499080770e3e320405087490e9a1bb42f08255190a2cf41d9867d250e148c0a64095800a1c7c0c3833704ce09942de809506a3004ca408a610e8e050c6dc42af941e191c5eb8a16812b061c00285bd261a0ccc19b809518fe487c132826700ee0d441d1950f26420aba1d1c267000a061c19b874d1b721c7c3a48f2306661a1c3ae9321044b4a9c091816902da00ac0129753044a0fc21a8c07727e6508c157cb9f055e2af41898b4b194e323c0ed81bf022e401a157d009055e06fc5438637157d0abe5a28c8b022e403204ad6c904ca099c34385fb2e825574b3798791b36050c01387e5016615943994005866e0ccc3ae80050d0e025463f93f90e4a1d64157976b0bbe0d44210856513f2027c7a687ed02450d4639286870bbe4fe43ac97f309661e1a157d879264200ac9fc87250d0e1d6409185650f0d02560028267030e0254295855f0dca508c17d40958666320c99085c7243e00141338095066e0ccc15781db0d0241fc87882cd06a2085c24787eb24d61dac397910928464ce480a96990b210d4655f8a9b022e03d480a42af96862a1c59f86650a9202ac5a08df7271617849668b3a81571594201800fa54e1b92002c095066e0ccc12a8005243e31fc00782af01550bee3238592855f1c6c12181db16922d1c37785e70cae19e494386990a3e22542c9886709f1090e83f910d02f2060c82e83851f0502ae12a80ab2642090c5a38c8d03b6152488642438cae19e405085730ade10d43db851f0d3a1b9444980f50f361da400b86ef175502ae64e8d1d1686195c2f1400fa6420ccc04a8337000a487c56a855f24c6200c09084f322fe090c00796992be6107c21285d91d22556c94687511d1e07ac2bf89a92659003e63f800f267245fc79981db16922d0c5a38b3f0afa0ad2007cc7f082e056c99c8db30b923be2002c333066e4fe434587250eb20014ad5976b30f200ac6a58f4d2f7e3c4a002c333066e025400787250d164fe43ac8ad510065a3c05582af30f262ac015811d1e9a001478942af8e4a1a2c9fc87630bbe2c3c2af913b0e0a056c99c917f1e662a8c15e857f207d02aeb5687250d164fe43b186710b62447c15785df161e02aa157c72527f21d74c3c81b300561bac08e8f4d0a223c4a055c55f0e0a056c99c8f33057a402c145881a801f0abc0f2827d0552543c3ae8725001e181cbb5868b0bbe0e8cb56821100260a1c9fc87591e325a3c17d85b30e0a056c99c82bd1eb6402c8188f0d246208d404480aa85f717141a58512855f181cbb587250d16177c1d196ad04224fe43ac82fb0b6a3c64392868b27f21d7415780130e4a1d7414f80f12a1e0d44289c9551e990abe009816911720abc28946078406274a2f1c8451139025619980950e4a31fc39387890e121b3419b831d0bc6099c3ba8ac719662d2c647821703b61a0408b848f0fd64c74c338bad01ea1b922f1c333012a1c9463f921f0f120cdc18e86070db2485c30887e1170a178c65147e19cf20e146d546d984aa32cc5a58caf0db2179c05a89cc8c0f02543938803024116762b9801a812b0c741998337030e167404a87e12702181a2f1c5e70bc63292303d50f10064c0c303811c8fc3167418e8333066e061c04a950f0fc24c8495347e182d2036c6578b4b19662b544018ac721923f7cc308bb2812b543c133924111b61f8404a852b0c8e1fa6953816c812b32cc46d86872a1e1d7464f87e90cda)))) (q (q (ReplayFast.packedGroup 6 0x2640b28f2a813303ac80b88851eda05fc89581631f8a039420f9123090e12440248099225a126cc18409981d622140b18fc5013203ac7b6901702fe44ac20f9123092211e407295010f7a1f340d0856b0afe44940a2874322765f1c890962f2239126e0fc81f3218a55ac875449381d657cc7b6409981d6221424d8493222603ac4428f6d0936405c0bf912b083e448c24380990922013c02484791e3644a40b1850f1f8a1eb488c8ecd0f82543496990c52c2e337224dc037006a3f140b08f2a892703ac80b817f22563db424884792226107c891848700923334862932d2ad63372243c38b1f8d03ae075912b030605e47c288df20bd03ae07593b7068503ae2439125004a03cc82f81751f0a107c891857f01d6048403c80bc81d744941cb80eb1f8a038c2408ce2890f236c243449181a2107c8914487827e44ac0bc930320bd11e6094812f202e543c7e244779a1614946944431851a07c47a843f18c163f6a1e8cf431e2a15d479e43bf842e09649a043738cfa179c8af889c86a3232c464887510ce1a5c1b9873085cb1a349548651254a62a2157c1d303b64aa46ce42258b12191a0c3c6ab0b3103f60a880fc82d715440cd414d8ab6137c3f940ab8e3602aa088d3a702224b3430792d90162283a088d2cd0c0614dc1df40fb8686099413382ae81a7127424d847708f211d424c86e109c61c8c272893309be1204214863b0c9e0ef48ea8925264e14f48d091292322460c821903322ee034c4b0803b106620dc4ad80fb03d60194093812b1fba44fc172973881f713942718f2f1ec657a47a040ab8d02076c93640959f060af47ad404180521c7cbdf80408117137c0454041863a061c00280ab00520ccc19b804126ea124a045c55d0b25010603b804101162d7c07d80951ba6238c17c8bb881f701dc68940958082022c5af871f0eba095468786570cfa189c1f880130142138c2728747036a471c56e83110e09022e2b58077012a4c5403b854501162a2a04ac545029e09c410d94a31032218c04a91d70d7a05ac58893211a09025613894a3102a151438f85232642341438e811729ca4b1a020c56b00ee095413382652d9216f41a8853f0082025410d80fb0a464c9caa58d29178a0c347e840fb84e2528c40c8863102e49543f1821b25c618a493481d303b64d345df8d231a622b8c1878fbe812b053c138931501162a0ca3c8a94811748145b5404184ce09941a885bd0ad601dc0208b7b262a2a3c9da929a808301dc133826506a212c4b6486870ad61c7c12a88c50082236c686934d0eb261e478987e50a7a4c9c3814041a3f64b0a014d3210052053408880ab000a061c682871d022e5394020851f0116006c74185490922211c5b5929523b6472c689408b8abe5604323858f1f5101060148111030e010404a83a31a6d0106014814d02223414a7280ab022e1c74347800504e2006c2608e830a9215bc85084910f12105c42688052636074c2ef91a9262a26747444029830e00a4260801b00824284b6c93ce8083061c0148333066e00140a6868f0982006c05582710eba0c7428f9381044a05241c28f1302c64094020808b277621c4933881910c65fd49e5408b81164a9c0a4801b0eba2ce4243878901f61bac37683d104d632e4bfa886525ee22345ae43d199f22ee408b901b051a3ec2020d2170081089611283d1029e4f2caad43d18036556c34d902b1f2500a62af853528ba560417d877922221f0c01442c5858a1cb4248414d8aca053217ac1170b4505360a683d105ea1a3cbdf895d096e1b6c1cf95b92a450f46b4c840285eb099c37283332fe61a1c3ae8225aa1e08920a6c111030e1564b7582fb029a34dc13382650a520bd40a1852d144d0bd62ac8a5b31d105360c3855905f661ac0504111866e05342188111029a00140558271063a0f4428f85b11d7e22d4903944505e90f463478403239a5042088c14d0a26164419980050156053428885130b620c7428f950f022209c43ae850b07a2527c3ff8a9f0b4634d434397f3044916c61878311153d1646a87966d0fd1144e0a683370a26100c1c281948a2715940a64511866e10c40a644f98a7e6302218d7bf08061b7436d82ad02c650420a6c005029a12e4990909108625a648338173204e035c05e8025024510c6848971709f109ae38e8fd2829b09ac218801b030e053227cd067254e1c12218c26b000a02ac0c3831d086111ee3778181275e5932218c14f04e2006c218926725ee23041d19447275e330c2af94bc88630e8c5b3426b800a02ac18e8523047e2da438886ef111211b49908b5c847f151429182710436475c35e816b8a8a148c0a798db24ce22d440c876910c6188497140ab800a061c19b8255063a02ac218816b047e13e413585230a8a053c9028a85156a636c37788b50eda50e43b48a99155a18843fe85052d8a21944fa92f7021a2e94a51426b965e311c558821b0dde0c443329801127e08ec5cb88b50372481c0f2826b08f513e66138c210a4615140a784f90a462cd43779849116a4c849609537165913e6c6d88b522ce612211fc16b086202ac002818704aa0c7427c814d187e34745988ab3029e1bbc10d83110cca226c40b92f70fc6230411f8771014a147c2929509182113e600d8c27030e0e8a0dac813264905ae0558187066e05ac0da8c270746) (q (ReplayFast.packedGroup 6 0x105435287031446057a12bc2572642278a12bc7630902013c02a96c7037a257449541bd80aa01449a8403d8bbe281401e85df00aa014c0278051037a095c28f85b3032a4ce47a689a30a7e05242da850f02c65adc2708569118e24743cd86210bca1fbc00b85a1147259c44a74621924247522f2c629127116ce027805500a23ccc2d983d70d3d16ce029804f00a2362c99c41bd807a0154029804f00a2065499c842b0a7e06f454085570ab628fc515893d1332362c0ed83d70b6627749c58a7c837b177c028804f1e6601a402a806d037a0f5c29b82690b3202641a195150d2a36ca0dec051009e177c0ca855b0aae014c99c842b0bca19ec08c81bd048e247c48b9337124506f602780511592195c4d181950a7e5adc46588751e66014c99c856b00aa0264af183370bc207cc1cc8621039a23644bd917f255a06f2310c04f0232031c029804500a223544b6964d255a45fa2f2c04f023201a40368939048e09a404c442b80d601a400f85390c5e4e048cf403d8bbe0154027842b0c6e188401e806b00d2014c027805100da01bc34785650ace179483b8c152516010404c864b087232e44b68641122d192e029804f00a2287c4bf89270c83045c9cc4637807a01ac034805100da01bc4db93650aca159c51a8a2520ee55d44c5462994d6076c4ca444180aa014c0289195231a12247f3403d8c420ccc31b86290c6e0ccc01e965314824d9434785650ace1e3c51885e514421c7c4ea82ab14cd00f6199803d0882014ca174637866600f4220965300a62994a178930807b0ccc4c5965300da01bc488868f0f1e1c7c30c803c888318dc220832b1315110631b831d2ca601b403784410c320cac01ed65300a6013c4c7803d130d18de18e89310c534d9434785650ace157c3c785e51246247c493871f122e0aac49a46218abe4d9201ec5e70079183e12c80988bbf177c02780511591182e2928a508bbf015402785df0a7e10aa2efc5df1436013c02a8689008248722efc60b063a4b64027805507960f1c2ef8a0b299e284c4e3927b13d5177e027805508161a2448e805300da01bc90b86172dfe177a305d2d900aa557402783cb078e01dc50989c713d649ec49b45e580aa013c60b45cd934e25ecb3589228b6b007c00e93308b6701540298a6f0d1a4f822d8ca0b0992278a270d2a90ad112764e4885688df1c6c03a434d8ce233b2172c16f30ee05c2103d7c922c5034e394868d255252ecbc58207075e034c270834d181a02149a7842901ae3bea069c0d308de04fca5d96b50d1a52ec954820701a611bc09f873d05ca21bc32081b485cb10a432588e481a752ec95482070d1a0b94b5a849d01a621bc0ca42e5893a1b843468079028a0b94214842b0c76026a172c8c32976625c37086d329765dcc92c83bd0ce20b92069c6d301a610aa1a6d4bb2552081c394868d2f16137c9cf84e129723034214834d0c762434ab586d30b89164606e80b28a531a04288451387064fba288c71b03b6220a272c54531b5138e54c83111731135e2a1886111964bbc28044b7826a033c48344a9829e5fd498088b28937422483181792281124e0fd81ff0d310f7647585f886bb45ac84d42dba1363e5483642a1a6025fd2120d2a92976408c12041b5836a12a4a11429184f64afa13bc00d04ee15a20f6c5990b2a1f14b1f41199f1a04647be414b99ae040a08cc02100da04640a581c91f01072e0b18fa6829704640288f5b025201547cd80531f0601ac036803903da052c7cb81cb23fa3d2414887c11b021c047cf41cb80a63e0c08c80511eb63bfc11a8e090925052e0298f8303da00e40288f5b025201547cd80570712052c77f92f5046a23dc3d18e0907c2256c7a48fa72bda058c7b4414b82963d2408c91fc829701447ad80551f3601ac034806d00de1ee41e78918823301547cd80511eb601ac034806d00de04647a4814b25ea3c9c6c087b9079e24647cb414b850e01447ad81191e92259c3e0882d006e04a402a8f9b00a63e0c0118d671f5a052c7c095051f2e0d74010806d0395052e14380511eb604647a489670f821f6401b812900aa3e6c0298f8300d601b402b81ed034a32a40e1870125a63bfc2d38f9f07125a547cb4119850e01447ad812902323e2402a8f9b00a63e0c011806f05423e041ee82db1dfe08d4654814b0fae0e243d88f9729f202b21eed2f505b70584147c0511e99046602980511eb6025416d849b051e04647a4428f80a23d6c14781611efa05cc7b4428f9dfe00d416d80551f36008c1ee84b7071e0e247d68f972a0a590c7c085a7051d12de24d805300a202547c181f11eb604ac02b960e8937126c7a4828d1f19126e14391fc85b701447ad80551f3601ac0378481091212347d18fab1b2a01447ad80551f3612247d1848100a602547c181f1025601ac037849b101a13c439582da893701547cd8f9f00a6014404a88d11eb63e0c0f8812b0e023df2249d1fd1e910a3e0298f8303da01447ad812b012a0a3c7a491fd050e20ac3ea880905ad0a3e14781198f8e04621aec5a706b90a46148896689230e5c09c87a4890f190c9684479914a05a204cc09921090dd626b85e506e90b4e060803511f6597a075c7cf05a6214a04cc0eb1eda405c0bf912b083e448c243849108f202648948f1b0926068479587d107be605204cc0eb110a) (ReplayFast.packedGroup 6 0x4ad446588750d3a10d419692552f123434348809915aa200c2e18d730a3e014c2cc864b09e11a965af83331f824bfc68885e31a19014e3528d1506661b6439380528db33f04688833316be028418d8cf91842512419590288d4b2b745af8259042e19f400d86570efa19e419888cb24aa21d48be888f10a21a7405a81d3197610d41de86a51a1a076c61046a58d1a1384217462785de344c32b851f0a6e1a6468a82f90c4d1a7e63c8d1317720c845af943325ee230456e91d91a2519e633c801a8d33344c00d83290a961a64b2588b523a2231c8ed8a4915b91a6625c8d128cf35b5c610464b8ab6034a2aec55d27f10e0e379870b27b9034e1c180d281b3191431e80d90135191e133845a8c83095442842f384e20bca07dc0f12f45007600e80fa844b007411244ab803a12aa17dc01d05f50e8e00e83a28c6f00745bc4629803a2002051c01d0145188600e88ee8c2f00743ca4615803a21fa0c8c01d0321184e00e86468bd3007437345e5803a1bfa1a0c01d0681111e00e8446874b00741d245df803a408215dc01d0575173600e944c8b9300749f945c5803a3fc22dec01d0f5916d600e98428b67007487b45b1803a23d22d4c01d2151161e00e91fa800f00740034463803a118a2a0c01d12c501ce00e80728a2f00746cc44af803a377a24ac01d134901c600e8070891b00743d4445b803a36e21abc01d06ad110600e85bc8867007453f442b803a29e21e6c01d07990fe600e8a6c87d7007453443bf803a298a1b7c01d08b50d9600e8516869b007452d42fd803a295214dc01d149d0a3e00e8a4a850b00745214261803a28ea12bc01d095d075e00e8a36837b007496a419b803a28ba0c9c01d142d046600e8a0e818300744fd4085803a27d2037c01d13dd01b600e861280d7007491f4031803a00c2034c01d0109015600e87de80a700744c64051a07e40142bf903a809f0ed465c40458cb60efa01ec7ab1129008e78f909a80431a1c328401f8cf63dea00ec021003a007c01e844b0046011402881cd138d01160228149051d011601180510cae00f421a80210cf6007403587152596232c43a869d003e013cbc080451245014600f803d08aa2812027c0210efa0cd400f85cd0aae0074010804f00a2240426d40238046284a022c04f023201ac00e801f007a015402980512732091c88691070b1a122488440238856007a00ec0210aa200842a9853f003e00740278051143a14b45ac8fa5076e008a00fc01d0042011400f828512ea00744f18021065e1c5c00e80450efa15a400f806900ee00f412b8435009e014408b8f5700da28c4535861d28c2148c3ce938280db007402280210efa15a4028811700a6404c0ed892300420cbc88d88c7252a23244248051003a01143be856900aa045c81a836f00a6404c0ed81d7009e3d5c00f897d2736131426580bb1e16007402280210efa15a400f806900ee00f449c89170a460fec037404580360f1c035806900ee007401e8055009e0144b63804504c23cfc21981bd0a1e3d32022c06d00d600f403482570a6211340c989fd0042151c38a872b007a10d402280510cfe4b7c14d88cb118e23342638a0510ea1e6c3ce88d70cae005c4768585129217a40cf80c105c643a480e4193807a1134298801d2d8e0084036806b0a8e1c540348257086a27f450292df0cae232c46488cd10ea21243e488ed0bc225d4794832f032615ec0cd81492cd247da0c9c05300a240442e4849480db01a403b8a1280d700744f14069803a278c0108069003a1c5429f801b0b6201ac01e8dcf086a013c0288119207e05ec0c991eb0b0d01a600e801b0b6201ac01e8dcf0042152c8d5401d80a200740278194803f0d24010401d86ca156c17e803d00d2107420a834d051e0074b86801f02be1d84027805100da09a419f83010ca20fe498996f886cb00f4226834d8ab60a3c2b082fd0f264934425428f809e0a3a17ec03d270224843ba944e8537480c3bf42858a8e150c50e42578d1a095a130c689289d095e02a805327c1008e28f803d0896284c01187fb13c5030602a804f091205ec7cc406f80aa01442a99041231e12248d340218042286c02a801f003a013c028855f28322574199815f1075008e29289c68043286c12b803d00aa013c990895d00421134060853d2d8e19aca5388b700ee278c037965300da185c0118365003627f402a8053231a3dfc2208f39099216a469340c1807a00842268055009e25743ed825680430154027895d26421a3c12b96530eba00f40358069003e008c036806f08d227dc1e783eb07e60fe4b63847f0ca209840108e25069a030453240218eba007c010871f23c21bf43c782fd08c2171414d8284869b0984b63803d00d201bc23483cf00aa014c1a6918d00360304a654261807a01a40378469079e01b430a8a052d8e03064f1804f023201540288f35006a0304b2d87b113fa015402980511efe3f9c8c6844104c217a4b514257807a01a402a804f00de095c990895d091a11a49c08a4714e628a4050892b0379123602a804f12ba4c8412b803d086a1134b6c804f023201444ec8a47145228f43c9939b0a82410c960817b25c1095e99082570ec600f402a804f12ba4c4c02a804f12ba1a3c50f9653148201ac029801f003a01448219191037a442c2468dcf01421cdc8d78a450f1e))) (q (ReplayFast.packedGroup 6 0x4c9c0a798af0a8a55da0cdc01304021ca413c8cbf052233140cd98eb1991066e394801304f6160c014819b0cba1c2c2a89245063a1e0cbd4894c84030b4c664829519720a4466282010db6302c173866515950b9e0748c67065e154c38786ef0bfa5242100cc0b002609e465f865d19720b4c66485530522331438780e9022e52cc63388c904f6110c42487ab08d6080424b42d3852a0a44392957f0036130443884f924810a5665c802908da0a4466286ef052a3324ad686e30036147c22a8599098a2d3c3418c7518150a563b182910e4a4dcc00d84c1264e14f443891a885230a446649375052233249af831d2d922d34663955d2c7a049465f829518ce0b4c5d8865d2dba2d3a169d55d0e4217ec00993df0e8e127c955920b05ce366a14ac2911f9e3322148c29518ce2d34663955d269a302cb1e8125197e197437a956b15960a445d8831314ba2d3a167c455058f1ad42cc826704ca046214acb4d198e2b2caae963d024a32fc37a95fb1815094ebea86c9065251520dac0e9181506c629083b508722b42066c4ef1192219c0669217065e2ef4c4487f72a9e2ec41aa843521d90336379955f059a47d430d97850bc2132490b8cfd2976348a033caaf01d22b9a014cc2100a6019c34f801d1a2a00a468780cd05f23442066c067019a014c34f801d1a2a4c843958cf90636130407a985e8053014c0338d1318f212e40298c790642007468a80cd00ce00a48b0914d264e010444040cd80ce344c61080cd0b862b74332805331c231e2066c01d26ea345200ec05300ce31e434c8c210d3e2ccc17183231a262b7400e8a031a1e4bdc46795bc80cf03340338d14819b00a4b6c8d0f00ee34449e68d0b0bda014c63c96ef0f7e0c745dc89bf15b9019e03b8053166500a6029806700ee00a45998d148053019c03b8d1100a631e490b8d0b18422b7401495b12e022ee418e852e80532b74610806700ee34446878029019a3432014c07725fe00a43078b5e819b120c5af40678a3e344c61080670b862b74029929b18f1019e029806718f21a6468a8c210d3e0334687935f00823972066c05318f2019c313853c80cf014c29c80671a2a2ccc1a08d1280cf344c03383411a21019e0338d0f0a561792033c51f0d22064426280a12dee1574686405380ce2ee40298b5f00ee00cc90b8d111a1606c4a2e80cd1a1d06c602992171a1601dc688803316be06c40da8d0f0662555a0dac05300ee3444019801b03621c2c03392171a16506c5dc8b5f013209940e88add0a960cc4c0d8217037e32c446590e303a6221c270980b1a1906c60298067242e342c01980771a221c2c5dc8b5f04aa06c468796d90cd614ec65d8add303606fc465888731321a2446941b180a6019c90b8d0b00ee34440198bb916be03363b28c2080cf014c5af80132d0632ec61080671a2a0cb403b95b127423444687801b3112485c6854067a836014e6898b5f15ba085c33280671a22170c0298d0f0cfa09640d88bb9062647644cb9097117a17842fa85f31a1a1f8c43a972b0d3a033461091d9116a46e445d931d16be1c4413682cd256a0a5468a94d7058d06c65af8c2105a6120c68a83571a19014e6898add16be019c68885c304a60c4c5dc8c21065606c468a9201118e1e6c6b9851f1192219c341871104f6004c3b089e513d2014c00d85e90b32165426281b50f8a503c97d8cf9013a0b2c16782d1022e181c8bf900f207506c65af8c2106560ccc1818357036250bc686425396be24fc45a91b918424ad41958d1506664532033cadd1a260dfc1298add073a2ee403383130dee044465d866516be085c7e78d1518420074341826d05960ba417583d526ae0d349478d0a873b0b8c00e42539a26006c1ce827b16be3f3c95f8d15184255ac33c934d118e34343cd88dd219e094a1cecbb91a26476445a91b91f9e19e468a4067837206fc0338d0a86ff344c6878add16be0dfc6108bb906561bdc1899851087634521bfcd0f1f8234546108625118e1e6c352410b88a601a2029cd130e1615ac34c8c7904f62b74332867900a6231c687879b0216094c68590cf1299042e689856b0d3231e456e80531a1e152c2e886650dde0dfc1ce810b0d964b34993439d86fe344c2b5869918f22b74332815502a217441df854b264e2e1a1bfc56b0d3231e45af827b0e1617841bf8d0d08fe19e21bfcb5f11ba3082129ccbb0ad61d8c9c8852711fa14f42e18d0b024a180c033963d2aba3434ab5910a80eb4bcc92a86890e2619fc10b832d03b601d43b58253049a0db42f080b504aa2474358410b96be09ec0099463061254fc1fc80f50666308432282230fa633e468a87150d060e7475c86db0e42344423f85db06fe1714085803088ff232c43a8add0bc211fc6d18d0e88ff1784ad885f71a26342c3fe894c873b33e46108b5f0e2e1a0c13d80130ec2110c23593e9022e3ae44648849092e0db444b885b08fe00bcbee435784f6004c3b083330e4a488ca31835710b619d2169c65b16be09642f18d0d0e22085c33e801313d24ad4196982b11964accaab87e324aa21d42f085f51a161abc126869d03a652ec3468cf927d2176c08b836d073a479c0dc84cf05a608f2352cb5f04b2004c32d86a51a2a1c5c95a832d11964acc92a85e12f12343436c82e30e421d1a36ccb5f0cfa196c12c86a51a2a) (q (ReplayFast.packedGroup 6 0x2b9c5e18b69037e5dec10b8259119635b444387e310ea0ee41dd91d3047a209434e404580a6087402280330036150c11f819b2d06485c570803300ee349c0668c24847f00cc00d867b059e10e41da84d715a221d4570885104b22d8a022c03300a6087433d80770ad652ac3178d270e9e2b8438582f90aa21dfc465823f274214e431a86cd0eee0d4418e8d7f008a2d8a15bc68d008908760198053056e0d2411f853528ba52ac32996fd03365b7c692859b184e08745b39211042e1bea15bc03300a601dc2b58543056e066c1678357242e0afc6938b6915ce166cb768683042e40e443088cb26ee1b04a5642bf8eea1b5490b803300a6066c1da856b059e1c2c15f8a8b15c21a0cc0d859b2dda31a44658149297e40e215fc0330eea1b5490b95b12db2066c02985430ad6506c1bf831d2b920c148e781cf02a205540b28031057e3d0c8b1823521c50afe15f856886ff00cc38587750daa485cad8866b076a15ac1678543239246d430e85dd163a2d8c4658863029206fc443939b2a7e0c24c4c980b16ba103c32285e128ea2d921abcd3515ca1c2c33383b50a8608745b3877f2542231c362929531150ade01980530a8615ac03b941b2d0614ec9bd92172db21b346928d3515ca2f0438581bf043a1dfc4658887296e602c2f08d2d0d1a52ec15b84c1299615a486f42f98de61bc45de403d8bda00f4ab842e78446055418342d3b0320ca49b44005995e5b249ba8565193e326c3ab8caf0882329c38f88e9000a301c9908881191e31cc236939b10be21249f3897d175a1314a4042cf8a42006a15fc3c506fa0dacbd9807d12850ad6a878168855714141da819a852b151400d4291aec205ba13fc67d0436285213ccc8305562a72125c1f90e9508fe1db801a836b15a425983ca81e303c4087419b833633240da9321197106d600481b5198e09e400d85490cae066c664848101422d3c605832b0496319cb6e823f176200a4a4088713181092e0cd8cc9001209e40da8cc70d1e302c199824b25fe330449482b5198909e60cd8cc9169e00249ba94192b02331418e83331982302c63385e7022e09c48db42018bca16620dacb4f033600cc633821b00ee33143878cc9181609c40da801b2dd600a42a7846d23ae251428f86f30f7e2ec20dac19b1992120460581170066319c03b8cc500120284438854926b2630495393970051066e0cd8b4e83570ca400c419b8012066c0da85e10402331c32b8279198a09fc5d883310dee0fa46338291197e06ac125982b181506ae37e87210c022e0c275973b27de0ba40d5429180120804663865704fe2ec41f48c670dee0cc40da85e103361d54605871704da4ad4c1588c90a3e3bcc142802908da52ec65c427f833609e46628721036a17849fb4279801208046638657036a17840cd867b1382271438585f50be61bbc5658a91042e09646338c0b065a4ad4c1588cb1192231c28f925510ea4c7442488670f36223c357869d050a074c06380290aa2148c23d868d29761b2415f85db29ba32e2100c1b5001201dc66285ed242e32fa0dac00918164ad446588751b462b2a0cdccc1001219ec565821704b2302c0ed832d24c24ad2004c07500ee331466195b117620024660819b0066319c60582cd169e25c41868aca8337302c03a8077198a330cad88bb100123304197826d059a485c65f893b169d01d60048cc1036a33143868b4f0402332403a981b0662232498e8c0b01d2076c0bb8c6722062ec4abc924480eb06d4662820119922d3c18e92011196066c0048cc1198611545658075181508060048cc1169e1a04661819b0a56302c65c832b022e50641998c6704e214448db836d0bc2157c22a8486836b330c0cd8cc7001233040a68cb9068206d46338fcf1992302c33f8eb911964bcc5a78cc3001233043b585e1059d06d60cd81b526ea33220dacc0b001233040cd8cc3029a32e42a983292236232498e8271133a2d3a0cdc19b198e06d45a78acb1986302c7e78cc9001233040ed801b2dae231c3cd88cb24aa19fc8ec821717620b8c24741b58036331c6338201005214f4993886d029e332483a81b5254e302c9fe8cb88403319c0cd801b198e330c1008bb1146633242b296c88403319c1008cb9198e302c07a8117204e0c4456542019986066c663936b19920024660867f06520064565419b8036331c662819b036a33243bd801b001233046638cc5033606d4664854b25be231c3cd86ef04024c9c6b98aca84031bbc23a8acb23b235cc2fe8bb0836b330c3439685258a302c18e833300522d3c11f8c668337006c65c84c110e2302c08b903f215a048c09092a7004a01e483980bd140d0026661819b001206d400d864b0d5906d60048b4f036a1e5c65f41b5836a33242a594a51196221c100424b8a3e0a14993420180122ec4a5d85e1296e2b2a0dad32100132b2c0048cc90e4a2ec41488cc5181623a4c75831d0082319c30f852f197d00261488cc50012331c5d881b5003621c49bf8c0a836b0a446628bb108aa56245658cbf0626476445d87f90496302a0cdccc3033656c4663419b852233140cd8c67040206d466442018336319c00982010e5209e465f87630a560a54374827f04fa302c169851f264e158c1e642d38a56006c34293ff116a4b049039457258a00a214ac01b0ec623cc2c1846b0052) (ReplayFast.packedGroup 6 0x1d8c0f58313061e2aaa103cab7180e0c345cc41edafd201120f5c4e3172106be0eb84950e9904be15c926e81d72c945c78313152d02ee80582351e190196198832b18c5005689b916f0e5e45d2008c71d2631002e03280bb002a4564008902700163f340728127006e424438296990132109408191550f821c040f781f521f255ac86a40bb8022409c83381732121016eaf98168802b424400890270e0a05fc105400ba122002c833801102e6409a005c00b22ba01940089027212204a402480ed02c645842bd81611e6200d40648705083e5a648ac8099072e0f7c25b91352a6643544da8b26801742440089027025e06bc8a883a700ca02ec2c691592122016c2c481430022409c09480491d52058407688731e620b9401a828703d61e04278913501d61cac00a9309057e559c8b29221073243e43d2880f001500561d3814309e2004c00890271d52257c14f94f721aa45541c5801483d7019407680110942155422198b90e0906be8488011204e07ac03280bb0b1a45642c4916107b60e4401d909100b615ac0089027025201247548f3102de0b9407680130e0a5a6404c84b7226a0a740f6953322ca26d40fe88f68177006c0a1806521223aa40d791610afa45641d584ed052a13d424c80bb10860a9205dc143212206bc8b0857d22b20eac14a806509ea081c79882e5083e004c03880ba840f0044813909103d7058409741afa12200448138163025f05cc83340658022409c848817f22c500460088065025e06bc2cb801a835f04bc00882070036019603290910022458c2bb85710aea45648b0915d027e08f202dc0d100b64562032c01122c64244097915d0aea019400d412fa12200448b1960d02f2419a032c481212200442b581af22b2165c06884a722aa01341c5950f1f9a00dc09781eb2c9a01941e78837048d07ae8488011035e165c26e813f22c607acbe481790bb2419c04c93b903f644d2123d6572c6645441a29764835f00440d782078b2611540c841af8b1e543cb06816c80b703240618f311f1a112ca77401180224a9c848805b11b64b0c833817506f1016e008959f035e455421281af22aa091c8ae8207212200441bf80572c52016a123c1af22aa586c833909102ea10947c641af91b60044b14915d071a4244026801106fe567c02dcfcd00b64572075d13503ee06ba02dd091006e04dc9969135212204dc0d080eb1ac90046848837f0902128c259915d22aa04dc026838d2a1e3f3401b8011048e3cc4125805b054d06be0d790d4849745741c6804d212204dc2b592c30af645841a8841f04963e341e783f32cb645443d88827068d0d46961841f0175092e89a8fcd006e457475191652ff607fca66424789464574259915521220dfc12392c30af6107c8b08f8d02ca05d48334247a2ba0e34848813709024cba008d50f1f9a128c8ae84b322aa0e3484881370902091c26a8ce3109e00441b842479d5222640098247027a543c7e684a322ba12cc8aa838d009a42441bf92c30af603748b0848d07f605948b2906701ce092c04c81fd3061092e09e80dd091a45947e6889f04964352123d50f277205a2103c397082e456205dcf8d212244d404c81750e0a081c833835121f2091c079961122ba3e340fd9091026a352c8aa838d01750d46079961122ba424404c8089014a00d40fd80cf2606352c8aa899106a21ec42b592c32cb6029c1e789b524b2628491c43898322164a105c41f22c506be89a81f103fe43e442c9164802b00e41d3909106fe3aa402481af028613c4395817320ce03b43c0810f226a0a1c00a41af9f9a0e9c8488129009206e41bf8ea907120514b1f84f122ca082c39d8741035e5aa437587c102fa05cc4b3914d20ce0a1c17f90d887133f340dc913526aa54346fa437f81a2030c8ac8379883e3e321adc2df2a2207921a3c34707120d6a1acc1450b5213ca1abc69124b10d46026838d096d0d260fe80cf29ad0afe390872909e10a56b2e84ec8123024423841bd842206f211fc691032108f61d594fe8453543c60a4227819a34aa10ec8bd119618fc96541cf9e1a3bfc0bd8f14836317b40df8ce48223117c35a40cd819a169c54440cd89ee011469f8bc715d60c4c0df87610df2033461681cf022217840d8411184da0c4c98b89050a460b3469081111a79073e69c8bc709ee011469f8aeb2dc62db20d8d35d10f2095410a823a819b169c5448bc70b4e13dc6648033019a0b3c29e8aeb037e34fc18990d1039e54fc0a4829510b903365758033178e34fc1898bc7037e33242b580cd0b4e14942d795dd14320d640d883411a7a17b43148d3883634344846930d2b6e445425b91308273153c1bc40cd978e066c0668d3f0a4a4c5c57540cd8b4e13dc0228a8880a715ac33d83b5059e06c426b404580ee00cc10e867b00a601142cd8655019a15ac29a862f0336539c09c8ae70aa2089c9088c28844f14d40cd8077119640e410b8b68827315444ff85ed0caa166c33d981f29361fdca7488cb072604e44438875207213542d686972bc6124c42a843d044e23c4b0340cd80ee00cc10e801b008a19542cd80530cf61d54066819b059e10e41da84d7111620e443a83e710a255c411485ed15cd033601980770036150c32a867b2d0619cc29d80cd23da17b43fb88cb06aa21d496b8696819b006c32a867b0eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x1812105c1590855081e0b1800684032f7462582cd1af107e6a87817083c30504bb441d1ad325be20dbc66d074e0ebc20341afb19a1fc4b998cf6832706a469f4191828602141d78265092a099c6cd840a80431d74010418780824ae2092c1910b310466070846708ca0152087c51f021e003c1a1410f829a0bac174810f069a58fc0704115ad3205ba087c2eb069a0b1a070c6130b3103460e782330131028e8da88c723b6187443182528117163c0c84075865231f2033c067157901beabd97b30d6901b6344809a809f152c9084011801e3972002c71f259215940078343009e3f3c03b869100220014036844105960b8c17482eb00ea0d34045806f173a4a2455d8c6f18da148c4c2406f8e3e4b2429f852500de25bc05188b50d924b049bb406f8e3e4b2429f8441174e01bc37b93a91915028e38f92c90a7e149437a93a9014601bc5d040a3930a2af2045cc6b250232545d18c931582149c4c2407585c60b2c7e78011167a01b49af831d001e1ad42f085fb18fe022c03a928128e62ffa045d28928e62fea03ac04f001e1ad43a192c305c63f3c03b86910022001438f92c90a7e1104037820119122f7c9d4404f9f9e004459e806d0e3e4b2429f935f063a003c03b804f1cba0d0c16584b103d601d435a85e10bf631fc3b5947310fa1b245f6928880eb003c03a83428023003c1a1801100eb11640684011802201dc7e7800f1cba0d0c258814f05d61c7c964800d0d6a1d0c39f845b00ea2a8c112859880eb428434d816510b662e4070404f801e0d0c7e780770a3e013c35a87430b324284283404f801e01dc1a182eb05d201b41a69326802300a4027801100da01dc348852500e9013e008851f00da1c7c964853f26be0c7422080770d22013c993808b1a0a539403a8477076a30742cd865f18562dac3158114809f01dc5bd8c490ece205498e806f1a92046c2ff931a80231c7c96480770022028c02785671a91013e051801100da1c7c964853f029e043c5da881910c61414037804e821f01dc0378b76814701b438f92c90a7e4d7c18e80a3029e043c90c82f7284e2ca2051c01100da4d7c18e84410b1601bc6178d4316de09c437a985c802301b438f92c90a7e4d7c18e844100ee028c0088029021f198c1da860a80231c7c964853f26be0c7403b801129ca30742db821b04e22cda008c07716f6312408b871f259214fc9af831d00ee086c3b3811b002220540e99573269a09ac6b740a38146306c5ad942119b1028e0518b290d6e303a051c0a316aa2d4437a826a8147045c10d811b26da0044a898cd480df1c7c2b392c880db2204007c00f00824d7a007c26504ce003403680a300de003c13b84bc81df03941d4400f801e099c132806d0146003403b80ef021e1e7c29e833d1d1a0cd2087c119001e099c132806d014601dc08780850c8e40b4321874d0baa3a1c6cd83a70a7a557409281e703a2061c0db825700da0cf41848334830f1b5482b410f81de003c037826704ca01b40518077010214f4087833502b254fc0b4842b03c253bcba9850d269a420c1e5410f80da0cf2077c26500da03bcb478951035d03be08c800f04ce099403680a300ee01bc0b1853d067a0cd42159629001a03bc35388771e9903be4a885d5021e03bc1844119801e09940368119021a058c19e81af0c8e0cd42ea947a823309940368118828f0c8425441378266135208dc32b0e31036632680d881f30be490640eda05633ba04ac0951f11003e133826500da028c03780ed02360b9407c816d144e09dc007411f82a20cd207cc26702865ce407c8de2823701b4133826501da028c037800d002604640a1914f010a191c0d78d9b01f20494816895f0c86559cb52816f070a0f2a08cca610c0641a207cc66d04ca02140d783a72e9226ba076c06d04ce0994051806f000d028e08c80a3030e1d32036c26504ce04dc03681190c26064a036c26700aa183409b85d50c860bac19b806d2b92473c18386d50dba1ba407c85b11d0e02ce0aa803080db04dc133805505d60cdc037806d03f203b492f80b329de009408f8c1481db18342ea800d10f101b602a860d0baa190c17582e3001a01dc0878843005a00ac01280ed225e21e4003853d06d201b41d88425028e046a0fcc26700aa183409b85d505d601bc006807710f204240b494c70dc904de13380d188a60152037c00d04ca099c03b814d0c421c8c2e4806f00aa0bac30685b12cd2034435486a308c60e7c4d5920912264944084d23702d10346391826704ca172403782eb0b621b5402a837b243e1834b3483371faa188425d814d090201dc2ea91cf0212034434d835d2586317c0f582f1065a2cf2068c72b064e141c8a2908b228e4334879914b026e034401c81f9009613620a3c3dd06b9046e19385071f16422c0ba906482134ee41bb84be80df0cf413382650b921d3422d966f13ae1a9c35586a108c21c8c7ea862109760034084811b013601bc327842e8213099413385c92cde1d344eb845b08c21c8c7ea86210976003408488ab066a051c180806f93f206dc037414784ce09942e4874d08b659ec08488a1066a22ac353800d0d42026c35584610e460534184953f0c9e088c0da803106a6502c561410984ca099c2e4874d001a116c3918fd50966051c9168421078a0cd44fc82210446042401841eb840e) (q (ReplayFast.packedGroup 6 0x101e00e933a87f3007498a41af803a06ba1f4c01d24990f9e00e8c5e87c7007499343df803a552a1eac01d1ac50f3600e8f46878b007453b43bb803a29ea1dcc01d13250ede00e8c588767007460343b1803a30ea1d2c01d16f50e7600e8b22872b00745bb4385803a2c4a1bfc01d1ab90dee00e8c8e86f300746bb4377803a326a1b8c01d1add0dae00e8d3e86d300745b54365803a313a1adc01d1b0d0d4600e8b36869f00746324347803a354a1a2c01d1b390c9e00e8c6085f300745c542f7803a369a178c01d171d0b8600e8d5885b700746ad42cf803a35ea163c01d17310afe00e8bf8857300745e742b1803a2f6a156c01d154d0a9e00e8bf0853f007429e429d803a2bfa14cc01d15ed0a5600e8b0c852300746c44289803a34ea13fc01d185509e600e8d3684ef0074698426f803a3412135c01d1789095e00e8ae8846300746424221803a283210fc01d0e0d0866065933283f70a0c018418d831a062ca87805a83db058441d414783da2f1c0a38727248207b45e38567028f00745e2875317862e4c3888b9f03da2f1c1188bb7022e051c01481fb0036130414485490aca40f4102d2a729f613f20fdc01d04622f143a98b93173e1c440a38029022e0c84138855927f22c745df821b0d02076c29492db06da02d44ae41ed978636bc5c941e386660cfa0dfc011239e0cf4b2385d4825701240958eb68363494c8be41ad819a2faa093c04d0092125a082c549233103e62b094ea80ff45bc8b98575213500ce01989be80ef148c0a7854509ca22d4c2486bd0d7e52842814033837e198437c8219061a09bc40b8815110e1f8c3fc91d31f7e491c6e48299072a07ec783401d80660072022c757028d00ce019877d01f100ce29c80330b3214e4317807705ca011406d98810685011629a853903c6289a019c07f09ee01140198105024e51746404127820a18bc5cf8abd295610d49d086ed020a19ec0d681b118f904160828219024e19ec0d694ab0e9e10d4317807f0eae14d4005819b055a0ed450a41278c5e517414f800a820b01dc033407f80fe0414a5581ad0c5e14e42cc8595098a14fc022803328ba049c5708c9517aa49c46b44127a936325c5ec812715f901fe29c8033020a01140d6807703da14fc3df843529561d6ca2e8535076e4e8431a86530d9a1b4c03f93c1052205c40129769054a5dcc2ad84170686175c12a820480ff4e8436986cd0a6a517429c875b02da05bc2c880dd004a3d94152807f2d7508167fa85a483db14e43df85350b260b949e080dd02da078e0a18f64832f154401441858626002a02fc18500be42d20c2c197030a40120a3c2710642051a0bbc3670ffe168a0a3c46d0c5a04e4236976680eb1c443c6405384120fb478c879f106a1aa41fb93a2807b543c08e80f302d900769c0819b03da0074019877d00ee06b410f803d0916014c464931d10ce01d40748b9f23ea4dfc2f08c7729762cf40bb8c7e80eb00cc5fe892d306e00a2029c54b29665cb201ec1ad006607b410f801d0cb210e40d680330e1601dc2a592cb119621d447685ed00ce014c63e80752d9500760f68033035a087cad8801d007a06b40f18032807b06b4019801d01d2095c385803d2596232c43a95710bda3094029d39300a600a201ec54b0065007612b8033002606b4385801d0a664e4c3b9863b0ca608140a3853f0a8e0d9428a827d08ea00f464541478e164b2c63e81471195081601995b10efa122c0d6401dab62320412b8033003a00cc0d683b5059e014c26b8c7d028f21d450841058aae26f2019c0f9180218bc07c82210066006c13b8c8715d6051c61640f9853a0a541108033035a01dc00d9217020a56c4b8080f9063a010445685e1040a2b841358c7c840b166c102927d14022a72102c205137e051c5c94205953e2a2cbfa814f04de2d4a082c10504420a5414e921700360b3c1da8757006606b41538659087209e400597f50a8a21849608887107221d443483e507ce0f8c2c0858501920e4c26982ad0bda09fcc389899040a23c43fa42ad95c20c345de42a7859e0ed46408bc115ca2bb414fcc8117820c34572410584420a5414e801b006604146138c81028e2b92082d4a70ca60a741108295003606b421c800b04f204142f697f5029e2184432887530e24bdc34b8aaf0c560d3a082d21704d6041213cc077053a088414a801b006609e214ec55f12d50a56c2a802884ef1efc299802884af5a0c0cd4221a702066a0d6c077035a347412b8221270200a40cd8ae7028e30a2135c147184906b612b80770a7206b4573425783da01dc641422183da01dc641807715ce14cc0d6d2770015049e186800a8217199c8e240118022042cad880e1024e42841d94127821600440d68aa504f60c2407095b10ec2006c2b98221249904060938100802306b49c6801104f6042c55283090d6a3bec009876104ae0ab4b1f87c5094a4b4212bc1432d6a050c0b184f10f8a16520d6c257021a09dc12b827b03ca099c0858013035a0c249e1819104d509de1338257021609ec2da8a53066e1754a3183af04d7058c2cc90a10035095e13d8013055a0ac452982e1035b0e940d640ab842e02aa129c2e105be01a2085c45904f60d6c08582e1021a2562125c20f1959040602480370201091e22782da83df07f40f7910e831f063c1b542218d12) (ReplayFast.packedGroup 6 0x70400094890346029cc3c8f2483830a2c0fb81c082b7010419a4137866e110c796908902b60fdc0488f8902ea418cb0d8337227a422422783f702b6110c79696991f120594061913f0af606843e78be901e64a9ca878d4b09023f2489c838d026d110e19b8e972112110c0ad83f711b616ac89e857b227e107c7c4817520c6105420e847d06024c0c41a8ca10ca111f619b85ab07ee422489e857b227e3a5c20f8f8902ea418c287841d02b615043548ca126050fde84491410936060c1fb4443866e110c0add01f2112056c0b9969920c5110e19b800b2112032422781a10f9a256c2218235219608243e880350082543c1e4833512b255acb5893e521e2009c01584711f1211f40c1914088fb048c74b8d4b095a12d489c86eb1ace16e48a1444fa616543c9564443abd6029c831808907ef5a647c4437584123c620a5cfe91f7504ce322863d07ee11f2081c13302061eec418814b07260dd214cc2991ef90fbe197832b152d0f160c683c1ad320cfa1ddd50f11be016a1bfc4a728450de6a878fba86e70fbcba94367a11242b46aa90b686b31a2422983a10ae50a9e7d98791203d0a5663f82a7061a0a52105c53f0416172a1a2c5690b964c1a062cefd083e0312181c441003504663a1811885f34e9c3098a5e85ef4924a9f833480bf017c33742f3a10e35f483042ed82a25c1a170d3af00510abe0b483fb02d90a860ac829e85333e8c2bf8f9e849723fc807424583e209d2116c54b0fdd083e1b388c7061e1b0c97591d083e70a8445840f195ce00f601e825916d1019619b8098807b083c34880650132200c0f983350ec200f4af9969901ae02f411183090daa1b7413d80f102d100f6348820f00ca02640f9800b066a0cdc401803d1e9a54fc0908cf524922f0c9b38313064e0abc17c403d8d22083c01e8065013207cc0058335066e200c0b29303039e0654116815502b2058c29f82250b7a15a45e18313064e0be417b82af0e2e48d201ec20f00ca00f404c81f383e60cf210ad5f3022904ae0f8812a83e71a449f880d731023abc27f8ac90026226201ec20f066a002c032865b0d2202644018337007a0a1410a8327078a0eec17c82f706f2085c38b92b50aa24acc4659235003e07cc92a81d303b663948bf8345016a4c14956900f0ad6138210ac691100600f456a8313178609ec303824b1e3201a42ec81cf01be3ccc0ad93392df207c4614917f012a4ab44dc965e80cb5c6c0328b8c841f2da410a820f048a0b8412c829918510b8610b82590cb61a2c614831f1caa0bca122c21506220a22107c21516d2083ca0c8d1d0e4e1c940508245061a0c445e18327068a430c18f81db088243f2122c725042a0bbc5b48259041e506468e8691089e091414cc8c51a5d09163938d03064a152403b8c470aca452210acc83041e0054a1f420f80820ccc04c825905f22cf4188800a83c70054c7541858a96520a097d0b12eaa45c200ac333002904b652c8cee802b506400d812d025e005438f8185099230a20c2c3330e4e51248b7903f02fa42b2097c12d0e4e0284613871f066600448fc833c825b0054392871f0e4e1b6c36e875d0666473cae48305289207a431e86450c9e088c0ac8151006249940978185025a24241fc93bb235104b60b2833f041e0fa44ef812d04d106fe2918028830b54848fc8e8706b100563938015030a50d4577418586660054392871f0e4e1d740c28cb9037e0d1c6188d1d1a9a2dc419581db30c2353c34380110cda0ef45e58651062655e487941bfa4ca1c9c0c28cb9037e0ccc38f86dd044a078c8e7833d10062b54a70820f04a60bb20dfc3330dba56fc22f8225037e16620c2c6dd06660c140ac8725239e55e431e82150cce005438f87270eba50641a38c311a3a35345b88d410ea6076c19583b50a4a25e487f90f3253a353c0b28233048a2934adf401585321c9438f87270e1200540c28aaf15ea2bc45798a8d0bce195c44e837303b64bcc4bc88af0af24bea0c2c71f06661c9439386dd030a30e46ab91cf16ea55e4c6a41858e4a1c9c67f82990dde005419987270dba06145968c370cfa09642f38305250e05642918c2e830b0a6400a83330e4a1c9c36e91cf060a55e40ac818516e6351419581db0a46151416dd0ff170244020c2c72709062d7200ac3330e4a1c9c00a8aaf15e22a340ed83032af2634a00ac71f0666004414c87250e4e00545e18c391aae2dd418981db060655e41e040158ad60b6c1708015030a2e52170c18517990b6e0c28b1e802b076c1959103283a275c0f391f100290a66392871f0e4e1c241bf83b105c20ccc14c848705721bcc221826d09160b6c18195c9067a0e5410a95791ffa0cac34081db217643cc117972289171c9439382e107621c7c1bf92910729121e39382990e4a0b841d8871f06fe0e54008848305b511fe007962c88670f0c219447b859e2f741898b0086170c2c18383050c8a088c1418ad688ef03741d5805480c7018c146879109a23592235c5b5144d011e023909488cf0ebc0a2806881f71cfc07d41938ebe226200ec01d0325119600e84c281d700740754109803a04220f5c01d03d5118600e8f58855f007415741a9803a06a2227c01d0c65110e00e93ea88830074741443d803a3dd2217c01d0a35109600e8ef688430074851440f803a4f12205c01d1545))) (q (ReplayFast.packedGroup 6 0x1840008f150032058404892511e9900660128337008204dc043805d00c2000478a80db070e079413e9879012e45fc00c810d042201a204bc025066e010409b808700ba01840008f1501b601641c3800b20fa0a2c01c9629027601a410890b706ce0e3c253909e800341f40fb800b051608d4000880905ae0b7423e80e915d5021e0128337010e0794154827d30f2025ca87917e812f009419b808703ca09f4c3c907f00961ba41549779026e41f40fb800b051600e4557810d046a3c5406d80190422075c4e181bd00d2429c4f383af1efa42b4063910480330094005833703ca09ec154907d155e09f4c3c907f2ace04dc0fb828b00820c7485b93f700320b5ca87922e8033069440388090fba1f540ef81dd0f321a0460283270032318a043c137004a0cdc043847d05de056a043c0870016009483e82351e2a04dc1458e4f00820cdc0488f7d018e429c19a843107da45fc05b8b18810f010419a802520fa002c11a8f15026e0a2c0fb8041066e0c7412a809100ae021c1428bc7001641f4145822b03ee08d478a8087046e00e404b80a72c1e041c1bc922e814f42c483e80391c962c742a8887b119a1f2438b9235238a04ac27d816a812f2e5c5908683256a232c92a824d03a6167c8bf92a92a1e1fa2043c16502ce41640988fba804b04dc0058041063a04d40918039051607dc0bc8087012e00940a4969902b6056417780ab00ae08d40538ccd0dbe43a440f872b062e02d410085231ea23c140b28fdc816b04dc0058123051605e4043802502b60bbc09a81f72d32015c01c831d008205240ac80ab014e1b7c40f83172c1e43a43888ccd0ad608ac04b8255016a152c590923503a6167c7a884e11fc102ae1568aa915320c545508717103a5184b1540a7824605e4043802502b60bbc09b800b051605640fb813500820c7412a822b014e0c5c163839d057e0ac440f881d256a1c5c2a8880b0fae1f34464923505ba0684433882b09a21bc42f78730814f048c0058237004a025c09b828b010e05e40fb813500820c740ac80bb0e56038c0558711014e492410081a3023e06843e687d5019a070a08fc6ef09a2148c2a287690f1a22fc1cc937c81c71bbc5cd8b9704ea1c2c23940bb8082047cb4c8137026a002c19b8bc305ba003c40488030f7a04740a58ecd054d02ae83581370016048c1458087004a0564020811f2d32025c0bc831d04aa1cac05380eb040202ac5f980bb036a038c0d641b580160104075825510062fdc08e867d2386052c2918d6481c75f6c2fb92a71b6502ee2f085f30bde2fdc5f587a70d9a598a055c5eb0155029e0128159016a029a012c04105ee009205ac6ef0e221d84091800b046e08d404b8137051605e409a8041063a15442398b8710f635940d0851f118e3c147f087cb02da4a5404888310292047c20c814b08624a9c6a58fd9090258cc7eb40a78dde1c443b0800b024608ac11b8097026e0a2c0438337063a0954590981b0d06232c46392550f36093c2478769016a05ec0c181d30b3e147c01292a90d1a05c452f830102aa2f241fe83d7099a0db48f34097826e002c091828b010e05e409a83372a1e025c012969902c2058c99c81cf03a208d465482ad15320fdc3eb809503421ec4293965a812f543c09b800b0516010492482f7066a068cb4c816105de073c11a83152bf20702043c33703ca09ec0ad4025817600940b4950f1e99009601281370016048c14580bb00820cd4a9f876103ee04d4ba982fd04c2025c7b48f4d2a1e10c40b68fb520e214dc200808720de038c4c095e0812f02ec7a68041066a0094ba982612a7e0bf405d87612a1e10c40b68537010e0a0c18480970886006a04bc37f11b65a5a043c041023a4c9440181b50b39009609b812300820cd41778179010e029c01280db012d009609b812302f2010419a82ef010e029c01280bb1e9a1d840bc81370016048c145950f08624c947da869b1ac9025e09b812302f2010419a82ef010e029c057809704460c2436a80250176015c3b08f4d086204749928081100627e4b3196b322f63334221c1750531029e00581690886543c11a80a68177010419a82ef02f204dc005812301ae024405e8087088608d4787816902e6543c05d417981921114b4c80910ea23c3c20f81791e850fb61f68203315620d478c4445a3363c9c1f680c31bca02fc09b812303ee002c1458041066e0cd42188f4d060220d40b08ad51006052c7ef8095020d10c61f6950f01160c0498182af906a200a045c2af02da1e7c0458ad513ed06ce20f8e90814f3c340b98f0e80031f544ad828b046a00040534123824642f409b92e9090e099c2228f810906113c09190bd009604dc09a800b2a1e3ef40d9960d21c2018c21841b383663e02222c69100963994b4c8091137602f482d8f1d21ba00940b980352016111499290e0890f200c2438f8101ae5a6405e905b004a05cc08e900a890f05ec8059303036705d482d4123a49200ac0ad953f2d323e040918803023a120a091d24902b654fcb4c8f81036600ac10181e7001e39940bd81832016438c0918cd1096a352c3759859043d113e061844f01223e02241c17b201511f6005907d05160c5440f87d7038252240d1987920fd113e83e80c91e39110e1458315103e20843eb87b32912029c79243f780160a2c3e6895b0faa) (q (ReplayFast.packedGroup 6 0xcf4b4280698f3e01a4084807f0a2e0f72034c2650b65018e3af80012d0a103c52f805d1376543c7aa406180020cf400d8267053e11ac229805d94be428402cc19129de045202bc00100a65a14132861500860d342cc862906d5014e133800100161a240298455067a015c11284ab07420a3a02bca5f0b3208540c84053801e130402985cd053e006c1338001067a015c1ac851704a60f9a02bc001001e130402985cd053e006c8cb83e900ae0424af9815280af006c8cb84c1287a0622029c01b04ce00040c3833d0aca0a7c850845308d5012e00d951b06060c4463b404380020cf40a082f8808318543564037a18204ba015c001088e0cf2013c26504ce0004233833c804b00041e2826504ce010c19e401989be156c1c44003850a05645c0842a800300640008041066e000c2388027066a543c4ac96b08007000400c833700b2002c09b80190002336c02b802b00ba010419b80032a1e0cd44ac80252a7e5ac2012c00b026e0064a878fbb051a0cdc01b8057000203cc0128d4b00c601848cd8366804b0064981807900820cd4000802506ea26c492f4025801604dc00c950f1f760a3419b8959215a015c0008cdb2336012c9864003801604dc00c800119b6015c015805d066e04d406181750306000c01b80ff051a00940298d5503e24d9c121910f00c700640008041066e0cd4953900319a2256425a86eb0b724c32012c0010032082483991ab01e64c0c6a5807900c200940fc406180820cd40aa837512965d4a012c22507d2252c134400380320094001950f1fb5009609b80190002336c0f8950f1f85000e015818302ea030c09b8135001600640008cdb00ae01740128fb51fc203cc0ad9303254e352c2408fd7071a018400181a080c30c041f88415055d01763b0875f1c9e39dc09a80c302ea060c0f88e2f1dde03cc0af961b01263b746e68053006a37fcb14816309663b94762857b2849016609f932519ea0172029c28d00c63d42025c03704c641fc1b381f10b76012c84e402b826e000400c8cdb1f0607c47be81351bca08240058041066e014ca87833507923d244ac828d2d62016401593251f45014e8cd80531e4d017601596b080b300dc02b8d551f5a16ec7cb804b87263d42012d50f0033000410480191c32018409b801900ba40540f8804b200a009478680c9006a386491780011eb606547a680590f464cb44ad856b2cb60f3c03483cf0ad63d340ca90051e6615f41f4904280d34d6c35486a3082a22e441a83012749016602083351e9a065400c9005004a3c340648137245e000410483370602021c4ad87cd034201a479980590afa10fc133806c80d3037c03440879e9a0c0400c8f5b004a3c3400083372cb601a40ca8f5b01be099c799965f086e01b65c0904280d3065470c820904d2016481d841510690176ab5800080330004ab58137003207c499c8137003207c40ff910f0002082406b82692d3e01a200cc019026e0004036923900ba0af40b993392d32417202ec137245e0004036930d050e0b5c40796d5004e0cdc7ff801900920094104817b010e09a405e819100ba466c0e78fa30d5200d42488f32810f02fc06b80df04ea3d340458f3280db00640248025026e48bc0008209001601b44018ad504d2176405f80df010e03bc0bd81cf1e9a3ccc0a5803501120684045c57d0395022691787cf0fa2332cb2a8db30b763e5a043c2bd2ad64ce2036c1370002099c334805d057a55ac034ce7700da4ce202ec0190092009409b922f001603bc02e919b00d209d40bd81cf029600d40c8960f1f460a641cd968f1b6501a600c800b00820c7412a8aaf06260d441a7817b02fe529410b81b080bb099cb4c81731c5e01b200cc025026e48bc0008209066e393c00c805d00c3035c13480610cd201b2030c0d72c125b5202ec001026e01740f8956b20fd017678a8035233601748538f7d011201240008137001603bc7dd8061216e01a41c58391213e42741a5950480d300d43d1960f12b60a1cb1c8411213901868538f151efa02248cd8035000204dc19b85e10732332c927960f0f624eac143965b2c720644b5883cf213a2b541b1405d80920004104813700160cdc06f968f04d242dc0ff80ef1f76064485693ab0736493a02cc387072e0e641c88069207e36cc81881430b760832012c025000204dc19b83750122016402e956b012a018436b805280c305ec02b922f202a40ec0f880610afa4c448214061a07619a47f690310b764aea02ec09100020dd40128137001601647a681650126058402e968f00a6598436794e280bb3c9cac4922103a2052c79993390afa0a341224053ad1e014a02cc337261a3ffcb6a8191004e5d4c9d38167021a006c15d90a0804b000419b900500320244700800106ea04dc00583371f763ffc07283a903fe07c485b907f0bee488200cccdb22fd000609b800b00820cdc0128e4f20fa0a2c0fb808700ba01840008f1500323eec02c808b200a0394a9e917f04064924c5581e707da3c640138685214e0dcc1c8909c80b3009419b8041026e021c02e806100023c5402c800b20fa0a2c01c8e4f215a0d9c1cb8393071a429c84e909f02660d2ca9a8412811704dc012833700320104043805d00c2000478a80db070e393c09f960d00d2022c10890a7073242da00cc025066e010409b808700ba) (ReplayFast.packedGroup 6 0x4adc29680710aae61f401340718aae621404e814d09d2621422b93710da61b6c03884512f024dd402a833a830f0cc41978350830758a40b1883a827f153c0a7846d0e1e09c402281170642097c3ff88470589045614483a31a3a00a400a8c8300ee2da2072c55f01c903f6007809481cb03f417d80e5001e04ac9de80268177060c2ac800f27f2045407e80bb05f604ac85f809d027d060e2b284030306006c0c38189825a15ca0c3d2a701764b120c1c0bb258a0014260417d8dde2ae206cc6450c9e0364214402180424cb2056d19b015a073a0bcc62317360cac592417780024c1a079d50f02da03ccc01416b853e45e20b0d50f03d9057e7f18094820f041c9e0809482bb0d6c2a282ce82b742c4821817d22e10436086836e807b21d434e839924aa09443f182171c1a223cc73803d03aa031c1258e352102222c16883d32c99055e01e838482ab1c8415b41538a8e56f4464931d11964bcc38b88dd03b611bc34a82c909122c2a071c3551d0103060ac875f0a62030407140918f8a15a2001c0910005046608c800280230044001400f801e000a0a8c69127e105363488388821f043c00140818102000a092c691024901be0378002800b0014001406b80d6000a0a5c6910481014e02980028287185c00141418bbe000a09fd417000504ee34883ac826f273c001413588fe000a099cefb000504c62c38002825f118c001412ba71a000a091c691244d047e3488b7c82371a444014115935a000a034c06900050446c41800282171a442e7410988b6000a083d833000503fe9d3800281fb14ac00140838106000a077c61f00050396b64800281c721e400140df8d22295a06dc6912a2903369a3800281934d3400140c39102000a006c00d000502fe3488618817b1a2400140bb8d0e000a05bc66d000502d6334800281671a4423440ab88be000a053c4590005028e2298002813f1a44308409d88aa000a04bc6b30005025635a8002812741448c44091801e0cfa047c3ef155d022e01e8a9281130a040fd40878ec20c1c60a863d1145021619480a28107003c4d04019829a0062040c3ab036d01ae007811080d3003cbaf40638426119a030c75f07c501761da86830f0a231c94a85010d8a1b040854053801e0272004c4df0c6d000e005827900ba002469c8053190209e40018523286a006a029c06100c63204a1a843b0666309cae48b67065601a4696952b2d9a014c5c091e9283e45b2029d5c92d9a0c2c1c0805280d3309c19585c703b607a416d4063801234e2030c0091a72000c2a7854500c232740dd8d4e80c350d46404009984e00245e080030aa209e4a5988c70f3651aa004cc270e2e0cbc001855104f2002400d94b30a4621b4a3088c9118e32040a4931d0f3609eca9f8309315e2d9c3e9864515ca34946b986bf288e0facba18d01133a34b2004c279184e1c5c00185512966232493d8867001209e401294471a6a112c02b40598ce20714219405781c25024013405382a202ca020c04101c1000e13c805700a6309c0148d0100b2000c58d8c810ab24fe46968b67023601761888ae480b3015c13c8053283e13046808d35184e045c0018c81064205dc5e080f5207d015e02b8003800600a202bc057317e00a202bc0570052014c6138059022e155c69c82050aa6411a02cc0531a01015e613824904f2320469c801b2dae231c8578ae480a700a4613805330d609e400d8d390006320458d8a33004a2f02029d86b003609e40298c810ac62d9cc5f80570292254cb618bc1084a1db202bc2791a6a014c6408b6730d6006c44692f7118250e4be1800880a7158c19985168083115c2288055004d00ae194820e804f0d0c000833c804b39740008964802b0054199943e8043067c874400f8056009400d8027001e1134850400f804e0004012800f004200ac1328267089a0cf400d866d06ba11849668041027a05041ee87612b9221e4216822306fa03f40184041938612bc1e595f32f6d009e015802725990096020800f8056099c000833d001e117c29b85992e8e0a3a007c0210056003c00d84c10b9a14c42b4857308ba0092010c02b0002061cbdd866d077a00843ae88e90d9a0cf444c89d103c6027c60a404b8096002a021c30d046100ae01580430036017402b800100a6010c14f85610a2d014e0008057001e010c029877d04ce018c0ac815d017a512460a40578056010c00d80530efa099c000805724be5a6402c83e9021206441ee808e80b3015cb4c802b0086006c02c8a5f032215b202cd1c1053d015e000818d0056010c00d8057053e017202bc02b001e010c00d8053000223ac1ae8561098100ae0158453010900ae0158001067a010c00d80530efa099c040846b053e1d7c034404384ca015c015804280af000419e826504ce038401381451b36190c02b822525a1015e02c8a5e80a7099c029853f00c2020c02b847502ae02f48e0802b00d5020e000853f0a2e626c00784c1003614fc0c3800107ba01fa030c0530a7e061c007800100c2018c19e987d00db17942324063853e1732030c06100af099430a84ab0087010c1a6405380a6015c00d80012d0a0184031806b23be0a841f4969907ba583426d406b80da003c00d806100c6000419e968504ca099c1ae85730a1e0f74a31815d01065d4c035810880db006c030875f0002)))) (q (q (ReplayFast.packedGroup 6 0x15ba08fc0b100c605f408f930682fb051422484f48197032c584404d809a04b208bc11704dd05e60078179012a591c8504005800a14620aec00502b905ee002827282d700140b54177800a4f1a0b6c0050415059e002847a82c300140d64151800a081a00ec0050039053e002822681d70014075414d800a17e209fc0050c9104a60029196800f00140034115800a06ba087c00507cd03f6002949481cb0014c3d40d7800a30b206ac0050669033e0028c90817700145e840a3800a32d2050c0050ad1024e0028c3c812300145ee4081800a35c203bc00506d501d60028b0080e7001469e406d800a2f1a033c00515d501860028c8680bf00146994055800a2db2025c1671e860f442bb82d91e75010e002802d000d00ee002815d029e142200ac0a3014e094a002d321002a00ec05d80050052010c007844104de030c0cd939b10be21244be827e808700ec072801a802b00ec072801b0076039405d800f01860a7c0029321098200540df804b235100ee0059321008603d401d8055003602840c44055a642053401dc04300aa159419e963501424bfc16f81e72832510400d8115002600543ae805f113200ec81f916f22120b041928b2a80bf2cf463b8c7f2212076c5fe405587461e2c0008565008600543ae856701420b5407a81150036026401d903f00aa46048ce85e10d2610e40cd83bd010e46a402f822f046643840b08f3c80bf10bc03a8aae80ab159c050804301ea0b5400a8565022a00ec026404380860054149404d883e5f02021c01504d6010c12b403b80360c0c63b831b00ee4eea017d56f04ad00b6013802380460514b1f802d004658fc07e8023005e05141d5823d09da1634087933c805f008c0a2802f00760eac11e84ed0b1a043cb0a92fc8077008cb1f80fc805f008c0a2963f005b5a9c07e4023ac7e008c0a2823d005a13042c4852d0142508c036817700bd00b60a28023047a0284b1f873b0e8200b43b089cb00060004822929715a605fc17f8159260e1624048402d828a008c11e963f005a14b429b83410b120154022802f0002035c27f402f832e4c1a016c7410e760514011823d2c7e00b414f875f139600bc82292970f420fa4569402fa4160542016c1452416008c11e963f0a6202840a883448047028401782e3005a008c0c8402d805e0b8c01680a12c7e098417280b108ee047c02a83448047008c33d802f05c60ba401681452c7e013490592f90102366c1d383ab06c25d2401d8f4b2f1a095429f874f1712002c46588752bc60a4c2034023805e0b8c01682ef009a4be404083a7075600ec000802300160c8c0f5404d85c6015405882e4805f00b405081452c7e0b2c26296a7054613c41d397492f0651a4026802f00c200740be97e7114e46e4c0f853f261d01860268c83005a051427896a7074e5d24bc1804d005e019c02680a100160c4400e402f814200bc69e404daf0600b40a296a709e20e9c873827b14a600ea017d63f028a13c41d3946901420b2c262836b02fa01349ed8709005d01361b5817d186a00be39a88a90f36069c8c3402d828a00b427883a72d4e066cb1f8bd3005e03d4af98db31e66251c0ca402f828a5cd4016c2e3005a11dc172402d80c20b8c17487410e7601340cd80a12c7e46c400d805509ce01cc7f797ad2eca00b40179739012618e40e496a08127063c19f900302d901ceb1f904507c20f6c7a280d51f3e3b444e5817b252d0186171804d028a01cc00d404d83360284b1f856b0872130490592f902461cec3a082e3070e0f647a5853f009a09548d0819b08721964207801f0e2e09fa026cf4b033610e42b5904523623c6c8d283e300c2064c47c92970692057a01dd63f23623fbc8228145079e1024058803b0ad615f426092ab1da21cec3a082e31b36272c47c9189252e24640af403b816258fc01d9045028a020402a82a309e20e1c04c8093019e0134acf929702524cb40f781f503fa5a6c872405589ce0152040d63f0982482c97c873b0756020405093f702a2002c2058285068904e60529758823b10d42b941058e461bf401387450c120152022c36b0746006c1d180452642028409c810506ae04842b2826f0606152481e8117822e09fa082c1390746011408e9321014215941378303020904e6c5f804580520e8c99080450a9e15141a3404587464c840cd8045068e0ec41bd827102720c7c10d81f282734c841ca80458746066c32c804507660d949cd886110ca4bdc3638350808b066c1da823106421c7408b813f008a0a2458b81388343027404a418d853e0aac0a4854c8303078451340478bea17cc13686f30302011a0bcc00f1cb905be05b840c8257009c09593b282c310144cd411d823a15940b095b8823b047405d41618aca5fb208ec01b0872066a08dd5f302c102262a28028810f0fe412c83de80070cfc04396990006068c5644087860e193c322863d060a0a0c37482e701121d840c6811b010e05a4af98c15023a352c03c8353080224ba043c3070c8a543c043833e823705bc0b695f30451023e18e8003063a0694a3183050506005418e81a1011e05e41898b03023a4edc08d41a5863a0f0418e89a327720cf20d1d3b92606046e08d833880e7139c3a0873b00e60b920aec3d502b906860c3834f06560bc20cac695013106461f3800a829b02840a64071878e) (q (ReplayFast.packedGroup 6 0x3d3200fc019033610e42a5856b23461584acf804307d23a42004c01f001213dc21080190ad629d446391db0072021413f8b5707bd00e600f80090461006600c8012803f004c00f80198036006401ac013005a0102018c0010c1d007e0478a75119649540048013003e00d40aa8256805713dc1f1818c803f0da4004c551001252944639295005600b427b81cd033600e417d801b0a461e6cc2486bd0a0218c435f86ed0b42052400b98af10da232c92a8013008a54fc0188bbd003e19c4939908e806300b417d80432a7e004c17189572ce251ec0c1811b0c7a088c06c841b2f6a00c41af9412808b03545cf80f5031500ae2a88009294a231c3cd88cb24aa07340cd80130056006c43685230b42005cc248149008a2ff48c58513157a1b4463f404580260faca9f8b93153e5f7c3688bbe8057156ca5e40098aa2002496f88c70f3600aa01cc02d0142112c070402b802600ac59e80030002397402240098aa207340cd801316561894463879b16ca011400482e3003600e4c578b628057154433d8013035600ac01382e3150500e65c180128013004c2258009005a038201ac27f04ae5e2413b401f8cf62edc58e8bbf17260cb40ed81530499004e00f80130dde03c2009c01f009600e41988059118e1e6cc24851f002600d4000800300e203cc01c8013003e012c1988059118e1e6cc24851f042a00045644039809600d4c6f80590072232421a886701161c2c02b40459516476458e40398116007c02c88c70f36612428f804b119621d43d785e10cf600d4aa780392f020b840cd8045163a0e0c545404585da01145b14039809619ec00f8b3d035603a455740138c1e039400f804b06620164463879b01e22324433931d0ff2232c43a80350ad62abc04c8013153e096c12e870b0662250417a85a3059a09b42f980490226535c2f88039052d004ebc098490a3e195c13d82ed05c22b340cd8ae1008a004c2f08ad880b3012c01a86252d6e0acc2a88071188d012e02580030002019c30780548097018406b801f027e46fc033404782c2024200fc01f00ed004e4ab80130ce201142f088ed086a01641e181e528b60a6a022c67100260efc2df80af0786071c0868170807b0ac41698376803f007402282850052095c01a82ef011e055c01e865b0aa20acc4648867263a232c43a92550fc61c2c2b5822106d209fc025825931ce368c447883f107a007caab80c7017217d40ec87d712b6207402381c301520c5c11c404b8cb60964c738da3003e031cbc9403d8aa2023c01a8003076a19640ab82b31192219c46588750e16000433d87550ad60da412b827f04b2368c02e91c500ca1aec01e40458cf600d428f852d0a6e08fc0cd84c5008a023c0ab802705660b2c463940f252a1af4014855126ed011601a8537033614b428f82310ba600a201ac035008a012c06a82468097011401a80d5077649d2022c035008a03541e04045804e4ee401a80d5159100d60228035004e012c00d853102b215840cd959f087206cc7a6404b8006000401387610016011401a829f0142012ca9f97df00e63d340768ad3084e042c04f8671013501cea9f8761095a2264516813d0daa11e410f8ffd093a100420285c08097011414f83cf000601940788001011e1d84177851f006a14fc0b283012772012c06880ad0f6a208c18c8657170e019a025c035008a0594062816301420a7c00d841f2786108c03e807b00f2620457d867107fe052c05f81e7050e01448bd815f03de0402022c0350036010c2b080450006009c03280870a9a4ee4b7c841f27862bec8504045806a010c2b0801b008a06fc00e4045806a011402185610902009c02584a3028a5ad475a91b10002056a025c01b1dca0f3c8508417083e10748c8932b2df220a42a083f52305011601a801b0096011401680a121420f1c1ab841f01ee10f4be040458a7e1584022404b8036066c21c80352342012c20f932a809700d420f96f92772009a022c19b0036149c29081152096607c46588752ae22be42f094bb06e100d601a804b00363d2c0b8950f025900d602580811e8600d400d851f008a00b48d58089079e01cc094830320f219ec32b822d043a340c43a811d098e132c476869d141207f40654089808a020400d819b0872468c1ab8089298e04b2044c01b033610e48d18357024233ba022c045053e020400d808915f6023401381452bb23ad47b3408d80960ad4677408980e615cc83c83cf09020fcc8c288292326106ca478faa80e715cc013805fa77204b2022c51f0102006c298819b08720224bf29829011a0114039933f00bd023600d808d051209dc9418af8811b002c00d822d2791022632c804b01023d0c01a8eed1dd2006c01691ab02520c0c33d821d045a21d40468d032ae221447ce84c7099607f450482330431020600d854b0a8a02242b784c5005a034c8f18081004e03f40ae85e72dee036c2b890b68113006c0448531033610e428f854b00160294bf29829008a028c18880668147456c05140a582ee006a025c01b009615142a5800b004e02940b2808919de477cacf40a5804e006c2b780431e96478c06e83ab04a6059a025c01b023e066c21c91a301ba02cc1cf9193024646ac09d91b301be461405290b50ade009c0b2804b19d241e47f0959f01ce1204081411f8036009c08f857307f6) (ReplayFast.packedGroup 5 0xf3400488c9263a09fc38b977704ee076c1b4400980ee152c027911b076d001600080030e56006c03b854b001e095c210800507720eccc0c92f70066233c612911b01de0eda002c0770842006c2a58717000a2054464956f295a2cf2002c07708420014000931d0ff209b403b87170842006c2a58287009e446c33b813500120b0c0e980c9052a372414840098596009a001c2570002003c1438099000603040ac953f0016009c11782331ffa416c83e8f1d02ea53bc7c04003803601dc2a584210006001646391db2ade08c2001c077296601dca678326800300040048076800300240008019029e002402a80170032004c001801b0682008401340038006002400c806d0626001412c82170cfa0004291928712e608ec2f088bd037220e400f40178012018400c8009021e000432b80170a3e148c292801b033619c40bd805500ce035c09c803e802f006400b402180261bf43b080350e46137c27580fb024a5a2c082401f80261bf400096592c9e038c0cd40038012019a000c009003e00b4005802100060004bf280748043002400980d512ca043a00fc02900e20024033801b00120004001814d003e00ba000c0090026000404c825900163974075401f803614c40cd84390a3e195c00480130006259403f801f07d2477c010402f850a15bc85080d5083e00da010c0cf0176024c37b929a803f043c3b788b5240e1524408810f00ce0184c1c806c802f195c004801680330094009401780da018406b921300a9002601c80190012005c0168030802f066cc768017003219ec01e801f0032224c448879b23724e4435c9278802f006421c801f0a4e002432b856b0cf6004c395831d005a152c53a81851616087484988c9118e06740cf839b107221d42f0931d10921e6c1f288512722005c0fe86ed0d7a1ae435f87450dba1b6c02094cd004246ec5c982e301ea47cc1e38151005e1472020c12713c1002600f801900261c8c020831d001256f446588c710ea1e6c021819b0a4e10e4ab893910bc21bb43a284c50a962c2a021d70d0071002600480290082035423a8041063a006453a88c70f36007c009828502b2537c28f80171725010601c801f00325c340cd85270cf6152c10e8875007b190419f4039801200a2003c56b0b02147c00340318ad614c4003402f85e6107c7a7401f804e061c00f84810e2a006453a88c9263a004c17182cb022e09fca61826a803f007c00982e30032152c004867b053a00f400180310749007e00982e3003e006453a88c723b60984b8682b9005e0dea00fc01f00260bac020803902590106acf930323bd00e600c856b0ac2107cacf804307d2))) (q (ReplayFast.packedGroup 4 0x360008009004e003c061819b017a001400d90a1012e15cc31c80b507d2087c037869b113201447a6817329de48a2004c001001e04ac002c001004e001400d817900060bac174812f0336149c0048025001e15340f08171017a041a004c00105d600940068739021203ecb4540058002009c17482eb001a003c00480b70a6204bc0a08137012a1d0c00240098002002401382eb001a0a7c00887430e7e239407c40118002002414f8475001e1c8c0138095022200441f4841f048e0004007809500d2003406a830905061b54152874508ee05a2008c00108ea003c00940098002003c00480110129004e28e815901c900460008027004604c2004c001001e009c175802300120484012800d0e72042407d801107d2016c7a640118002006c053857280130004061400380020024001815d001e01dc00d8013001a004400b808f0c3a009c43182eb05d200ac0978141016e025409b87430ae5005e13f826b00ee1c5c136823100760da2009c00300520004009800f011e000c0ae80770036187443180c30055004e004807700360a24118826b206e095a008c00300510026000802500220072002c001003615cc2b7812f053d000e0008003000a01dc135801103510016012826a8007000403b801b000600140ac808f2a7e009c81282cb0192) (q (ReplayFast.packedGroup 3 0x1ac29b80ab01fe04cc0038062801f000c004800d000a000403880cd016a011a006c00900060004006400b8012000c000800b001b0d0c0a180e10106014a005c00504d50026000800e800b00040018005001e0682003c001016205ba002c0030002027414380e12c8e009a001c001004e003405380150012003c001801b0186066c2938005000e002c008856100be477a008c0030036066c293829f02d6107c07996f880175f9414f81810a99001e0008027001a000c00280150a1610d4004800f067e0c7400d80c30336149c005938f116a22fc8dc879d000e05b4242959f02520132003c01b028e0c3c63b80a5000d) (ReplayFast.packedGroup 1 0x270002000c00481a1000a00340008003001e002c003819b0596178408c850b178601c40cc93bf05c1001e00180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38828 : (runProg 6 (evenMask 217) (s38828,get4 s38828 0) p38828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h78 h80 h86 h87 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38828 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z7199 u80 80),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R (R Z4574 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,(R Z5424 u91 91),Z1968,Z1968⟩,⟨Z2700,Z6170,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z172 68),Z3789,(R Z7423 u80 80),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),Z4732,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R (R Z5547 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u53 Z2819 53),Z6482,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4182 u86 86),Z7602,(R Z461 u14 14)⟩,⟨Z1487,(R Z5171 u86 86),Z1487,Z1487⟩,⟨Z2316,(R (R Z5757 u42 42) u106 106),Z2316,Z2316⟩,⟨(R u121 Z2977 121),Z6736,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4346 u91 91),Z7810,(R u15 Z713 15)⟩,⟨Z1805,(R Z5303 u87 87),Z1805,Z1805⟩,⟨(R Z2475 u64 64),Z5842,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3233 u64 64),(R (R Z6958 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3602,(R Z7248 u94 94),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),Z4604,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2014 103),(R (R (R Z5465 u42 42) u91 91) u106 106),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2724 53),(R Z6254 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3839,(R Z7474 u80 80),(R u65 Z219 65)⟩,⟨Z1328,(R Z5080 u86 86),Z1328,Z1328⟩,⟨Z2221,Z5571,Z2221,Z2221⟩,⟨Z2892,(R Z6554 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4222 u87 87),(R (R Z7672 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1565 15),(R Z5200 u87 87),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2350,(R (R Z5773 u42 42) u106 106),Z2350,Z2350⟩,⟨(R u121 Z3027 121),Z6809,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4384 u42 42) u106 106),(R (R Z7839 u64 64) u128 128),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1853 68),Z5331,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5868,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,Z7028,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,Z7287,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,Z4656,Z1101,Z1101⟩,⟨(R Z2052 u39 39),(R Z5482 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2743 117),(R Z6326 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,Z7509,(R u4 Z335 4)⟩,⟨Z1358,(R Z5107 u86 86),Z1358,Z1358⟩,⟨Z2240,(R (R Z5667 u42 42) u106 106),Z2240,Z2240⟩,⟨(R u57 Z2921 57),Z6646,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4258,(R (R Z7731 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5227 u87 87),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2402,Z5789,Z2402,Z2402⟩,⟨Z3094,(R (R Z6880 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z885,(R (R Z4473 u42 42) u106 106),Z885,Z885⟩,⟨(R u117 Z1905 117),(R (R Z5378 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2609,Z6006,Z2609,Z2609⟩,⟨Z3417,Z7099,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3738,Z7347,(R u4 Z156 4)⟩,⟨(R Z1207 u32 32),Z4692,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2071,(R Z5506 u91 91),Z2071,Z2071⟩,⟨(R u53 Z2760 53),Z6394,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4132 u86 86) u91 91),(R (R Z7560 u64 64) u128 128),(R Z384 u80 80)⟩,⟨(R u96 Z1432 96),(R (R (R Z5151 u42 42) u86 86) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2275,Z5689,Z2275,Z2275⟩,⟨(R u121 Z2940 121),Z6694,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4306,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u78 Z683 78)⟩,⟨Z1750,(R (R (R Z5270 u42 42) u87 87) u106 106),Z1750,Z1750⟩,⟨(R u103 Z2438 103),Z5817,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6923,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z4555 u42 42) u106 106),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1942,Z5401,Z1942,Z1942⟩,⟨Z2666,Z6094,Z2666,Z2666⟩,⟨Z3530,(R (R Z7171 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,(R Z7205 u94 94),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R (R Z4579 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,(R Z5430 u91 91),Z1972,Z1972⟩,⟨Z2706,Z6186,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z176 1),Z3805,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u1 Z176 1)⟩,⟨Z1290,(R (R Z5061 u86 86) u87 87),Z1290,Z1290⟩,⟨Z2198,Z5552,Z2198,Z2198⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6494 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4190 u87 87),(R (R Z7626 u64 64) u128 128),(R u78 Z467 78)⟩,⟨(R Z1498 u94 94),(R Z5182 u86 86),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2321,(R (R Z5761 u42 42) u106 106),Z2321,Z2321⟩,⟨Z2999,Z6753,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z717 15),(R Z4354 u91 91),(R (R Z7822 u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R u4 Z1822 4),(R Z5309 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2481,Z5855,Z2481,Z2481⟩,⟨Z3256,(R (R Z6991 u64 64) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7260,(R u65 Z30 65)⟩,⟨Z1079,Z4616,Z1079,Z1079⟩,⟨(R u103 Z2024 103),(R (R (R Z5470 u42 42) u91 91) u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2728 53),Z6278,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3859,(R Z7479 u80 80),(R Z250 u14 14)⟩,⟨(R Z1335 u94 94),(R Z5087 u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2225,Z5576,Z2225,Z2225⟩,⟨Z2901,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z551 4),(R Z4230 u87 87),(R (R Z7684 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u15 Z1569 15),(R (R Z5210 u87 87) u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2376,(R (R Z5777 u42 42) u106 106),Z2376,Z2376⟩,⟨(R u121 Z3039 121),Z6826,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4393,(R (R Z7845 u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R u68 Z1860 68),Z5336,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2576,Z5954,Z2576,Z2576⟩,⟨Z3355,Z7034,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3719,(R (R Z7292 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,Z4672,Z1137,Z1137⟩,⟨(R u103 Z2057 103),(R Z5486 u91 91),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2748 117),(R Z6342 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3883,Z7520,(R u4 Z345 4)⟩,⟨Z1367,(R Z5114 u86 86),Z1367,Z1367⟩,⟨Z2248,(R (R Z5671 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u57 Z2928 57),Z6658,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z599,(R (R Z4276 u42 42) u106 106),(R Z7738 u94 94),Z599⟩,⟨(R u1 Z1668 1),(R Z5232 u87 87),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u15 Z2408 15),Z5794,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3101 u128 128),(R (R Z6900 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z911 u86 86),Z4482,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5382,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2623,Z6022,Z2623,Z2623⟩,⟨Z3465,(R (R Z7127 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,Z7365,(R u68 Z160 68)⟩,⟨(R (R Z1231 u86 86) u87 87),Z4702,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2082,Z5523,Z2082,Z2082⟩,⟨(R u117 Z2780 117),Z6406,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4142 u86 86),Z7576,(R u1 Z405 1)⟩,⟨(R u96 Z1438 96),(R (R (R Z5155 u42 42) u86 86) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,Z5695,Z2287,Z2287⟩,⟨(R u121 Z2944 121),(R (R Z6705 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z4316 u91 91),Z7783,(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R Z1763 u106 106),(R (R (R Z5274 u42 42) u87 87) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2450 u79 79),Z5824,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3179 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z4559 u42 42) u106 106),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1950,Z5406,Z1950,Z1950⟩,⟨Z2673,(R Z6110 u80 80),Z2673,Z2673⟩,⟨Z3538,(R Z7178 u94 94),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7222,(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R (R Z4583 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,(R Z5447 u91 91),Z1976,Z1976⟩,⟨Z2713,Z6214,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z202 65),Z3826,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u65 Z202 65)⟩,⟨Z1305,(R (R Z5069 u86 86) u87 87),Z1305,Z1305⟩,⟨Z2212,Z5558,Z2212,Z2212⟩,⟨Z2859,Z6514,Z2859,Z2859⟩⟩,⟨⟨Z493,(R (R Z4196 u87 87) u91 91),Z7641,Z493⟩,⟨Z1509,(R Z5189 u86 86),Z1509,Z1509⟩,⟨Z2334,(R (R Z5765 u42 42) u106 106),Z2334,Z2334⟩,⟨(R u57 Z3003 57),(R Z6781 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4362 u91 91),(R (R Z7829 u64 64) u128 128),(R u15 Z721 15)⟩,⟨(R u4 Z1831 4),(R Z5313 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2502 u80 80),Z5860,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨(R Z3260 u128 128),Z7005,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R Z7271 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1088,Z4632,Z1088,Z1088⟩,⟨(R u103 Z2028 103),(R Z5474 u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2735 53),(R Z6294 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3866,(R (R (R Z7485 u64 64) u80 80) u128 128),(R u78 Z269 78)⟩,⟨(R Z1339 u94 94),(R (R Z5094 u86 86) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2232,Z5583,Z2232,Z2232⟩,⟨Z2908,Z6606,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),(R Z4240 u87 87),(R Z7693 u94 94),(R u4 Z560 4)⟩,⟨(R u15 Z1573 15),(R (R Z5215 u87 87) u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u78 Z2383 78),(R (R Z5781 u42 42) u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3073 u64 64),(R (R (R Z6847 u64 64) u94 94) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4402,(R (R Z7851 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1865,(R (R Z5353 u42 42) u106 106),Z1865,Z1865⟩,⟨Z2597,(R Z5970 u80 80),Z2597,Z2597⟩,⟨Z3375,Z7048,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R Z7302 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1154,Z4679,Z1154,Z1154⟩,⟨(R u103 Z2061 103),(R Z5493 u91 91),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2752 117),Z6350,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3914 u91 91),(R Z7527 u94 94),(R u4 Z352 4)⟩,⟨Z1404,(R Z5132 u86 86),Z1404,Z1404⟩,⟨Z2259,Z5680,Z2259,Z2259⟩,⟨(R u121 Z2932 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4286,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),(R Z5250 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2417 15),Z5799,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3105,Z6908,Z3105,Z3105⟩⟩,⟨⟨(R Z916 u86 86),Z4491,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1925,Z5389,Z1925,Z1925⟩,⟨Z2649,Z6038,Z2649,Z2649⟩,⟨Z3472,Z7145,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3775,(R (R Z7387 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),Z4714,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z5528,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2785 117),Z6434,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4151 u42 42) u86 86) u106 106),(R (R Z7587 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1450,(R Z5160 u86 86),Z1450,Z1450⟩,⟨(R Z2292 u106 106),Z5701,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2948 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R Z4330 u42 42) u91 91) u106 106),(R (R Z7793 u64 64) u128 128),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R Z1787 u39 39),(R Z5278 u87 87),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2458,Z5831,Z2458,Z2458⟩,⟨Z3183,(R Z6937 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4563 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1959,Z5410,Z1959,Z1959⟩,⟨Z2681,(R Z6130 u94 94),Z2681,Z2681⟩,⟨Z3546,Z7185,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7242,(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R Z4587 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2009 103),(R Z5451 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2717,(R (R Z6232 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R Z7458 u80 80),(R u65 Z212 65)⟩,⟨Z1313,(R (R Z5073 u86 86) u91 91),Z1313,Z1313⟩,⟨Z2216,Z5563,Z2216,Z2216⟩,⟨(R Z2881 u64 64),(R Z6538 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z517,(R (R (R Z4214 u42 42) u87 87) u106 106),(R (R (R Z7651 u64 64) u94 94) u128 128),Z517⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5193 u87 87) u91 91),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2345,(R (R Z5769 u42 42) u106 106),Z2345,Z2345⟩,⟨(R u57 Z3013 57),Z6800,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4368 u91 91),Z7834,(R u15 Z725 15)⟩,⟨(R u4 Z1837 4),(R Z5325 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5864,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3319,Z7018,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,Z7279,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1097,Z4640,Z1097,Z1097⟩,⟨Z2044,(R Z5478 u91 91),Z2044,Z2044⟩,⟨(R u117 Z2739 117),(R Z6306 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z295 15),Z3875,(R Z7491 u94 94),(R u15 Z295 15)⟩,⟨Z1346,(R (R Z5101 u86 86) u91 91),Z1346,Z1346⟩,⟨Z2236,(R (R Z5663 u42 42) u106 106),Z2236,Z2236⟩,⟨(R u57 Z2914 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4248 u87 87),(R (R Z7717 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R Z5221 u87 87) u91 91),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u78 Z2390 78),(R (R Z5785 u42 42) u106 106),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3087,(R (R Z6868 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z864,Z4410,Z864,Z864⟩,⟨(R u53 Z1888 53),(R (R Z5374 u42 42) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2601,Z5986,Z2601,Z2601⟩,⟨Z3382,(R Z7077 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3732,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u4 Z147 4)⟩,⟨Z1186,Z4684,Z1186,Z1186⟩,⟨(R u103 Z2066 103),(R Z5501 u91 91),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2756 53),Z6370,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3942,(R (R Z7538 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1418,(R Z5137 u86 86),Z1418,Z1418⟩,⟨Z2267,Z5685,Z2267,Z2267⟩,⟨(R u121 Z2936 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4294,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u78 Z635 78)⟩,⟨Z1724,(R Z5254 u87 87),Z1724,Z1724⟩,⟨Z2430,Z5809,Z2430,Z2430⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6915,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z928,Z4508,Z928,Z928⟩,⟨Z1933,Z5393,Z1933,Z1933⟩,⟨Z2661,Z6054,Z2661,Z2661⟩,⟨Z3493,(R (R Z7162 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3783,(R (R Z7396 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u57 Z1254 57),Z4722,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),(R (R Z5543 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),(R Z6454 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4170 u86 86),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u65 Z430 65)⟩,⟨Z1472,(R Z5166 u86 86),Z1472,Z1472⟩,⟨Z2300,(R (R Z5753 u42 42) u106 106),Z2300,Z2300⟩,⟨(R u57 Z2955 57),Z6719,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4338 u91 91),(R (R Z7802 u64 64) u128 128),(R u15 Z709 15)⟩,⟨(R u103 Z1797 103),(R Z5286 u87 87),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2465,Z5836,Z2465,Z2465⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6943 u80 80),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4568 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1964,Z5417,Z1964,Z1964⟩,⟨Z2694,Z6154,Z2694,Z2694⟩,⟨Z3566,(R (R Z7192 u80 80) u94 94),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R Z7200 u80 80),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R (R Z4575 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1969,(R Z5425 u91 91),Z1969,Z1969⟩,⟨Z2703,(R Z6174 u80 80),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z173 68),Z3792,(R Z7428 u80 80),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R (R Z5057 u86 86) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,(R (R Z5548 u42 42) u106 106),Z2191,Z2191⟩,⟨(R u53 Z2821 53),Z6486,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4184 u86 86),(R (R Z7604 u64 64) u128 128),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1495 u94 94),(R Z5176 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2318,(R (R Z5758 u42 42) u106 106),Z2318,Z2318⟩,⟨(R u121 Z2979 121),Z6745,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4348 u91 91),(R (R Z7814 u64 64) u128 128),(R u15 Z714 15)⟩,⟨(R u103 Z1808 103),(R Z5305 u87 87),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2477 u64 64),Z5843,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3234 u64 64),(R (R Z6970 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3603,(R Z7252 u94 94),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),Z4606,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2018 103),(R (R (R Z5466 u42 42) u91 91) u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2725 53),Z6258,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3840,(R Z7475 u80 80),Z225⟩,⟨Z1329,(R Z5081 u86 86),Z1329,Z1329⟩,⟨Z2222,Z5573,Z2222,Z2222⟩,⟨Z2895,(R Z6558 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4224 u87 87),(R (R Z7677 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1566,(R Z5206 u87 87),Z1566,Z1566⟩,⟨Z2351,(R (R Z5774 u42 42) u106 106),Z2351,Z2351⟩,⟨(R u121 Z3028 121),Z6810,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z811,Z4386,(R (R Z7841 u64 64) u128 128),Z811⟩,⟨(R u68 Z1854 68),Z5332,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5869,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R (R Z7030 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3696,(R (R Z7289 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,Z4658,Z1102,Z1102⟩,⟨(R Z2053 u39 39),(R Z5483 u91 91),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2744 117),(R Z6330 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,Z7510,(R u4 Z339 4)⟩,⟨Z1363,(R Z5108 u86 86),Z1363,Z1363⟩,⟨Z2241,(R (R Z5668 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u57 Z2922 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4266,(R (R Z7732 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5228 u87 87),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2404,Z5790,Z2404,Z2404⟩,⟨Z3098,(R (R Z6882 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z888,(R (R Z4474 u42 42) u106 106),Z888,Z888⟩,⟨(R u117 Z1907 117),(R (R Z5379 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2610,Z6010,Z2610,Z2610⟩,⟨Z3418,(R (R Z7106 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,(R (R Z7352 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z1208 u32 32),Z4694,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2072,(R Z5507 u91 91),Z2072,Z2072⟩,⟨(R u53 Z2761 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R Z4134 u86 86),(R (R Z7565 u64 64) u128 128),Z387⟩,⟨(R u96 Z1433 96),(R (R (R Z5152 u42 42) u86 86) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2276,Z5692,Z2276,Z2276⟩,⟨(R u121 Z2941 121),(R (R Z6698 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4310,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u78 Z685 78)⟩,⟨(R Z1760 u106 106),(R (R (R Z5271 u42 42) u87 87) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2439,Z5821,Z2439,Z2439⟩,⟨Z3158,Z6927,Z3158,Z3158⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4556 u42 42) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1945,Z5403,Z1945,Z1945⟩,⟨Z2667,(R (R Z6098 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3531,(R (R Z7172 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R (R Z7214 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R (R Z4580 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,(R (R (R Z5444 u42 42) u91 91) u106 106),Z1973,Z1973⟩,⟨Z2707,(R Z6194 u94 94),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z180 1),Z3806,(R (R Z7444 u80 80) u94 94),(R u1 Z180 1)⟩,⟨Z1299,(R (R (R (R Z5063 u42 42) u86 86) u87 87) u106 106),Z1299,Z1299⟩,⟨Z2204,Z5553,Z2204,Z2204⟩,⟨(R u117 Z2843 117),Z6502,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4193 u87 87) u91 91),(R (R Z7629 u64 64) u128 128),(R u78 Z472 78)⟩,⟨Z1499,(R Z5183 u86 86),Z1499,Z1499⟩,⟨Z2322,(R (R Z5762 u42 42) u106 106),Z2322,Z2322⟩,⟨(R u57 Z3000 57),Z6761,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4356 u91 91),Z7825,(R u15 Z718 15)⟩,⟨(R u4 Z1825 4),(R Z5310 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2482,Z5856,Z2482,Z2482⟩,⟨Z3257,(R Z6992 u94 94),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7261,(R u65 Z31 65)⟩,⟨Z1081,Z4620,Z1081,Z1081⟩,⟨(R u103 Z2025 103),(R (R (R Z5471 u42 42) u91 91) u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2729 53),Z6286,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3860,(R Z7480 u80 80),(R Z253 u14 14)⟩,⟨(R Z1336 u94 94),(R (R Z5088 u86 86) u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2226,Z5577,Z2226,Z2226⟩,⟨Z2904,Z6578,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R Z4234 u87 87),(R (R Z7686 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u15 Z1570 15),(R (R (R (R Z5212 u42 42) u87 87) u91 91) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2377,(R (R Z5778 u42 42) u106 106),Z2377,Z2377⟩,⟨Z3052,(R (R Z6828 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z840 65),Z4394,(R (R Z7847 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),Z5337,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2581,Z5958,Z2581,Z2581⟩,⟨Z3357,(R (R Z7035 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,(R Z7296 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,Z4674,Z1146,Z1146⟩,⟨(R u103 Z2058 103),(R Z5487 u91 91),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2749 117),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,(R (R Z7521 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1394,(R (R (R Z5128 u42 42) u86 86) u106 106),Z1394,Z1394⟩,⟨Z2249,Z5674,Z2249,Z2249⟩,⟨(R u57 Z2929 57),Z6662,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4278,(R Z7739 u94 94),(R u15 Z612 15)⟩,⟨(R u65 Z1689 65),(R Z5233 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2411 15),Z5795,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3102,Z6901,Z3102,Z3102⟩⟩,⟨⟨(R Z913 u86 86),Z4484,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1914 117),Z5383,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2634,(R (R Z6026 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3469,(R Z7134 u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,Z7367,(R u68 Z161 68)⟩,⟨Z1235,Z4704,Z1235,Z1235⟩,⟨Z2083,Z5524,Z2083,Z2083⟩,⟨(R u117 Z2781 117),(R Z6410 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4143 u86 86),(R (R Z7577 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u96 Z1439 96),(R (R (R Z5156 u42 42) u86 86) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2289 u106 106),Z5697,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2945 121),(R (R Z6706 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4322 u91 91),(R (R Z7786 u64 64) u128 128),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1764 u106 106),(R (R (R Z5275 u42 42) u87 87) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2454,Z5827,Z2454,Z2454⟩,⟨(R Z3180 u64 64),(R Z6933 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4560 u42 42) u106 106),Z970,Z970⟩,⟨Z1952,Z5407,Z1952,Z1952⟩,⟨Z2674,Z6114,Z2674,Z2674⟩,⟨Z3539,Z7179,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7224,(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R Z4584 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2004 103),(R Z5448 u91 91),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2714,Z6222,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z206 65),Z3827,(R Z7455 u80 80),(R u65 Z206 65)⟩,⟨Z1310,(R (R Z5070 u86 86) u87 87),Z1310,Z1310⟩,⟨Z2213,Z5559,Z2213,Z2213⟩,⟨Z2875,Z6526,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z499 15),(R Z4198 u87 87),(R (R Z7642 u64 64) u128 128),(R u15 Z499 15)⟩,⟨Z1518,(R Z5190 u86 86),Z1518,Z1518⟩,⟨Z2336,(R (R Z5766 u42 42) u106 106),Z2336,Z2336⟩,⟨(R u57 Z3010 57),(R Z6787 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4363 u91 91),(R (R Z7831 u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R u4 Z1833 4),(R (R (R Z5317 u42 42) u91 91) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5861,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨(R Z3261 u128 128),Z7006,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7274,Z35⟩,⟨Z1090,Z4634,Z1090,Z1090⟩,⟨(R u103 Z2029 103),(R Z5475 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2736 53),(R Z6298 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3868,(R Z7486 u80 80),(R Z277 u86 86)⟩,⟨(R Z1340 u94 94),(R (R Z5095 u86 86) u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2233,Z5584,Z2233,Z2233⟩,⟨(R Z2909 u128 128),Z6614,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4242 u87 87),(R Z7694 u94 94),(R u4 Z561 4)⟩,⟨(R u96 Z1583 96),(R (R Z5216 u87 87) u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2384 78),(R (R Z5782 u42 42) u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3074 u64 64),Z6853,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4404,(R (R Z7852 u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1871,Z5355,Z1871,Z1871⟩,⟨Z2598,Z5974,Z2598,Z2598⟩,⟨Z3376,(R (R Z7052 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R Z7303 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,Z4680,Z1155,Z1155⟩,⟨(R u103 Z2062 103),(R Z5496 u91 91),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2753,Z6354,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),(R Z3915 u91 91),(R Z7528 u94 94),(R u4 Z353 4)⟩,⟨Z1409,(R Z5133 u86 86),Z1409,Z1409⟩,⟨Z2261,Z5681,Z2261,Z2261⟩,⟨(R u121 Z2933 121),Z6674,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4290,(R Z7751 u94 94),(R u78 Z632 78)⟩,⟨Z1706,(R Z5251 u87 87),Z1706,Z1706⟩,⟨(R u15 Z2420 15),Z5800,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6912,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z917,Z4494,Z917,Z917⟩,⟨Z1926,Z5390,Z1926,Z1926⟩,⟨Z2658,(R Z6042 u80 80),Z2658,Z2658⟩,⟨Z3488,Z7149,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3776,(R (R Z7391 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u57 Z1250 57),Z4716,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2102 57),Z5530,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2787 117),Z6442,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4152 u42 42) u86 86) u106 106),(R Z7588 u94 94),(R u65 Z424 65)⟩,⟨Z1469,(R Z5161 u86 86),Z1469,Z1469⟩,⟨Z2293,Z5703,Z2293,Z2293⟩,⟨(R u57 Z2950 57),(R (R Z6712 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z4331 u42 42) u91 91) u106 106),(R (R Z7795 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R Z1788 u39 39),(R Z5281 u87 87),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2459,Z5833,Z2459,Z2459⟩,⟨(R Z3205 u128 128),(R Z6940 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4564 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1961,Z5411,Z1961,Z1961⟩,⟨Z2683,Z6134,Z2683,Z2683⟩,⟨Z3547,Z7186,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7243,(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R (R Z4588 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2010 103),(R Z5452 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2718,(R Z6234 u80 80),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z213 65),Z3833,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u65 Z213 65)⟩,⟨Z1316,(R Z5074 u86 86),Z1316,Z1316⟩,⟨Z2217,Z5564,Z2217,Z2217⟩,⟨Z2882,(R Z6542 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z523,(R (R (R Z4216 u42 42) u87 87) u106 106),(R (R Z7659 u64 64) u128 128),Z523⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5194 u87 87),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2346,(R (R Z5770 u42 42) u106 106),Z2346,Z2346⟩,⟨(R u57 Z3014 57),Z6803,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4374,Z7835,(R u15 Z728 15)⟩,⟨(R u4 Z1838 4),(R Z5326 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5865,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,(R (R Z7021 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,Z4642,Z1098,Z1098⟩,⟨Z2045,(R Z5479 u91 91),Z2045,Z2045⟩,⟨(R u117 Z2740 117),(R (R Z6310 u80 80) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3876,Z7492,(R Z304 u39 39)⟩,⟨Z1347,(R Z5103 u86 86),Z1347,Z1347⟩,⟨Z2237,(R (R Z5664 u42 42) u106 106),Z2237,Z2237⟩,⟨(R u57 Z2916 57),Z6630,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4250 u87 87),(R (R Z7722 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5223 u87 87),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u78 Z2394 78),(R (R Z5786 u42 42) u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3088,(R (R Z6873 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z871,Z4414,Z871,Z871⟩,⟨(R u53 Z1891 53),(R (R Z5375 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2602,(R Z5990 u94 94),Z2602,Z2602⟩,⟨Z3412,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,(R (R Z7319 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1189,Z4686,Z1189,Z1189⟩,⟨Z2067,(R Z5502 u91 91),Z2067,Z2067⟩,⟨(R u53 Z2757 53),Z6378,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4122 u86 86) u87 87),(R (R Z7551 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R Z1419 u32 32),(R (R (R Z5148 u42 42) u86 86) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2268 u42 42),Z5686,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2937 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z644,Z4296,(R Z7760 u94 94),Z644⟩,⟨(R Z1734 u42 42),(R Z5256 u87 87),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u103 Z2432 103),Z5812,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z935,Z4510,Z935,Z935⟩,⟨Z1935,Z5395,Z1935,Z1935⟩,⟨Z2662,(R Z6062 u94 94),Z2662,Z2662⟩,⟨Z3495,(R (R Z7166 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3784,(R (R Z7397 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),Z4723,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R (R Z5544 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2808 53),Z6470,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4172 u86 86),Z7597,(R u65 Z431 65)⟩,⟨Z1473,(R Z5167 u86 86),Z1473,Z1473⟩,⟨Z2304,(R (R Z5754 u42 42) u106 106),Z2304,Z2304⟩,⟨(R u121 Z2973 121),Z6722,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4340 u91 91),Z7803,(R u15 Z710 15)⟩,⟨Z1799,(R Z5290 u87 87),Z1799,Z1799⟩,⟨Z2467,Z5837,Z2467,Z2467⟩,⟨(R Z3209 u94 94),(R Z6944 u80 80),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4570 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,(R Z5419 u91 91),Z1965,Z1965⟩,⟨Z2697,Z6162,Z2697,Z2697⟩,⟨Z3568,(R Z7193 u80 80),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R (R Z4576 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1970,(R Z5428 u91 91),Z1970,Z1970⟩,⟨Z2704,Z6178,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z174 68),Z3801,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u68 Z174 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z5058 u86 86) u87 87) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2194,(R (R Z5549 u42 42) u106 106),Z2194,Z2194⟩,⟨(R u117 Z2833 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4186 u86 86),(R (R Z7611 u64 64) u128 128),(R Z464 u42 42)⟩,⟨(R Z1496 u94 94),(R Z5177 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2319,(R (R Z5759 u42 42) u106 106),Z2319,Z2319⟩,⟨(R u121 Z2981 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4350 u91 91),(R (R Z7816 u64 64) u128 128),(R u15 Z715 15)⟩,⟨Z1815,(R Z5306 u87 87),Z1815,Z1815⟩,⟨(R Z2478 u64 64),Z5846,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7254 u94 94),(R u65 Z28 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4608,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u103 Z2021 103),(R (R (R Z5467 u42 42) u91 91) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2726 53),Z6270,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,Z3854,(R Z7476 u80 80),Z228⟩,⟨Z1330,(R Z5082 u86 86),Z1330,Z1330⟩,⟨Z2223,Z5574,Z2223,Z2223⟩,⟨Z2897,(R Z6562 u94 94),Z2897,Z2897⟩⟩,⟨⟨Z546,(R Z4226 u87 87),(R (R Z7681 u64 64) u128 128),Z546⟩,⟨(R u15 Z1567 15),(R Z5207 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2356,(R (R Z5775 u42 42) u106 106),Z2356,Z2356⟩,⟨(R u121 Z3036 121),(R (R Z6817 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4390,(R (R Z7842 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),Z5333,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5871,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,Z7031,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7290,Z88⟩,⟨Z1134,Z4660,Z1134,Z1134⟩,⟨(R Z2055 u39 39),(R Z5484 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2745 117),(R Z6334 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R (R Z7511 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1364,(R Z5109 u86 86),Z1364,Z1364⟩,⟨Z2242,(R (R Z5669 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u57 Z2926 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4274 u42 42) u106 106),(R Z7735 u94 94),(R u68 Z592 68)⟩,⟨Z1659,(R Z5229 u87 87),Z1659,Z1659⟩,⟨(R u15 Z2405 15),Z5792,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3099 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z899,(R (R Z4475 u42 42) u106 106),Z899,Z899⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5380 u42 42) u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2611,Z6014,Z2611,Z2611⟩,⟨Z3420,(R (R Z7117 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3741,(R Z7353 u94 94),(R u4 Z158 4)⟩,⟨(R u96 Z1226 96),Z4696,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2073,(R Z5508 u91 91),Z2073,Z2073⟩,⟨(R u53 Z2762 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4135 u86 86),(R (R Z7566 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1435,(R (R (R Z5153 u42 42) u86 86) u106 106),Z1435,Z1435⟩,⟨Z2278,Z5693,Z2278,Z2278⟩,⟨(R u121 Z2942 121),(R (R Z6700 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4312,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u78 Z687 78)⟩,⟨Z1761,(R (R (R Z5272 u42 42) u87 87) u106 106),Z1761,Z1761⟩,⟨(R u103 Z2441 103),Z5822,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3177,Z6928,Z3177,Z3177⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4557 u42 42) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1946,Z5404,Z1946,Z1946⟩,⟨Z2668,(R (R Z6100 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3534,(R Z7173 u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R Z7217 u94 94),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R (R Z4581 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,(R Z5445 u91 91),Z1974,Z1974⟩,⟨Z2709,Z6206,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z181 1),Z3809,(R (R Z7449 u80 80) u94 94),(R u1 Z181 1)⟩,⟨Z1300,(R (R Z5064 u86 86) u87 87),Z1300,Z1300⟩,⟨Z2207,Z5555,Z2207,Z2207⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6506,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4194 u87 87) u91 91),(R (R Z7631 u64 64) u128 128),(R u78 Z478 78)⟩,⟨Z1505,(R Z5185 u86 86),Z1505,Z1505⟩,⟨Z2323,(R (R Z5763 u42 42) u106 106),Z2323,Z2323⟩,⟨(R u57 Z3001 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4358 u91 91),(R (R Z7826 u64 64) u128 128),(R u15 Z719 15)⟩,⟨(R u4 Z1827 4),(R Z5311 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2485,Z5858,Z2485,Z2485⟩,⟨(R Z3258 u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,Z7262,(R u65 Z32 65)⟩,⟨Z1084,Z4624,Z1084,Z1084⟩,⟨(R u103 Z2026 103),(R (R (R Z5472 u42 42) u91 91) u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2731 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3861,(R (R (R Z7482 u64 64) u80 80) u128 128),(R Z254 u14 14)⟩,⟨(R Z1337 u94 94),(R (R Z5090 u86 86) u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2228,Z5581,Z2228,Z2228⟩,⟨(R Z2906 u128 128),Z6582,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4236 u87 87),(R (R Z7687 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1571,(R (R Z5213 u87 87) u91 91),Z1571,Z1571⟩,⟨(R u78 Z2378 78),(R (R Z5779 u42 42) u106 106),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3068,(R (R Z6838 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z843 65),Z4398,(R (R Z7848 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),Z5338,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2582,Z5962,Z2582,Z2582⟩,⟨Z3359,(R (R Z7036 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3724,(R (R Z7297 u80 80) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,Z4676,Z1151,Z1151⟩,⟨(R u103 Z2059 103),(R Z5489 u91 91),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2750 117),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3885,(R Z7522 u94 94),(R u4 Z347 4)⟩,⟨Z1398,(R Z5130 u86 86),Z1398,Z1398⟩,⟨Z2250,Z5676,Z2250,Z2250⟩,⟨(R u121 Z2930 121),Z6666,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4282,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u15 Z614 15)⟩,⟨(R u65 Z1692 65),(R Z5234 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z5797,Z2413,Z2413⟩,⟨(R Z3103 u128 128),(R Z6902 u80 80),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z914,Z4486,Z914,Z914⟩,⟨(R u117 Z1917 117),Z5385,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2635,(R (R Z6028 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3470,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,(R (R Z7369 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u57 Z1239 57),Z4706,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z5525,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2782 117),Z6422,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4149 u42 42) u86 86) u106 106),Z7579,(R u65 Z418 65)⟩,⟨(R Z1444 u91 91),(R Z5157 u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2290 u106 106),Z5698,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2946,(R (R Z6707 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z4324 u91 91),Z7787,(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1765,(R (R (R Z5276 u42 42) u87 87) u106 106),Z1765,Z1765⟩,⟨Z2455,Z5829,Z2455,Z2455⟩,⟨(R Z3181 u64 64),(R Z6934 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4561 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,Z5408,Z1954,Z1954⟩,⟨Z2677,Z6122,Z2677,Z2677⟩,⟨Z3540,Z7183,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R (R Z7226 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4585 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u103 Z2005 103),(R Z5449 u91 91),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2715,Z6226,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z207 65),Z3828,(R Z7456 u80 80),(R u65 Z207 65)⟩,⟨Z1311,(R (R Z5071 u86 86) u87 87),Z1311,Z1311⟩,⟨Z2214,Z5560,Z2214,Z2214⟩,⟨Z2878,(R (R Z6530 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z503,(R Z4200 u87 87),(R Z7648 u94 94),Z503⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5191 u86 86),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2342,(R (R Z5767 u42 42) u106 106),Z2342,Z2342⟩,⟨(R u57 Z3011 57),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4364 u91 91),(R (R Z7832 u64 64) u128 128),(R u15 Z723 15)⟩,⟨(R u4 Z1834 4),(R Z5318 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5862,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3263,(R (R Z7008 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,Z7275,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,Z4636,Z1093,Z1093⟩,⟨Z2030,(R Z5476 u91 91),Z2030,Z2030⟩,⟨(R u117 Z2737 117),(R Z6301 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3873,(R (R (R Z7487 u64 64) u80 80) u128 128),Z281⟩,⟨Z1343,(R (R Z5099 u86 86) u91 91),Z1343,Z1343⟩,⟨Z2234,Z5585,Z2234,Z2234⟩,⟨(R Z2910 u128 128),Z6622,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4244 u87 87),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u4 Z563 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5219 u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2388,(R (R Z5783 u42 42) u106 106),Z2388,Z2388⟩,⟨(R Z3075 u64 64),(R (R Z6855 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4406,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),Z5359,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2599,Z5978,Z2599,Z2599⟩,⟨Z3378,(R (R Z7067 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R Z7304 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1182,Z4682,Z1182,Z1182⟩,⟨(R u103 Z2064 103),(R Z5498 u91 91),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2754 53),Z6358,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3926,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u68 Z361 68)⟩,⟨Z1410,(R Z5134 u86 86),Z1410,Z1410⟩,⟨(R Z2264 u42 42),Z5682,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2934 121),Z6678,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4291,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u78 Z633 78)⟩,⟨Z1712,(R Z5252 u87 87),Z1712,Z1712⟩,⟨Z2428,Z5801,Z2428,Z2428⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6913,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z922,Z4496,Z922,Z922⟩,⟨Z1929,Z5391,Z1929,Z1929⟩,⟨Z2659,Z6046,Z2659,Z2659⟩,⟨Z3489,Z7150,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3778,(R (R Z7394 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u57 Z1251 57),Z4720,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2121 121),Z5531,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2805 u86 86),(R (R Z6446 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4166 u86 86),(R Z7589 u94 94),(R u65 Z427 65)⟩,⟨Z1470,(R Z5162 u86 86),Z1470,Z1470⟩,⟨(R Z2294 u106 106),Z5704,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2951 57),(R Z6716 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z4332 u42 42) u91 91) u106 106),(R (R Z7796 u64 64) u128 128),(R u15 Z707 15)⟩,⟨Z1789,(R Z5282 u87 87),Z1789,Z1789⟩,⟨Z2461,Z5834,Z2461,Z2461⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6941 u80 80),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4566 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1962,Z5412,Z1962,Z1962⟩,⟨Z2684,Z6146,Z2684,Z2684⟩,⟨Z3550,(R (R Z7187 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,Z7244,(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),Z4592,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2011 103),(R Z5453 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2721 53),Z6242,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3835,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u65 Z214 65)⟩,⟨Z1317,(R Z5076 u86 86),Z1317,Z1317⟩,⟨Z2219,Z5568,Z2219,Z2219⟩,⟨(R Z2883 u64 64),(R Z6546 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4218 u87 87),(R (R Z7666 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1553,(R (R (R Z5198 u42 42) u87 87) u106 106),Z1553,Z1553⟩,⟨Z2347,(R (R Z5771 u42 42) u106 106),Z2347,Z2347⟩,⟨(R u57 Z3015 57),(R (R Z6805 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4376,(R (R Z7836 u64 64) u128 128),(R u15 Z765 15)⟩,⟨(R u68 Z1848 68),Z5328,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5866,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,Z7023,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,Z7284,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,Z4644,Z1099,Z1099⟩,⟨Z2046,(R Z5480 u91 91),Z2046,Z2046⟩,⟨(R u117 Z2741 117),(R Z6318 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3877,(R (R Z7500 u64 64) u128 128),(R (R Z328 u79 79) u87 87)⟩,⟨Z1349,(R (R (R Z5105 u42 42) u86 86) u106 106),Z1349,Z1349⟩,⟨Z2238,(R (R Z5665 u42 42) u106 106),Z2238,Z2238⟩,⟨(R u57 Z2917 57),Z6634,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4252 u87 87),(R (R Z7726 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R (R Z5225 u42 42) u87 87) u106 106),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R Z2395 u106 106),(R (R Z5787 u42 42) u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3092,(R (R Z6877 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z877,Z4418,Z877,Z877⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5376 u42 42) u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2607,Z5994,Z2607,Z2607⟩,⟨Z3413,(R (R Z7094 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R (R Z7331 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1192,Z4688,Z1192,Z1192⟩,⟨Z2068,(R Z5504 u91 91),Z2068,Z2068⟩,⟨(R u53 Z2758 53),Z6382,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4126 u86 86),(R (R Z7556 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5149 u42 42) u86 86) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2273,Z5687,Z2273,Z2273⟩,⟨(R u121 Z2938 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z645,Z4298,(R (R (R Z7762 u64 64) u94 94) u128 128),Z645⟩,⟨(R Z1736 u42 42),(R (R (R Z5268 u42 42) u87 87) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2433,Z5814,Z2433,Z2433⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6917 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z938,Z4512,Z938,Z938⟩,⟨Z1937,Z5396,Z1937,Z1937⟩,⟨Z2663,Z6078,Z2663,Z2663⟩,⟨Z3498,(R (R Z7169 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3786,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),Z4728,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R (R Z5545 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2810 53),Z6474,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,(R Z4174 u86 86),Z7600,Z436⟩,⟨Z1484,(R Z5168 u86 86),Z1484,Z1484⟩,⟨Z2308,(R (R Z5755 u42 42) u106 106),Z2308,Z2308⟩,⟨(R u121 Z2974 121),Z6725,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4342 u91 91),Z7806,(R u15 Z711 15)⟩,⟨(R u103 Z1802 103),(R Z5297 u87 87),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2469,Z5838,Z2469,Z2469⟩,⟨Z3211,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4572 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1966,Z1966⟩,⟨Z2698,(R (R Z6166 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3572,(R Z7197 u80 80),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,Z7202,(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R (R Z4578 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,(R Z5429 u91 91),Z1971,Z1971⟩,⟨Z2705,Z6182,Z2705,Z2705⟩⟩,⟨⟨Z175,Z3803,(R Z7438 u80 80),Z175⟩,⟨Z1288,(R (R Z5059 u86 86) u87 87),Z1288,Z1288⟩,⟨Z2196,(R (R Z5550 u42 42) u106 106),Z2196,Z2196⟩,⟨(R u117 Z2834 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4188 u86 86),(R (R Z7617 u64 64) u128 128),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1497 u94 94),(R Z5181 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2320,(R (R Z5760 u42 42) u106 106),Z2320,Z2320⟩,⟨(R Z2998 u106 106),Z6751,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4352 u91 91),(R (R Z7817 u64 64) u128 128),(R u15 Z716 15)⟩,⟨Z1818,(R Z5308 u87 87),Z1818,Z1818⟩,⟨(R Z2479 u64 64),Z5852,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3237,Z6983,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u65 Z29 65)⟩,⟨Z1077,Z4614,Z1077,Z1077⟩,⟨(R u103 Z2023 103),(R (R (R Z5469 u42 42) u91 91) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2727 53),Z6274,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3858,(R (R (R Z7478 u64 64) u80 80) u128 128),(R Z249 u14 14)⟩,⟨Z1334,(R Z5086 u86 86),Z1334,Z1334⟩,⟨Z2224,Z5575,Z2224,Z2224⟩,⟨Z2898,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z548 4),(R Z4228 u87 87),Z7682,(R u4 Z548 4)⟩,⟨Z1568,(R (R Z5208 u87 87) u91 91),Z1568,Z1568⟩,⟨Z2362,(R (R Z5776 u42 42) u106 106),Z2362,Z2362⟩,⟨(R u121 Z3037 121),Z6823,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4392,Z7843,(R u1 Z817 1)⟩,⟨(R u68 Z1859 68),Z5334,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2560,Z5872,Z2560,Z2560⟩,⟨Z3353,(R (R Z7033 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3718,(R (R Z7291 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,Z4668,Z1135,Z1135⟩,⟨Z2056,(R Z5485 u91 91),Z2056,Z2056⟩,⟨(R u117 Z2747 117),(R Z6338 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3882,(R Z7512 u94 94),(R u4 Z341 4)⟩,⟨Z1365,(R Z5113 u86 86),Z1365,Z1365⟩,⟨Z2247,(R (R Z5670 u42 42) u106 106),Z2247,Z2247⟩,⟨(R u57 Z2927 57),Z6654,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4275 u42 42) u106 106),(R Z7736 u94 94),(R Z595 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5231 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z5793,Z2407,Z2407⟩,⟨(R Z3100 u128 128),Z6888,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z905,(R (R Z4476 u42 42) u106 106),Z905,Z905⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5381 u42 42) u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2613,Z6018,Z2613,Z2613⟩,⟨Z3424,Z7125,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3756,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u68 Z159 68)⟩,⟨(R u96 Z1228 96),Z4700,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2076,(R (R Z5522 u42 42) u106 106),Z2076,Z2076⟩,⟨(R u53 Z2763 53),Z6402,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4141 u86 86),Z7567,(R u1 Z392 1)⟩,⟨Z1436,(R (R (R Z5154 u42 42) u86 86) u106 106),Z1436,Z1436⟩,⟨Z2285,Z5694,Z2285,Z2285⟩,⟨(R u121 Z2943 121),Z6702,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4314 u91 91),Z7782,(R u78 Z696 78)⟩,⟨(R Z1762 u106 106),(R (R (R Z5273 u42 42) u87 87) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u103 Z2444 103),Z5823,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3178,Z6929,Z3178,Z3178⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z4558 u42 42) u106 106),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1948,Z5405,Z1948,Z1948⟩,⟨Z2671,Z6102,Z2671,Z2671⟩,⟨Z3536,Z7177,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,Z7220,(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R Z4582 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,(R Z5446 u91 91),Z1975,Z1975⟩,⟨Z2710,Z6210,Z2710,Z2710⟩⟩,⟨⟨(R u1 Z182 1),Z3823,(R (R Z7450 u80 80) u94 94),(R u1 Z182 1)⟩,⟨Z1302,(R (R Z5065 u86 86) u87 87),Z1302,Z1302⟩,⟨Z2210,Z5557,Z2210,Z2210⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6510,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4195 u87 87) u91 91),(R (R Z7632 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1507,(R Z5186 u86 86),Z1507,Z1507⟩,⟨Z2325,(R (R Z5764 u42 42) u106 106),Z2325,Z2325⟩,⟨(R u57 Z3002 57),(R (R Z6778 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4360 u91 91),Z7827,(R u15 Z720 15)⟩,⟨(R u4 Z1828 4),(R Z5312 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2491,Z5859,Z2491,Z2491⟩,⟨(R Z3259 u128 128),Z7004,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R (R Z7264 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1087,Z4630,Z1087,Z1087⟩,⟨(R u103 Z2027 103),(R Z5473 u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2732 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3862,(R Z7483 u80 80),(R u78 Z263 78)⟩,⟨Z1338,(R (R (R (R Z5092 u42 42) u86 86) u91 91) u106 106),Z1338,Z1338⟩,⟨Z2230,Z5582,Z2230,Z2230⟩,⟨(R Z2907 u128 128),(R (R Z6600 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4238 u87 87),(R Z7692 u94 94),(R u4 Z557 4)⟩,⟨(R u15 Z1572 15),(R (R Z5214 u87 87) u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2382,(R (R Z5780 u42 42) u106 106),Z2382,Z2382⟩,⟨Z3072,(R Z6845 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z845 65),Z4400,(R (R Z7850 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z5339,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2585,Z5966,Z2585,Z2585⟩,⟨Z3373,Z7040,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,(R Z7298 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,Z4678,Z1153,Z1153⟩,⟨(R u103 Z2060 103),(R Z5492 u91 91),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2751 117),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3886,(R Z7523 u94 94),(R u4 Z351 4)⟩,⟨Z1403,(R Z5131 u86 86),Z1403,Z1403⟩,⟨Z2252,Z5678,Z2252,Z2252⟩,⟨(R u121 Z2931 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4284,(R Z7746 u94 94),(R u15 Z615 15)⟩,⟨(R u65 Z1694 65),(R (R (R Z5248 u42 42) u87 87) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2414 15),Z5798,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3104 u128 128),Z6906,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z915 u86 86),Z4488,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1924,Z5388,Z1924,Z1924⟩,⟨Z2639,Z6034,Z2639,Z2639⟩,⟨Z3471,(R (R Z7144 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R (R Z7376 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),Z4708,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),Z5526,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2784 117),Z6426,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4150 u42 42) u86 86) u106 106),Z7586,(R u65 Z421 65)⟩,⟨Z1447,(R Z5158 u86 86),Z1447,Z1447⟩,⟨(R Z2291 u106 106),Z5699,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2947 57),(R (R Z6708 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R Z4329 u42 42) u91 91) u106 106),(R (R Z7790 u64 64) u128 128),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1773,(R Z5277 u87 87),Z1773,Z1773⟩,⟨Z2456,Z5830,Z2456,Z2456⟩,⟨(R Z3182 u64 64),(R Z6935 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4562 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1957,Z5409,Z1957,Z1957⟩,⟨Z2680,Z6126,Z2680,Z2680⟩,⟨Z3543,Z7184,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R (R Z7237 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R (R Z4586 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2008 103),(R Z5450 u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2716,(R (R Z6230 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z208 65),Z3829,(R Z7457 u80 80),(R u65 Z208 65)⟩,⟨Z1312,(R (R Z5072 u86 86) u87 87),Z1312,Z1312⟩,⟨Z2215,Z5562,Z2215,Z2215⟩,⟨(R Z2880 u64 64),(R (R Z6532 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4208 u87 87),(R Z7649 u94 94),(R u15 Z512 15)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5192 u86 86),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2344,(R (R Z5768 u42 42) u106 106),Z2344,Z2344⟩,⟨(R u57 Z3012 57),Z6793,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4366 u91 91),Z7833,(R u15 Z724 15)⟩,⟨(R u4 Z1836 4),(R Z5319 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5863,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3317,(R (R Z7015 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R (R Z7277 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1094,Z4638,Z1094,Z1094⟩,⟨Z2042,(R Z5477 u91 91),Z2042,Z2042⟩,⟨(R u117 Z2738 117),(R Z6302 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3874,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u15 Z289 15)⟩,⟨Z1344,(R (R Z5100 u86 86) u91 91),Z1344,Z1344⟩,⟨Z2235,Z5586,Z2235,Z2235⟩,⟨(R Z2911 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4246 u87 87),(R (R Z7704 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u96 Z1637 96),(R (R Z5220 u87 87) u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2389 78),(R (R Z5784 u42 42) u106 106),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3086,(R (R Z6862 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z859,Z4408,Z859,Z859⟩,⟨(R u53 Z1881 53),(R (R Z5373 u42 42) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2600,Z5982,Z2600,Z2600⟩,⟨Z3380,(R Z7069 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3730,(R Z7305 u80 80),(R u4 Z145 4)⟩,⟨Z1185,Z4683,Z1185,Z1185⟩,⟨(R u103 Z2065 103),(R Z5500 u91 91),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2755 53),(R Z6362 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3934 u42 42) u106 106),Z7536,(R u68 Z366 68)⟩,⟨(R Z1415 u32 32),(R Z5136 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2266 u42 42),Z5683,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2935 121),Z6682,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4292,(R Z7756 u94 94),(R u78 Z634 78)⟩,⟨Z1718,(R Z5253 u87 87),Z1718,Z1718⟩,⟨(R u103 Z2429 103),Z5808,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6914,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z926,Z4506,Z926,Z926⟩,⟨Z1931,Z5392,Z1931,Z1931⟩,⟨Z2660,Z6050,Z2660,Z2660⟩,⟨Z3491,(R (R Z7157 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3780,Z7395,(R u68 Z167 68)⟩,⟨(R u57 Z1253 57),Z4721,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),(R (R Z5542 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,(R (R Z6448 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R Z4168 u86 86),(R Z7592 u94 94),(R u65 Z428 65)⟩,⟨Z1471,(R Z5163 u86 86),Z1471,Z1471⟩,⟨Z2295,Z5707,Z2295,Z2295⟩,⟨(R u57 Z2953 57),Z6718,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4334 u91 91),Z7799,(R u15 Z708 15)⟩,⟨(R u103 Z1796 103),(R Z5283 u87 87),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2463,Z5835,Z2463,Z2463⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6942 u80 80),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4567 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1963,Z5414,Z1963,Z1963⟩,⟨Z2693,Z6150,Z2693,Z2693⟩,⟨Z3563,(R Z7191 u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3601,(R (R Z7247 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z4596,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2012 103),(R (R (R Z5464 u42 42) u91 91) u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2722 53),Z6246,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3837,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u65 Z218 65)⟩,⟨Z1322,(R (R (R Z5078 u42 42) u86 86) u106 106),Z1322,Z1322⟩,⟨Z2220,Z5570,Z2220,Z2220⟩,⟨(R Z2885 u64 64),(R Z6550 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4220 u87 87),Z7669,(R Z543 u91 91)⟩,⟨Z1564,(R Z5199 u87 87),Z1564,Z1564⟩,⟨Z2348,(R (R Z5772 u42 42) u106 106),Z2348,Z2348⟩,⟨(R u121 Z3026 121),(R Z6808 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4382 u42 42) u106 106),Z7837,(R u15 Z767 15)⟩,⟨(R u68 Z1851 68),(R (R Z5330 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5867,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3339,(R (R Z7026 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,(R (R Z7286 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,Z4648,Z1100,Z1100⟩,⟨Z2047,(R Z5481 u91 91),Z2047,Z2047⟩,⟨(R u117 Z2742 117),(R Z6322 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,Z3878,Z7501,Z334⟩,⟨Z1355,(R Z5106 u86 86),Z1355,Z1355⟩,⟨Z2239,(R (R Z5666 u42 42) u106 106),Z2239,Z2239⟩,⟨(R u57 Z2918 57),Z6642,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4254 u91 91),(R (R Z7729 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5226 u87 87),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2401,(R (R Z5788 u42 42) u106 106),Z2401,Z2401⟩,⟨Z3093,Z6878,Z3093,Z3093⟩⟩,⟨⟨Z882,Z4420,Z882,Z882⟩,⟨(R u117 Z1903 117),(R (R Z5377 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2608,Z6002,Z2608,Z2608⟩,⟨Z3415,Z7098,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3737,(R (R Z7342 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R Z1203 u32 32),Z4690,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2070,(R Z5505 u91 91),Z2070,Z2070⟩,⟨(R u53 Z2759 53),Z6386,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4130 u86 86) u91 91),Z7558,(R u68 Z379 68)⟩,⟨(R u96 Z1431 96),(R (R (R Z5150 u42 42) u86 86) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2274,Z5688,Z2274,Z2274⟩,⟨(R u121 Z2939 121),Z6690,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4302,(R Z7763 u94 94),(R Z651 u79 79)⟩,⟨Z1744,(R (R (R Z5269 u42 42) u87 87) u106 106),Z1744,Z1744⟩,⟨(R u103 Z2435 103),Z5816,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6921,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z941,(R (R Z4554 u42 42) u106 106),Z941,Z941⟩,⟨Z1939,Z5397,Z1939,Z1939⟩,⟨Z2665,Z6082,Z2665,Z2665⟩,⟨Z3527,Z7170,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3787,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),Z4730,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),(R (R Z5546 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2817 53),Z6478,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,(R Z4178 u86 86),Z7601,Z440⟩,⟨Z1485,(R Z5170 u86 86),Z1485,Z1485⟩,⟨Z2313,(R (R Z5756 u42 42) u106 106),Z2313,Z2313⟩,⟨(R u121 Z2976 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4344 u91 91),(R (R Z7807 u64 64) u128 128),(R u15 Z712 15)⟩,⟨(R u103 Z1803 103),(R Z5302 u87 87),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2472,Z5839,Z2472,Z2472⟩,⟨(R Z3232 u64 64),Z6946,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4573 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1967,(R Z5423 u91 91),Z1967,Z1967⟩,⟨Z2699,(R (R Z6168 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3574,(R Z7198 u80 80),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38828 ok38828)
