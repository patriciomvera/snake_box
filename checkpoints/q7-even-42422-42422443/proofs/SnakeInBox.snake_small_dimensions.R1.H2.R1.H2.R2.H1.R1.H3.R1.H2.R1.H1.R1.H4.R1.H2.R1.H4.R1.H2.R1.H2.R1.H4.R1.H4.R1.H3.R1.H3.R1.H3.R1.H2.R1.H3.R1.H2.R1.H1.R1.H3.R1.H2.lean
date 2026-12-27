import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s25138 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 1008919572671741980) (lf 3288670247) (lf 3288670247)) (node (lf 11806195463340117327904) (lf 1135024762163953750) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1062977070778040516) (lf 7010510426915794632724) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11476770955) (lf 3277185) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 927836088755142700) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 1044959918052671508) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7010591498306157215776) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004497941) (lf 963882479369502796) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 1135006070466101300) (lf 101716973740197) (lf 101716973740197)) (node (lf 941365585509941392) (lf 1022431477776384068) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1024123) (lf 7969876249829001691198) (lf 1024123) (lf 1024123))) (node (node (lf 51129237020685) (lf 918828887084204060) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 112156226519116) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 8560226075896518934540) (lf 68725718605853) (lf 68725718605853)) (lf 3440927))) (node (node (node (lf 1335435) (lf 3375461) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 1135024762163740700) (lf 12416589993) (lf 12416589993)) (node (lf 8412634141899923931268) (lf 9371981940512506298464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044962122311188646) (lf 7969849205141493235732) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7527046280383705464964) (lf 123154228576284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 9371981911925203976236) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 1130507970812559392) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 8117450185926272122912) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782145171) (lf 1135020364721520718) (lf 118209782145171) (lf 118209782145171)) (node (lf 65425170178103) (lf 9298086854736732602422) (lf 65425170178103) (lf 65425170178103)) (node (lf 51133264076869) (lf 8117206980551277395980) (lf 51133264076869) (lf 51133264076869)) (lf 2089087)) (node (node (lf 270353) (lf 95663149137948) (lf 270353) (lf 270353)) (node (lf 1135011022429913260) (lf 1008918474234003532) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16913244364) (lf 7305586271203111387150) (lf 16913244364) (lf 16913244364)) (lf 3440941))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 126451354222620) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093574) (lf 1022405085738827788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 7305631311597431685142) (lf 892971) (lf 892971))) (node (node (lf 1140973581) (lf 1135001673023848492) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 9371783754641110941742) (lf 97318524526737) (lf 97318524526737)) (node (lf 1695823) (lf 1022413883576811558) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 6936804530807277813808) (lf 1007733) (lf 1007733))) (node (node (lf 10805780631) (lf 138547525812314) (lf 10805780631) (lf 10805780631)) (node (lf 105015642742935) (lf 8412643141396086767674) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 6493974566855176880140) (lf 119311441748119) (lf 119311441748119)) (lf 3416479)) (node (node (lf 12013854883) (lf 98963563118620) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 1135020364117262414) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288977) (lf 6789194530728616263694) (lf 6510288977) (lf 6510288977)) (lf 3522871))) (node (node (node (lf 1646727) (lf 3449251) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 9371756731943835041836) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 792711606386950158) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 8117423158830949711894) (lf 1859787) (lf 1859787))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 9372080992216517935150) (lf 12282388643) (lf 12282388643)) (node (lf 16040714383) (lf 1044959919931719728) (lf 16040714383) (lf 16040714383)) (node (lf 8389566517) (lf 8117450194722365145136) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214830093) (lf 1135032459349426276) (lf 2214830093) (lf 2214830093)) (node (lf 4228358203) (lf 1026922976333479994) (lf 4228358203) (lf 4228358203)) (node (lf 14564384969) (lf 7969786150348663422988) (lf 14564384969) (lf 14564384969)) (lf 3244303)) (node (node (lf 8412526040113757855876) (lf 1026922976333217820) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228325425) (lf 123152819290196) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 8560280120191559106574) (lf 827491) (lf 827491)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 117653516222492) (lf 3825541157) (lf 3825541157)) (node (lf 14161584323) (lf 1135030259721961562) (lf 14161584323) (lf 14161584323)) (node (lf 1062975421309026468) (lf 7674638249566820237332) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 909820592747806859) (lf 98964972404764) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 91277957943850287122169894) (lf 94565516869676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 1022420479572934678) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 7231970441589584003104) (lf 16980484301) (lf 16980484301))) (node (node (lf 83418980732527781374738436) (lf 1035940073407561804) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 1035926877858742324) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 1022431477910601798) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 8560280146579838173246) (lf 2072827) (lf 2072827))) (node (node (lf 270351) (lf 94564040146972) (lf 270351) (lf 270351)) (node (lf 4094009373) (lf 1144026463994544204) (lf 4094009373) (lf 4094009373)) (node (lf 68725987057741) (lf 5903624714399380570126) (lf 68725987057741) (lf 68725987057741)) (lf 3359011))) (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 126450683035676) (lf 3959791659) (lf 3959791659)) (node (lf 1630279) (lf 1035953266137808996) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 8117459186528457113620) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5301739535) (lf 8926396444) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959783715651726) (lf 6862999539014284247086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301325) (lf 1022435873407041568) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 8117540257918819696672) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386017198214) (lf 126452763508820) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 65425170161703) (lf 100063075057718) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327403610133) (lf 6936642381429482881036) (lf 64327403610133) (lf 64327403610133)) (lf 1040509)) (node (node (lf 123156108083344) (lf 1026916379263352860) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 1035940071998275660) (lf 138551150149804) (lf 138551150149804)) (node (lf 17114603727) (lf 6493974567954688507918) (lf 17114603727) (lf 17114603727)) (lf 3359023))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 139646433361948) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 1022418279878557708) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 8560009908611962896406) (lf 811083) (lf 811083))) (node (node (lf 2214731789) (lf 95666437832750) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 9298086850338686091310) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858300559) (lf 1022431475763118118) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 7010609521500759752752) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 1035951068523839584) (lf 12416393365) (lf 12416393365)) (node (lf 855785096552431766) (lf 102260621869114) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14430134471) (lf 7969714092754625363980) (lf 14430134471) (lf 14430134471)) (lf 3383707)) (node (node (lf 55528894308389) (lf 100061195714588) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228309039) (lf 1144027563506401358) (lf 4228309039) (lf 4228309039)) (node (lf 15101305049) (lf 7305703364793423233038) (lf 15101305049) (lf 15101305049)) (lf 3440955))) (node (node (node (lf 1646725) (lf 3391869) (lf 1646725) (lf 1646725)) (node (lf 130304812916909) (lf 7527109346167288709164) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564335817) (lf 1022431474152505358) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 8560226081394077073430) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 8264979113515059462196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434573) (lf 1130507972691607612) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800679) (lf 8117540266714912718896) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093878293) (lf 126452897808486) (lf 4093878293) (lf 4093878293)) (node (lf 9224227824150620029098) (lf 1144016568389943354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008925627905540248) (lf 7231970430594467725324) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277077)) (node (node (lf 88858040197222780681601030) (lf 1144016568389681180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516145) (lf 1144039658134208596) (lf 516145) (lf 516145)) (node (lf 1892579) (lf 7969669061156398088212) (lf 1892579) (lf 1892579)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 126450682986524) (lf 7046897705) (lf 7046897705)) (node (lf 8338874188302428700867) (lf 1144039658134208602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 6936804515414115024916) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80999653353768227677749252) (lf 102263641554972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 1026915279752085548) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 1022435872735952918) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 7231979448788838760480) (lf 1957999) (lf 1957999))) (node (node (lf 83572884127876) (lf 1144026463994478597) (lf 83572884127876) (lf 83572884127876)) (node (lf 846777897163571348) (lf 9372080995515052818484) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 5704933395) (lf 1044959922079203408) (lf 5704933395) (lf 5704933395)) (node (lf 8389566557) (lf 8117504248913009967172) (lf 8389566557) (lf 8389566557))) (node (node (lf 4228128783) (lf 94565516541980) (lf 4228128783) (lf 4228128783)) (node (lf 68723570810925) (lf 963882477960216652) (lf 68723570810925) (lf 68723570810925)) (node (lf 51132995575837) (lf 7674512145478718750734) (lf 51132995575837) (lf 51132995575837)) (lf 3260709))) (node (node (node (lf 303109) (lf 3506535) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 1026943867054456860) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 9372081021903331885156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 8117540251321749930004) (lf 15638257893) (lf 15638257893))) (node (node (lf 113811198713999) (lf 139646903238684) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719405) (lf 7527109347266800336942) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 1022408385884373028) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211049) (lf 7231970443788607258660) (lf 7584211049) (lf 7584211049))) (node (node (lf 2214797335) (lf 117656804786262) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 9372080996614564446262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 8117234002149041668108) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8389533793)) (node (node (lf 123156108083344) (lf 1144009971319816220) (lf 123156108083344) (lf 123156108083344)) (node (lf 516155) (lf 9372081008709192351820) (lf 516155) (lf 516155)) (node (lf 17047486670) (lf 7231844330904412749838) (lf 17047486670) (lf 17047486670)) (lf 3375413))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 90671650296583557193433100) (lf 7527055302971760164908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286981) (lf 1022425976460066828) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 7674638250666331865110) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 95666438012974) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1008901980485795886) (lf 3691421747) (lf 3691421747)) (node (lf 14027448463) (lf 846773495223779376) (lf 14027448463) (lf 14027448463)) (node (lf 2056419) (lf 7969840213335401267248) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 1135030260460388448) (lf 14564139161) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 1135009369000935482) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777753) (lf 7674584201973245181964) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 88255274414891845003001860) (lf 1135007169977434140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866551) (lf 1135024762163740756) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101272225) (lf 7674692289463813898254) (lf 15101272225) (lf 15101272225)) (lf 3408193))) (node (node (node (lf 1384601) (lf 3539325) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 837764096207568940) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 1022413882368851988) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 6789194540624220913696) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 102263507599418) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 918833287546896436) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553310987325458780586000) (lf 1022435875286089788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 8117423177522647384120) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241624093) (lf 139646903238768) (lf 6241624093) (lf 6241624093)) (node (lf 1126004372998078634) (lf 1026922977138868282) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555817037) (lf 7305793435686459179020) (lf 53332555817037) (lf 53332555817037)) (lf 3211543)) (node (node (lf 127005338427555) (lf 112156226453532) (lf 127005338427555) (lf 127005338427555)) (node (lf 499769) (lf 139646433362004) (lf 499769) (lf 499769)) (node (lf 57731139018789) (lf 6936696429023057936404) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 117653784674332) (lf 15637749927) (lf 15637749927)) (node (lf 97926090784102505085681668) (lf 1144052852273938522) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 7969840197942238478356) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552835723) (lf 9060384796) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458762415) (lf 1008900882047959084) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 1022418281220735008) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 8117423164328507850784) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 113258623877198) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 9297996782744185028662) (lf 1499191) (lf 1499191)) (node (lf 117661905731730) (lf 5903597691702104670220) (lf 117661905731730) (lf 117661905731730)) (node (lf 139105000063196) (lf 8117540284307098763344) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 4228046863) (lf 819750793317302300) (lf 4228046863) (lf 4228046863)) (node (lf 139100906021045) (lf 112157702963276) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553499295948) (lf 6789077437138304417806) (lf 138553499295948) (lf 138553499295948)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3342697) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 1144037459110920220) (lf 11745452171) (lf 11745452171)) (node (lf 127008023109831) (lf 1144052852273938544) (lf 127008023109831) (lf 127008023109831)) (node (lf 1049465172316979368) (lf 6789122477532624715798) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842263877932630150) (lf 837764097616855084) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703085) (lf 8264979110216524578862) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 1022425978070679588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584161841) (lf 8117450188125295378468) (lf 7584161841) (lf 7584161841))) (node (node (lf 3825410069) (lf 7516930053) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 9298077849736501100602) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788998) (lf 6936651388628737638412) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1729451534465237088)) (node (node (lf 11208532131) (lf 98961684070428) (lf 11208532131) (lf 11208532131)) (node (lf 8523341879) (lf 963883577471844430) (lf 8523341879) (lf 8523341879)) (node (lf 53332555800657) (lf 8560009904213916385294) (lf 53332555800657) (lf 53332555800657)) (lf 3359031))) (node (node (node (lf 79791760605869320014184452) (lf 3473779) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 9371729710346070769708) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047159881) (lf 1130524462145044492) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 7674692293861860409366) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 1008905281503756340) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 9371954891426951331886) (lf 12550840499) (lf 12550840499)) (node (lf 13893197967) (lf 1022425978875985968) (lf 13893197967) (lf 13893197967)) (node (lf 1728691) (lf 8117423173124600873008) (lf 1728691) (lf 1728691))) (node (node (lf 745531) (lf 1144037459715145824) (lf 745531) (lf 745531)) (node (lf 12416622761) (lf 963872582355566650) (lf 12416622761) (lf 12416622761)) (node (lf 12691760790363645214744) (lf 6936768482219049484300) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3244301)) (node (node (lf 6641602578041397330052) (lf 102260219002908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196298414) (lf 138546787336276) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709890896033) (lf 8117423154432903200782) (lf 123709890896033) (lf 123709890896033)) (lf 3547567))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 918828888023990316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1022431474555158548) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 7674638256163890004000) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 1135009369605242938) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1144013269855010868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858316945) (lf 1022424880303865918) (lf 114912858316945) (lf 114912858316945)) (node (lf 1900728) (lf 8117459208518689669180) (lf 1900728) (lf 1900728))) (node (node (lf 33537319477261) (lf 1144052852877934716) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094124061) (lf 7896134317226884448332) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605909) (lf 7969885229540465754124) (lf 68725718605909) (lf 68725718605909)) (lf 3375389)) (node (node (lf 8486322021408760414342) (lf 1135019264605519900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 3825606689) (lf 1135024762163773526) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076771388835266596) (lf 7969714097152671875092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211601))))) (node (node (node (node (node (lf 548871) (lf 3490133) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 113257214492700) (lf 3825541159) (lf 3825541159)) (node (lf 4765294659) (lf 1144031961552912470) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 6936768486617095995412) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 13624254603) (lf 94567060045852) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 9298086849239174463532) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 1022405086409916438) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 7674674284960909033504) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801155093) (lf 112159112249420) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995749) (lf 1144013269855060020) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322190992) (lf 1022435875822960708) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040507) (lf 8117450202418946539582) (lf 1040507) (lf 1040507))) (node (node (lf 51131384569877) (lf 927836086473162780) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074925) (lf 1008918473160163404) (lf 4094074925) (lf 4094074925)) (node (lf 53332555767885) (lf 8117540246923703418892) (lf 53332555767885) (lf 53332555767885)) (lf 3473695))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 1144031961552699420) (lf 15637815465) (lf 15637815465)) (node (lf 1026930679425286276) (lf 1135030259722092640) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 8117423157731438084116) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828891447050372) (lf 123154362794012) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 1135001672419770412) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 1022424878290599968) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449731119) (lf 7969930276531855818784) (lf 7449731119) (lf 7449731119))) (node (node (lf 819738705199775878) (lf 117656670355540) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772698647) (lf 100061598613558) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076821) (lf 5903624713299868942348) (lf 51133264076821) (lf 51133264076821)) (lf 14093884496544902529086)) (node (node (lf 794657) (lf 963865983540641820) (lf 794657) (lf 794657)) (node (lf 138551150198964) (lf 9298167931624653324364) (lf 138551150198964) (lf 138551150198964)) (node (lf 138553499295948) (lf 7674521152677973508110) (lf 138553499295948) (lf 138553499295948)) (lf 3457325))) (node (node (node (lf 581639) (lf 3506539) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 1135033558256893980) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486466157489704943750) (lf 1022407284762116108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 7674566193072293806102) (lf 909411) (lf 909411))) (node (node (lf 2214731791) (lf 1144008872278605868) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 7896125293534955274286) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523106831) (lf 1022420480646676518) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 7010591507102250238000) (lf 958563) (lf 958563))) (node (node (lf 12416393367) (lf 139646903238746) (lf 12416393367) (lf 12416393367)) (node (lf 855785096552530086) (lf 927843785336537146) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564384967) (lf 6936696424625011425292) (lf 14564384967) (lf 14564384967)) (lf 3449251)) (node (node (lf 1351717) (lf 1135006070465789980) (lf 1351717) (lf 1351717)) (node (lf 4228341815) (lf 1026933972255146062) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 6936768483318561112078) (lf 53332287299617) (lf 53332287299617)) (lf 3309881))) (node (node (node (lf 1187973) (lf 3187075) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 8264961094718503436332) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 1022413881966198798) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 8560145016600784257046) (lf 1859755) (lf 1859755))) (node (node (lf 11879587985) (lf 1144013269854748679) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 6863008549512073887796) (lf 12282388627) (lf 12282388627)) (node (lf 8781587041621250719886) (lf 1022420481854636088) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852564565) (lf 8560172052492199690288) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093911069) (lf 1144039658604183652) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550665770) (lf 1035930175722438714) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 8117360102938608271372) (lf 14564384921) (lf 14564384921)) (lf 3178773)) (node (node (lf 1368103) (lf 1035930175722176540) (lf 1368103) (lf 1368103)) (node (lf 4228325409) (lf 1135030259721961556) (lf 4228325409) (lf 4228325409)) (node (lf 843875) (lf 5903633724897170210836) (lf 843875) (lf 843875)) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3178841) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 6040485916) (lf 7046766629) (lf 7046766629)) (node (lf 13624729795) (lf 1144037459110920282) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7969786154746709934100) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 98965106622492) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1144008871808499756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 1022424877619511318) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484269) (lf 7674692299359418548256) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980840614172431630340) (lf 112159112429644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 9371981916323250487348) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1022438074980466758) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 7674737355146901635140) (lf 2089211) (lf 2089211))) (node (node (lf 516129) (lf 1008900880973791260) (lf 516129) (lf 516129)) (node (lf 8389107757) (lf 963882476483821644) (lf 8389107757) (lf 8389107757)) (node (lf 53332555702301) (lf 6124985643284297842702) (lf 53332555702301) (lf 53332555702301)) (lf 3424547))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 7516930076) (lf 3959808043) (lf 3959808043)) (node (lf 56630687899719) (lf 9298194966416557129828) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 7969930269934786052116) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5301985295) (lf 9060614172) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715618958) (lf 810743597954924590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 1022438072430329888) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 8560280130087163756576) (lf 17114718415) (lf 17114718415))) (node (node (lf 963870385950048390) (lf 8926396500) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407855654) (lf 1135007169977729078) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995510293) (lf 7010429357724455305228) (lf 51132995510293) (lf 51132995510293)) (lf 8523751521)) (node (node (lf 15033704600) (lf 1035923578652311580) (lf 15033704600) (lf 15033704600)) (node (lf 1564735) (lf 9371981929517390020684) (lf 1564735) (lf 1564735)) (node (lf 17114521807) (lf 6789122473134578204686) (lf 17114521807) (lf 17114521807)) (lf 3408175))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1144052852273938460) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 1022420478901846028) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 6936768487716607623190) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 1008901982968873006) (lf 3288473613) (lf 3288473613)) (node (lf 97318457376912) (lf 95663552102446) (lf 97318457376912) (lf 97318457376912)) (node (lf 14027448519) (lf 1022418282294476848) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 7231970450385677025328) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 123154228707424) (lf 14563877013) (lf 14563877013)) (node (lf 855784546461073558) (lf 1008908577555513402) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14430134423) (lf 8117288045344570212364) (lf 14430134423) (lf 14430134423)) (lf 3178761)) (node (node (lf 55528894341157) (lf 100061598367772) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341879) (lf 9372081009808703979598) (lf 8523341879) (lf 8523341879)) (node (lf 15101305041) (lf 7674638246268285353998) (lf 15101305041) (lf 15101305041)) (lf 3473723))) (node (node (node (lf 1253521) (lf 3416479) (lf 1253521) (lf 1253521)) (node (lf 130304007577741) (lf 837764094328520748) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 1022438071222370318) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 7010501426313609642016) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 100064484524086) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 837768494254080052) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 1022424880169648188) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800663) (lf 8560280138883256778800) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241361941) (lf 1135033558861054054) (lf 6241361941) (lf 6241361941)) (node (lf 1126004373065261234) (lf 8412724206189379584058) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12765696388745191374922) (lf 7969840193544191967244) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3293461)) (node (node (lf 88859811084653856798556166) (lf 927853678659469340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 516129) (lf 1135033558256894036) (lf 516129) (lf 516129)) (node (lf 1859779) (lf 8117243013746342936596) (lf 1859779) (lf 1859779)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 7516880924) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 126451354222682) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 8117396136133673811988) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 112159246352412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 94565516918828) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 1022407286104293408) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211047) (lf 7305766425083811184672) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 1144026464464650316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 828761849185206420) (lf 837769592289312822) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107619411) (lf 1022438076188426328) (lf 6107619411) (lf 6107619411)) (node (lf 8389369917) (lf 8560226106682844512324) (lf 8389369917) (lf 8389369917))) (node (node (lf 188431) (lf 1135001672419213340) (lf 188431) (lf 188431)) (node (lf 68723570810909) (lf 9298122895628379537484) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556701) (lf 8117234003248553295886) (lf 68725718556701) (lf 68725718556701)) (lf 3309861))) (node (node (node (lf 565253) (lf 3539303) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 1035951066443415580) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 1135033558256975974) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 8560280123490093989908) (lf 15638257865) (lf 15638257865))) (node (node (lf 113811198697611) (lf 139647037456412) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695688749) (lf 7600896323561772761134) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629901) (lf 1022413883442593828) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856913489) (lf 7674692301558441803812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410071) (lf 123154362794074) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091763) (lf 7896125300132025040954) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761367) (lf 5903633720499123699724) (lf 1761367) (lf 1761367)) (lf 1024113)) (node (node (lf 2617548835) (lf 819754091852234780) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 113255738146894) (lf 8523341883) (lf 8523341883)) (node (lf 139653010866382) (lf 7305631307199385174030) (lf 139653010866382) (lf 139653010866382)) (lf 3424565))) (node (node (node (lf 335897) (lf 3359091) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651620) (lf 783720899202629676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 1022431474018287628) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 8117360108436166410262) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 95666572230702) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 95665028546606) (lf 3959857203) (lf 3959857203)) (node (lf 131405666967695) (lf 1130506872374657072) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 8117414165925346115632) (lf 2056403) (lf 2056403))) (node (node (lf 483357) (lf 1144037459110920197) (lf 483357) (lf 483357)) (node (lf 12416639157) (lf 1144016568389894202) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 7969732107153134878732) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 125906229436579) (lf 1144014369366392860) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866543) (lf 123151745499220) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101206689) (lf 7231979438893234110478) (lf 15101206689) (lf 15101206689)) (lf 3440961))) (node (node (node (lf 1646745) (lf 3359103) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 9297996777246626889772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107553867) (lf 1022420479438716948) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 6936768493214165762080) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 102263641817146) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 9371864822732938641460) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461298454544) (lf 1022438074309378108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 7674728343549600366652) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 139647037456496) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 1135009369001164858) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 7674728317161321299980) (lf 68725987057755) (lf 68725987057755)) (lf 3277079)) (node (node (lf 127005875364007) (lf 1008918473160097820) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094042145) (lf 1144052852273938516) (lf 4094042145) (lf 4094042145)) (node (lf 64328208785445) (lf 7010483405318030360596) (lf 64328208785445) (lf 64328208785445)) (lf 3408207)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 1008923970718318620) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115941660810297348) (lf 1026943867859796064) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 8117414150532183326740) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 117656804573212) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 9298167914032467279916) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849541) (lf 1022420480244023328) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 8560145022098342395936) (lf 7449927759) (lf 7449927759))) (node (node (lf 5838921751) (lf 1026933973664432206) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796951) (lf 918834385179476022) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972369477) (lf 6493893502061884063756) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105000063164) (lf 8560280156475442823248) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1288063580436086798) (lf 837765192095219740) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 139100906021037) (lf 1135019264605634636) (lf 139100906021037) (lf 139100906021037)) (node (lf 15034196172) (lf 6936651389728249266190) (lf 15034196172) (lf 15034196172)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 125351842578460) (lf 12550758563) (lf 12550758563)) (node (lf 7896134315035445444742) (lf 1022395190134030348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 6936696430122569564182) (lf 893027) (lf 893027))) (node (node (lf 927837190414786694) (lf 1008900883457245228) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7583703081) (lf 8412553062806469427246) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132620) (lf 1022431475628900388) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 8560226089090658467876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 8926396506) (lf 5972893717) (lf 5972893717)) (node (lf 101717107859607) (lf 9371864826031473524794) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788950) (lf 7010438364923710062604) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3162371)) (node (node (lf 11476967587) (lf 98962086723612) (lf 11476967587) (lf 11476967587)) (node (lf 516143) (lf 9298122896727891165262) (lf 516143) (lf 516143)) (node (lf 6510321753) (lf 6493992582353198022670) (lf 6510321753) (lf 6510321753)) (lf 3408183))) (node (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 6862999537914772619308) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 1044959917515800588) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 8117414151631694954518) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 98964972896308) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 1026916380069101614) (lf 12148170915) (lf 12148170915)) (node (lf 16040714439) (lf 1022431476434206768) (lf 16040714439) (lf 16040714439)) (node (lf 137454121795762) (lf 7305793455477668479024) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 6107389971) (lf 1035953267547095140) (lf 6107389971) (lf 6107389971)) (node (lf 12416622745) (lf 9298122885732774887482) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438467608) (lf 7231916387398939181068) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260685)) (node (node (lf 8412490009117514285188) (lf 963872580610506780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650796044470) (lf 139646433181780) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709622460577) (lf 7674728318260832927758) (lf 123709622460577) (lf 123709622460577)) (lf 3178821))) (node (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 918828889500385324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198019) (lf 1022435872601735188) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 8117360113933724549152) (lf 7315693613) (lf 7315693613))) (node (node (lf 945853788350218387) (lf 1144016568860000314) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025196665124454420) (lf 963869282344288308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556937) (lf 1022431477373730878) (lf 123709085556937) (lf 123709085556937)) (node (lf 1769656) (lf 8117504244514963456060) (lf 1769656) (lf 1769656))) (node (node (lf 51129505521677) (lf 783720896249823260) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389107771) (lf 927853679464792140) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294557) (lf 8117459182130410602508) (lf 51133398294557) (lf 51133398294557)) (lf 3440925)) (node (node (lf 8486322024707295297670) (lf 1144026463994478620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 466993) (lf 8486529212276024311894) (lf 466993) (lf 466993)) (node (lf 130307766132933) (lf 8117288049742616723476) (lf 130307766132933) (lf 130307766132933)) (lf 3244369))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 1135020364117164060) (lf 7046766631) (lf 7046766631)) (node (lf 13356277955) (lf 9372081014206750490710) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 7010555462912068419604) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476787339) (lf 95666437472284) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 94564040474668) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 792716004433461270) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 8117396142730743578656) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 1008918475643289676) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 9298167918430513791028) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008921229322158224) (lf 1022438074846249028) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007707) (lf 8117504245614475083838) (lf 1007707) (lf 1007707))) (node (node (lf 85837127663781805736230924) (lf 94563637493788) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 112157702914124) (lf 4094074909) (lf 4094074909)) (node (lf 68725987057749) (lf 8560280119092047478796) (lf 68725987057749) (lf 68725987057749)) (lf 3490079))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 123151745499164) (lf 15637881001) (lf 15637881001)) (node (lf 1026932878448541828) (lf 1144037459111051360) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 7674728321559367811092) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 125353386082332) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 1144008871808729132) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 1022425977802244128) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 8117504229121800667168) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 9060434004) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 65424767508503) (lf 1008906378532257846) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 6493920523659648335884) (lf 64327403610181) (lf 64327403610181)) (lf 17114718399)) (node (node (lf 6509830173) (lf 95663551791132) (lf 6509830173) (lf 6509830173)) (node (lf 138551150198956) (lf 9371954907919625748556) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101255887) (lf 8117243010447808053262) (lf 15101255887) (lf 15101255887)) (lf 3506477))) (node (node (node (lf 1171591) (lf 3539307) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 1144040757645852700) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 1022408384273760268) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7969714098252183502870) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 837765197128482862) (lf 3288473615) (lf 3288473615)) (node (lf 97318457409704) (lf 918829989012013102) (lf 97318457409704) (lf 97318457409704)) (node (lf 12322920481182758551566) (lf 1022424878693253158) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958547) (lf 7674674293757002055728) (lf 958547) (lf 958547))) (node (node (lf 14563877015) (lf 1026943869269082208) (lf 14563877015) (lf 14563877015)) (node (lf 855785096552530070) (lf 9298086856935755857978) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564384919) (lf 7010483400919983849484) (lf 14564384919) (lf 14564384919)) (lf 3514795)) (node (node (lf 29140078338083) (lf 1144013269854748700) (lf 29140078338083) (lf 29140078338083)) (node (lf 4228341807) (lf 9298194954321929224270) (lf 4228341807) (lf 4228341807)) (node (lf 6510288929) (lf 7010555459613533536270) (lf 6510288929) (lf 6510288929)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3219847) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 819749697698054188) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 1022420479036063758) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 7674728322658879438870) (lf 2056395) (lf 2056395))) (node (node (lf 14027071633) (lf 100064618512438) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 819754093865517108) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 1022424879901212728) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 8117459201921619902512) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241394717) (lf 1144039658738401380) (lf 6241394717) (lf 6241394717)) (node (lf 105016045559987) (lf 102262098313274) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272265) (lf 8560081960708442816524) (lf 15101272265) (lf 15101272265)) (lf 3195157)) (node (node (lf 56628540153895) (lf 102262098051100) (lf 56628540153895) (lf 56628540153895)) (node (lf 516153) (lf 1144037459110920276) (lf 516153) (lf 516153)) (node (lf 811043) (lf 6493929535256949604372) (lf 811043) (lf 811043)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 123151745450012) (lf 3825606697) (lf 3825606697)) (node (lf 14161600707) (lf 125351842578522) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127207) (lf 8117360107336654782484) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 24740957921293) (lf 100064618266652) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 9298122878036193493036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947140) (lf 1022425977131155478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 8117414157129253093408) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980840616371656237060) (lf 112159246647372) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996881045) (lf 1135006070466281524) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 1022435876628267088) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 8117459212916736180292) (lf 2056379) (lf 2056379))) (node (node (lf 2214780943) (lf 1026915279751708700) (lf 2214780943) (lf 2214780943)) (node (lf 8389107741) (lf 8265105227498765598796) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057693) (lf 6493920524759159963662) (lf 68725987057693) (lf 68725987057693)) (lf 3178789))) (node (node (node (lf 106501) (lf 3408231) (lf 106501) (lf 106501)) (node (lf 90067113590792198824411146) (lf 138546787336220) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687948871) (lf 9371981942711529554020) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960348811304) (lf 8117504222524730900500) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 81605370723237347941498886) (lf 138547391594524) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 6863008546213539004462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 1130524463487221792) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 6936768495413189017636) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 9060614228) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 9371954895824997842998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 7674512144379207122956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1040497)) (node (node (lf 15033704592) (lf 95665028186140) (lf 15033704592) (lf 15033704592)) (node (lf 4228341815) (lf 1135019264605814860) (lf 4228341815) (lf 4228341815)) (node (lf 15034138830) (lf 6936696425724523053070) (lf 15034138830) (lf 15034138830)) (lf 3457327))) (node (node (node (lf 204817) (lf 3441009) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 6641611587432091074604) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 1022421578413490188) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 7010555464011580047382) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 1026916381478387758) (lf 5435957261) (lf 5435957261)) (node (lf 97318323159184) (lf 1008901980485746734) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858267791) (lf 846773493613166640) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 7305757426680649449520) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 123154362925152) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 1026922976333430842) (lf 1515577) (lf 1515577)) (node (lf 14430036119) (lf 6936714439023520940044) (lf 14430036119) (lf 14430036119)) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 1008906378532012060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 117653784674388) (lf 8523341871) (lf 8523341871)) (node (lf 15101304993) (lf 7969786151448175050766) (lf 15101304993) (lf 15101304993)) (lf 3522875))) (node (node (node (lf 1384593) (lf 3441021) (lf 1384593) (lf 1384593)) (node (lf 103915460010125) (lf 837764094731173932) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 1022399588717477908) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 8117306070738196004896) (lf 1941613) (lf 1941613))) (node (node (lf 172051) (lf 1135007170581987382) (lf 172051) (lf 172051)) (node (lf 29140480991253) (lf 9297996781644673400884) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 1022425979681292348) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800631) (lf 7674692312553558081592) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093878285) (lf 138547391594608) (lf 4093878285) (lf 4093878285)) (node (lf 1126004373065261226) (lf 9298167921729048674362) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1810525) (lf 8117414146134136815628) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 88859811120682653817520134) (lf 112155823800348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094107697) (lf 1144040757645852756) (lf 4094107697) (lf 4094107697)) (node (lf 1859747) (lf 6051252713483388846100) (lf 1859747) (lf 1859747)) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 138546787287068) (lf 11879653543) (lf 11879653543)) (node (lf 55531042021443) (lf 138546787516506) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 7010609506107596963860) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 113258623778844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 1135001672419590188) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 1022408385615937568) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 7674701306558673305632) (lf 7584211023) (lf 7584211023))) (node (node (lf 98966046916740) (lf 1144026463994478599) (lf 98966046916740) (lf 98966046916740)) (node (lf 846776247694688404) (lf 8264979114614571089974) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134467) (lf 1044959922884509788) (lf 14430134467) (lf 14430134467)) (node (lf 114852565098911132447113276) (lf 8117504250012521594950) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 516119) (lf 1144008871808172060) (lf 516119) (lf 516119)) (node (lf 68723570745373) (lf 9371909871923351961676) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718491165) (lf 5903633721598635327502) (lf 68725718491165) (lf 68725718491165)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3211625) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 123152819290140) (lf 11745452195) (lf 11745452195)) (node (lf 118211393151171) (lf 1144040757645934694) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241481) (lf 6125039690877872898070) (lf 15638241481) (lf 15638241481))) (node (node (lf 783705509597364358) (lf 783720902088310828) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288719377) (lf 837765193840148526) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 1022420480512458788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211025) (lf 7969840206738331500580) (lf 7584211025) (lf 7584211025))) (node (node (lf 5972893719) (lf 125353251864666) (lf 5972893719) (lf 5972893719)) (node (lf 101717107957911) (lf 918836584605384762) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 6124994649384040972300) (lf 48934106587207) (lf 48934106587207)) (lf 1024097)) (node (node (lf 2885984291) (lf 837768490630152220) (lf 2885984291) (lf 2885984291)) (node (lf 4228309039) (lf 113257214541902) (lf 4228309039) (lf 4228309039)) (node (lf 17047404750) (lf 7674566188674247294990) (lf 17047404750) (lf 17047404750)) (lf 3473717))) (node (node (node (lf 598041) (lf 3391859) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651596) (lf 8264925065921484406828) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 1022435872064864268) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 8560081966206000955414) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 1135002772535476270) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 1135002771931217966) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 1022421580829409328) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 8560136023695180660784) (lf 1859795) (lf 1859795))) (node (node (lf 745501) (lf 1144037459580928096) (lf 745501) (lf 745501)) (node (lf 12416639145) (lf 963872580879171642) (lf 12416639145) (lf 12416639145)) (node (lf 103971162662587912732344344) (lf 8117306059743079727116) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326217)) (node (node (lf 99517413531813) (lf 918836583665713180) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551833775) (lf 125351037190228) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890961617) (lf 7305766415188206534670) (lf 123709890961617) (lf 123709890961617)) (lf 3506497))) (node (node (node (lf 1646761) (lf 3383707) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 918828887621337132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214411) (lf 1022421578950361108) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 7010555469509138186272) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 1008908580038639674) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 98962086985780) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553901350691461164236816) (lf 1130524465366270012) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15638143161) (lf 7969876248729490063420) (lf 15638143161) (lf 15638143161))) (node (node (lf 33537319477269) (lf 1144052852743716988) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124085) (lf 1144016568390123578) (lf 4094124085) (lf 4094124085)) (node (lf 53332555816989) (lf 8117450174931155845132) (lf 53332555816989) (lf 53332555816989)) (lf 3293463)) (node (node (lf 6715398561535624495238) (lf 1026932871938015260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 499761) (lf 1008923970718351446) (lf 499761) (lf 499761)) (node (lf 107598678076773038304280644) (lf 7231844334202947633172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 1035945568885194780) (lf 12416524453) (lf 12416524453)) (node (lf 97926681115943860034904068) (lf 9298185957018279116896) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1071984270166999238) (lf 8560136008302017871892) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 774698310208405636) (lf 8926216220) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904807) (lf 9371954890327439704108) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 1130506871300915232) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 7674728328156437577760) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 113258624057422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 9298077847537477845046) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972369429) (lf 7231763265011608305676) (lf 48933972369429) (lf 48933972369429)) (lf 139104999932092)) (node (node (lf 1318945) (lf 918829986595848220) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 1144026463994593356) (lf 139100905971885) (lf 139100905971885)) (node (lf 16913268957) (lf 7010438366023221690382) (lf 16913268957) (lf 16913268957)) (lf 3309867))) (node (node (node (lf 122887) (lf 3391851) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 1135032458745249820) (lf 12550758539) (lf 12550758539)) (node (lf 8486430125394151096454) (lf 1022398488668962828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007725) (lf 7010483406417541988374) (lf 1007725) (lf 1007725))) (node (node (lf 927837190347636870) (lf 94566926385196) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583703057) (lf 837765195719196718) (lf 7583703057) (lf 7583703057)) (node (lf 8707854107422429315212) (lf 1022438072698765348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7583965233) (lf 6936768496512700645414) (lf 7583965233) (lf 7583965233))) (node (node (lf 5972959257) (lf 7516930055) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 927843783457488954) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419007622332438) (lf 7674521151578461880332) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227907)) (node (node (lf 12013838499) (lf 1008905279020367900) (lf 12013838499) (lf 12013838499)) (node (lf 8523341871) (lf 1008919572671840334) (lf 8523341871) (lf 8523341871)) (node (lf 6510321745) (lf 7674584203072756809742) (lf 6510321745) (lf 6510321745)) (lf 3424567))) (node (node (node (lf 1253511) (lf 3539315) (lf 1253511) (lf 1253511)) (node (lf 103915460059301) (lf 810742498443296812) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399367) (lf 1022399588314824718) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 7674701301061115166742) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 1135006071070359604) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 1135002771931398190) (lf 12148170899) (lf 12148170899)) (node (lf 13893165199) (lf 1022435874480783408) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 7674728336952530599984) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107389963) (lf 125353251962980) (lf 6107389963) (lf 6107389963)) (node (lf 833265998702641304) (lf 9371909862027747311674) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691792317210304249880) (lf 7305703363693911605260) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326221)) (node (node (lf 8412526037914533249156) (lf 102260621656092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796044462) (lf 1026943867054456916) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013430876934635680) (lf 8117450176030667472910) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195205))) (node (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 9371864818334892130348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197963) (lf 1022438071625023508) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 8560081971703559094304) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 927853682350473292) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 1008905279020679220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556881) (lf 1022435875420307518) (lf 123709085556881) (lf 123709085556881)) (node (lf 15571026104) (lf 8117540273311982485564) (lf 15571026104) (lf 15571026104))) (node (node (lf 51131384602653) (lf 810742494416699420) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 927853680941187148) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605901) (lf 7969930265536739541004) (lf 68725718605901) (lf 68725718605901)) (lf 3473693)) (node (node (lf 1384489) (lf 113255335444508) (lf 1384489) (lf 1384489)) (node (lf 466977) (lf 1035945569556414550) (lf 466977) (lf 466977)) (node (lf 130307766132901) (lf 8560009907512451268628) (lf 130307766132901) (lf 130307766132901)) (lf 3260753))))) (node (node (node (node (node (lf 286731) (lf 3473751) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 1144027563506122780) (lf 3288670245) (lf 3288670245)) (node (lf 13624713411) (lf 123152819290202) (lf 13624713411) (lf 13624713411)) (node (lf 1044961022799544484) (lf 7231916391796985692180) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 13624270987) (lf 95666571690012) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 1008900880974118956) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 1022413882503069718) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676909) (lf 7010609512704666730528) (lf 15906676909) (lf 15906676909))) (node (node (lf 83417800140907063963435012) (lf 1026932874152804428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 9371954894725486215220) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229187940496) (lf 1044959921273897028) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007675) (lf 8117540274411494113342) (lf 1007675) (lf 1007675))) (node (node (lf 270359) (lf 963864884028997660) (lf 270359) (lf 270359)) (node (lf 8389107765) (lf 1135019264605585484) (lf 8389107765) (lf 8389107765)) (node (lf 53332555767837) (lf 5534689832924518449166) (lf 53332555767837) (lf 53332555767837)) (lf 3522847))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 125351037190172) (lf 3154485291) (lf 3154485291)) (node (lf 1026932878649892996) (lf 9372081019704308629600) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 8117450179329202356244) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1171471) (lf 126452897726492) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 9372080991117006307372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960662733) (lf 1022431475360464928) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911055) (lf 8560226086891635212320) (lf 16040911055) (lf 16040911055))) (node (node (lf 7896026202252887867526) (lf 125353251864660) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 9371909859828724056118) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 6789068428839538032652) (lf 48933972254741) (lf 48933972254741)) (lf 140204511707326)) (node (node (lf 10805772432) (lf 1008901980485435420) (lf 10805772432) (lf 10805772432)) (node (lf 1135011022429913260) (lf 9371972922318135263308) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17114603735) (lf 8559964868217642598414) (lf 17114603735) (lf 17114603735)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 33538124898317) (lf 138546787516444) (lf 33538124898317) (lf 33538124898317)) (node (lf 4899528773) (lf 1022413881831981068) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 8117288050842128351254) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 918829990421299246) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 9371864819434403758126) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12322920480632667160590) (lf 1022425978204897318) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974947) (lf 8117396151526836600880) (lf 974947) (lf 974947))) (node (node (lf 10805780629) (lf 1026943869403299936) (lf 10805780629) (lf 10805780629)) (node (lf 828762948696850582) (lf 963872580610719802) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 119311441649815) (lf 7674566187574735667212) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 55528357437477) (lf 837769590141796380) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 1135020364117442638) (lf 8523341883) (lf 8523341883)) (node (lf 6510223393) (lf 7231916388498450808846) (lf 6510223393) (lf 6510223393)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3375485) (lf 1384581) (lf 1384581)) (node (lf 103915728511117) (lf 9297978762848117375020) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 1022424877082640398) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 8117504223624242528278) (lf 2056363) (lf 2056363))) (node (node (lf 14027202705) (lf 1008906381015384118) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 837768492777685044) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412365) (lf 1022431476971077688) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852433461) (lf 8117504237917893689392) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946329101) (lf 126452763590758) (lf 1946329101) (lf 1946329101)) (node (lf 105016045559979) (lf 1135009369000984634) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272217) (lf 8117396131735627300876) (lf 15101272217) (lf 15101272217)) (lf 3227925)) (node (node (lf 56628540203047) (lf 1135009369000722460) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228259873) (lf 125351842578516) (lf 4228259873) (lf 4228259873)) (node (lf 1876195) (lf 7674521155976508391444) (lf 1876195) (lf 1876195)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 125351037141020) (lf 7046832169) (lf 7046832169)) (node (lf 14161633475) (lf 1135032458745249882) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 8560081965106489327636) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 102263507337244) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155307) (lf 1008900880974168108) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114947084) (lf 1022431474689376278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 8560136014899087638560) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516071190675) (lf 1135019265209892940) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163571364) (lf 1144013269855240244) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5704933443) (lf 1022438075651555408) (lf 5704933443) (lf 5704933443)) (node (lf 2072701) (lf 7969930296323065118788) (lf 2072701) (lf 2072701))) (node (node (lf 4228128791) (lf 1035922479140667420) (lf 4228128791) (lf 4228128791)) (node (lf 33538661785629) (lf 8486466156383682871372) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718556749) (lf 7010429358823966933006) (lf 68725718556749) (lf 68725718556749)) (lf 3195173))) (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 139646433181724) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 1144039658134306916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960214593576) (lf 8560226080294565445652) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113809185431691) (lf 138547525812252) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450033) (lf 9297978763947629002798) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 1044959918857977888) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 7969786163542802956324) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910037) (lf 139646903238740) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 1144014369366868022) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 7969660049559096819724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1040481)) (node (node (lf 123156108083344) (lf 1135002771930857500) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228341807) (lf 1144026463994773580) (lf 4228341807) (lf 4228341807)) (node (lf 17047486678) (lf 7010483402019495477262) (lf 17047486678) (lf 17047486678)) (lf 3522863))) (node (node (node (lf 335889) (lf 3457393) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 6862972516317008347180) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 1022424876948422668) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 7231916392896497319958) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 1035923580733145134) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9298122879135705120814) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 1022420481317765168) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 7674692308155511570480) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 1135030260326170720) (lf 14563942553) (lf 14563942553)) (node (lf 3825655861) (lf 102262098264122) (lf 3825655861) (lf 3825655861)) (node (lf 972895731106496662) (lf 7231862344203410636812) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227913)) (node (node (lf 88255274378863047984037892) (lf 100063074762780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309487) (lf 117655261069396) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101272273) (lf 8117360104038119899150) (lf 15101272273) (lf 15101272273)) (lf 3350935))) (node (node (node (lf 1646737) (lf 3506557) (lf 1646737) (lf 1646737)) (node (lf 130304812884133) (lf 8264979109117012951084) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 1022405086275698708) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 7010510433512864399392) (lf 7584194661) (lf 7584194661))) (node (node (lf 188435) (lf 1135007170716205110) (lf 188435) (lf 188435)) (node (lf 33538930286629) (lf 918833286070501428) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843418129) (lf 1022431477239513148) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 8117414170323392626744) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241361933) (lf 138547525812336) (lf 6241361933) (lf 6241361933)) (node (lf 1126003273486450858) (lf 9371954898024021098554) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555817045) (lf 8117423153333391573004) (lf 53332555817045) (lf 53332555817045)) (lf 3162391)) (node (node (lf 88859811120685952419553286) (lf 963882476215304220) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4094107681) (lf 138546787516500) (lf 4094107681) (lf 4094107681)) (node (lf 1876069) (lf 6493974571253223391252) (lf 1876069) (lf 1876069)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 139646433132572) (lf 12416524455) (lf 12416524455)) (node (lf 55531042086981) (lf 139646433362010) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 7231970434992514236436) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017453136398098436) (lf 113258757996572) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015240155279) (lf 1144008871808548908) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301387) (lf 1022413883174158368) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584210991) (lf 7969849211738563002400) (lf 7584210991) (lf 7584210991))) (node (node (lf 98966248267908) (lf 113258623828046) (lf 98966248267908) (lf 98966248267908)) (node (lf 846777897163456660) (lf 8412553067204515938358) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430134419) (lf 5460875833932270125068) (lf 14430134419) (lf 14430134419)) (node (lf 139104127525053) (lf 8560226107782356140102) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 516111) (lf 810743593928343580) (lf 516111) (lf 516111)) (node (lf 103916399665325) (lf 1008918473160212556) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103322218701) (lf 6493929531958414721038) (lf 139103322218701) (lf 139103322218701)) (lf 3211559))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 1135030259721961500) (lf 12550791339) (lf 12550791339)) (node (lf 127007486173379) (lf 9372081023002843512934) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241449) (lf 6493974572352735019030) (lf 15638241449) (lf 15638241449))) (node (node (lf 927820697673220230) (lf 783720902222528556) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703087) (lf 837765194242801710) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 1022424878559035428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161873) (lf 7969876235535350530084) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214797333) (lf 126452763508826) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 918836586081779770) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 6493929530858903093260) (lf 48934106488855) (lf 48934106488855)) (lf 925793)) (node (node (lf 87650737709102135901454371) (lf 918833285130780700) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 516151) (lf 1135020364117213262) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 8117288046444081840142) (lf 1843297) (lf 1843297)) (lf 3522869))) (node (node (node (lf 598057) (lf 3424627) (lf 598057) (lf 598057)) (node (lf 90673421238057828838834188) (lf 9297942734051098345516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 1022438071088152588) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 7010609507207108591638) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 1144009971790233646) (lf 10805715087) (lf 10805715087)) (node (lf 12282405043) (lf 1008901981559586862) (lf 12282405043) (lf 12282405043)) (node (lf 113813078204559) (lf 1022424879364341808) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859763) (lf 7969849220534656024624) (lf 1859763) (lf 1859763))) (node (node (lf 6107389981) (lf 1144037459110920199) (lf 6107389981) (lf 6107389981)) (node (lf 12416639129) (lf 8412679170193105797178) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438565912) (lf 7010510422517748121612) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195149)) (node (node (lf 125906229502117) (lf 927843783054671900) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015844192430) (lf 7516930132) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709890961569) (lf 7674701296663068655630) (lf 123709890961569) (lf 123709890961569)) (lf 3522881))) (node (node (node (lf 7379454317793767374980) (lf 3408255) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 7896125292435443646508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 1022424877485293588) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 7231916398394055458848) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 102263507779642) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1008905279020630068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085573325) (lf 1044959920737026108) (lf 123709085573325) (lf 123709085573325)) (node (lf 1900760) (lf 8117450201319434911804) (lf 1900760) (lf 1900760))) (node (node (lf 51129505521685) (lf 1144052852273938439) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124077) (lf 9372080998813587701818) (lf 4094124077) (lf 4094124077)) (node (lf 51133398294605) (lf 7674737324360576057356) (lf 51133398294605) (lf 51133398294605)) (lf 3326231)) (node (node (lf 8486285992611741450374) (lf 112157702848540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 499745) (lf 117655261102166) (lf 499745) (lf 499745)) (node (lf 107598678076773038304280612) (lf 7674566191972782178324) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490127)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 117655261069340) (lf 15637749925) (lf 15637749925)) (node (lf 918844288368394372) (lf 9371972933313251541088) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071984270166999206) (lf 7231979442191768993812) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 918813498284261508) (lf 9060433948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904783) (lf 9371972904725949218860) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849485) (lf 1022421579755667488) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 7969876233336327274528) (lf 8523735119) (lf 8523735119))) (node (node (lf 118207768879251) (lf 113258758275150) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930775) (lf 9371864823832450269238) (lf 34638441930775) (lf 34638441930775)) (node (lf 46734814781461) (lf 7674485122781442850828) (lf 46734814781461) (lf 46734814781461)) (lf 1139548160517701820)) (node (node (lf 270365) (lf 927837185984806940) (lf 270365) (lf 270365)) (node (lf 103916332548268) (lf 8412724216084984234060) (lf 103916332548268) (lf 103916332548268)) (node (lf 138553499295948) (lf 7231799294908138962958) (lf 138553499295948) (lf 138553499295948)) (lf 3375405))) (node (node (node (lf 188423) (lf 3441003) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 1144039658134208540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466154191170060422) (lf 1022399588180606988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7231844335302459260950) (lf 893003) (lf 893003))) (node (node (lf 1187857) (lf 94567060602924) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 9297996778346138517550) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898083468) (lf 1044959919126413348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111225344864161882050265136) (lf 8560081975002093977638) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268893333) (lf 9060614234) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841239) (lf 927843783860142138) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384979) (lf 8117243009348296425484) (lf 14564384979) (lf 14564384979)) (lf 3293443)) (node (node (lf 11476983971) (lf 1026919677798285340) (lf 11476983971) (lf 11476983971)) (node (lf 1040447) (lf 113257214591054) (lf 1040447) (lf 1040447)) (node (lf 6510321697) (lf 7305658328797149446158) (lf 6510321697) (lf 6510321697)) (lf 3473719))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 9297969755648862617644) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 1022405085873045518) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 7969849206241004863510) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 1144013269854748677) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 1144009971320356910) (lf 12550856883) (lf 12550856883)) (node (lf 131405532684431) (lf 1022438073504071728) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566549) (lf 7969876242132420296752) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214830101) (lf 125353386180708) (lf 2214830101) (lf 2214830101)) (node (lf 1531963) (lf 1008908577555562554) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 7674638245168773726220) (lf 15101272279) (lf 15101272279)) (lf 3211535)) (node (node (lf 8412526040113556504708) (lf 1008908577555300380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139650796011694) (lf 1035951066443415636) (lf 139650796011694) (lf 139650796011694)) (node (lf 1859683) (lf 8117504219226196017166) (lf 1859683) (lf 1859683)) (lf 3260741))) (node (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 927836086876094508) (lf 1433647) (lf 1433647)) (node (lf 927853687049044106) (lf 1130524462681915412) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389500973) (lf 6936804522011184791584) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801122323) (lf 112159112200268) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447603) (lf 98963563429940) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229322191048) (lf 1022425980218163268) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 15571026104) (lf 8560280145480326545468) (lf 15571026104) (lf 15571026104))) (node (node (lf 33537050976269) (lf 837764092583575580) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 963882476215369804) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398229021) (lf 8117504218126684389388) (lf 51133398229021) (lf 51133398229021)) (lf 3408159)) (node (node (lf 2751782949) (lf 113255738097692) (lf 2751782949) (lf 2751782949)) (node (lf 401441) (lf 9371981935014948159574) (lf 401441) (lf 401441)) (node (lf 128108474179749) (lf 7231862348601457147924) (lf 128108474179749) (lf 128108474179749)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p25138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe40ec41e1807207820eec03903b9077e01c81de884300ec210441f8076107a212c03b0849108e01d8422884f00ec21343698e1a0da21b5c70d06d50db6386836c86df1c341b746058bce1812304c5e70c111c7e384871e8e371c2438d47198e121c627cac0491f291cee39d800ca06b17442b4503388923eb2043c0b5010a021c335503180b2041c3b2874c94af40c415b82b914ad40c656e82b1154540be21f85eb081a1b6a816cd3302ce378a813c6db01f6409a815c663047a08ec36d90298a2a145c01550278cc6409a7e5c13b00663f2a813c66101123e3a812cebd1d820c8c7254e7fa04a39fc1fd8e72a04b0ff41ff8ec0881f103c23f9023803e1462810c087016d407e11b83cf0551407633d81cb04a5406e34e86e90e4540662f6866303ba09da80bcec707fa39ea80ac46f09ce1312805c3572015404e6ba85dca02335bc71181731d313ee60a781b09aeb15947dc4b879aea27e45c3857b1735403e0a281430df5403637b86f902a20d72805c35500ed40266a28df303023a6271fcd1902ce36226d8cdb1032638fa3e2c591082e1f12713ce47032636da6bacd750b2215fc5ec4d75942a15dc51647c59c4e059c6ba46138bc61a7437881e70c251d263a487c4a00f178441087b10bee0bdc3129005869a1be27f7cfef033e37c2801c7b50f4721443d1500188e621ca7ffc19f18de3ff60b38c409ff717440d74ff9806e00e47944ff78e6a22827fac19f1fe737bc0b38d409f0b08ac7c24f2384563c8a7f8c25b0cd51fd642887f49fdf057c0b38d429f97149c7e54fe783963f9a7f6c2e90db53fae2eb8f72904b209442887b49fd308a41bb8f848d331c0c34c87229fcf1b942f0867b0562089c1c185f704a63f9641188610f413f8e3d687ca9e5f3cbc3674fe1806e00e47efc2d706a60c4a7eec1cb19693f167e280589fb70a4414b83709fb301647e280969faf0bc417984009fab018c03382c29fa7157c37b4fd190a220923a7c85f0e9e01627d6c4f31f5a01627d9c0591f6607327e7c82310c221b27ddc29303ed21ae7dd886b0df53f36405876f90c61dba7dcc56700ed21ae0a68fb890ab21ac42a86ce9f973f1c084880d0ecb21943b24fc98e521cd44ac4fc788a215727e2c7570e993f062b98fc09f872f4c2c78b969f8315f42bc8b8297473f047e18ba30aee2f8a7e1c56f0ae22e1a7e0cc091736160c5ec4fbf828a048a3dec8610f79297e1c2838914bd3d3e3858f4e9f7b1b9442bc86110ae1b3a7c4c3db0549184637785391f1218423fcc7f90eaf21943ab4fbb829e3ee607180769f6f1cbc4a84fb588d21bda4a3c0e500ed25164a2894700ed3ece3c7874c9f6315743a8c0590ea2203a7d7c30907453eb63a7885f0ff525964b1896500ed3eae06d80769f53054403b4f9b8e161ab47cd47cd8f9a1f6440d4fa58e161a94393482f8de63e92402c86110091fde40f87f68fd7214441744938bc220843f585f9049e124a7c2c707075a3e127d3c0d9016d3e9608d83309f4710b43084fa1811e105c2484f9f88ce01da7bec75100b11f0e40e87c28e931d243cf48419082193a434c19f023602ac0cd47418e8221a2409c2370cd51ea643a881285933df43d442c5859201b416246158bc618527cec5e90d4e10e43114f9b87a61c9a7ccc3d50e4d3e5e10c82130c053e562f485ed03ed206640c864e90771d2441d864e8f4b1fc440f87a49033210c2b587458e8a20627c9c47908ee00aa7c8c6270c253e3e2f585ed00551fbe42887ee891f19d4274846f011e123a7b1c68d1ec53e3628685770ad51ebe2f386830c051d1e3a387ae9f1708ac144483d907a193a7c4c82f10a2201a7c3c0df05953e1616a83629f0715ac247881310ea1faa7c0c1871c993dfe4098f7d90ea219a3d6c8510f593dee05e80bb003e01ac0924f7983ea1aa40fc4751908e1d427bbc2e30db603e41a24f7586720d727b9c0e30361027601a826701393dc607a80f30db53dbe16c83689edb0b5c1a24f6b8a7e1b6a7b4c037029201da7aec61908c23d7230dc5e90c3619aa7b3c1b903b5102e025840b08ea10ea7b2ce93089a3a6a26ac4d5081610ea78fcf1f1eca110421f84cb080a12d27b2c45b08ba12d278fc4d51e3d3d8e38682310cd53d760248f5c9ec3012410b80769ebf0f5c35683da9ebb07e4014843e8a93152436d4f5b829a069a7acc45d1eaf132c2824f558096118403b4f538c620772753c6b90d7a3a9a7a8c26705993d3e38683da9e9b17a47a5c70b0db53d261368f409e8f0c541ae4f459e82027c34682749e8703740d34f41806a02723c7c8650f1d3cf61098f3c9e7f05340d74f3d809206e40fc47e390c61f8a27dc4fb00ed3cee118836e8e87072c1c787429e731c24341871a9e6f1c0c37683cb0e453cd623580769e673cc438a88670e921f1442983630c961b3a798c63b0c821b3c1b18f2f90ae21843e447ed81e204523a1c591082e1b8c04785e10bf2208c3a187a10fda3c9432684909e5b01ac2b44f2b8fe2193c3a288428a0721d43e244ff89fe01bc2814f258d023c92790c5e10dca19ec7904f2985b20c52300c5e70c011f5e3a387d69e4f119437b47c790d61f1a792c08f04ad3c8e16983629e43072c2fc483d90d620f2439c7050a1a15e42b541ad90ea21ca0d5c1ab00d606b278fc40b08853c7603580710599) (q (ReplayFast.packedGroup 6 0x78c3118a40903728d43c3881b0fae20543d988170fea0edc0cd8a031f3626b480a89f70d12284c38d837307320e6c4e08991069e1b9c16882f705f20ac47eb508b8d160e6c38d419ba11642040cd81550e5229220cdc721033642ce16f83d1216642d285bd0b71871425e3949096a1770d3c168832ca1730eec113828aa1430d4c85050b78e521cbc61150b587a21c9a859c65f06e142c61eb8726a15f1a2c38d50ad85be1b6a855c5c10919416e2a8905aa15301ac08850a7a112429c2d28bce8c871c1450986431381429e2b5815508e227da852c1051491428e0e586e50bed422684481550a1a284a850c2d7062121463568850a13f0d4c37d509d845e19aa84dc1cb05ed066e0cd908ea133105c2fc50978e6a309284ac4730d46131a5fec34d0df51e1e0d1819f1469066e59490950b4e16a41db856d16522f3c844881510361ef440287871f3605544d68a1f14062ff408d86f30a7a02ac35284290336188c1fe81e3065d42560aa90938e6a28d2848c1e7105d42163a3864e8c9319242b546e18dc219fc842508f82aa2922846c07f0055422e0aa8a469e6f1a7c79b4bfd97fa287c5019087148142262b5847302aa280a843c11b085a14f25fec6f10de62ff2322c13f0245190e28686ed05a21b9c32186450ad521de0eb86028c8b191432488771e6d190e37688150e8a215c43e86431e6d42161c88714a1070f0c5ba508182b241fe0aa89e49e8b1a8c7a2507d88e611c45be428b81561a8c1454e5f830e062c72f501581561a8c80a4bcf8a2614345e7507b88e602ac35184c4a0f30514094507781ba12e283ac4750b5941ce3568726a0e301bc0d7506f80d6141a137c26f0cd541b60eb86870c1141ae3428422a0d31abc335436984620da2833c2d90db541961b7823707bd3dbe1188f6ea0c702047a050618c621bda82dc6250ded1886318861d0c4219443548f9720b607d282fc1bd03b1417606d82a88d1f1a3c335505b8372180a82cc4050875415e2cb901aa0ab1a9422f846d0c3918ce2b286330ded414e10c81f4a0a310643e78058a09f1a0c38c504d88be118437b504b810e138a43bc85510ed412620b8f82a08f1be4822c46d0df5410e1cc83d6a083050c0914831844a18e2404c22106b91fde239851310621fdc40484c7032614f281fc2a9055608d40fc45398a72201440a503d846e0da281dc2b108013cc60e58f309eeb19e47ba4f838aee3e0c41550398ace1bea7bfcf7f0e2940ce33f8714a0371a2438c50198d06401e2cd87189fb7036c05d4fd98fea205a7ddc6890e353e8e238856a9f33088c31c4f8d8a1a3cee239856a96533cec5944f838a5a3dee40088149eeb105c2fa4f538abe1bea7a8c0d901753d1611388389e7705544e74f33880a10fa415c47110553cc637290069e47010c8194f1f805a3f62434c3b710d1124e33d849290eb1c147c14865843a3d4a431c70d1e7521863808f32810f0114043485f8bce4062308c5e30c21217601a8f448c7b18f4798485b8dde3e8a42cc04b1e3d214e381901a90a31c2c7cc484f8e1a3f6a423c7071e4521160248fba9087050c7ba4841808e3dea415c7051f19207e06f8f508beb17842fa4107805e041a0e7c031039d074601881d0839b00c40e644198066106220dc033083502560168094812300b40484093805a024a04bc02d012d047601f811c821700bc08540ad807a02b20f5c04103d507b602081ec83d301040f4410d805e043220ec033083907be02081ee821300bc0844431808610c2217c043085d10ce02184328f1721d43c5475390ea1d4a3fec87510551ee643a87b88fbf211c3ef4791908e1e423adc8470eb51f6642387fc8e7b217c39e479990be1e623b3c85f0ecd1f063ec87c08f6f1f643db47a78fb21e9a3c3c7d90f0d202640f88089007207c40147f1903e1fc23c2c81f0f0920e642888409047214442741b790c206da3d9c8610f65200643088008fc3218441147cf8f9e1f8240ec7cf107120463e788108fff1f3c3ff47e98f9e1fa2116c81d045920de40e88368f3720743cd4793903a1e4a3eec8650fb91cee431873a8f2b218c3ca46cf90ba1b3a41fc85b0d9d1e7642c86ce8f17214c367464f908a193a3c4c8430c9d1d5641f864e845b1e7411641b78f1606da3a9c789036d01663aa80588e9b1d4c02c474b8e9a016239fc74b00b1003639f800c8e7b1cf40065037882e19e43718491011609ec0e185f89f231a4c2f18f9086c71c1c1b147158e021c52391c7030e4515ae382856a8bef17842fb45f98bc217e23a1c6810e85408602290209f7f011c7df4fa7808a3e9a7bcc0491ef1027606f809c9f2f179c7cb4f6f8e1a3dba26ac04b09a93d9e1098f669ebb08647ae41f5809207d20fbc04903ed07e602481f883f701240fd443f809610fa221c04b088510f6025843c8877012c21d444180961102393c70b0e4d076e01c81da86e31c341b8471d8e121c72051c0350145027e01a809e882317ac2084115806e0452088c037022102e602280b8817b011405e46238bd2188a3f6c0370fd904960238124824f011c093412b808e04aa094c047025102ee02280ba816b011405a40b7808a02da050c0350141029601a80a4822700dc0894123808e048a08bc037022d180e2f386028c0f179c30346218bd2188230fc5e90c3d18762f4861c83b3) (ReplayFast.packedGroup 6 0x111464f8ca1083e108c27b85ef0bfe10f4735860b0c3239bc0d980551be604fc0a48f711c7a3a0419181ed0f2e1e3c0e882eb022901560038e9708963a4c22c8e9b088a11447488405087a186473781b308aa3a5424a8ca1193e128c30b866b09423a642528d4500d603f40c0852300aa0bc474081431c7a03ac3218daf021b021405b405580aa015c0e887670219001e02b8445028a05440a58e3d1d0237cc2b18f37000e3a54224844f08ae3a4c7488e9b0dda10dc30c860b1cde0c8c21185ef0bfe39ac17881b303a207b43c9c7950f191d9e3c9876a800f3cdc0358445000e173c28384a51e89001e0a581451c7a3cdc0a88e8100d601c422280070b9e141a003c4cb1d26111c74884811a8a3e7c6f980eb00aa014422284a12012001c211802909a236bc03c87670125001e02a805100ae001a81dc4050dda18c42114f9f89963d92321cdf300aa014424084a51a8a402403c81090c86024a7a2ce91088e132c7494f378ac6111479b8e9500d6173c28247678eb21d9c08382eb05e2077473540078bde17fc73582f1020e1da43ad87910126001c0e84f37888a11242278e9320b23a42799c405083d02b603c80ac9e4b1bd41fd8e809d133a041fd8e749bff150c21d4c0d80fe035405b493d8dae0d1a49cc08101c2027a43fc21b03b921ee10e81da90f30b441a782f690c700ec7cf48538a321b6a3ebca6f07162db23eac455089e3b7a3e9c02f006600c46ff477b840207ba3bcc52302111c8e19c81288e071d3441b862e8ddb116c79946eb83660732353c26503b51a861ba8383070a25fa34fc29701b20b0a323c72f149118ce38690ac8a77052c08b45119ee20452287c14f20e215a2196c2df20f90bb6173836e847b037405241ad828204a20cdc0d7017501f6353866a801b1f4c0cd8a2b0a76305c2b687d50b9a165c5eb8b99077e067c0068bf70dd6142c03e823d06e61c5c1cc839b15fe2a4c3738105011e1d0c0c28c0d0efa1dec3bc87a3100206b429887230826191c30481c31e4908f616f87031e72303411e86a115a60f3c81e423d9732105c33c86e30bc215b443d88791fa2200442b85f90a62070c176909880fb2fdc37583bf17ae2ca408d807d06e60e6457f86e7069e0b4408282f9065a08b63dc87b080fb2fdc594811b033e420471d900f025100360cd8a2b0a76305c3ea85cd0fa616945df800d05be41f4515819f077e165c5cc8ad3015601f41cd8a93058a0ac40478d411b520354052407d8b2e2e6423787031e7230342f0867900fa21ec7a28863152501f65cc8bd71e72303420b8853182618cc84084271d1100362cb8b99177e11bc60b869f033e2f5c3818b290dda3cdc43c887f0f661f5c11e827f001a0dcc1cc90c715fd003643d87ef1fa2165c5cc8bd7127224f41af856d1e7230342f086e30cf2105c8628839092217e42878511036a01f4047822d001908f65948c17077e2b4c1ef903b047a0db2862c59717322f5c20b86790dc617842b6887b10f23f4440088570bf214c416782d10386426607e831515fd1f560cd853b21311f4e0cd8c150a761ca460b46a1879a1a84391423d977e08f411b80bd15a60f348624785832636ba3bfc39905b21c6c32c836e8a771dfc0cd8a2b033e1f4c2e485cd0b4e16a45fb8bbf21662ca41db811b0a763e9471e8c13025210b403984411d2514ee5fb8b290de6046c1db819f07a62b4c43487810f0a1ef43ea903b0a751f4e0cd8a2b033e1dfc8598b29076e1f4a840c37307121c6c3458a928fa728ac2cd8bd70d121c6c840837307321f4c57f87b3218f1b9c1a782d12187041417c477f833628ac0cd90c30b9a169c2d48bbf17ee067c3bf8fa5182610b48598b29076e046c7498e3d0886009c09550c5815636ba3bfc19b2186169c2d48bbf182a0e345fb856d07a20f4c5948ad310d21e043bf88050e822f5c59486f302361b7c28587150a7a19dc214842d181a18846094fd7876e3f5a861c19b182a429e39a8c06a133301c3978c16a1033e6c38d8ad320770dcc1cc839b15fe2a4c1a7903aa0671b7c819501586da197c3934a8185be0f441b5481b8cf24262321c75b0ed1066e0cd9080865f01ac165419b833615b480a8597214e066c197856d102a1d1443e908f077e190c540839902aa287c40d86eb16521c8c16f86a1135a41f61e78bcf846e0dc2540cbcf0e0a3ce438d865902aa0dbc5098a1f14760b3c37585e10dc6215a363c4710921190e3a2887d0ada066c19790150b2e423c1df88170e1216945408399073641f43828155115622a44fb8a031322190c34f868116521c8c16f86c720563d141b883cf135943063188a3aa17f04142984a819e7241f43f7871b0cb219b43458a811e6e2ca47d0c2df06dd2a065018bb516fa2f0c7d08a80a17b3f342ac5015865e055480a8a48a1133eec2cd50158e5e28d240dc64314910cbe0cd856d065e17242d385a92166422440a87bd16520edc40d839902aa287c4e08fd782361bcc85d481ba11220543de8155143e046c379853a865f42cc0cd832f02aa1e1c0d587090ada166c844868908ea1aac7cd87270e3626b41cd8367058a264433582b1192d14ee37d871b069a196419682cf06dd0cbe0aa8b29102a20143de88170fd60edc40d85ab0d56287c289811b0de614f429d84290aa23e6c37d86f7135a0d34312832f0c26))) (q (q (ReplayFast.packedGroup 6 0x221e444888b00ed2216442888700ed439e3458718a1cb0c8c64150e380c601940d850e18292045a86fc46301c212942834bed8bce17a45f48bf10c4e2fb286ec5e70bd2018402f8638a17b42f462b817318f942f60bb817b187941de4d186fca0a7038479b4eb99a221af46704eb78e5a28d24d8c15100ee08844d849ab93563ee437d49b1843a09da4d7c21d03b926b64d68c9907f6325a4d6c3fd07fe332a4d5c9a11e7d26a61cd89a7934e277c0aa8b5e934f054c0ac8a24934b08941ae49a38bce17a403980710c71268603680e301ba217a4cfc0e70a0926761ae8319217a04723a8c7510aa9266e3438600932f1014211497b8fbe203a42dc21703f106e60dc81d8907f037c7a048278c46414c30e48198c12087c30048038d1a09ea3f8c0df01ce12e23cec0e520ed1d560718fb88d8b105c36246c187321c6a35ac5e310b519b633689ac8d63050c094466d8e6e1ccc4d38243135d17d615c8252892720ec3cf42fd90721e72121c6c120ae26744d082fd0ada2694382850d08e2090c38d83730926104c20b89a90c0218242b589ad0c4a18c40e18817102a1d1433989ab0f46208c3d985e30d2620e42fa899b045225ec1ce899705a620fc17b86ef069a3d4c4d145f58ce60dcc845897b0572096424286be8927415c4ce84930ce626b2249c9ad20ae267417e89a508e22684286856d0ad6205c3f7848d09d2267c39685a91361091e7e888168487268482b899d0d0626a420b89ad0d1625ec17e87170cda269423887050ada1b0429682c50bc2200c12385f90bea090c35886b71076124a123c8270fc21fc424684910d6a091c3aa48039d961ae435e86c58bea12343f888268a5b109c2338f2685fb268482b899d0d821c6438e86510cda1a2c341837312f626a44d6841705fa0e644cd82c5057214b44cc8fe905aa0eb43e587c91fa21ef42fa86250c4e26ac30f86f70df2078c2af834d13461bcc195452d934226744d4841706a6411c21386c51dc10bf64d0899d1352105c4bd86c1132e072c2fc88271052200c3db82fd0aa2157c4d1850b0a5a1b162bb89a48d87087c0f042fd8dee0bf4233842685fb1bdc37d834d044a0bf40f08eb90a463ada360c6c113521b8c4d046c18d82437c4d746c18d82267486e9057134d1b064d690df135e1a0c3398f390e3226842b686e7134a265c2388399073a266c4bd82290d821cb44d846c1a1ba269c36086950b52267a360c6c30d821b1440c50df8dbe268286ec7371359436e38590d985ae1b6a86bc22906c543560dc81f49f7f053c7b6c0e5035d21de1a98f6c8f831a1c43b43318c26079c41987c106610cfe8688145024a3efc2a0833f0db5434e7b890ac88170a1c0f4407d887e10ec205807ca1a303e407b86daa19f01fc06a8f41013e303405a90cd88ea1abc47250cb81ae069a864c52701d6042a862c6230c7112fe25f8657096d42b60a3811083d7183c0f550998f2a07a4840c27f016941f601680cd0e7d41c632c86690975025e0b980969f6b072420d4f9f8fd21dda7b2c527080610627abc46b1f693d1607385069e6f12a42834f3381c21412197c071065d3c9616582211d23088c37f48ef88c21102474c6510cba12ea472c68d21391e4e3e7876c8ecf01d403685048bf711343a7434385ae0d0a27bc6a903e6187a251c68b0e3d0d2624c84ab0cd506ee1048031007e04cc7be410d827603ac29b811c800f11140dd8e750692039c74a8449089e3a4c7488405083e043474b80070b9211140868e97037639d41a480e71d2a113c74884571d36112474984050946037c25d85430815128e2fd8422800f06ec73a834901ce3a542248e93021a3a5c00384450a8615a21a4c3491d22111c2278e931d2a3d641a48e91089e3a5408685cf1d2d0d260dd8e75000e00ec1a48e950892115c7498e9b04463d521a4c03b037639d400384450ece13dc1118077009239bc222810d1d2e00740238e3d1d32107c25185cf0e321bd41a48e81064623940248047069a0c8c1a488e90b0a23ba27bc10d1d2e001c2228f65080a13dc3c94daf899a02e23c9c4451e651d9e0868e97088a1754376c4a10a0d185e25280e10046027a0ddc10d1d2e001c22281bb1d363d9422b84531d2a3a44202841f09ef150c2b484f7087512560de81dc800b041c0028090839f0cd436d41bb821a3c9474b410d88aa112c74a8e93021a036c6d781bb0996073a0ddc4551d2a04340708d4501b636bc0738e7500da1144748844b1d26101422c8e9b088a327c6508481092a128c27c843d0c16185c30c866b1cde06ec37681b31cd6190e2ff8422837709041258e6b0bfe06ec0ed410d8ece38f42288e9108963a4c202804b08aa3a5422c8e9b000e111464f8ca110c6086410f8225044639bc7358e811cea06cc19181d10902129424a84a31a8a092c3218daf099a10f430b810d0cd5190e0288057050601e432181e8839f116474d84511d22112c7498405088a10842ff8e6b0bde115474a8057087a1404305861901c2039c7378d451cea06cc14181ce8ecf111422a8e9508963a4c2288e91080a10da0e7c24b03d61e4c0e746ed80a2015c141807903d6190e04a87570f2d10de26580558a9a10ea003c055000e3a5c2258e9308aa3a5403584451ead0746265850080ab001c74b84511d22112c749840508aa3a5422c8e9b00ae) (ReplayFast.packedGroup 6 0x3b2c293917b10ca0bac864876d1022464c2ac517ba2f2392c013843d09ba464230dc63503fa00940a88149029a3b447018e730c36465c2e28ebd232a45ea8cbc61903f146560138643220a3b2a30dc35b0c6a07f40128cd31daa082c1028ead1d7a07640ee899b03f207d4343822f0c3645aa8c9d1791c96009c29991332323064c6e1461b84f2127430d518783ea3af231ac6351d5a07fc8c34fb580ae014c86485271f69463e765918d88ce108a8c5c6431d954626230843e8c6b18d476a8205230f3af419b8ec922f20654725499b83b2266c0ee518582ce356406e9183895e027a31ac353199e334c7b88e0305c645e472581fd004a07742ff86db1d96145c31a814d133b061c7394635a2f2392c02b805303fa03a401386310dea18d4768843f0a4e3b3429b899c928f00640088463128d460620c8d5922ff12048bec0dd013d45ee0ff8eaca2bf457c6e15179999e334c8685177816e370a8bac481090a45ce04f8d58a2e307e475e516f8a4e45b620f8ecaa2d7101422d841ea2d303342428092a2cf01ec0495165889210ba8b1c22500ed45862d685af0d561c9a8afc2a11d9145768688124a2b735644458dc2a2b3117c21d5157999e334c0c69155a19e370a06ac07f01aa027a8a9c4a5013d0cce19986daa2a3087c7aa45fb808617ea8a7c2d91ed54536008801900ed452e007801700ed45267b8811086030c0436d514780d601b419982ff06b94516868913aa287101c210482d90aa20b430a4dff88d2132c6ff51419ee2044a828c4af083d020e021840320a1020604080830cd544fe23481450a8a15a2321c4670c8506e610981b8a24b00bc8924fc3805e04ec22a9124812b01e424280949f8303547a04847806a037403b44c98992134c33543af86ea0ebc4234ba3873a128a5c3c40908492e0626f8ba31f8616142c48b8089bf3f045d144d7970e135c26f85930b1e27c226fc4d7141616545c044d78b0215e42be89ec8537135c26f866a85230a4414d866a84b3111403787db1eca120404f425184a2190412c513d8b9a06a289dc1450a8a049289cc79b03d944de2a580f9024944d60a58110a267137421d4f2d80de3cb2898c45b09ba416279ac0e71e69447e0af81631a51040634581010e35338e0b1911e9997332c66783f919c5025e064809699970fbc1f98ccaa257198c895512f86a626ba896cb2d075a2dba895c27b10fe09e2894c4571a0e113c688512785e61baa892cf7d0ed20422891c0d5224301fc05a511f82c2312a88ec039006a09ea88dc0c9223301ec048487f8bce17b443f511781a603146345115827e03c40885113828e06c2888c32315c9443e03881d5022d4436254809ea21700cc0188cb688af115c2298d009f6706cc7d951098c1e33b2883c16302be31ca002c74f0e961d643b28004a1f700bc0198c76a1f30364874c2970595324600b805b013d31b618589ae8393117c8744101839204043458bc38b921c625dac15f19452d365e18b7d082e2ed20e4d0fb073a43e408085b70736415c87086f7044a07245a6818718da062c4218c74969b2d3411281871922062c4218cfca20b057c8814b4d844a179c2f5842502be440c1f58cf91086061c64541c98dee43842f385eb084a32a46518c6f0a4e2d340e4910381da3f2a0e4c5e70bd61094651845121c231bc09d85270aba20343b2880f135e324c11287d302ce03b4620810b04ce072464b83e9193e210c641803f1efa02fc062809f00fe317a5a6c5e7141e2f540ab8b4c8d77343c35d8cdea20305040d349a180c6268287fcc750a4e33e287ec147022d43ee080868b0b9a1c6287cc1010d161c642e486faa1ef11243a549af8bce17b44d750f58a061ec2879c01f013d43c62f88ca2a1c71f7c3b94c8d808600fc6464f7b8daa17a42f5854f1853132c21e4889911230a2297cf7b0a5d3ff68788ca29353328c2938ca891171344606410193520e742f385ed0d160404037806d00c626844d881dd0dee26ac4458f3721c643ac8778ffd21e3171c68050ef8b8e34427fec5e71ff943b639b8a3aa1d7171c65d50e38bce32bc6498ca31ffb1cdc2f88a3a9e6f179c2f58422911726ac03189a100de26c40d28caf0e6e222a4d5c06300da0384073885e911714ec03189a118de179c2f6806d03ba324c03790e91ffa3294653806f0cb619842f385eb01aa026c62f84e30842130c65185f117850406345839d1352439c445810113623d5c23689ab034a30a665385c1195126ae4d8839d135526c62f385e910623e644d649ab8cb62c24393873713461b5403a9047209a3d5c236835d1086153c4288a1f14263c942a989b11951040644586f70a7604040d189aa96131cdc32349b187fe171c66d49ab8dee1be432d85e9195e1cdc3978a41149226ac3938c2900ea085c87490e31929040637b86f90cc617a40d28caf18de1cdc397802f1356325c1f4820f193e30a403a805f00ce085c4d88c951e6e0104653845701a643a4652860f161218b408088370e9943a62f485eb0a8610fa614ccaf0df21bdc0a886630bce17a42f681dd201a324c13b8337006a32546148077009625a4871c60f194930a62f385e9209a11946528ca30c1e17c461449ab995e1be437b81510bce098c1108c93059640344288971185e25cc2f8807708ca328a445d0e3135522262e285c71a19)) (q (ReplayFast.packedGroup 6 0x2840a685c51ce504e6701807d001603a4084876d1022025400c8ccf19a63f1c05090d11c9617140fe8e73029a211a050ce031d5a3b0418b82f11371025670181391ab206ec0058e0301d200640088109014202fc02880c9019a03047398ecf1b8611ac04a80771da205043b585171d991dae725876d102214dc2ac4517803e12be26680b6814335640dd800b01d2380c0908057004e449422284af09020284228916c8143380c0058d59037612bc240812101d2015c8928445004e3b448b68027088e113c0508ecc895f03a408487690eb6459a0ddc1210016380c0178057004e06ec768813b0a4e148c7658ed308ce107c24084a11d9e033422a874b0eae459a090c03f0242392a0ddc00b00fa3ab47018ccf19a606ec1a8d0d11c9506ee236805701d2009408c812f0dea3b0417881070ed21dac3e1835106323e7c8128e7f232e06ec04a8ecd08923b3a005ce030016145c25781671ab11f3e6678cd30db512be00f801901ba027c3c88ed10a4e148c76584af1da51e4623687e48a2f057c739427d8dea39fa108c52722de12bc765400b9c0608442178e4b001639cc0b991571ab1002e701821100fa002c756427384e6196413e400b885e392c0978057003e00640b3816b1ab23b4c42380dd1e82027c2549185029e053412084811d9e3b2c7688ec10faa0bc486487690f221f7c0e6800b083110be00c815f02ce39cc6ac8141108d0846037844508c211ac23684671d9a3b3c7688ecb027608420fec46d1da2119c76584611d9a100c2358ecf088a01bc00f853703fa1f8c8b2825f8982130c8bb4211805e015c00f8ccf19a6059c6ac90cf013e370c24080c7010504e609d81391da21bd47604121804a009c021804104223b3475e812108c2186421f4259a2aa3562108c04300823b348cb8ebc80fb01f40e8d1791c9501f601382111d9a0964765807d08a2113c76880a19bfe3b3a04ac14f01ca453203ec2111d9a096476584611c0604bc01f802f00ae0064012807d03a201ac05f874f0eb21bd40508e73108e039406b8d591d9e370c04a82410a2e07620e8c0111eaa053c73980a188c2009c2a191330312370a03ec2111d9a096476584611c060094768842f0bde02840ec87cf0bfa17bc2938461025e00fc0178057003e009c6678cd303a210743ee880d0e961f6c12f809f00fa14cc2ac47db9ab209e406680c1045e3b3c6d78dc283a3118400f8481013e356424281d11d9d1f3e293812f007e00bc02b80e9003202fc02c912510221f3c20e87db1ce605cc6ac80e11d9e170c2ae47db80d6211c0728d590ee7121476740a1885e17bc70182111d9a09647658527025e00fc0178057003e004417582dd03ae432418887690fbe3df420e80bf09023d54050814d1ab20324739442f84223b3412c8ecb1c0604bc01f802f00ae00940ee82eb05ba43243b48f7d0622004405f8f55004a0d6c0ee42119c06009c3b982111da2462c054c537025e00fc0178057003e00942018527085e432417581dd0bde106c3ed87dd0fc602a43a5442f8a6e00fc02b801f0ec61da43f18f7d015310bc05f84c1015245da108c773042200947bb81dd05ba3dc27cfc319023200640088025017e01dc0a8814f1d824094739831f03ea030c8af4f7786320464012863103f21bd48124773888e096476542119c0604bc01f802f00ae0844768846d04b23b2c20186f50ee645ec02c87cf1eee17bc20d852b1da617247cf85689eef00947bb81dca2f7007c00c8011017e01dc0a78e7301a2030c76790e39b86134405b4f9f829e39fa3b9c46d007e015c0748019002214cc08e87731efa02fc2b180769eef0b7470182111da23dc637a83108c6b04747cf843084b3009c3214211804a009c8c5810d0ee21d940978635219217bc17581dc83fb04bc01f8057003e11ac2338ecf1d9641f412c8d5880af333c6698f7100ae3b041018ebd03fa009410881f903ee015c76082031d7a45e47258ccf19a63ddc15091908c6b149c201810d21c6106a108c0571d82082475682111daa00940fe86350c6207723f2c14f108d18d602b851785ba0c4202bd1791c96009c28b8ecd0fca0bac16e863522f6380c18a86431d96015c37a8ed0a2f71f9416e8ccf19a603d436d40578a6e015c02990c90a4e21963b688110ab118d628b8635004a21928b5c01f1e811f9628b863503fa00943f28ed5041608147568ebd03ba3ed631081f88fcb145c766863522f2392c02b81fd004a009c6678cd30dea3b4429b87e50bde3ed40fc8ebd03fe3ab43218ecb08063dc4701852708361f6c3f1876f08620794086497b92f615527dac6350c411f968bc8e4b03fa00940138ccf19a6077475681ff1d7a07e43058f711c06463c20180570a6e10c43f287650fba3ed2432c1fd1daa081475e861b83f23de430e451783fa18d401288651daa081475e81f504163ab430d8ccf19a63dc428b81d903ba266c343822f08b645ac13c809b2299145e70181fd0c6a00944328ed5040a3af40fa820b1d5a186c8bc8e4b004e333c66982eb0602145c8c98ed108be45ea8c9d1791c96015c029919300de116c22e8ecb1d9e149c864876d102215742e181a71ce5464e8bc8e4b03fa009c8bdd14d087602c48c848658c6a45e4725805700a607f40088025004e333c66984610dea465c7b88ed11d7a380c0ff8ead0c86) (ReplayFast.packedGroup 6 0x1540a080a900163b5409c8ed108b20254701805701d2007c00c8011224a0424021803d0002000c3b48ecd1b861d6c3ef80d700ee116c765916923010156054807d00163b5409c8ed1012a380c0748e7302be030c76785c300aa3f2c765405582be116402b80e900aa4494021803d1d9a370c2a6913080ab170c0178057003e0154037845b1d9a097c35b8f2280ab148c76985c302be11640178057004e45bc10884811ab201ec04987590eba17ec3ff8ecd09e2130402a40c39c0601f4739815f0152002c76a81391da2116404a802f00ae03a401380c31ab201ec0648463023e1d2c8928757083645ba08fc0190022009c021803d1d9a370c26680db0876047c03b40c9815201f40058ed502723b4422c80951c06015c07480271d96149c89280431d9a117421b40c39c0639cc0af80a900163b5409c8ed108b2025402b80e9003e03840618ecb0a4e4494021803d1d9a12bc6e140c381c21562054c0bf00fa006400880a900ee050473980d1018603248ad8ece8153333c66980a904b23b3a054c073003e02a46ac80bf1116370c0618e7303fb174c0d440a9817e0304871407d80163b5409c8ed108b20254701805701d2009c725803f015201f47658527224a07f429985371d9a0d4422e8ecf019a031c6ac8dc309ba30320fec459086501f60548e4b007e002c76a81391da2116404a8e03005e015c18d807d1ce610743b581fc883b116420e831b007e126220ec31b007e00bc02b84631d9e034420e44998a463b4c22c802f00ae009c8b782110942356476780c9083b170c192cf7d101e156a18dc03f005e015c07480270a6614dc766845b08760d4426084cb0e9e449476787fb0aa645bc24084f080fb02a40058ed502723b4422c80951c0603a400f807d1ab203748c18ed30a4610ca03ec07d1d9a116c0548e4b007e002c76a81391da2116404a8e03005e015c074802706363b040a6914d017e035c3a591251b861d5c20e431b9d9a116c22c802f00ae03a40138cd1199a10cc294851d22de108c2f7831b0a463b3c2508ed2863700fc066907d0e9a1dbc41b811d0c5618bc18d8323064a1a4c416443390ca042203ec0a91c9600fc0058ed502723b4422c80951c06015c074801f004e126403e810d0ee21dbc3b281090a463b4c8c18d5920fa3b3c23184a122dd01f6701800b1daa025409c8ed11c9600fc054849908b200bc02b80250632145c2568d5900fa370c2ac8ecf0986031c21987e900b1156600f915280fb00940058ed50632145c05481391da2116404a8e0301d21564812807d06ba0bac606810709821d8c3f184328ab30c640058429004a186a256c02500163b5418c85170152392c09c8ed1012a380c2ac81f5095a03340608ecf1b86251c150814d1d920c7c76044ad807e126422c802f00ae03a400f85fb0e7e44943ac87e30a4610cc76984c1095a45da2acc3190152392c01f800b1daa04e47688459012a380c017805701d2409403e894706ba3b3c17580cd2061145e305860f22e112b603c8093090217342cd449988b200bc02b80e9004e01bc05f80dd01ae17ec8928d591b861d6420ed16f00f2106e24080928153392c01f800b1daa04e47688459012a380c017805701d2009420e8ecd0a6e057c73980a91d96126405f80dd01ae03942fd873f1ab2370c76787610fc61dbc26180ad0866047413f860f0632461a054c1391da214dc0058ed508b202547018527080602a475685f108361f7440685588933380c00f84991d9e118c8a98d5903023b4c2ec86ec8933002c76a81391da20254701801f0a2e01cc2568d592306126476944ad80163b5409c8ed1029a3b04039803f08b20254701802f00ae03a40128027199e334c066818120fa3df4769876f101e04742ac831900fa0c7c8b78f7903ea3b2424d84ad053a19aa28bc03f08b200bc02b801f0f22148c76991831ab203347be880f035216dc2ad441d9c96007c28b806f08ba116c7678ecb22ea1db409c8ed11c06149c01f800b1daa116404a802f00ae00947be874b0ed21f7486481dd883a0bac2f785f103ba3ab23c8c03f005e1dac3c88e728ed703443b54791807e00bc3b687510b6e06a23b6cccf19a6096606680c704b1145e701815f0a2e39ca3b5c5c30ea1145e28b85331c9612642ab8ed2893300fc0058ed502723b4422c80951c0600bc02b80e9003e00640128ccf19a6148c0c08d59219e211c06e8dc31e82027c2ac880b101e1dbc7be811d018e0c6403e8ecf1ef207d424c88e48a2f392c01f800b1daa04e47688459012a380c0178057003e009c21d84c10a2e1d3c3fd84cb22663b3c6e181891ce6155c76981810b7235648bf84f08aaf17340d54517804e0d4621d84cb22663b3c0638dc283fb07f4767427d81c244320fec01f0312370c26880db016d06ee30781ee8273333c6698351133a04862e881aa8143117c0a7854320690256701812f03a1002e7018019012a002c09b813b1ce61e44768407d82820534812400b812a380c013800b00fa3b4429385231d963b4c233905080fb006403e400b812a00640058ed100fb1e4413e400b801603a470181090eda204404a802702723b2c233807d0aba155c22584550a663b347679189094a18c4210407d82723b2c04a81210016380c02b80e90b6e01f47e190df1d9d01f609c8ecb00fa002c00c80bf10c6)))) (q (q (ReplayFast.packedGroup 6 0x40d632f827885c70b841715031833e28e2817c3b32259145e3458516a05727cc20b8a30907b0c0c36d464b8f8e192c41e480f807200dc18a413f827e203a812ce751c9a06346e24b05856242e256bca5515320ac456b4a9b960a2ba41c38b6c8faf2a6c3eb49df871a277a582c37b06ea2c1254dc37b06ee2a6a409c70b0d5a204a7dacfb506e1404605a84e2a0133764730818d1d313fb623a84b894ab0ae415b8a5486d30b7c1e8839b06d13f2e2b78f8c8c3b1a9430e4fc78d16040484e4f2b88ca109a12fcf2b04bd3f0e34186089f8300ec01c8608880f08bc203476b8a1a1daa7dfc05b005520e62f1869b08e620e27dac2310751192e32586cb06c53ea60ac8153145d3e7e88a88769d8f0f8c7634f978af2164c5174f8382ce352a7bec10511c13dde87f8cfc95432a7c3138aa09ee311bc41c4aab8092012c3114a5d95560ac452e43e387c63b623fcc7f909e10f861f083f91d31181634286049edf01ac8794f67804e00a47f64f2f8e0e0b547f486f31e5d1ace20b86e30bc211c42bb86731fa21fbc41c8f750d6612321f1c3e31cf51fde2938ea88f83045470146c78aee1b1a171c2e3005507ce0f983468c171a9430f451d885a1fdc30541d7845e101c346822f0bce41b40eb851c880f179c343906d080e1f027b2c039006a09ca79ac37906ee264a791c4091e451f0683687c11e47119c20f4ed787620eec55f4ed5811e1a0412a4ed380e201ac1614ecd84620b641cb836e9d830e5c7b74e218a563882258ce0d02ce358a24ec49d096219aa5e7c3d3179d3af6197897a9d5b3f443f790369c0b020404f4407880e19aa6ffc0df01492966328865d0969239652c88e49b5f18c430f41c5879e0712669d06506d533460c38e7a8c4318c431086078c06181c22d84050d0a107a666c06f00e6069a52cc16b14b12f4e76c8e050a463b5a5c1d011201205dc0bd8d2a94b305946f748e59cf6057c706487191ca21c455249b99c26059c6b340f5870603d24d5c627186d2686082819f1bdd267632f86630cd2412a092c1450249265e78e897b81c6069a4a3c2230599239615c82b115bd222e2c8857b173921d68528b0e90e30adc52c4865804602da42fc2e506e121167cb81f6906f0edc1dd8aae903319d412a46158d3610b43fb861483b3182440c81d88fd71fac30a482d86560a2440fc7ad0f7d203e07881248fff1a8c15882270fd113f601c8067006e01947a3831689f713f427d47e988e6421414547e587060ac43efc227203917d60e582290be91f76230843a89270acc113849304a91f6e3d388708fab0b4c1be90d68f9f178c416431b88a20c6a219c13b0865020e22380828f871c348154791809640ba3bcc47110e91dbe386914e8153081405443318de20cc23b6c50d1f051dae37190488ec7194c42f47618d4a209a256c13509591d760ff91268ea7112c7b2474d826a4322391c467207517963999096836f17940db46ed8bca1d4a132c0df04c91bae2688fda828311e40a046b58b9e44fa353c1ff0dd518be32989a08c57194c4d5461b8ca644aa308c16122350d0e1a983428c171a6c35a40ad818202b2300c21b0d4d17ee0a187228b87085442245b98442207a2cac07f1f81084e10990d48ae7119479b455988b641622a9c0391ecd0b6e16e82da8a531cb45f2451d91ca127413b4517873a1c6a27bc2211f51099610d82650599132e0a4914886a316e41a844b781c2029217cc37505f112be22e84cb088112b629b80ef0239126630081da889f1abc271443781da04ec0b58778885f176c7df429f853e19aa212c14b0016044220ec0e70599106e0798a2514161614516441984463cd216dc2db00550be616983af21ea0be21a8c44f0a42120c18dc97b08310aae386906685470364043425f88de123212cc45d087908ce0a381a684230aac32f82a283d718c427b411f823e12d20eed06b0975074625b84bb0d0a265a0e2c2df207903ce079856f0aea15cc50a41bb944a2f4c2c98c08828302641198088827316542c98b82823f1a347a084be821310b4313861081eb072c75640f381e628dc2bc8a0c81e716042bd8be28193050c19c8122818702dc09485a5035d000600081d0812b01e404a40a9850e06ea04ac0c1012500060c38e73000201f6038805780da069a02ac349013d002e00c8011029611a403b400388be01da000c00101ea03cc3e7400180ae03a400f80190022380c017800b1daa025409c8ed108b201f405480550282000476780e5128e01dc765845d0a4e3b340218083224a12040b39172800301f402a814102723b4470180010a4e3b2c0018043007a3b346e1845b01ae4532001c01f1c06015409c8ed10002149c76585231da64614054800b1daa116404a802f00ae009c3a58757000601bc06e916f1ab212048b340039c0603a400f807d00aa04e476880010a4e3b2c2918ed3230a02540058ed508b2015c054802f1efa1da408382eb0e961d5c39f8795028200640088025004e01dc8c1845b1ab23b3403d809301221204120842503b23ab417881c51d82000c0cb8dc3016a09fc0f58ebd06763ed2001c8431d91000602a80a900fa002c76a81391da2116404a8e03005e015c074801f004a333c6698001085e059c0b5806f1ab23b4c8be90cf230612046e18ecb007a3df43a587690fba0774085400180fa) (q (ReplayFast.packedGroup 6 0x179c2f48830a2bf179c2f4915588d620c25e1c1611785442e65d8c43090a32da878cc4f090e340240cc36f103119de6258ceb090a33ba2c7c6770b1d43266208c970496324a7dfc5ed0bd6018c7df4bed829a25ea177cc9319320bbc64d4bc382ce31ba54fc14f0df5151e65985f119ad10fe2f485eb0a8e10fa49eccb10be233122e1c6d70bd217b41a285c3127929168788c928c5f26ac618462b88da43120e3c5e70bd229143138a3e80af18bc399862f00ae17a42f3862b13461bd4112914f06a620c42358467153e198432981171786071c5f98b112192292c63c8c77070a1af420b8c7318e22ec42dc84b8838f015c2f485e70c560d4c3179155134608948a7883108d611842338117153e44bc0809057059a02940d38083194e0ffc66d40838d7a442c66c8cb319ae31c46238b0b0276149c0668485038e020a5e1cd0d18f61af48648cdd02020b325d5cd0919fe12146284a9f8c56015c2f385e91062119c1a9914f044a1bd44d1862f0bce2a7c550c73318612a7e2f38be902022a7c16682b919ba335c08b852718e118ae8aa80570c5e179c329835506a644bc39986f70c562f0c618462b8dee15cc3308653154232fc683862b04820ae40e58ce115f20b343f8841715e518ae37b85731a0e19843298b0b12f225d45f98aa71aea105c315915f17612c2e08090571516105c53e4aa18bd2189c5f68b0b186e040482b8aa117561d0c522515f8fe23ae28adcc710a4e335a8abcd1119b60ae455051558c5e1cdc02b85e722aa44bc1a9914f044a18bc60f8b070e663ed40808fe5059a0ae40e58cb2a2ab015c31785e70bd2455460f8c210c4e1ccc7da810106a644bc7f28b07039632fa8aac7370c5d454e0d789b0a29f179c2f4912d80de44b285cc5e90bd642e289fc5e90bce44fc37c4fe385722a2a550c5e70bd22a82665cccb193632641f68c969fbb179c2f682630436076a35dc6bb1a2918be02b914f0bce30bc1758057135e3f7437a8fe3020230e4524819f0c5e32bc64985f10bca328c2b28f368c5f18bc7ad4fe385d6179c6178aa50706072c65a83a90ca61c64524819f1926175e2eb81aa9fbb015c7ee8b750bce17a41aa83570dee18e4037846b034e22247f18c2480af179c2f486f91346015c37d4fdd9fba1be42f385e91346454c02bc46d0c72015c4d851538df63f767ee914f86a62c3a7eed1531fba0abc1a6914f0bce30bc1759155154a186c06f8a491eb6067c64d51539fba0abc1a6914f06be179c6178353161e454c8aac2d30dca08a40e5901d20060bda8a8ccbd0be234127eecfdd06be0d4c1cf835f22a1454e552915182020e8a7eec3531fb9453e1bb837b229d3f762f38c2f0cc6194c4d78b0f04ea0dd47ee8aa4a29f2a940808c38a27f1bec2368f98a26311b431c512d80da18e2895c7331491449e2348504a24b179c2f58caf0dea46344d44f7d9efa22c243ac87517e13f9639b8a9c9d53089c7f245c59d52171c2e28f189d533aa42e08ea4a2371ccc5f850c99622292c0828bf29f5711a47d5441ba19203cc20d858717b144366178737183d3ed6613873718710dae7da836aa1ff1ccc4b8452f8b0e14ba87ac6870c62180a879c2b105722342871c57515093bf6184835c9def0b8c36d4aab8d4a2aaa40fc1510ad1191601c9150842718c410940f181e21912001c04b00050a36417881f05191d2677b8e1b0a4e3bf21d7c3af0e921f927f1c00d0bb93f6634e82889f0b0e146f844c788e63cd47ec84c68dd3117421f432b8de20caa34cc6e90d310f0633c86dd0afa1c52144c3c11f0a079c7f18288a1bf087c0ed50d78102027286ac19f1ce90bb6176811496ef06ac6f84819903227a41c68b769deb00e401b831284271a9430e82130c3d386670c852b1de93ece0208fb28fff0eec3ff50c98b1a106a861c733169d42e6230843c9f171eb47c5425384ae032c12950ab9fa21922122c64d0489097e20b825ea00340042bc8f7ea14b143420b85770a611fae3f5853c8a3b1bbc28e50a38c4e3c4a83dd07b10553f3e07385008b1f163c3248fcf0e2942762bc8a26a0f73f6483d44918396425a122c24509212d8e41588170fde11c420b867921561daa4f1c9e302aa2d8a84bc82b048e206a842c45f087d3f2e23591628ef315fc340808f0ef114be7e581050a1a14ba0dfc1bf068d41f63fa84c69f6707fc7d9506b84c606e2834c0d90595419e86881228a83150436d506585ce0dc2089c0a3014a37fc11e801f00d6044c472505981be0b327bac385218508de11b90689e6b144c79d47af8f5e06e430f485f8e12436211dc23b10bd21ce1bd8f3490af179c155481b8dc6206a324c6e31ee918fe33d90a286570b541958f848c7714342bc86490e2a18ec31f8857102a21ca7b8ca4b0af63062303c0731ee1084e1098606a0a31a0c7e04fc78156376212fc46f04bd3dc6035850090db1d1c146486784560d8a40cc37906f6292a210c37906ea270a202c40508411f2633e8f708d5f1c2435747a981a61d2a1bfc22b06fe023c15983630e922062357c6af1f8d10d607b812a882310d4208432b83ce1f243de832a8c9321b443388570f521922825d0d102551fae3f58806a07f084410c903ea093154c1a34fe58cde0acc8518fe5203940f61cf8f38904b072c851882505f521164228346a0771c9c81bc6ab0b59) (ReplayFast.packedGroup 6 0x3f74300915f08a6313a215c5e70bd201bc215820508ad10ae05f833919f20c6402087970e9610fc683912f0dea32dc68181b308aa102c68080db18cd043618c8cc500821e5c3b8802f0dae1b442f48c8b025e03ac08e85330c8a335c100810d0f5201bc05f8b090f221d2c6338cff050610ac3bd410d825e03ac08e85330dae1b442f4807302a21e44681810d19fd2c2636b86d10bd201bc05f80db0f222c243a547a98f52061c65147a9835e17442e98d031a0211543d446458c8a319c06c818716633d6c6514645831a17065f68ca289fb0104102874a88a703f467584530442022c1fb8ca301c60d4c30d82cc88a73404110880d19d61b5c1fb8ca3029a038c1ae8f4709fa191422986f519fe340c2e0855b0a6614dc0948c8a88a7179c10e85e9088a114c22bc8311a0d114e2298457089a039c0018cfe964f038c59381a7069a2cbe0a786fc964f179c2f48f99069a411258fd12118cd2c2e06680c11a02319c0228418961334042248cfe887f1114229844d087e33fa188c6d71fba0c4443f4aad84ce0b1241fc07f107d2a8603f809c953b04dc08349ab8f2233fa4d4c203064607a21dcc3b915591ff63fe8187031231724bbc04500920ab2431c1010cdd1b7618983a8800b001436e48618cc2194c3f884b922960272002c005227d20862f485ed042a07e22f9c5f3193120660d190308467035c11947fd9906064c62f46dd800a1be48a789a3034e26b2367c55f025119be8a789468c5f053c7f545f78bd217b410c81f88be7439464a405780e601d41ae400580ae3cdc02b80051e4d177e2ef8d088baf175c65245df9a22183c66445d7992a183c657445388a61164681458f82923bf22a3c5e90bda216a292c43d19fd071e67f85f11971020e6278c550a4e30f202bc00500ae1b5c36885e70bd217b40418f3d135e0c1c185821d03b604048b286f70aca157c29a8791038e341c640852b0b9234520e3c5e90a4a071c8848cc28a4b30d43998c36838f071c292838d187114963998524838f071c52445258bce17a4317451f84421072277c9a918dd079618490e08107001433085e70ca6020c0f282210a3e25c44b985250a8e1bdc2778d750e1e446c3f8858e8a8f179c617897312e217a461a80570bda07e433086d70da2194c49e860f0dee35d42b2855f01ce037c3f8879117562eba292c51f184a179c61781e5000a1bdc0a88f731612069428d451f83ca088400286610bce194c2f4851f0e661cdc8868fb51842040438d8627059a3f942dc87f118b628e40478ba48a3f1b5c0f280050dee159436885e90abe1e440a880570bda08840fc85e70e6613bc35b851f199232ec6848d010c1e17c4616451f8bce194c2f480e70baa259438c89aa89df001437b805703ca08848068083197e33dc2dc83091902173c62d8d070dee157c02b86610bbe179c32984b91a22121458f8bb1174e2e245ca86c1161617cc28f8f2f1675079600286f709de001429283ff0bce0794617851b0a8e30e42e885e48a8f194c2eb871883cb194c35e873703ca0ae48ab87190baa2a72292c5e70ca633842a38c2f221a1ccc35b86f71862336c2ea871889df00142f381010dee13bc6708547154230ba277c1510202198c3298277000a0d342f383ff03ca25cc6178c390bca15942af85351806142c2778b0f06b2211c28dca45195d13be0808c390e02179c61786dd00ae2cbc2f48c350de2177c16886cf0f6e3dd452441e587fe1ccc35e86b91f6a34442ed8cae81070dcc36b86530e36198c40c40058cc61b5c32980830e36206411286f521ba453c4d188630bce17a4418904d00ae020c00281e519e233ac29085250a3633b4329871b0daa198c36b911506de153c644853717fe2d745938c050de20b541d6886083cb194c38d8534800b194c041871b044a015c4d1835d05d6179c2f4883108d6111486e914f10c61bd42f686250dae3d1c0ed8535000a0794399838d149107966788ceb0a4e31ca002c1c30ca61c6c02b85e70bd230e46188c37166219bc37186f10bee20843f087fd109a3e440f2800504ca449435e8fe2800b17a461b86930bce30c43378977048243ec33086630ca609e425c82af17621afc20b867709de340c63b8c4f027605fc0024083844a015c4d1835d05d6179c2f4883108d6111486e914f10c61bd42f681f90c4a1984329837306120c1c04182cd0b72090408084b90a6a163c5f9873322162ec22c7cc2f18722ebc371858e97e7179c3998c311762105c6818d0121f6179c6188bb109de105c6628c7702763eca29ad11b17e5020e86e914f044a268c431853500ae0d7418483070bce17a4418904d08d61bd460f8fe30d7a3374892911b17d22fcc041915b8202415c0524fe39a1a340463c8cdb0a4e446c7f1810117e5307e86e914f044a268c43186f517e2307c892d15b19b9307e5f8862507fe307c660d14f1eb5309e25c85a0983f4494637495799ae254e1ff8ca28a6b179c2f4883108d611148b48955229e08944d18f5512b2218c6128057165a307c610895712a61bd42f681f90bbe194c1ae8c2721be2a7416682b919ae33646608cdb1966337479f85f303ca1ccc64b8fb5027a0344360832516de14d47974c27a2d204042f28c26a2db050c8a680c8a2d31bd42f485e722d2455444451698bce17a4418806f1e7d45962f28fb4a2c7))) (q (q (ReplayFast.packedGroup 6 0x14960af8c7c89fb344c0bb8c7a88af0594229c16319e5113629b8750887f010c0208cc6868b1b5c2f485ed03ee07e41508344886f179c2f681db043a1be2215c2251ed1102e35b8eb88677179c2f48f98855f0cec2a342058e26326a0ffc0dd0ba23ee20f4c1471e8506766378cab03023102074c05d12f500be0178573005e3cdc23386f680a7130c29b8b78805f00bc63b9115191603a402981870ba6328a074c0e90ca6198425a8d05024f1c6426b40e980a603a42e68ca281d3014c2e48bfd19ca00bc63b83f703ca33aa061c045211902b625485a280a702b40178c770ca607a4651805301d21c6a029c59d03fe014a056c12700a600bc63b865b0ca6030c37b86fb044a02b40ce859f02021c6c184858f216a0e7a056c0c30df600bc63b86610ca612d4056859c83ff03cc68240c383fe04040178c770cc2194c38c91350b36007c25c8f41229e030a0ffc0530cc2194c2ce8d05096a137a0f4c1471ed906763298d050e3203ca093c005005e31dc394872d0e5e308c08080c3229e268c33781b112ad030e37c8653015b079438d4053815a34142ce8653024e0674651871b0202030c0178c770612014a0cec101024e26240178c77028e07a462781b10bce17b403680e303b6335c1258cb6824f02b46828127033a328c2cd802f03fe31da0cec101033a05846278ffd02ff12a425b4127820200bc63b8a8f02fe313c0478b9703fe328c0bc812683ff1984329814703db1e740d8417f820200bc63b817f194607a606e8f41003e42b20bfc163024f33ac0178c7701d3079402940ad815a03a40dd4107945a16244f840fd8b1616345cd40e9815a106a067c6530e31030e4c485e7144e17b44dd81df039632da056c6530ada1c62050c5e90bd61ba204bc14701ba06c203cc215052a3e52017c02f00f2328a017c02f19ca2c9c66b802f07f63392048c07b0196024203cc02f00a70ff4672402f80a6457c683802f0eae025c6278167014201e466b40a18196033c88c407980f2328c3128053029a1bdc2ed8f7280f3025c627816701da014c01787650eae04dc30880a1020e09040678ceb05d6335c11080e722be01e204bc09700a6038401787651e7e176c2ec8d03086e3412050c0ed005e1d940b4810705d60bcc4d78cb6812f014c07080ed005e1d946518bb5026e041c17589af196e0bcc675895319ae08848af826700f30b0c806832d073d014e04b8cd712a6014c7ad80dd189e06ac0c080c280a7053404b8cd7005e1e3c0298cc5015a1d5c05080cf012201e463380d181ae3d6a067c5e70bda0904125887b196d025e04b85c0818717346824097812e062463340b181da2a7204bc02f0f1e014c66280ad0eca01140588cb717da328c09b8097006a01fc7c780e9154233ac1798175020d025e0178bed19461d5c3308653189e12e406182410202025c87885a11a09030e06c8221059902c6110802f0eae179c2f689af03b618041838241189e33ac0bf9118815b34042f385ed01a6031c0668cd718ce313c5508601107e33ac65b82410eb900be01780538a8e0cec19b8c8b032a33e2017ccc500a6322c09781ff005e0104056874b017e33140298c8b025e07fc0178041015a1d2c3228cd7019e2cc2056c5e90bd6111405680b10dea341c2268c2919fd02c622286d70da217a4681844b1ef626aa056c1e91a0102a6110829706ba1a7c76683d680a7014c3af814301a233e405480b119ae02b407e8c4f0186319c14b80b5003e048a07ec0b119ae08840a1805301fa1b5c2f385ed0c0216e47a340c38ebe034467c80a90162335c06184450286014c6628041005e030409485611a0604ec09340c3815a08848b640ad8bd217ac03780d901ce037c6338d01189e02b426084c30a4902c60a18053198a0104017865b0cc617a42f582af040207b41538123003e102c061806f0162035c06d843d1946340467f813721ed030e029814301a233e4331865b055e07b41538123003e102c6628201008200bc0618ca3026e08143a540c38286014c331865b055e07b41538123003e030a205c0bf01a602dc2688d0083db07b405f80cb018a2c7c62741ed998a08040688cf90286014c020802f03da08143a581370276328c68186cf035d0816222843f1a0e08948b641ed998a050c029802f229e341c21f84fd0276340c2a281288153050c0298cc5008200bc13f80a919ae08041418c670246007c05a80bf01ae036c6518d01026e1d2c0f4c45522521bd4681410d8cb61c9a068c0a907d2335a054c14300a633140208835005e034468080a9021a340c09d8455024f07fc3a5410d9a02072437a8cff1a0e44a430782050d6e18b2068c1430442457c7ab80e70dee45342a28126815303440668ca301433d0c6274053998a043419c8cf906321e5c0f48053026e04ec6518d03014244ec67f801f01521bd468340a98152183c63381ef01ae42020f4c33919f20c643cb802f0bce17b421581ff08ae341c21f84fd03d206cc65b89af043a076c1838ec119d607b463380c50182114a0f6c5e90bd60d844f1860f19fe13742a6844283d3102c0f681e918ce183c13f80bb09ba33fa22bc42b067233e40a1831900821e5c112912f196e06cc20581e918ce09fc14080b519ae003c03f914b189e1114585874a88a7313c3008cd683ff179c2f681ff0402081465b8cd71a0e) (ReplayFast.packedGroup 6 0x41447b8e0707f60be2202c40508061cb445e851711b5101619d831b88061cb4485905706350cee201872d11520cec49544038e5a1ca44b64381890e3b721b0c039007618121a8c0c300c600d401c80670d1a08c41a2c2cb04ed0c9e2bc86df0cfa3dfc415431992ba06bc48541b38d0a1822061c0c30e521cb44b680c30e5a1cbc0d99057129506ce061872d063206cc19388a886330c64061872d121622a419dd05112ba105c01a803b0e860e2404788db1ad20e6447b832782ae24ea18cc31912550c6e397894a86331cb406141b391ee06cc45e43118bc23ef2177cdf902ce352215ac37b084109663c28e3c8187030c12c86ad0e4e0f4c0aa8159111d096612c889c84fb3e0c6fd42599f36054c47840c59d421fdc6fd40c384b2030c13e88c3018a0e6c4a182ad91f6055c458427d925e3df4458905112c623840328063006e00e40e587431226415c4aa81b1034a37b2136c68d04ed09664978063006a00ec03380c320a2145c4b188c3116225c416687370572255482b8913040b105c0478d5a83fb0e647fc41bb85ae3bd20d9c39b018906be3428fc0834313a4851410f8e6625d2079c4171e410316117868b2239030e87f89748153012402286690cba0ab204ac09509861fe2050c21908c2186431c405188b61012027c3bf07622b02005c6790d8900260058009034206ac64140098342002c6418009005e104c33086530ba6323c0638c5d01aa173425a400b801601442e9804e8107106c07981ba80a3002c0048051005e104c3308653096a08f406a810109ae343c0638c6a80a3002c2e6804f8356002a026d11718c6031c66d400b8012068436a86630dae179c2f6800b009e329c06380d318be325c03f8079009a16543008aa101f609041b7805121c2326c2e182ef0be62b8c1c089b2809f0684005870f001202fc36a86d70106006400f80fb1e82028464b80c3015211ac21582b50342002400580830daa1b5c07d80bf003e3d0438780a1192e031462f80c319260064054810f192a06cc12c8ca50482013c64c85f3135242643cd878d0eea1a9c25682eb0a7632a2054c1a1005e104c28d80a8821f11ac10c8f690689030e00f827d195609b410240a98342002400f827d1956179c05485930b022f52054ccab0e1e179c2a340a1803e09f4655802f0826179c2f686010b82027428d8c9b02e2151a041c0830011002e004800b010701343fe400b8106068400480bf005e104c36a86d7003e03ec7a0827d020232ac00580a108d202a428d833b01831bd44d640a1805e32a4188852101422f4429b8ca48017068400f827d195602fc7a08101005e09b48878c9b001605c46548521142902a62f38a3d181e15d42e78c1c8107068400480bf0cc61b5c65380c701a6317c64b80790b2a2a8464a810119360dbc3078c9f06960c9c1b08b1880a306846498079192a06cc02780bf0dae0bac187810f0d4e1e3484c84cd063202a464f404d806a17b42f580c28013020c06581fd06a206bc18880a10012336464380cb19ba14dc0d08c97017e444c065802f082631c48928167141100260d78351062202840fe8083034202fc01784130bce17a42e0831b00120c644108f3f190632a465785d7194a14dc5fd8a4518da2f0c50e4009863607f404180c1034202fc00480791e7e317a004c31b035e17041a88311014207f40d0804d00a2013c05f802f08ba3cfc6548c950bae32942018537086218d43f380092271117618d81fd034202fc79f8c82863706bc2e083510df90c4636a831b0a9d06be1a881fd0106032c06080cd034202fc01786d7194e323c6348cdb1a1a01e46648f3f19ce170c19181af028e31e418883130a4e32ec1788ae486a3117404180cd0342329c0fe835088bb02fc0fe8fb908b90d460a7835088bb11a404180cb0182068405f802f0826179c2f48c5f192e011412c85c100f2175c37c84f70072146c4ad41fd810607f42e780cd0342174465341fd8daa17a42f581fd0a9e1694826843c83fb020c0d081fd08ba191436785550ba6320a367c5d31951191601784130cc2194c2e584bc8aab16dc06580c103420134028802f0bce17a42e98c5f192e32942e08079080614dc2eb8431171e2fec3f184171016155222ec1fd010603340d0802f0826198432984b9194e323c6848d0d0a6e1734686802f1a1e110e244852116fd07f604180c1019a17a42f580a1088613746344083987e020c0fe8c50863711747bd41fd817e06540c98c4d1876096426e8c530176034c14b8c46810707f40178403187e0684620804d0826191461d86cf18a6034c6238079188a1d4437485b70b9a174462b808318aa120c29b831a8ea330f461f802f08261b5c0a6814f062231242e1808318860c4c17891108dd306841a88c408d9f068462085d3035519160d08c41017e031c0628c53188e174c0d885c1029a2cba0fecc3f034231040fe853718aa17440d08c41028e0d4605f81ae83fb00bc20181fd18a606846208147009a02fc017864518ae0d447fd8c548c8b051c89e41fd834231040a380bf03f9183e03f8644899b013c05f8327213109662668258838f00bc20981c70c1e24f212cc5e90bd60962322c29701691706235833a887f10fc1578c8c8b3f196c33185e90bda085c0fb81f91ec20cdc073905c8b1b290c50885791451151e507909d1479)) (q (ReplayFast.packedGroup 6 0x55445141bb92e625640dd8045009616c40dc871883771cc44bc41b98ca2195c27141b18322066472141af9056091c324410f828644dc0e79066821304246be844b1aed042622484551af103d67a884e10545030e0078fca81730e1c1c5897c80d3052c8a4406786a60b7c8508313072e154a032cbe903961b9433d82d304520df4032863f104a20a43d3825702ce285a032c37d17d2072c33d862500ca1ed43d185f517e101961698be90dca018e80282f68073050c83340378672419a01ac2390166022200ac00f00ee13dc11186f88027003c073841909ee1be2008c6a903d636bc0dc8620801f030c17a80b91fc2004c39982ad0186003c1eb8011117a0d143934011855a003c00980b901860e2c158873300223f84475845b0512259a008c0130e6623dc007c2f9021e02e47f080b9006e00e47948397001e030c00890f31169004600780b9006e00e47948397056e0ac445e400f806a16a405c806300ca00dc01c8f29034e030c1cb8fd5002a019400881230172018c01b80391e52069c00780c3016a0e5c7ea806700d2221444a80ab1b5200ee0c38d96806b004c7fb80b900c6019401b80391e52069c06183971faa00560cf84308027042407a890f0172004c01b80391e520e5c46088ad011e030c46a82b1007601940318035034e067c6a04013821223e401d80350072004c1b9837704e62302009c1b1021223e40d788ed00ce030c00981f511aa0be44ba845b12d6182c318801483630424061837f11a906be7f080b88077042405c803b035e030c7ea41afa0da005207ac109035e00564b681090186235415b80c300c6019c165810901723f8417c897512c2030c009806700d203d431c86a5104e042417c8975002a16a40fe401582120be44ba801500d210ec2d381fc81eb042447680670186004c0fa88d505f225d4305896b0c4e079c75f40b98212030c031800f0072019c0d881bb01720b3c16583190c4a03d446a896d1242243c1b08351056e258446081cb015636ea07ac2cf01ea1ccc48540f586a203d439988bc81eb1ccc1a883190c4a0d84061806300ce0b2c0d881090072257487983a901e90c6616781b106560eb44858351117a3f9c18c43ad86560b3c0d881090e66243c1a888c11fce06bc4b043518186018c03382cb02120d441d18f64859f06ec167891d02121ccc49042cf859e0cae06182f591a20424061873311a90b3e351846f00c601a40dd84810a02003c06180b90362042401b8035007200ec033832b0156376c68f8dbd1b220b3c24582f305ea13143f987410e2a0b2c6e5837f856e25b21a2c65106890cae05584e9001e018c06181bb0172019401b80351152069c0cf8e3e859f00d401d8ddb0912347a159c2b30fbd0ab617c810e83770be40dd810f92e2042408742058322066471b41bb837616a4084896d03fb1cdc4a741bb8e6616a439a894a8363236c084873311b90426061806300ce0b2c0d881090186018c01a8039007601a40dd90f3065603d410282ad03fa1c6c47b868906ee141c4858d590ee63b2a102c039036206ec06190f3065603d410281090e6e232c38d86510d121c9c48283ab11b2203c0fe82cf11ea0dfc450432b82124144032806300ce01a44a2873712b90ab646c873711b506ee0d88035007209cc45e8109036200d401c82730e6e22ea0d8c1bb0212019403184210362030c1ce8fd50732231447a88b9111e06941588430837706ec7f08420837710841cc8205018606ec144c3d71f4906ee0dd905100ce01a431c41bb8842030c1b9820503763f8437c834d051223ac4688967075a0caa144c421040a030c1ce8fd5037604240328063036241440338069099a0a2446688cb119e221431381a51cf90a26210820503760424144873712910a26210839d055a0dcc7f08697099a0424144873711cd133606190f3056e22d20ddc0c30026019c7d2860b03ea0cdc0dd43458186018c01a803900ce197c1a2445d8e321a2c1cf445b84563f62210c20502121c2406180650026019c034842108b617a43528fa5216a0d941ae88270df615242b4445b88420814828806700d2116c1e886392019116e0098067018607dc10290510e1201a439386390cb61bdc806914505be0d2a218c037006a3fca210c109084223d439b88f6884305640a9889c88071b9484d42ad818608ac11488b4840b0be408489550e6e25c20d0c5c910561bdc40b862521550426201905720a20be4031801500ce01a4084892f11fe24ac2d48421122e1404494843d0c7213a43138fd31e2e10b449141098806415c17c80c300c6019c08488d7122625c445881a111860b1c159820483430be4084894321160ab2084c40320ae4144061806700d216a421086390dee15440d08109118e1dac46441a191fa1dac48c410980ce414403484210c72018c82b85a90a02100c01d86a30212240c49d8937082e0682210c5a901860044009801500d21a947d285a70a3210ec7a68827067a188a084c50d0806415c828806700d218e437b8fd30aa21dac48589010212242220dc3330db6101617f900c8807415c82882f901860194031806700d225944668927120e24d42d4891b12ba0cee274907a840b00d401d8204863716a42d3843a85f30c6c202840320a21cb40618063006e00ec03388d112ba22a4165833b0dca22f4495908b082e) (ReplayFast.packedGroup 6 0x195670786b71c111576399872d12f1156e39b873312a1155e15c82b714a5155632a86650975152635590b089e70adc52843f587ea39fa230c72d22c910ee09b843a81631ae412c81d901621da43ad855b0d7a3aea221c2071f6110ee09d812f1c8904c6098813d1bd110660c681911cc5103615c82b7116d0a1614082851b150f8e070850684b31af46c041d98d7a38ba0bcc6530cc212e201bcf4f006d04862a583e282133fbc0bc911e81d700a40ec40d19b5a064c71d40c78d4226d41bb897c814f05a40b68d22814302840cb818b032a3652050c2590312061c6ce405380a6415c0d540538356173409086fb01a2048437d8f5b0e32194439380eb02421a2c329871d209e1bec37b8225029a03b43a080530e12451c39586db07320c245c380a10d7a10340538d1d09063482053c487090a3772050cdcf1a3636343ae8dc680a7048438486fb0aae1c64827871d0ca2194c3938053170e1b6c8a3875080a7155c38c8651035616dc32c904f0dee03b43a080eb018e029c390870f00a61af439c88810fb210647cd82a7014210340848449098613ca206cb9902b22cda084c4e5021215547864109890e120c6b840538aae1c6432887270e3a1bec37b8225029a04241208053081a1d0476f8ee901da358438e86fb0dee0894428858f0eba382a029c0eb09ca03b42ab874107021c6432881ab0b4e16a438486fb0ca61bdc1128727006e196438e904f014e106442882a70b1e028419b80531db63b942218d5c8833155c38c86510e4e1c7437d86f7044a05340848241081b1cac205c353208504260d585cd0356174437d86f7044a0534076874101d613943848719209e1c742058109229e44b434591491f4a18d4395852d073210341c0898102a629a2206c6bd13221f1453d43379ca6393c69b875d1bc9042607587190d1606ac2d48a75151213a453f40eb82421c2437d86f7029a089407584610842458c2ab904f0e3a20c47d291470db61524206843b0b5206aa075c0ed0dee1bec07585570e32413c38e868b060e1b0a076c0dd0ea103ae2ab86f70e8215743a880e50df601bc8b180d7017e08940a687090e32413c38e86510e4e043c8a383370db626942c78b8705d61f4c0d585a70b6e1d5c0768f0f1e223c2c7328d730a46112c0b780ea81db042478c845101d90426295875d1abe347c69e8d511aee35f4084803d040e10623aec52b091206044f647579c5638b47128d2d1bce110e24484428ea33d6c37d474197da1bea2aec55d03551cc679186da8abb1bec37b82250b9a1c648278651218a042e0378f5a81db04ec293855d101a1d94076810a88871484221811b16351cae1ae83d1073d19263248a168e2b056451543c78e6e2792146c1e7085a0a321e1c2d70e2a1cac1e383c313a51cae16b87150e560eac839472b878a0f0c4cc471587560b5c16c89c707920f2c336907313d114e628985391e691c0637390be8dfb17a486c4687829a0394061464d845e179c343866a851b02ac351882f051a1efc326907c8a8f01142a3429b8cc2196c271425b84b609a414d443381ae44cc26e886481d714dc07584328dd3053c2b441bd8bce18240ec8025037a214a208c411130d1b8e27487788a17142c37990868da71b8c37389be8d9f3a640af8e228d37008434d46c58232061c71346b3975e2b1c53e8af31d522e9a353c16702c237ca34dc01f05d1154e35285528433012410c80768cfb422438e466989da139c5014667946a27cc2748a008cbb093c2f886348c8b29b40aa897e8c83092c6b544c7885a131a032caf9151601945a9463f8cb219444bb4031806600c40168d4e8c6319ec79845538c621eba178ce811cd60bc46f9407580ea01c42b4452f8dce14ba1a1c3430aa63f7a31ac635152118ee05e80bb004201b40fa437586a61be21b1c2d306ea0d8a31ac1551319189e035835c8c430edc16887050a26046c42a87bb2175085e0fa821704321be230cc07320dd184610f822506250c4616983108ab7092c30844a5894a107a02ac08100a913d609a844b0a6e156a069c6bd01a613d2307c2b905622b12305c5e70db518160d7905b0ed5180e34386028beb18c437c45198a32217a2f9c0a3014a007c85445c385f6400c12b4037828600da048c0cb04023f14048459f89be03f460445559e2a12146bd400f801e167a2a3c00f1f55000e00780028a3b003c77b42e3801e0b8a27dc00f09f50b6e00782da8a2b003c81444f7801e1f0a270c00f0ec5133600790268927003c809448b801e402a23ec00f1ae9116e007886a889b003c7c94431801e3e3a210c00f1ea900ae007802a80ef003c03b4419826a11321c0c41907023b9c2428ee0870312241c044199ac6357c2418d5a8823260c4c783451311102e7ad81ab2072069a1f1c6d50da6412a1f0c7010c750be634b82f8875b0f2484842458c8209121cac56f16c50e4636f900086ff3e5c7b842f58cce0bd211bc70d046d0d86272840a81fb15d407e43518dc642921a2c69b0a3902c60af80b0806b11f401a432b8a2a104218cc7050fd10be633a849285eb19644ce42cf8e0a1ffa156c7010f910a8e38286b285130f841f14247861a41aa11cc3950722271205cc38d017107f6289853d212a1fd440341c5873207120f5c72f1299073e0c48da4837706ec0e7893f02aa22aa0e7c72b1266))))) (q (q (q (ReplayFast.packedGroup 6 0x44fc36d44d98e1615c426c43ed87ee3a92092c1070b92173c28780b10e4e194432d86ad104a03e41f68124904b1c2c07a8109039d0fb60848824820f166c08341258dea0fb2083c0b10e3a3cb444a80750a1e40ec26b812510a60b2c874885120f2041a429c70b111e0cfc26c41258b5a1aac058871d09ae3cb444a850f0e161e3406a809f014a0fbc00f80690102049437e826b1049143e2e8850e908339640c98dd0907f373c0c98e52906f0a5c7a847f791ca1af437ec6fd0fed1e363d4878d1d191d5e08485fb02191d0606f801484fb19940c3827d0d7a1d0213ec6650ea21ae413e46c3981a1caa12cc6c30d72096207ec0fd030519563ab8ea483b3195435c81d8824f1ccc41b40b1816220fc093870b106a052c3858069227e0c24110835d21660e8a41fc14b0b920794413d0470ad1049e058870b024e173c41388358e32194c03448278e16209a12ec25d20bd209e44a80691702453c3ddccdf0d723452093c0b102961c2c3dd85a90ba2209c8a48653024e343a413c13f0e16052c08b81112292203c00f914f016e21aa3ddc0b10e161eea407c3090df11f4e35e83808f7701d4447806881f303e442947578d7a39ea1a0ccdf0d7a343a058c0b10b5217442e785c90aca159c1a0904f0e3214b432886530d161c9c0848757058a0a5c3dd880b039e18743f1875d0fa6351c0c48d1e8fc736c40c481871b3d1f4e295848313d91eee06f8c9100291d5e827852d066d1cae395803a8e73199473c86f510c90cde26c83370ea21cac606887a8e5720fc41a433790d6303439586bd030e0cda395c6bd0eae39dc3ae8d408dfb22040b58df6868302c42b385650b9217441a0870b09ae1b140e7913b20f244dc07b90b30c160e8c1ba86fd1f311b1602288268b33099c6ff45718d7a337c19f4341816217242e785d10b52135c1a084d920f2214442044d9901e1af43e98ea4868302c426b85670b9217442d4870b09b21c940e7913b20f20d0489b802701ee42cc8ac860b07460dd4308862a89b302c42b385d10e4e196c0509079226e1f8a058c0751e5a40ec05890e9059a3ee4165826910a241e480385991702073a058c59b01610a7e355870b09b2021c428829e81f31af442b40b18a1e3cb444a85ad20761aac03a80f90e32413c442868b0a5a0294362872b110215c426e80b10c560a843dd80b5073e008485981f48ae3225439c82b90ae11b1638c868b014a22543f486c5104903e62878f2d112a01d45c080f910bd2256234850681f313944478825227641e407c87e3a1661f8a202c6db080a1be2447c5e90bce44c41b04885a2760514084914d08da0d82440c1650fed21ee1ff872b9d4a37dc6a3875d1d3902c638c868b1e5a02943288727209e14b403a86650df2214c0a8872b05d60c1c05886c30caa1d7476e486b8d7a00ea432c3fb1d05217e75283ff1dcd215e35b8eea90a73b9c35c8f1a907f06240c386bd1b4520d635e87f8807720d40c4803a906b36a40c98e36905f035c7dc482781b20052412c6bd101d20864d88360901f334472946c58d7a16f4362480d8e6e269a405c1cf02d618723ddc39908161eea2b8c989131626042b881ce8fff0b147cd83a48ff3390c0c98db48fcf0ea41d2885705560b642f487e684fb061c7344183830609f23fbce2d02be3a923fac6db06660cf417186f900be4312362c38113e5041e08381cf8d8a073c71347e98d7a23923f3c3610c2218e23f1d0db07450ba60ca8dd6803701dc8a6863900360ba430543619d720d8435c8cda87d70fac1fe8ec28fbf38b40b38d7e8ccb3a9c332477381fa2e0c3b987d886070c0c82f4773970603f40c787728fb3391c0cc8db68fa7061c73347c99d2a065472147c3832a39d2170c2c50eca068c52a423f890e34e20dfc3d7047e0b840df47bb87ae3f7c16b904888f315cc2cf41dd897e008c23c81dc8f5f11e404447a982c605940b08d6c8ccf0e341c48a7282e7199c0b9817b02ee34923bac7751b2505ce6b181731c19167e32986610969137e3298661097904e605c89930706270a083c4df020e289207ec0fd0272167a218c6d70daa10c23cec06100ba15a2021c043007e39021f3c3e71de11e6e1348ff089ab415426a418382be05846984109828a060a053c109014e3fba3cbc3a309c23d8a3c8c733146d1e360b68d4a8ee734fc0b98dea8cd332ac0b88c9a87df072414d43ed87de0fb2333ce7b0ee637ba08fc0990136047a13dc6530cc609ea0c1c70b22b905f608f809e82eb060c333817502fa38ca333ceff02ee38720c1ce8f1bfa060c755445f8ca240d2220c6670cd213ac4f5426f88be110212ec25d04dd1e160b38d468ef71a3425d477582e605dc6904773830235023b8c6ad054d1ce639c8dca8ed30ae415b8a4c892b010c020803d1b7d0fe64cd849507f11d960c58f80883310646f0468f882600bc8a1868e8ec700bc1398c47199e338432e8cb28ebf36e472481991d351d6e2a18622886303ec21843f38bd63d9a1f7c3ef1dda0fcc76243ed9cf23a0c1f68e8a87f317b436d43ef87de0fe476742158092085403b47579bde061c6f247519cf2061c7284467832e064c726405188ce0144862461d8c3a06240c38d868c3b378c0c98d8889ab135430e429f9ebe0a7c1eb47418d6e395239cc1931ca11b0e6b286b71abd199673c86b71cf9) (q (ReplayFast.packedGroup 6 0x118207bc5630a820cd483340b38112406c067870901ee02cc0ff80d5021e1caa059c0890dea03dc059825901f203dc044871901fa20bc2a181b881fb033c38486f5021e09f207bc0892036033c38486f50ac2141c036853f0db6101417f863303b902260d589ad011203dc385806881ef022423080b38e1220d2057c16502c2315a044c089015e150c2a281ff016616ac36140b388c207fc80d8719209e035429681b9066d02be0e880fd0e320aa40448543037220bc38480cf1ed6151429f85ab0376085432b832b0d161fdc16d836505ce0b9401580af016603dc170865485b720bc2d581bb006a077416d83c3015e03dc1448ef08553022410a81d10a8a16c4029833683ef13341b280a0806b0f741ed80350a39074680d8089097e155423c856110f61f9c1d486d903a20c4a044c0890ac207dc10bc4ab1e6507de2b18f6d03ee02262b08709209e033c80d87190df23cac1f1850709fe194432b8659225a0cac02d80db0872188c7b5808903820d9416f82a9042d02260ee808905b5013e1dd804e852f020414b41d9a03615dc4f940f98dea03e436f82152036076225dc4ff095716ac230449d8e1201a2232c57309bd07de0c1857083b3076422081f688bb38a40b38d7a8863036c89341819a6606046f144239a3206046c444219a8a001c78f40f78106413c38c86890d163cac05280f713da27cc2b789f0852f0a5c7a0441b9e121ae476c4259883603e210ad04f08ca02f479541d983b21d7412c41f983f208542c985811765106e0ec818104b1102639689fa87eb303489180d50b2a11d435743f19f420f7a15fc2c1057e01da18bc31707e205c40b18dfa87e305a418bc3171be2059470d431782d6057c746429f82c6059467a4183830620940b7816b1a450a366c981671a4109960a9815516cd08560fc8bb70af62f020fcc9fd140a15e44ff412587ea04920fbc1f70d723b720fbcee30d7a3c4a0eec45d0745074641e840903a1075e35e83f083a3190c37c4125824a39fa0dfc1bf0d7a3fd20dfc1bf02be058469641bf8f0a37da0d9c6091f3103f60d580fd0ae106c60c68e5882eb07e442881f6820f110478281b11bbd03de3e983f10701006e555801a818f0f2414640b788361be2058c0b1037e173c2e480b70e1611e403440b7837e159c2b280b10b5217242e7870b016e44ec83c9137004e007c07b91590c16108c52c859f0fea1c9a05bc0b1037e17442e785c9016e031c2b3856520ae16a4606872b0e6622bc3a040c78ace159482b870b0dfa1fdc35b80df04ca085408386ad0e4e0a3c063810902ea088c21081b30c55042613387fe818f15cc24e40bd897e1a2482784bb08ee108a05bc0b1037e173c2e484bf082600bc08481bf0162173c2e488e90e4e415c25f84650b5217440ee855920e207440eb829f106e02f405b827d1f360a8403686f50c561a142ff8e7f04f20c5c063429f816206fc2d485d10b9e172482b88e90e4e075c25f846503ba07442ac850f039e21ac21882c50526188c14f449f90e625fc1c589e6886306fc2e885c9039e173c28780b120ae16a425f90710ef6200c23b864309aa0a7e2c687330d6e0a7a0ebc4bf08ca07742ac88e90e1610c441b80bd016e09f47cd82a100da0e941d181d70c5510c625f846503ba074428781cf10d61ffc131877b08ee108c87a86030b1a1894399829f945a28141a28a2083a31bf43f48fa7101506fe0588f2d03a211a435a91270dd213440df84a909561c6414f4099813210c414b429f8952127a0dfc1d108d215a40a88f2d00ea02c40df84e3065d06fe0e884691e5a449c26886b501621ba414f81bf1f36203214fcfbb0b3a127a0dfc70b0f3a11a42b4814b10be3cb4893903b02a21ba403a829f037e406c24fc083039d06fe81d84750d561c2c253859d0cd60e741cc81bf0a92008c00f8518853f11d4355870b0f2e1a24335836710190a5e34682610cd507460e886ad0e4e3cb403a80b1053e0544001849f052e16b4227c475089d127e14f81510ad2119405884bf0b3a1a247f685ac853f0744356872710a241e47968fb900ea02c4271829f052e1caa14fc07501623cb40e884e3111e1ab43938f9b093e1a2437c85ad053e11d422787230971138e385913f059a43342d6449f80ea074435687271e5a3ee427141d19e5a3ee403a82cb03a21bd43ab827c83a301d479682cb111e02c438581d110a63eec34487190b5a127c355808110ae19aa429cf2d00ea0b2c7dc903b09c71674041885283a301d479682cb111e02c438581d10d121be42d686ab08ea021c25c872309c5074603a8f2d059602c479685ad0dbe1674355847508da07440ee90108dbf167443243e18dbe0f8243dc4bf20e21a343bd82770e3211dc3218865810603e242fc6d70daa13323cbc79707510a5e38590cf22460a5c447485784c23d02412c165030501fe02290cf00fe10c23fcc16702d605a46b647918d1a09e239cc0c7056a1a86350838914b515c639b87908a1f1fe40c481871b450ba628782e91b45143e0cb81931cb913666dc81931c910fc61ff873887db370c0c98e4a86671be4199900c824b0fdc1f88e70820f037c7c3801580be0052058c0b1020e172438e810709ae17242e7850f016204941f68efa824b143c08385a90b9e172426b81250ace1c2c26c8837039e44ec89b85fb01ee) (ReplayFast.packedGroup 6 0xed21e1c1671c610ed634e83b48727162c2ba8b9c871f0f0c54b4239871e08e41c98a60880b057c6c943eb8e5a2e421f3c72d17310f8e3968bd6879b183c53d43cb8aae2b4a1e1c08f17390ed60f383b505a20d3c41643bd9f3e3f7a1dcc733182d0e3e588838f154d097e2c88ed50f4a123a11ac5e104bd07c611a81f0873b1cb45f7436595c21cb456e40f981f21bea19ec3bd07710a1e1439094866f0ab43e54335a13e01a485043338e5a3052195c72d17c10c660ee871c862314946554303a20e326a173c39b09450b963538d4502be34aa171cd4d090a3ac2170c42d0a710b76098843b1bf105e6017841302f10aa615487c8837b397c74b81951c8903ae07581bc85b7147c37d42a98316061c72e42a78312061c6cd428985121d22021c0430fb24022148c16f1a850a3e8178b6f07962c52144ce190a42148c70b42859c423c02141c0e1050612da124c2491d6a19047684283a0c60d2213ec4d10409093e33683cd04f90936126824e84fb0f244e9425d949608e44ca41d38bfa074c422424fa1062ca2126c3cb165109261248d61049e3aba124c24d0492354a0f8c1f1054d09663968a1284371c1c1884205840a171210cc37b13bd03e61ad80f8842f127c4398666842b16fc2dd8e96840b16f42df85bb1d4507fe19788088037118400d41ed83da16142c48b8483db2eb42c18bee83af32b40b08c5883a31dd46db418f9c46059c6b7418d974a15fc605412f850a38041418d8e81130a240448e84820f00bc244848318a5022614483e71d8d010e021818f031a3762021ce6103223692004c1070112033c2b180890ca619842b08f37020e166c0f681010bce00540048c1b13621e1c21b851a8013158c04486530cc2158479b81070b3607b4080802f006617a42f5801503461cbc00285ab087a151465280430012320c22389b1042e10dc6578c6f0a36324c097820b0e0506ce60d84171741050668785c71955041e08380890b3a020c0d581a3195502260448107802a02da044c0890282041c00a81b30e4e1944006871883671c2c1b28f6a820f00540838141011200542a885ab0ede06cc39a8bc7161a14bc52341b38e6a30520a0c015036605640a041b3a0fe2d920a0c1531455041e39a8bee81f30d6403b40898112005407c40fb8e5e269a07cc72f016f28d40aa8c0681130054015d08f182d006e2f290b6802b022400d8653005615842b180b7200e00bc20986610ca61fc400a8860816f006c2f3802b0bd215847cc8755011200bc2098fdd016e16642d18b811a2a343c62b8cab22a212145cf81a513e902de01784130cc2194c2ce84b4811300ac234899f0b5600ac00d85c108c2040428f86f88037006c2d5808900561d5405b870900d203e42cc8183006903e60e88089816e00ac00d80890ac2158c36285430b36113c162839b006a1cdc3968c0b02ae2dba00dc02b01f2166405b87550e1201a400d8545011215842b186c50306110428740f9805602dc2d8801b0e120224344810721ae081200dc02b016e16c42cd87091ed614fc31785430a8a15842b186c501f20e741cd801b0df2088419980a080371b1411180fb0582214400d82be81f70504165805b01421c941eb879b08ee0b8a07cc7170e120b140eb8f9b0d5a0e7c39382ff01f203ec37c849b0365075e10d830283a3406c05b41c1a0420a42084c69b08fd02de25580b6820f1ab408340b78b3a00ac3aa80890a8a16c408481c10e4e1ab44748f51016d0706041859d106e073a083caad11d103ee14c82930c4502de2d1870b00d22e043b98106811300ac234899f1e8a11d40448709099e1e6c20e805f016d03e614782990cd502de2b18012811300ac23484ab133d00ae044802b016e0d842349053042e10bc2a286d50dae03ec7ff80f90b5600d207cc4690cc614140e88fbe816f00ac4d1846d229e454a015c1ab0055021e23380b6810b0ffc1f540358e6e1cb451c402b8056166c044402b83fe11b42b181d7010a00ac31c80350112125c253846d0c72167438481c0806b3e7427c8218805702240eb84a10ece03e40ff85ab00da017c043846d20a6167438485450056028429f80348383150c7b585b11f4a1a94315866b03820cf414e876083ef07dc6d981931c8107de0c481871b41075e2a281d6810f12742ce40858a8a1a140ff808903ae128430486370ac6151c24b80870e12028429f8f6b010a20f4267825c83af021c3848f6b03ee075c71b87c306ca20320fbc3ff0eca1d441b285c7134d021e2ce8088810b14fc2d887250e163d2c41e825c806b07dc01a402b89a6128407c84a708ea167438484c9010e02148668237046a1454015839f05ba03ea0ffc1ab0a8a07fc33282150d7209f210ac21509b107fe0ff818704fa062435c825884fb085401d4259842a369a10bc80f0a7508562688430840b085425f41ff8a8a09f20e8c4311e661ebc27f4095889202520ddc705107100de19c803683731bbc30a4137870a431a098c137026103f623184a481f311ec195401388d2004a07bc6a3063102560668094816f37140ca8d96816740941028d97031e36a2044c0890dea02dc05986de816f02cc2b08217016602dc23284ba816f158c7b680f90b5610c43b380890e1603dc37a80fd037214fc05b41b9883606e435c82051b9d06e620c875e81fb02cc04140f98166))) (q (q (ReplayFast.packedGroup 6 0x13ba127c6530df601fc01784130bba19842dc8c26826308944d1866f026220240808851043f072400240ad97b22edc5f5834517a101fe02686fb0bd21bdc329807f06120c1c84f85f7005e104c8a786250bba16dc3308663043e12e413b85a1073202b42d385a9082243241ff8cdd220a31c2056c65b0cc60f6c05682a5049d087e026915b039200142d385a90d62081e60687fc83931cb43948a46815f01340178cfd220631d203fc07f0bb902b601784131eee33ec66a86bd142501fe37b86fb1346269432d80ad020201fc1cf40ad8cb60e8c03fd0b5000a01be396800c809b01bc02681aa80df01bc21e806f00fe013405680ae82fb00bc20985e70bd232ac64d85d70a361c4c61540af88ae19a2037c06f009a0024057806f029601fc23481c8819f170437c40af815e033c0268497015f3ffc02680ad00ff01bc026802f0826194c0be800900fe167c38f820680ff01bc026817d001201fc21e80af0df203242ce42078cd22e04229417d80de02bc37c807f02fa14ec184843c82fb01fc05786f900de052c026802f0826198406481111e5a007c2ce817c8403177c2e385d680ff01bc026807f00120c0a03fcfff015e1be4037804d060616e403f83ef040101fe32d86630da2448c03f82af0bf60a92100c65b0b66303439381758bf61ff2057c175015d0726026856882eb01bc0a5846d0dea013436b85e70bd205d42b48009061e060610f913082eb14ec03740af9ffe01bc37a804d0ca602bc21881750b3a11e20bac06f01aa453c04f801f22761ff2057c06f009a179c2f48075226101be37d806f015d04366498c9b1882197465740af8df602bc08681e50879034e37b82250b1e0c240698faf065a04c2086c0af009a032408681e50106114c334410d815e0724064c653020205ec184871a815f1bec057806f819201bc8b186f68193013479f40af819202bc0c0804d005e0c4418184970a4204042338465091e0ae48718a868193179c2f480c908aa1bda056c0ad020205fa064c6f70df608940e482011ffe04042ca8303009a1b5433186d70bd217b410390b90b62153c08681750192210c00f840b013a1dc2103c6f70df607241008fff0202165436884890ff908067ff81010b2a01342f485eb23120a6c2d641c9809a1672069c4e1075102be27e8ca881331b5c2f385ed21be1b72026c44b009a02642e480ae81331bec04c80d28263453c16540d3809a112c7ff404d840e00bc209804d01a617242e7853b0b3e108a069c6fb009a026610386630dae07941b7404d805e104c2f38653009a17240e485670aca173c38c859f192203543a083ef09ae343c6858c6b0682130c5a6404d8dee127c225849b0b96198c10386d706de1bec1b886f7044a16dc2dc848f229e013405280d51d9a210c3fe404d8df6179c37b85e90cc61b5c1b783710b7220c4826843f088a43748a782250bda120404c82eb1d9a0c1c84f85951e82216c026801f04024104017803302620c8c3a787fb01a5026632d86610da20ea44218098864700bc6478d091a1a0c8c63c44239d9a17ca103c49d0b921bec37b82250846112c32d8207222a05240888c6d03ca007c25087fd21f21c9c0c58005077e058c64f44a18cc6453c42e42078846112c181820701be099c8ad83a4840f112c181849d0b921bdc2118207093f453c8ad43038606441c0b48c6e840f127c2504201840e0804658449f893a172437b865b21ba268c211844b0cc21b441d183a5213e026409485a70b4a303424f44a18b42127224fc6f70cb617a41d1909f07b640fc0278c9f02be31d224ec423089600bc20986530e32126c2e7859f01aa135c18891150ff9126e2f385e90dee177422ad1550df5108e22580af0b92108a21ecce3087a05b462044239ffe1bec636865303ca1c6c211843c815f02bc620816f1955112e2e886f719821bea211c27b042d0a7e00c805d022105c614f8cad02e232721e1c4b90b450c8e3a687930ea50c762a582aa83a3134427f419d88aa112a0ccc3c31b0505860cc831f063a34d40b08e34833306641918d5702c239ba0ccce3d032b058469d4191832236ac0c98e38832306240c38d98830342f40ce417782ee2e0c0c881990302010a0bbc1d102ee108a0c5c49b0316065471d412f82be04ba24dce87030e395a21cc16b02de34a2174c2e902c610e2174ce7302be380a00ac0150161021e04386bd05d1125e0418310821b04347a5448f98e2057c64b44898a9a0a6c087446389ee0dc2226c39f014d10c638d80090df50e4e226817108610bbe118906285bb118c177418d872606320bdc117022a01ac8b5417782f605dc68b405581c20152098c13105b910be2178d6c889b3bbc0b48e12823f12fc226811e890b3c6471685271e2111fe4dc816f02d6349a23dc057083a1402233c2670b723a4482c42918f1a1ea40b8829088cb11942c3857517ad11965f0857b180d10ee0b58df285bb10ec16e81351bc5118e0af81611a5d113e22a844e8533037c14c8e048897112c2288f0a889f1144779444985622a4a01ec03f007a366a223ce8702be385205cc0b914bd10f66718c9a887305a46f743b3a1c2045c29d90770a210cf61d9833c88330e1420c44378ed229721bcc3790d4110c6777816b1c2110be0b38e1a883b01b4313441b9732139c5df441986f20e3457643b58de2) (ReplayFast.packedGroup 6 0x3b340ff40c18a1e20dc154409980060262057c003099502666ff826b0531025606a80790e5501fe0e4912b149501e60948f6f02550136395800c80931ca41ce40418006043a019cf530861004e35481f0801f1bcc31040058dde1faa001c005000606ac2e88002800b1bdc37d8cc1000702bc89f80af00f200cc026865302a21c6c0018013000a00cc2e78003800600cc37a8653001e31b403c871b009a15c403f402f92de1cd44a6400380661bd43298041005e104c2cf800f18da01e438d8151015e01342f485ed0bd616dc2af8565210a1b14001835310b605f4024813d0e8101261fb80948083003c01980af044201040738424808301e4019800f18da194c38d80af04421bd4026802f0826198406487f1053e04c423e8570801f01e4329871b015e013401784130cc21b5c2f385ed00060c54300800f097a02642b880790ca61c6c019804d0abe033a007c0af0bce17b403c86d700060c54300865300660544026802f0826198406484b9002600bc20986610ca612e42ea86530e3600164518735115d000e03c865300661c6c05782210dea0544026802f0826198443f800500821fc42cf800308d2003c009817d0b9e228c02485bf1a29010600280af10fe01e432980330e361bd40a8804d008237fc0868013040e0304389810713f101060578033008211a42e78f44808302bc03c887f04f600cc32980af01be01e438d822102a220247c388510036194c0578221000a01e438d84930aba0402002c0c9015e00cc0a8880900f2194c38d8221005e104c33087f1008212e430d85d500260b0c42880051f923eda020c0af0ca600cc0a8880900f21c6c1108f8710a2010400d40c980f2194c019871b0b92168a057c0330ca602bc01784130192167c23484df00f21c7c02681411e66006c2d580b101a5050601980af005e104c06485cf0b3d032603c8ccb00f2198c32980af028212a413c80330bce1bd415280c907fe1d8a0a0c07900661b5c0a08149061e179c2f481810df105260a080af02f200cc02685e90bda054437a835306b20d8442d8131054a026c52080030b92080451a414180f2332c4d780330dea0d84098c04d008201fe2f38a3b00fe28d2069d093148d030601785e71a2a32f432e8c56815f01e4329871b009a03040698033015e194c03c871b0baa168a057c0af06c2013404c40af806611b44d84079815e01e4019802f082604c423c84df0b8216e437c407580ea0b32098c079026200ca09ec10101621572098c6530e32002402680ce821b00bc2f3824e819f0264058821e8093179c2f48049114e071c45240af806602bc23480cf0012030440f86f8815f043432980c100f200bc209859f019e1c641b080ae821b030406780790d7601e468a802f0826179c37c814102ea454460d40af83da02bc5f040c1818200ca080c02f0bce24b4486841712bd033e01985cf019d034e04c84d70f75033e03c80330aca013401784130b3e208404cc02f0bce02465098a3b082e27da03cc033001201e40a581e50082209a004c55f001101e603c8099019e024204cc07901321be2057c02f0bce06ca04cc0330132179c2f48180813300cc02080090122088c03c86d7062602642ce8101073e3e6c79682c2813300cc0208009012201e436b8313013204041cf81010446198c36b83710d3e0fbc2da4099805e104c33086530132099c1e1409180f226b203fc02f0826146c87585f121dd01e601980790baa0024234881e80f301042f485eb0066002484286f502ea013403f85b900f2024410087371481024651a8015006901fe01986f5009a00bc20985e706c228d451d81a30a3501062e480338df604f40a4807f1eae003c63686f70b82013414d81e50066194c38d827b0cc61b5c0574033805e00cc6788131189632d46678cc308a2092c0208090819309ec01785e7021901fe026807f0192222406986630dae0dbc329871b027a31b413d802f0826198432984b913e61f5c33b40d3911200bc20986610ca6032425c813d18da01fc02685e7061226f44f98a312216072c4c5810101a5032609e807f111201340648a35009a15c20bac02f08261b5436885e7043a0c1c1fc413d827a222413b807f009a00bc20986610cc61b5c2f386530bda0abc1b7871b02ea2a6c18a860109720c0a157c27700fe01341578303805e179c8158a0c855f119c0bc42a5805e104c32985ed043a126213bc88900fe01340178413141a28d413b91250d7a34348828c7885371bdc0708149053e030a03fc07f0df5093e4528899082e224a03fc07f027b179c2f491550ded01fe03f86fa812b00bc209867719de312c632809519d901fe03f85dc815f0dbc10b407f8ca601fc38d80af0279081e13d802f0826198432984b90bce19dc65a89f5136e072c4c0413d805e104c3308653184d04c664d813d19e102be057865300fe1c6c0269115039200142d48206815f02bc329807f0e36177401784130cc2309a057c6f700fe1b5c2f385ed015e180418a804d026105d60178c9b19e2441463940af8cc601fc36b836f0b6e196c0ba912f0bee02bc2d4872707ae30343b8417580fe1b5c32d89a3044a3d1c12780050b4e1c9c1ea912302e9093e329807f0e3601340e440af8cb6198c7c4800507b20cf405740798da2012403c82af10bd01fe03f86f710c6093a13bc02f0826)) (q (ReplayFast.packedGroup 6 0xa8615a82a10832279a150c37b070e10644da429b8d2a11bc27484c484df09bc47786f6848708ac12142998e6e2bfa135c5cd0459084e73a81891b8907664d381d9053628e414c89cd03b2286c08d821313e6422c4c58681144a11c414d8a390a261c140d587091f3609ac0678227056228d416280b10d2e321471b86f70f1220ec1fb86250e8a212417c86bf090e3e8a109c29b1472076450d86890d8219f44de903b21163e6c1b980cf07a2262c11382b1139a0ed47eb82d114661ee4318821314610a6e0ec87210b5d07660ec8eb7147107662d58a0104be2894286847303b215ac40b87ad134e422c0678b05131507662b681d885330f4481d429789b615620a1c14313e10a4e0048f2c834319fc0d0421d8de60872145c2e31d650a1e02e805b034d03a6074845a84f31ca4459423f9cb208fc72d4223801242bc79c86f9058a088c898829304f10a0e2af80b084f7212c35f42798d4a1d6a135d00f043d07060e0812a84bf09ac5a5825f04f22b341418a87056228340d58389033e0a2c13d839915ed09ee13d8b2505060a1a13dc32b17ca09ac5a58279159a0a0c54382b107a20b1413d428785d60cac5f2825f04f22b3454382b1044e0b441a783b5050e2f7c2a98bdc85170b14739428787061f948018402850709ac5a5908b04bf097c5f1427b941a09e456681ab0776435213ccbe10a5209ac7cd8b4a84ef194401942438dde090a135c1531419097e3998be084b71cb4603425985720adc528872d14fa1ab453c815914d20f4c39341c587e20db2086c1c50732043212ac25507d62e5212ac25504d6097a12ac25b172609541358b3304b2096c5c98b8b0e0a0da41e890b510a216a453b8b911f4a1a445618b79160a19d45c7822708e61d1c2f1864e84d72e2c0ab89ee84bf3e6c5994255972202c4029825f009a095212fcb9101621bdc37d822500a62b0c15b87190e3a1a2c2c782c511ca27ba12dc733172109665c882558e6e2e32121c42d0bc61c1c289847310aa1f3c17e87f3050e18f204ac5cd0129077e20d84ed09d62dea042c08503be0f941f48e7083bf0214744402183be008405141d386ca1ca43998ade80cf1c341a982df06ea019c7ef821f0bea074a116c5c90099019e16f835300ce087c1a3421d85a20e1c1f0400f8bc21b9400741a187160e420a5c0410df504de0d08a2e8193155c22483ca81831cb451d406f8c1e13cc1e6404d819201bc0268095826e02544ee8a2b076203042d4885113fe090c11582b705161eac3e38363213e26ea060c137012a28ac2cb89f10e12169c4e58a19023616a437d89ff0082172c27480c11c860ffc3a84095826e165c04a8153166902560a9819f026e1c245b28b49012a16a44288b3f156e0adc055814b14da145c57381050df602bc1aa8def20d236220a5c2b70712089c12f4095826e2d940cf85970e122c4c2d38b550236169c37b86fb015e0894020902d0b96025209bc59702aa04dc0a1c15913a904de0aa814b02b227943398137138e169c4ed882b102e205441187bd1fae26d428b85a90dee25fc4eb86250572087209bc5a910a2275c19d8242809b0324026806e817704dc1168fd6809b3e6c2cb908b058a42cc3bf85a90df61bdc20e8057134a02ec2808143009901be037825181d609440d0872d02a1094607581550e5a093e0a98b6481d703ac4f48159145d06167d48b3a81d705547d48b6880df01bc064859701d6061439689f6830b06140d0c72d145506161df81850e8a21f434c872d1426290430290c10ded0616415825881d70324037859721161dfc4fd8a17030a1c5c52489950572285c517859713f61c244158817102a208c3de824f144603ac0d08a3e849f19cc2d28fd3140e189410ec4e90d2a1afa075c9c50a663f5c4e982df0dee08740754185938a26545178f39092228fa037c0c9030a165c03781551739070e0828f84830b01bc06485970ada05545ed8c17033e422c339838f152e0e2415c824f07322c0c0828743030a30443be87ef0f46095412881c3048a104c7e1424f9a8637fc739400380060c7202ac00300a9092e0018334846f000c141422180060a5a10fc00322b908760018730806f000c01b42078006096a01cc003007103d600180f48403000c11b4069800601a20ffc003102507c600190cc8103000c04041ed800645020e4c0030601071e00191488383000c86841b38006433a0c0c00321a505f6001833e82f3000c319417580060d220a4c0031ed504c6001866a820f000c36d40c982620324516873314550326098856d0292041c50a85a9140a3e3440a87bd100a03240ac89e68193000c2d38a210b52281450a850d21662744285811b0de63f5c5238a430a7a270c3528f9b08520aac06786230df6048415b863b019200ea083c131020e1ccc0a8c15913c9052e0ac89d8829304c403f4141932a1b844e24131826209940aa813102a61ccc5b2413d8e662f5a098c15501aa041c2d485a717822fe45ec90b31f362cac56a88690f061e043d687b3160a04dc54a8ecd1601043e16c8462821b0b6466940d5821a03540aa8332821b1ca40aa83b881ab055460c407981aa01e2083c733001900163668004820340cc1648b0480f301e405040d98c3a149c3f140d385420d1a067cf9b0cd9026600180d90381025606a8095014202647c340c9858a) (ReplayFast.packedGroup 6 0x2cec33d81cb05a60df41148157027a018c80e825304ae083c07f807b0126040c3ac82fb0f321ed43d8815b1fa2140c3c585f90faa105439e86ed06520a040c2406386fa0b4c0e586250dca1e843d9806281ff055c114837d05a6072c33d850d0dca1d3c39f87590f2a05d407f818104ae1e843cf87e10f66086c28182f70faa057419083af030a17e40db84150e75061630681ee8303055c8b3417584520df416981cb0cf61b942e1815d012504f63148bae827717bc079806500b2124409ac155132903ce02c86e502aa285c4fd8995039603cc41487a70f6e0e0c3f288790cda0cb44e941098212042e0aa89fa821306bc028405995e604242db867915f215dc20b847111be238c41581af0ed6425c40b8815041611643f78801091a1b1c1a880cd02761d2c02c878f103a042c1518fad037618b2085c1b5048a0732084cb0715f20e5457940bf8e6e076201ec03d01860554509403d81861cb401e805182aa285a01ec73704be1dfc009d0570b52014c141804d21661bec37b8057002500c623a82008023214409e85a702ea00448618b50802710744d28501029a1772008c6ad027a21442d38175002600c42d4870b090220ac40a8805002200f41938407042d00f65ad8b4516322dcc285828320c2278a008c6ad027a21442d38175002600c42bb826b0b521c2c240803d0c9a0e84008873913c609bc1938ef916b610b45a2403d881e182c1f9810880632d943998b66802704f4135813d030a174437d810b030a04f42e886fb029a1bdc11285d310a2169c0ba848101d20114009858f0a5a00c2009c185027a174437d814d0dee0894074804510a226942e985a702ea1c2c240801304e607241858b8700630e0426b81910d7a12143ef89d88027061409e86ad0ba21bec0a686f7044a007406b80e91062004c05f80450ba6214438585a7038205d42db87270902085c0ed823f007a06a409a80310a5a060414440318d5a12040ce805107020a2c018844f08850676356870b09020a747ae868f033a0e041458031088506a61248644830b04f42d38185016206465b88b650c0a2d3a0c2c48110a204f42d381750e1607042ee86f70df618940c286f708d6135c0ee807701b6073a0c2c0af062e27744ec81af13c105d62d48053045a1c64345904f0e160704240852d030a2c4c5aa8b3f01862d845b28a6d0236105c14184e90572399472781750ded061638c868b209e06145a38b3d169e29ac28986e313b1061638581c1090215dc3028b57162e2dc45a0863502360a0c27482b91cce1bdc729817588d63f3a09ec48102ea2d7c12f818516da406409e418596be0864193417582d21cdc240901916e22d941ca8b4e82d31cdc39a8b72827b2dac302825e8017002c560872d1579002e0058ab3157a16a409e400b956a2adc2868abd00162aa40ba816915722adc82b8517156219b427482ae801705a455c8abd05062adc23986e70e662afc82b80530dee2ac402686250aee13a4827800b157505d63998abe82d31cdc55e413d8e6e2ae2092c26102e9043e240810f0e5a415c39b8a3902aa302a08fc6cf02ca10ea088c1691be5043e396908b030903e612c80d980b6036c01d40c381862d240a98a0a8187282c06c877f0185036609e8bd881870f8c07c8bd917b6030c06c870d2116014c16283b301920ba207cc3e317b603e48598b2281f30f8c5ed8af50e6a097c2d485a7176603e45e640c381860f8c5ed40c3821e030c12f410f9416043c2d38bcc821f42cc59185a91766036456580f915ea0e5c5428869160a1eb43c140f981b22b2c4348fd70f7a1e0206cc3e31f362f6a061c73717ad02a67cf90a0813f09ac827409584ee088a00bc017021d01de00b80f880c3005c343405f802e047a02ec017057d016e00b80c28097005c2154047802e13ea022c017108d00be00b848a803b005c03b401985de41c200bc2c3003202a402f805b003a0b1c02e80170352011402382b5007500761618017211600ba00cc01703fe07ac4b940178096005c04a8191002f00640228287008e073c2e4812500b6005c00e80610b2e027c20f829f05ba03640aa892480330064088819180961572088c12512de160449f409584f225ca00cc56d20ae0a1c092805d00b6006400b809f0222060a025c287008a011c02582c9039d012e2d38aab0b520a1c0258191016207dc022804700b6017c2e580950e5602a416542c98b4e2aac2d482870096064405881f700b601842b685dd20ae14020c8c9310322247a0fbc12502aa07da161c12502aa054c47942b5881a22fc15888d284f31cb4394896e81530f4c054402f8ab600ba0ffc7370e5a25620fbc93f0e662502054c0a90c7e07fa0c8c42d12d1049614381f7115e06448578125056a22ca092caab032207dc457805b00be018445582cd024a3ce441887370dee0a0c451419185a20644164827903ee22bc1cd83cf0585064602d806100ba017c4438045008e22341ae834f03210b0e441805b008a011c02f866d05860ac401d42d183ee22bc1cc82c99122056444f42b58e5a22aa13cc045008e0a1c05041f7856a09e2025c04b008a011c0fb42b580ba016c0258045008e2aac45382b50b4e226c0d385a9112e10b40fb42b58e6a228a111c0530df61c9c14180b1002a088c09242af82ae1de452742ab85622642152c2b70cd9)))) (q (q (ReplayFast.packedGroup 6 0x1f46b1803f01b2055454940d98396036201fcd63007e0fec6b340d987f60ac41f48d6715b635bc0a683cf06b90086010823d00fa07846aa40219a96008473640078002413c5388aeb16e21d0c5a74001800e000438e83990131001e396800700021c741cc8ba3012d03362c8857f0185001e15c871d073203ac00080070e32194480d8ba30e3a169c05880530446177418484b705b605ca000c71d0732000438a89e480031cb40008a2f0e3a00041cc815913d1000600387190ca2406c5d18709050616a402982230dee1774000835b00820b6c07c4007800e019439b80072036413c51d89f700ca284c1ca8a2a806b00d40324007800e1c741cc904f019a036206dc72d0319036638483db07ba0b5c1a98375213e01a4823817d0c2207cc31c40cd812606ac80d8ba30e3a033437d8205061212dc0c140cd8e3a406c5d1870900d206ac0c182930149032e33682a5055500d601a8646800f1c6432887271746413c38480cb03561c741cc901b000e033412681a31d3208542de80091d2a18642348568819b1c741cc8737000f0a3c003401b8e121c2c00d40cba13e01a41a140c785aa08ac34e81e70c260cc4419819310d901260248534817f01b4146409d84d61672031c5d500c501ce21c842e80db01b40d983f50e1a1c2c075872904c901b603680730522079437d807303ae01a4036409982aa093a04bc1530c89023600486fa80e708cc036c18300da01e406b81a7199a053c0cc8073011a060a039c18301ae3d6c23f807300da01e418f818f00fa05540a9809716aa0d3c1fd8afb09623b3434f4097830606ac06b8f5b08fe01cc0368079063e063c2d283fb106e12c203ccdeb02ce34fa039c18301ae44040d381ab029e16dc0cc807902ce34fc0398d7b095a3f3427a40738306035c04b818f00f2059c62c87f91eb611fc03e807280f3060c06b81a7029e06640968ccd220237ac0778099023a12b42998078813334c40b6842f0306035c04b818f220237ac63f8f5b08fe069c0a78199035616dc03e8777102213d422e807380e61a7c1038836812f060c04b814d07ca11fa04bd0cb03050236299853700f310cc22e407387f612c2036c0d7220100fe7ad80d700da05341ae871906321944345901f086d00b630b80fc800f019403c81ab05ca03c405f818b018e001c0f28e80800f03640d5806500f20b9407880a1018e35140b78e990132001c05f818b01b600b471e803f013a054c1a6813300e639ac104874f0ff60214050808d0552025c7a880f50982137417a826909e20dc40478a6e812f213c14a80968133032c0668e751d2a02360e886eb09a2129c04c40739c7a04cc6a2802d01420194172830d0a7606f407980730196023473a824704c605845314073800e00fc19285330a6e045c08a8e9300e6009c89940f3841a080c73a82471cdd036e03282e501b20c141d940c7830e065205fc16d02c6351204ec1ab00ca01e417280d900d6071a04bc161162901e60328153035603640d9809700ca028408f80c7017e10d435881290256111c03c807100d6009400f809d1e9241d4259822104260c4c32f8f7906e208440058ae9025e0bc204bc0f1012e028206cc70d134d02fe05f81ab0142151406c8ca102950366032815f0312363a063c163022102fe04983bf07760ec41db8ad916de0cb45964093817e014c049827f0e1601944d3815521161dfc56b82c515fa0ecc4d0825e817f01940aa8c090e66301a049c0650126055456840939f36269a032ca3503b215c200ec05d045e1a343c882750136075400e40118002004403f4005818e046c216800480231ccc0008a1501260004516833b0cda033c0ac80108003000438c826b006a1c3c032403b80a603fa000c70f0076019401d809301e615b434580d902121c14341868b0d2a19cc3968a3f142e000411a8229044e27a4086866c807702fc08185cf017e040c240860700761a0c34580930d2a03cc33981090e5a0ae451f86f70c4a1afc42687e10c9100ee34586510e12014c11182830dee0b6c020805b01b6073c01d82b9130a15dc4c44103817e040c02982830bb9040e345810305720426396899482071a2c34180bf0206120411e899707021a0c29641038bba154406c872d147e1dac50b40d98e5a28ba049c4810e6628143968a0700a6040c38c871d0ca21a2c111809309fe280400a82048127260c15c87090082014c04982830c0e0b6c06c86f682071ccc502872d140e0196029873700ca03fe141804c81e71ccc27484810882139450280930e5a281a049c053050601ee02685dc80cb076451b4051947e014451740638bb20132028d08f0e66019402c905700020564031810f16ea3094524887504620e6c0d2838505da2dda000c07b0002006c3848871058a018c02883b3012604140d588191bdd000602c9057026a01ec031805106fe03cc0828239058a21c41d480010f8103ce3368a49149609740a087db0565024e01a8a4880f7016403d80eb20ae1a2401885b080f7055403f406582aa292a031cb0f00b21cdc58390570e662c4202cc05101d6042c2bb841708e2143403180590dca08c40498817102a1d147e8880110de206c032853105e60f0403d8a4a812720ac085407b87361a2c75640658a1a15ec38040638212016437285ef0bc21c1407980650a1a04ec48a891114fa) (q (ReplayFast.packedGroup 6 0x149c2908e2280a30a14783404980020272022cdb7039e4454202403582d600d201fcfdb0336177201ec0010e66036201dc06d039d00e600085a701a900d60b28d888067000407c40318002012200fc00114ca1ccc533400d93d60044501400180021dfc006400780d21bea000c001000e2032000c099000100360068007000206ac066801f012e029c1cf8f9b006600340038001035603340c18ff500a22b5a00fc0070cfa025c00080cd000e0e7c019800d035603140c18ff50e2e007c018859a803f0334003801e806700340038001035603343848f1d0066202401a85af076602340534035819a001c162800d000206ac3848f9b073e0ecc0534033819a001c78e82c5001a00040d58709065a07b4226401f80b221c2006c007000206ac04880cd003e00341bc839f008a39ca006c007001a16bc2d686ab207600cc06683d1083a029483a8078801b028c004801f019a0e7c0bd80350e3205fc384803300821654006800703561caa01ac0cd000e0e7c01e81ab01221a0c34487170a5a02ca019c0070066023433e40338066001c79686fa806703340038709014a3d043448081006640dc2d7401f819a37fc06f89470d123eec2dc86ff006600d2007c3390071000601f8001019a2642000c08b0002003c06680070e122824061803d13b2285c2d5801f0cfa27f42b6839f011a0d4c05f89c90a1203ac7f440138012427a000c0db000e019407d87370e5e003c50f80010d121b04047871b00121bdc3128a49000e019401d8fe7019d00060008a2b0002004c39b800f000e1c245fa8b9716be301c340870704520ddc39682b9181616ac04a83b1177a13fc1a6846f0d2a13a404f864b0c4a1f443f986f70802010400481b10535004e000800f000e004c03280cd1f36001c16280c900a61cdc5fb85ab03be13fc0d18e7880270004009800704b600043978013800e01d460540018026001c000401380261cbc047803f002603f4248803b149100062cd800081fb001c032873713ed01d639b8c16806b03340038074801f003c0038034801f003c00385332075003e00780db800e03f4032400f81b6003c07dc00700ca05641e340eb8f9a3cea007c3d10efe01840038065019a1cdc4c889cf001e00ea06dc0070a6616ba01fc007007d022e003808a819b001c06680db00c9033685780cd0736001c0758092819b0e6c00380cc81d71cdc04c40dba1160f1c0ac80fe819b03ec07540c5800e16c203acf2d00e9030617f86fa8147001c33e409f8e0e1a54237864b04f5025e38483b28123001c081406f828a087a02ac93900a901663978ad680770904175803b00b21cdc81e8b7080b30164003859b007a413c03790ec80b3406c17582411f760e7c028c737001900ee39b835f0482014c175870907660e7c79c8a3b033e070c5f3401380ca001e135800700a6415c00380130b9e16a40008007003e1bec859847a8027415c000904f0026001c2ee85510b4e16a405880a3142627dc04886d30ed9004e0aa801320ae025c5cc4013800e00ec0008013003d00ee01d8007800e016482b840913ed001e02c80cd013e01440628059000e20ac39680db102e3f4402c9057019a027c047809113223c8406040db800e1cb48458150818b001c0ac8059007a276202cc155000f09ac061801f026e0004003802f153e00da003c06f00021c341d9800720ae01642bd8b9900261cb44454059833e0004003904f20ae37ec0828aef15e2004c396805880df01bc0aa80c480df0004173870d0356036c7cd800720360ecc162806f02263fd206dc10303561c341d98dfb08ca406c06d40c5820a000414c8afc816702cc0628e9f0a4637d2081c19f0346019207fc15301fb1cdc51540f98e5a1ccc60c40f58dde0b82063ca050e66280a038c9e50e66279a012c3c90d260b541d680c703ce1efc35c8f8a804304a40958071004e00940fa802081cb0f1421680ab1ba9033613580008197201c29e40b3818a14842958df880870b1402180b3019a032a05fc2ff020d02f60558b42814727c40088a2a812f09ac003402f829a00ba03cc70d0d123eec81d83670261011604b82b9013100de01781ab0ba21bea017c1ab04d6069c0728ccd00fa0114051897b022e00dc05e802f07461064039402f84d612fc8388555017a0b7c859836f06e20ea4017877b04da16d423b86431fa500de0d585d104d600dc029871d063200f482780070dee0dcc196908b0c4a01bc35984b10af60f9a01bc1ab04d6135c25883e9031e00dc05f819300f103ce0798bc70e5a2f2a079c7330e522f22077cbbb0e662ee206ccaa50e522a8a066ca570b020322051c07d06b9016602c8ba6805f11d40f8877b07be026c017408f9382018439689c481171cbc0324061811e27040308011136e406c045408f9382018400889b7007e165c045c733138501864e085a9007f1cdc03240218c461f7430f4007a1ce067c06684810002413c003808b011e18d40108ccd21fa109c3e28a890e5a014c54540218002001c045806d03061fb40e7401f80020c62003c00700020d7c18c400789020004003801f1a9612dc08986bd1d49007e11e89970356358c35c86bd1b0a35fc2ed80610df5001e2408001209e1c240038021007e352c0d980a50146044c035801f1b6e073c0cb815502463a641e780c8807f0004827823d132e) (ReplayFast.packedGroup 6 0xd606081068057169c058800a800300ac000402d81f60434039402b802201fa014c0350089005e0298049002e044c0008291062e05c43f681b30039005e02981ab04a20004135802f006e051c00b8392804f0fb435e8840804b16c401c85b4803f0c5c0c1812504e2015200bc5a700160d3405886fa80233e6c008801701d6005c0aa866c802f002c15b827f00560a0c01687330b52002401f85a707a20094055801f1b520ff40cf8dc1002e17ec6cb401f805616a413f800900160a0c01f802501560adc0168dcd0e66169c1e883ab199a06b42e98d971b9613a400b803d023614dc0408dc904d60c6c2ac801f004e00a402f403d8056002c2d3873302aa0312016c0e31e4a039c03d4025805616a42d380ef00160adc01585a900120f4413f802d004a046c39980b2805b16a42d38129035a1ac4197826b021e405a012c00b050616a4016807b004a38dc0cf80c6805b09ac00582830b52038c0878e528057002c39b80928007000c04640118e66002e00881550015008605c811c8017002c50940118186002e0168735001600f4015400b8096010c5fb800b0002012c127400b809628ac01680b70096003c8598b29023616a400580430b2602ec5698bbf017e2bfc02086a50042004413583971cb5012e0aa804b016e00b400080610b52280c0d08ecd0021012e021802d02aa000450f90b3043a2ca2023c5d1213d010e01e8043016e00e452440438b4e02da020c00f020100f6394802d812a05540664017819e046c06a40098012001481d4009802e002408a802d000a05648538094805b1cdc00bc00501250026004854b02f200242a287270cbe037c37d4009800a40540d5800901261c9c32f90b3002e0dc436c86fb0a9e10747ac80c90409008e0588108803b0a9c0684011807a00740118011001e26142d48983072219c44c8402382aa004200ec7350e662a62008c7331525003e007838d070e023c766838d07161ccc4c8400f871a0002001c0c90356003c16c870d000600440a4801d04fa16c200ecbcf0dd60812008c70d0b5e16b45e784d1020e081414980b50046408a001c1ab0106032416c8ecd0e1a073c00180410b5e2f3c0e0821f07a23b4c044400f81060324386806500da00ec0918045032e047c007800300de1bea006c6fb06b608bc03b82c101360074183826c80030034000815901b1003600087330e29002e1e98005a0e63e942d385a900220014005809d013e0264048809501561bbc21681b903fa078c08c834b05be056404b400b801a001413587270d2219440088fa50b4e16a4859802d0ba6010c00585a90b4e3e9400880050e4e09ac00690b30ca21a4401685d3008616040a840438ca22d945698bbf00860f14055829710b237646eb8dd309062e62016c02d00162d945698bbf078a3f1a005c1590016278c05e8b43098e2d62016c7110e2600b442c804302b2002c4f180bd16862d64050842d0dde04640fe404396ca2fdc5698bbf01ca304a016c0a1023200b436686cb0d92010c5b28bf715a62efc6098b99045610b415680ca808715f40ac8078805b00b45b28ad3177e304c5cc822b078a219c2f18336805b15f4562807916fa2ea41218254801b09ac39380111f4a169c2d4870b181a3f6c0cd803f11d2154403481831456290450f800d01ee03d2002c5a90b4e3e940088b29017e05545018a41143e001433640118b4e02c413580111d7a1774012c0e71e4900462d380b1002242cc393865f04d616a401f8025010a037c02180111d82169c05890b30e4e197c7d2823b03f6009404280df0b5200fc13585dd095e125420e80570dee140424082410c4a016c025812d0e66042c0568bd300a20ffc15e82bb005a05dc21040258b52169c058803f002242cc0d685d3010d00462d380b10df6169c13580b1004a17742d4803f0e16013484f835706aa014c0f68047062e00440a1404d8d620282012c5a90b4e02c401f8ebd004a1c9c2d380b1009a427c02980ed08bd01362e985a7035a021a01fc03f03360132012c5a701623e942d4826b007e03e4399807501fe036c05380a300b20f1401283771d92022c05940ff81fe002c0ac80ea81ff02ac0818dc480eb03bc03a80c48117427c04540f98e6603fa07bca2b019a15f44fb40dfa0ca410205fcbf715a62efc0028c1280eb037c04f82b701560b1403a8c610cea0b3a00fc0b3017e03e400f80ab0cea089c63080f6800b079c34e800480f32cdc399807881c7038c7924127861200ba091d115039d01c67ab80768003000403840c78002031a021c00100850476000813881e7000407940ef800203ba08bc00104c9045600081688227000415041118002074a03fc00100fd02b600080ac8173000405c410f800207e2086c001042d042e000812682130004230410580020daa041c0010105040e0008ed681ff000452b40fd8002135a07dc001074903e60008b2a81d7000456a40df80022b3a06dc001168903660008a2c81ab00044e840cf80022882066c001148d0326000859c818b00045fc40bf80022aba059c0011641029e0008bc481470004564409f8002300204ec001178d02660008adc812f00045b9409580023052048c0011865023600083a8811700041d3408180022c7203cc001167101d60008a8c80b30004541405380020e8a028c05100a63c0c2918e1e80a7))) (q (q (ReplayFast.packedGroup 4 0xc2007c5cf00130424064800f00061c2c00880150012005c00981ab0e4a048437d80fb0612060c00f82670079004e0088035002d003e007801302121c2c05740138212003c003c70b000d003e06481ab062d000e00980190006428401f40038026003c00180fa8033445400981ab0106032401d4013801e00e413580130ba6173c00d909f065a023401086eb00320c5a00dc00f01f6043414883170b2a006609f801c8027004c1358039001e01ec2b38019002e03ec0b8824a8033003c386832d038e0c5c033808c802709ac00785d1213e023400b803700420b7c035814700e60dbc00c80a4801f008c0098a81002e006c007824a8047006c009802304620712011c0130036005c1ee80a8801f1c34385804f07ba33a400781168037004c19680170046006c135804702e1008e009832d0496005a009c013005200bc00b909f0046002a017c029002645841e885ae805300a42e8909f005e1bea014c04105be0e5c082804104d642cc1cb870d079e01140c182670016060c0d9802902221fdc055801f099e03ca022c7ed007600c400580438af600ca020c013002e0b5c1a9909f0b9200ac2b285670b9e010402e800b0fee0c3409f83bd01a61caa020c3dd009e21dc09f811e802700e4009803f802e002c0088108807b000439581b3037d) (ReplayFast.packedGroup 2 0x35c00a80fd001a00b200ac00904d6003c41f86bd0fbd001e0a38037001208cc0f4897b000600e40d6800f0022001c093830b004e09cc086400f8012174c0048063002a005c3868011001e00640c1801f046d00662678024801f003c00a90e10df500560048063001e1bec03880e105220c240c140138086)) (q (ReplayFast.packedGroup 1 0x1c03d803b0162004a003c005000e0032002c005001b05540194005801209ac01c800f00060014015801100f6005c1eb81ad00fa3334074807701ba) (ReplayFast.packedGroup 0 0x2002c004826b0072003c001800501e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25138 : (runProg 6 (evenMask 217) (s25138,get4 s25138 0) p25138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h13 h15 h32 h64 h78 h79 h96 h106 h109 h111 h120 h122 h123 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25138 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R Z4852 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1627 32),(R Z5812 u120 120),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2607 u122 122),Z7098,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z207 65),Z3890,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R Z5144 u120 120),Z1134,Z1134⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z7435,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z452,Z4478,Z452,Z452⟩,⟨Z1316,(R Z5395 u109 109),Z1316,Z1316⟩,⟨(R Z2079 u120 120),Z6606,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7771,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z670,(R Z4756 u78 78),Z670,Z670⟩,⟨Z1510,(R (R Z5664 u106 106) u109 109),Z1510,Z1510⟩,⟨Z2358,Z6872,Z2358,Z2358⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z4874 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1761,Z5846,Z1761,Z1761⟩,⟨(R Z2663 u123 123),Z7140,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z277,(R Z4022 u78 78),Z277,Z277⟩,⟨Z1172,Z5186,Z1172,Z1172⟩,⟨Z1961,Z6316,Z1961,Z1961⟩,⟨(R u53 Z2821 53),Z7464,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z535,Z4546,Z535,Z535⟩,⟨Z1348,Z5462,Z1348,Z1348⟩,⟨Z2147,Z6727,Z2147,Z2147⟩,Z3211⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4774 u78 78) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1548 u96 96),(R Z5689 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6910,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R Z4894 u78 78) u120 120),Z1076,Z1076⟩,⟨Z1816,Z5970,Z1816,Z1816⟩,⟨(R u53 Z2725 53),Z7195,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4182,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,Z5234,Z1211,Z1211⟩,⟨Z1977,Z6402,Z1977,Z1977⟩,⟨(R u57 Z2915 57),Z7633,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4644 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1384,Z5536,Z1384,Z1384⟩,⟨Z2219,Z6781,Z2219,Z2219⟩,Z3331⟩,⟨⟨(R u65 Z851 65),(R (R Z4795 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,(R Z5730 u109 109),Z1564,Z1564⟩,⟨(R u64 Z2471 64),Z6971,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,Z5087,Z1110,Z1110⟩,⟨(R u68 Z1854 68),Z6053,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z7261,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4310,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),Z5312,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2023 111),Z6486,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2953 57),Z7663,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u13 Z654 13),Z4686,(R u13 Z654 13),(R u13 Z654 13)⟩,⟨(R u13 Z1450 13),(R Z5560 u109 109),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R u124 Z2276 124),Z6824,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3385⟩,⟨⟨Z916,(R Z4820 u78 78),Z916,Z916⟩,⟨(R u32 Z1611 32),(R (R Z5770 u106 106) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7032,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z4859 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1694 65),(R Z5821 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u122 122),Z7112,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z225 u77 77),(R Z3986 u78 78),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1151,(R (R Z5153 u106 106) u120 120),Z1151,Z1151⟩,⟨Z1942,Z6194,Z1942,Z1942⟩,⟨(R u117 Z2787 117),Z7445,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z462,Z4494,Z462,Z462⟩,⟨Z1326,(R Z5408 u120 120),Z1326,Z1326⟩,⟨Z2083,Z6630,Z2083,Z2083⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7792,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 (R u13 Z707 13) 15),(R (R Z4760 u78 78) u109 109),(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,⟨(R u32 Z1514 32),(R Z5671 u106 106),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2362,Z6886,Z2362,Z2362⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R Z4878 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1765,(R Z5853 u120 120),Z1765,Z1765⟩,⟨Z2678,Z7154,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4034 u78 78) u120 120),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1179,Z5194,Z1179,Z1179⟩,⟨Z1965,Z6330,Z1965,Z1965⟩,⟨(R u117 Z2845 117),Z7479,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4570 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1359,(R (R Z5484 u109 109) u120 120),Z1359,Z1359⟩,⟨Z2152,Z6738,Z2152,Z2152⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4778 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5698 u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2435 111),Z6934,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R (R Z4900 u78 78) u120 120),Z1087,Z1087⟩,⟨(R u4 Z1825 4),Z5986,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),Z7200,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4222 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5266,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2007,Z6426,Z2007,Z2007⟩,⟨(R u57 Z2922 57),Z7643,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4654,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1392 u123 123),(R (R Z5543 u106 106) u109 109),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u111 Z2226 111),Z6788,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3341⟩,⟨⟨Z879,(R (R Z4803 u78 78) u106 106),Z879,Z879⟩,⟨(R u15 Z1570 15),(R Z5749 u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u111 Z2481 111),Z6975,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1117,Z5103,Z1117,Z1117⟩,⟨(R u68 Z1862 68),Z6078,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z7281,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,Z4344,Z387,Z387⟩,⟨Z1282,Z5333,Z1282,Z1282⟩,⟨Z2033,Z6536,Z2033,Z2033⟩,⟨(R u57 Z3010 57),Z7678,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u13 Z658 13),(R Z4696 u120 120),(R u13 Z658 13),(R u13 Z658 13)⟩,⟨Z1495,(R Z5565 u109 109),Z1495,Z1495⟩,⟨(R Z2290 u106 106),Z6840,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3417⟩,⟨⟨Z938,(R Z4825 u78 78),Z938,Z938⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5778 u106 106),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7048,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R (R Z4863 u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1706,(R Z5827 u109 109),Z1706,Z1706⟩,⟨Z2634,Z7118,Z2634,Z2634⟩⟩,⟨⟨Z249,(R Z3996 u78 78),Z249,Z249⟩,⟨Z1158,(R Z5166 u109 109),Z1158,Z1158⟩,⟨Z1949,Z6214,Z1949,Z1949⟩,⟨Z2806,Z7453,Z2806,Z2806⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4509,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1337 u122 122),Z5417,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2093 57),Z6666,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z3170 64),Z7804,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4764 u78 78) u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1518,(R Z5676 u120 120),Z1518,Z1518⟩,⟨Z2366,Z6895,Z2366,Z2366⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3791,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4883 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,Z5862,Z1789,Z1789⟩,⟨(R u124 Z2694 124),Z7163,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z317,(R Z4046 u78 78),Z317,Z317⟩,⟨(R u32 Z1184 32),Z5223,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1969,Z6350,Z1969,Z1969⟩,⟨(R u64 Z2864 64),Z7523,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4608 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,Z5508,Z1367,Z1367⟩,⟨Z2161,Z6744,Z2161,Z2161⟩,(R u64 Z3278 64)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4783 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5707,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z6938,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1097,Z5061,Z1097,Z1097⟩,⟨(R u4 Z1833 4),Z6002,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z7232,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4238 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R Z5285 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2012 111),Z6455,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2939 121),Z7647,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4668,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1418 u60 60),(R Z5549 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2242,Z6800,Z2242,Z2242⟩,Z3355⟩,⟨⟨Z888,(R Z4811 u78 78),Z888,Z888⟩,⟨Z1592,(R Z5759 u106 106),Z1592,Z1592⟩,⟨(R u111 Z2487 111),Z6995,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3879,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,(R Z5111 u120 120),Z1122,Z1122⟩,⟨(R u53 Z1879 53),Z6122,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),Z7423,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4390 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R Z5359 u120 120),Z1302,Z1302⟩,⟨Z2052,Z6550,Z2052,Z2052⟩,⟨(R u57 Z3014 57),Z7701,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u13 Z662 13),(R Z4718 u120 120),(R u13 Z662 13),(R u13 Z662 13)⟩,⟨(R Z1499 u77 77),(R Z5573 u120 120),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2350,Z6856,Z2350,Z2350⟩,Z3424⟩,⟨⟨Z956,(R (R Z4841 u78 78) u109 109),Z956,Z956⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5785 u106 106) u120 120),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2576,Z7072,Z2576,Z2576⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z4868 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1734,(R Z5837 u109 109),Z1734,Z1734⟩,⟨Z2649,Z7132,Z2649,Z2649⟩⟩,⟨⟨Z264,(R (R Z4012 u78 78) u106 106),Z264,Z264⟩,⟨Z1164,(R Z5174 u120 120),Z1164,Z1164⟩,⟨Z1954,Z6306,Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z7457,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,(R Z4522 u109 109),Z493,Z493⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨(R (R Z2131 u106 106) u109 109),Z6716,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7833,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4769 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1533,(R (R Z5683 u109 109) u120 120),Z1533,Z1533⟩,⟨(R (R Z2395 u106 106) u109 109),Z6906,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3800,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4888 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1808,(R Z5871 u120 120),Z1808,Z1808⟩,⟨(R Z2715 u120 120),Z7191,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z330,Z4134,Z330,Z330⟩,⟨(R u32 Z1197 32),Z5228,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1973,Z6374,Z1973,Z1973⟩,⟨(R u64 Z2877 64),Z7542,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4633 u109 109) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1373,Z5530,Z1373,Z1373⟩,⟨(R Z2210 u47 47),Z6754,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z4789 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1560 32),(R Z5721 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2465,Z6944,Z2465,Z2465⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3839,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1102,Z5072,Z1102,Z1102⟩,⟨(R u4 Z1838 4),Z6016,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z7251,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4286,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z5297,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2018 111),Z6466,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2944 121),Z7656,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 (R u13 Z615 13) 15),Z4672,(R u15 (R u13 Z615 13) 15),(R u15 (R u13 Z615 13) 15)⟩,⟨(R u124 Z1435 124),(R Z5555 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2266 u60 60),Z6819,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3375⟩,⟨⟨Z911,(R (R Z4816 u78 78) u106 106),Z911,Z911⟩,⟨(R Z1601 u96 96),(R (R Z5766 u106 106) u109 109),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2495,Z7005,Z2495,Z2495⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3883,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,(R Z5130 u109 109),Z1126,Z1126⟩,⟨(R u117 Z1907 117),Z6146,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7428,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4414,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,(R Z5381 u106 106),Z1311,Z1311⟩,⟨Z2060,Z6570,Z2060,Z2060⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7750,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z666,Z4732,Z666,Z666⟩,⟨(R u32 Z1503 32),Z5654,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2354,Z6864,Z2354,Z2354⟩,Z3451⟩,⟨⟨Z967,(R Z4847 u78 78),Z967,Z967⟩,⟨(R u32 Z1623 32),(R Z5794 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2585,Z7077,Z2585,Z2585⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R (R Z4855 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),(R Z5813 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),Z7108,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3980 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,Z5146,Z1135,Z1135⟩,⟨Z1935,Z6174,Z1935,Z1935⟩,⟨(R u117 Z2784 117),Z7438,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z456,(R Z4482 u109 109),Z456,Z456⟩,⟨Z1319,(R Z5396 u109 109),Z1319,Z1319⟩,⟨(R Z2080 u120 120),Z6610,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7772,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z671,(R Z4757 u78 78),Z671,Z671⟩,⟨(R u32 Z1511 32),(R Z5665 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2359,Z6874,Z2359,Z2359⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4875 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1762 u106 106),(R Z5848 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2665 u123 123),Z7141,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4024 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,(R Z5188 u120 120),Z1176,Z1176⟩,⟨Z1962,Z6318,Z1962,Z1962⟩,⟨(R u53 Z2822 53),Z7474,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4554 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1349,(R (R Z5465 u106 106) u109 109),Z1349,Z1349⟩,⟨Z2149,Z6733,Z2149,Z2149⟩,(R Z3237 u47 47)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4775 u78 78),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5691,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6911,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3808,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,(R Z4896 u78 78),Z1081,Z1081⟩,⟨Z1817,Z5974,Z1817,Z1817⟩,⟨(R u53 Z2726 53),Z7196,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4186,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1229 u96 96),Z5249,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1984,Z6410,Z1984,Z1984⟩,⟨(R u57 Z2916 57),Z7634,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4646 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1389 u123 123),(R Z5538 u120 120),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u111 Z2220 111),Z6783,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3333⟩,⟨⟨Z864,(R Z4797 u78 78),Z864,Z864⟩,⟨(R u15 Z1565 15),(R Z5739 u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2472,Z6972,Z2472,Z2472⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,Z5095,Z1113,Z1113⟩,⟨(R u68 Z1857 68),Z6054,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z7263,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4311,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),Z5313,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2026,Z6494,Z2026,Z2026⟩,⟨(R u57 Z2954 57),Z7665,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u13 Z655 13),Z4690,(R u13 Z655 13),(R u13 Z655 13)⟩,⟨Z1469,(R Z5561 u109 109),Z1469,Z1469⟩,⟨(R u124 Z2278 124),Z6825,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3412⟩,⟨⟨Z917,(R Z4821 u78 78),Z917,Z917⟩,⟨(R u32 Z1612 32),(R Z5772 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7038,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1698 65),(R Z5822 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7113,Z2613,Z2613⟩⟩,⟨⟨Z228,(R Z3988 u78 78),Z228,Z228⟩,⟨Z1153,(R Z5156 u106 106),Z1153,Z1153⟩,⟨Z1943,Z6202,Z1943,Z1943⟩,⟨(R u117 Z2788 117),Z7447,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z464,(R Z4498 u120 120),Z464,Z464⟩,⟨Z1328,Z5411,Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z6638,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7797,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 (R u13 Z708 13) 15),(R Z4761 u78 78),(R u15 (R u13 Z708 13) 15),(R u15 (R u13 Z708 13) 15)⟩,⟨(R u32 Z1515 32),(R Z5672 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2363,Z6888,Z2363,Z2363⟩,Z3481⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,⟨(R Z2690 u60 60),Z7158,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4036 u78 78) u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1180,(R Z5204 u120 120),Z1180,Z1180⟩,⟨Z1966,Z6334,Z1966,Z1966⟩,⟨(R u117 Z2846 117),Z7484,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4574 u106 106) u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1363,(R Z5486 u109 109),Z1363,Z1363⟩,⟨Z2154,Z6739,Z2154,Z2154⟩,(R u64 Z3272 64)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4779 u78 78),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1553,Z5701,Z1553,Z1553⟩,⟨(R u111 Z2444 111),Z6935,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z4903 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1827 4),Z5990,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z7228,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4226,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5269 u106 106) u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u111 Z2008 111),Z6450,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2927 57),Z7644,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4658 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1393 u123 123),(R Z5544 u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u111 Z2228 111),Z6789,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3351⟩,⟨⟨Z882,(R (R Z4805 u78 78) u109 109),Z882,Z882⟩,⟨(R u15 Z1572 15),Z5752,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 Z2482 111),Z6976,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3875,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1118,(R Z5105 u106 106),Z1118,Z1118⟩,⟨(R u68 Z1863 68),Z6086,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z7402,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4354 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z5336 u120 120),Z1288,Z1288⟩,⟨Z2038,Z6538,Z2038,Z2038⟩,⟨(R u57 Z3011 57),Z7683,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u13 Z659 13),Z4702,(R u13 Z659 13),(R u13 Z659 13)⟩,⟨(R Z1496 u77 77),Z5566,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2316 u47 47),Z6843,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3418⟩,⟨⟨Z940,(R Z4838 u78 78),Z940,Z940⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5781 u106 106),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7049,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,(R (R Z5828 u109 109) u120 120),Z1712,Z1712⟩,⟨Z2635,Z7124,Z2635,Z2635⟩⟩,⟨⟨Z250,(R Z4004 u78 78),Z250,Z250⟩,⟨Z1160,(R (R Z5168 u109 109) u120 120),Z1160,Z1160⟩,⟨Z1950,Z6294,Z1950,Z1950⟩,⟨(R u53 Z2807 53),Z7454,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4510,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1338 u122 122),(R Z5423 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2095 57),Z6674,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3174 64),Z7806,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u15 (R u13 Z716 13) 15),(R Z4766 u78 78),(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨Z1519,Z5678,Z1519,Z1519⟩,⟨Z2367,Z6897,Z2367,Z2367⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3792,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4884 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,(R Z5864 u120 120),Z1790,Z1790⟩,⟨(R u124 Z2700 124),Z7168,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z323,(R Z4048 u78 78),Z323,Z323⟩,⟨Z1186,Z5224,Z1186,Z1186⟩,⟨Z1970,Z6354,Z1970,Z1970⟩,⟨Z2865,Z7525,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z554 4),(R Z4624 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1368,Z5523,Z1368,Z1368⟩,⟨Z2189,Z6749,Z2189,Z2189⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u1 Z814 1),(R Z4784 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1557 32),(R (R Z5709 u106 106) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6939,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1098,(R Z5065 u109 109),Z1098,Z1098⟩,⟨(R u4 Z1834 4),Z6006,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z7234,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4240 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R (R Z5288 u109 109) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2013,Z6456,Z2013,Z2013⟩,⟨(R u121 Z2940 121),Z7648,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 (R u13 Z602 13) 15),Z4669,(R u15 (R u13 Z602 13) 15),(R u15 (R u13 Z602 13) 15)⟩,⟨(R u124 Z1424 124),(R Z5550 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2243,Z6801,Z2243,Z2243⟩,Z3357⟩,⟨⟨Z899,(R Z4812 u78 78),Z899,Z899⟩,⟨Z1594,(R (R Z5761 u106 106) u109 109),Z1594,Z1594⟩,⟨(R u111 Z2489 111),Z7001,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,Z5113,Z1123,Z1123⟩,⟨(R u53 Z1885 53),Z6130,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),Z7424,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4392 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,Z5362,Z1305,Z1305⟩,⟨Z2055,Z6554,Z2055,Z2055⟩,⟨(R u57 Z3015 57),Z7742,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z663,(R Z4720 u120 120),Z663,Z663⟩,⟨Z1500,(R Z5582 u120 120),Z1500,Z1500⟩,⟨Z2351,Z6857,Z2351,Z2351⟩,Z3427⟩,⟨⟨Z961,(R Z4842 u78 78),Z961,Z961⟩,⟨(R u32 Z1620 32),(R Z5788 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2580,Z7073,Z2580,Z2580⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z4869 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1736,(R Z5839 u120 120),Z1736,Z1736⟩,⟨Z2658,Z7133,Z2658,Z2658⟩⟩,⟨⟨Z270,(R Z4016 u78 78),Z270,Z270⟩,⟨Z1165,Z5176,Z1165,Z1165⟩,⟨Z1955,Z6310,Z1955,Z1955⟩,⟨(R u53 Z2818 53),Z7459,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4530,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1344,(R Z5444 u106 106),Z1344,Z1344⟩,⟨Z2138,Z6719,Z2138,Z2138⟩,⟨(R (R Z3206 u122 122) u128 128),Z7838,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4770 u78 78),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1535,(R Z5685 u109 109),Z1535,Z1535⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6907,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4890 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1813,Z5954,Z1813,Z1813⟩,⟨(R u53 Z2722 53),Z7192,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4162,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1200 32),Z5229,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1974,Z6378,Z1974,Z1974⟩,⟨Z2878,Z7555,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4634 u109 109) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1375,Z5531,Z1375,Z1375⟩,⟨(R Z2212 u47 47),Z6755,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3317⟩,⟨⟨(R u65 Z843 65),(R (R Z4791 u78 78) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5723,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u64 Z2466 64),Z6947,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,Z5074,Z1104,Z1104⟩,⟨(R u68 Z1848 68),Z6022,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z7253,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4298 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z5299 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2020 111),Z6470,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7660,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u13 Z618 13),Z4674,(R u13 Z618 13),(R u13 Z618 13)⟩,⟨(R u124 Z1436 124),Z5557,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2267 u60 60),Z6821,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3376⟩,⟨⟨Z913,(R Z4817 u78 78),Z913,Z913⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5767 u106 106) u109 109),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2498,Z7010,Z2498,Z2498⟩,Z3632⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z3884,(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1127,(R Z5134 u120 120),Z1127,Z1127⟩,⟨(R u117 Z1909 117),Z6150,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),Z7430,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z436 u77 77),Z4418,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1313,(R Z5382 u109 109),Z1313,Z1313⟩,⟨Z2067,Z6578,Z2067,Z2067⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7755,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z667,(R Z4751 u78 78),Z667,Z667⟩,⟨(R u32 Z1504 32),(R Z5655 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2355,Z6865,Z2355,Z2355⟩,Z3454⟩,⟨⟨Z969,(R Z4848 u78 78),Z969,Z969⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5802,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2598,Z7078,Z2598,Z2598⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4857 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),Z5816,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z7109,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z213 65),(R Z3982 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,(R (R Z5149 u106 106) u109 109),Z1137,Z1137⟩,⟨Z1937,Z6185,Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z7440,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z459,Z4486,Z459,Z459⟩,⟨Z1320,Z5401,Z1320,Z1320⟩,⟨(R Z2081 u120 120),Z6614,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7783,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z678,(R (R Z4758 u78 78) u106 106),Z678,Z678⟩,⟨(R u32 Z1512 32),(R (R Z5668 u106 106) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2360,Z6879,Z2360,Z2360⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z4876 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1763 u106 106),(R Z5849 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z7146,Z2666,Z2666⟩⟩,⟨⟨(R Z280 u78 78),(R Z4028 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,(R Z5189 u120 120),Z1177,Z1177⟩,⟨Z1963,Z6322,Z1963,Z1963⟩,⟨(R u117 Z2843 117),Z7475,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4560 u106 106) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1351,(R Z5466 u106 106),Z1351,Z1351⟩,⟨Z2150,Z6736,Z2150,Z2150⟩,(R u111 Z3257 111)⟩,⟨⟨(R u32 Z774 32),(R (R Z4776 u78 78) u109 109),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5692,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2432 111),Z6913,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3809,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R Z4897 u78 78),Z1082,Z1082⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z7197,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4198,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5254 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2001 u47 47),Z6418,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2917 57),Z7637,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4650,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1390 u123 123),Z5540,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u111 Z2222 111),Z6784,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3337⟩,⟨⟨Z869,(R Z4798 u78 78),Z869,Z869⟩,⟨(R u15 Z1567 15),Z5745,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u64 Z2473 64),Z6973,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R Z5098 u120 120),Z1114,Z1114⟩,⟨(R u68 Z1859 68),Z6062,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z7266,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4332 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R Z5317 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z6502,Z2030,Z2030⟩,⟨(R u57 Z2955 57),Z7669,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u13 Z656 13),Z4692,(R u13 Z656 13),(R u13 Z656 13)⟩,⟨Z1474,(R (R Z5562 u109 109) u120 120),Z1474,Z1474⟩,⟨(R u124 Z2285 124),Z6827,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3413⟩,⟨⟨Z926,(R (R Z4822 u78 78) u120 120),Z926,Z926⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5773 u106 106),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7041,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R (R Z4861 u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1700 65),(R (R Z5824 u109 109) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2622,Z7114,Z2622,Z2622⟩⟩,⟨⟨Z242,(R Z3992 u78 78),Z242,Z242⟩,⟨Z1155,Z5163,Z1155,Z1155⟩,⟨Z1945,Z6206,Z1945,Z1945⟩,⟨(R u117 Z2789 117),Z7449,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z466,(R Z4500 u120 120),Z466,Z466⟩,⟨Z1331,(R Z5413 u120 120),Z1331,Z1331⟩,⟨(R u57 Z2089 57),Z6654,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7799,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4762 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1516 32),Z5673,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2364,Z6889,Z2364,Z2364⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1044,(R (R Z4881 u78 78) u109 109),Z1044,Z1044⟩,⟨Z1782,Z5856,Z1782,Z1782⟩,⟨(R Z2691 u60 60),Z7159,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z304,(R Z4042 u78 78),Z304,Z304⟩,⟨Z1181,Z5208,Z1181,Z1181⟩,⟨Z1967,Z6336,Z1967,Z1967⟩,⟨(R u117 Z2847 117),Z7502,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z546,(R (R Z4576 u106 106) u120 120),Z546,Z546⟩,⟨Z1364,Z5493,Z1364,Z1364⟩,⟨Z2157,Z6742,Z2157,Z2157⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4780 u78 78) u120 120),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1554 32),(R Z5703 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z6936,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,Z5057,Z1090,Z1090⟩,⟨(R u4 Z1828 4),Z5994,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7229,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4230,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5270 u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2010,Z6453,Z2010,Z2010⟩,⟨(R u57 Z2928 57),Z7645,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4660 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R Z5545 u106 106),Z1394,Z1394⟩,⟨(R u111 Z2233 111),Z6796,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3352⟩,⟨⟨Z885,(R Z4806 u78 78),Z885,Z885⟩,⟨(R u15 Z1573 15),(R (R Z5753 u106 106) u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2484 111),Z6977,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3876,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1119,(R Z5107 u109 109),Z1119,Z1119⟩,⟨(R u68 Z1864 68),Z6102,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z7407,Z2753,Z2753⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z4362,(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨Z1296,Z5338,Z1296,Z1296⟩,⟨Z2044,Z6542,Z2044,Z2044⟩,⟨(R u57 Z3012 57),Z7691,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u13 Z660 13),(R Z4714 u120 120),(R u13 Z660 13),(R u13 Z660 13)⟩,⟨(R Z1497 u77 77),Z5570,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2348,Z6844,Z2348,Z2348⟩,Z3420⟩,⟨⟨Z941,(R (R Z4839 u78 78) u106 106),Z941,Z941⟩,⟨(R u32 Z1617 32),(R Z5782 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7068,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z4866 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1720,(R (R Z5833 u109 109) u120 120),Z1720,Z1720⟩,⟨Z2639,Z7128,Z2639,Z2639⟩⟩,⟨⟨Z251,(R Z4006 u78 78),Z251,Z251⟩,⟨Z1161,(R Z5170 u109 109),Z1161,Z1161⟩,⟨Z1951,Z6298,Z1951,Z1951⟩,⟨(R u53 Z2809 53),Z7455,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4511,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1339 u122 122),Z5424,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2123 121),Z6694,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3183,Z7819,Z3183,Z3183⟩⟩,⟨⟨(R u15 (R u13 Z717 13) 15),(R Z4767 u78 78),(R u15 (R u13 Z717 13) 15),(R u15 (R u13 Z717 13) 15)⟩,⟨Z1520,Z5679,Z1520,Z1520⟩,⟨Z2368,Z6902,Z2368,Z2368⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3794,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4885 u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1802,(R Z5865 u120 120),Z1802,Z1802⟩,⟨(R u124 Z2706 124),Z7189,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z328 u79 79),Z4122,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1190 32),(R Z5225 u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1971,Z6362,Z1971,Z1971⟩,⟨(R u64 Z2867 64),Z7526,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4626 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1370,(R Z5524 u109 109),Z1370,Z1370⟩,⟨Z2191,Z6751,Z2191,Z2191⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u1 Z817 1),(R Z4785 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1558 32),(R (R Z5713 u106 106) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z6940,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1100,Z5066,Z1100,Z1100⟩,⟨(R u4 Z1836 4),Z6010,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z7236,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4246,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z5290 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2014 111),Z6458,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2942 121),Z7650,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 (R u13 Z603 13) 15),Z4670,(R u15 (R u13 Z603 13) 15),(R u15 (R u13 Z603 13) 15)⟩,⟨(R u124 Z1429 124),(R Z5551 u109 109),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2264,Z6802,Z2264,Z2264⟩,Z3359⟩,⟨⟨Z901,(R Z4814 u78 78),Z901,Z901⟩,⟨Z1597,(R (R Z5762 u106 106) u109 109),Z1597,Z1597⟩,⟨Z2491,Z7002,Z2491,Z2491⟩,Z3618⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3881,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R Z5128 u106 106),Z1124,Z1124⟩,⟨(R u117 Z1900 117),Z6134,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),Z7425,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4394,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1308,(R (R Z5374 u106 106) u109 109),Z1308,Z1308⟩,⟨Z2056,Z6556,Z2056,Z2056⟩,⟨(R u124 Z3098 124),Z7743,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z664,Z4730,Z664,Z664⟩,⟨(R u32 Z1501 32),(R Z5583 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2352,Z6859,Z2352,Z2352⟩,Z3428⟩,⟨⟨Z964,(R Z4843 u78 78),Z964,Z964⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5789 u109 109),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2581,Z7074,Z2581,Z2581⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z4871 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1738,Z5841,Z1738,Z1738⟩,⟨(R Z2660 u123 123),Z7135,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4018 u78 78) u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1166,Z5177,Z1166,Z1166⟩,⟨Z1957,Z6312,Z1957,Z1957⟩,⟨(R u53 Z2819 53),Z7462,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,(R Z4538 u120 120),Z517,Z517⟩,⟨Z1346,Z5452,Z1346,Z1346⟩,⟨Z2140,Z6723,Z2140,Z2140⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z758,(R Z4772 u78 78),Z758,Z758⟩,⟨Z1544,(R Z5686 u109 109),Z1544,Z1544⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6908,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4892 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1814,Z5958,Z1814,Z1814⟩,⟨(R u53 Z2723 53),Z7193,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4174 u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u32 Z1202 32),(R Z5231 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1975,Z6386,Z1975,Z1975⟩,⟨(R u64 Z2879 64),Z7568,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4635 u109 109) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1378,(R Z5532 u106 106),Z1378,Z1378⟩,⟨(R Z2215 u47 47),Z6758,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3321⟩,⟨⟨(R u65 Z845 65),(R Z4792 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1562 32),(R Z5725 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u64 Z2468 64),Z6953,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1107,(R Z5084 u120 120),Z1107,Z1107⟩,⟨(R u68 Z1851 68),Z6034,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z7259,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4306,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R Z5308 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2021 111),Z6474,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2951 57),Z7661,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u13 Z619 13),(R Z4678 u120 120),(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R Z1441 u96 96),Z5558,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2268 u60 60),Z6822,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3380⟩,⟨⟨Z914,(R (R Z4818 u78 78) u109 109),Z914,Z914⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5768 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2506 u128 128),Z7012,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3885,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1128,Z5137,Z1128,Z1128⟩,⟨(R u117 Z1913 117),Z6154,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),Z7432,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,Z4470,Z440,Z440⟩,⟨Z1314,(R Z5390 u109 109),Z1314,Z1314⟩,⟨Z2071,Z6582,Z2071,Z2071⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7759,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z668,(R Z4752 u78 78),Z668,Z668⟩,⟨Z1505,(R Z5659 u120 120),Z1505,Z1505⟩,⟨Z2356,Z6869,Z2356,Z2356⟩,Z3455⟩,⟨⟨Z970,(R (R Z4849 u78 78) u106 106),Z970,Z970⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5807 u120 120),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2599,Z7080,Z2599,Z2599⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3721,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z4858 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),(R (R Z5819 u109 109) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u122 122),Z7110,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3984 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R Z5150 u106 106),Z1146,Z1146⟩,⟨Z1939,Z6186,Z1939,Z1939⟩,⟨(R u117 Z2786 117),Z7444,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z461,Z4490,Z461,Z461⟩,⟨Z1325,Z5402,Z1325,Z1325⟩,⟨(R Z2082 u120 120),Z6622,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7787,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 (R u13 Z706 13) 15),(R Z4759 u78 78),(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,⟨(R u32 Z1513 32),(R Z5670 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2361,Z6884,Z2361,Z2361⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R Z4877 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1764 u106 106),Z5852,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,Z7148,Z2667,Z2667⟩⟩,⟨⟨Z281,(R Z4032 u78 78),Z281,Z281⟩,⟨Z1178,Z5192,Z1178,Z1178⟩,⟨Z1964,Z6326,Z1964,Z1964⟩,⟨(R u117 Z2844 117),Z7477,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z543,(R Z4566 u106 106),Z543,Z543⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨Z2151,Z6737,Z2151,Z2151⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4777 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1551 u78 78),Z5697,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2433 111),Z6915,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1084,(R (R Z4899 u78 78) u120 120),Z1084,Z1084⟩,⟨(R u4 Z1822 4),Z5982,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z7198,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4206,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1231 u120 120),Z5257,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2003 u47 47),Z6422,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2920 57),Z7639,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4652,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1391 u123 123),(R Z5542 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2224,Z6787,Z2224,Z2224⟩,Z3339⟩,⟨⟨Z877,(R Z4799 u78 78),Z877,Z877⟩,⟨(R u15 Z1569 15),(R Z5748 u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u64 Z2474 64),Z6974,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1116,Z5100,Z1116,Z1116⟩,⟨(R u68 Z1860 68),Z6070,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z7279,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4342,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R Z5332 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2032,Z6510,Z2032,Z2032⟩,⟨(R u57 Z2956 57),Z7674,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u13 Z657 13),(R Z4694 u120 120),(R u13 Z657 13),(R u13 Z657 13)⟩,⟨Z1475,(R Z5564 u109 109),Z1475,Z1475⟩,⟨(R u124 Z2287 124),Z6835,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3415⟩,⟨⟨Z935,(R Z4824 u78 78),Z935,Z935⟩,⟨(R u32 Z1614 32),(R (R Z5775 u106 106) u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7047,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z4862 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1703 65),(R Z5826 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z7116,Z2623,Z2623⟩⟩,⟨⟨Z248,(R Z3994 u78 78),Z248,Z248⟩,⟨Z1157,(R Z5165 u109 109),Z1157,Z1157⟩,⟨Z1948,Z6210,Z1948,Z1948⟩,⟨(R Z2805 u120 120),Z7451,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z469,Z4506,Z469,Z469⟩,⟨(R Z1336 u122 122),(R Z5414 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2091 57),Z6658,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3158,Z7803,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z711 15),(R Z4763 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1517,Z5675,Z1517,Z1517⟩,⟨Z2365,Z6892,Z2365,Z2365⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3789,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,(R Z5859 u120 120),Z1787,Z1787⟩,⟨(R Z2692 u60 60),Z7161,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z311,(R Z4044 u78 78),Z311,Z311⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨Z1968,Z6342,Z1968,Z1968⟩,⟨(R u117 Z2848 117),Z7507,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4586 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1366,(R Z5505 u120 120),Z1366,Z1366⟩,⟨Z2159,Z6743,Z2159,Z2159⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4782 u78 78),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1555 32),(R Z5704 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z6937,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,Z5059,Z1093,Z1093⟩,⟨(R u4 Z1831 4),Z5998,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z7230,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4234,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,Z5283,Z1235,Z1235⟩,⟨(R u111 Z2011 111),Z6454,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2929 57),Z7646,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4666,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1395 32),(R (R Z5547 u106 106) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2239 u123 123),Z6798,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3353⟩,⟨⟨Z887,(R (R Z4809 u78 78) u120 120),Z887,Z887⟩,⟨Z1590,(R (R Z5757 u106 106) u120 120),Z1590,Z1590⟩,⟨(R u111 Z2485 111),Z6978,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1120,Z5108,Z1120,Z1120⟩,⟨(R u53 Z1874 53),Z6110,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z7414,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),Z4364,(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨Z1299,(R Z5355 u109 109),Z1299,Z1299⟩,⟨Z2046,Z6546,Z2046,Z2046⟩,⟨(R u57 Z3013 57),Z7693,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u13 Z661 13),(R Z4716 u120 120),(R u13 Z661 13),(R u13 Z661 13)⟩,⟨(R Z1498 u77 77),Z5571,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2349,Z6852,Z2349,Z2349⟩,Z3422⟩,⟨⟨Z942,(R Z4840 u78 78),Z942,Z942⟩,⟨(R u32 Z1618 32),(R (R Z5784 u106 106) u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2560,Z7070,Z2560,Z2560⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R Z4867 u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1729,(R (R Z5834 u109 109) u120 120),Z1729,Z1729⟩,⟨Z2645,Z7129,Z2645,Z2645⟩⟩,⟨⟨Z254,(R Z4008 u78 78),Z254,Z254⟩,⟨Z1163,(R Z5171 u109 109),Z1163,Z1163⟩,⟨Z1952,Z6302,Z1952,Z1952⟩,⟨(R u53 Z2810 53),Z7456,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4514 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1340 u122 122),Z5425,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2125 121),Z6713,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3204,Z7821,Z3204,Z3204⟩⟩,⟨⟨(R u15 (R u13 Z719 13) 15),(R Z4768 u78 78),(R u15 (R u13 Z719 13) 15),(R u15 (R u13 Z719 13) 15)⟩,⟨Z1531,(R Z5680 u109 109),Z1531,Z1531⟩,⟨Z2388,Z6905,Z2388,Z2388⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4887 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1803,Z5868,Z1803,Z1803⟩,⟨(R u124 Z2707 124),Z7190,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z329 u79 79),Z4124,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1191 32),(R Z5227 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1972,Z6370,Z1972,Z1972⟩,⟨(R u64 Z2876 64),Z7541,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4630 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1372,(R Z5528 u120 120),Z1372,Z1372⟩,⟨Z2198,Z6752,Z2198,Z2198⟩,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨Z833,(R Z4787 u78 78),Z833,Z833⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5715 u106 106),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2454,Z6942,Z2454,Z2454⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1101,Z5071,Z1101,Z1101⟩,⟨(R u4 Z1837 4),Z6014,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z7248,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4250,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1265 121),(R Z5294 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2016,Z6462,Z2016,Z2016⟩,⟨(R u121 Z2943 121),Z7655,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u13 Z609 13),Z4671,(R u13 Z609 13),(R u13 Z609 13)⟩,⟨(R u124 Z1430 124),Z5553,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2265 u60 60),Z6809,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3373⟩,⟨⟨Z908,(R Z4815 u78 78),Z908,Z908⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z5764 u106 106) u109 109) u120 120),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2493,Z7003,Z2493,Z2493⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3882,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,Z5129,Z1125,Z1125⟩,⟨(R u117 Z1903 117),Z6138,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z7426,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4406 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,(R Z5375 u106 106),Z1310,Z1310⟩,⟨Z2058,Z6562,Z2058,Z2058⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7744,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z665,Z4731,Z665,Z665⟩,⟨(R u32 Z1502 32),Z5586,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2353,Z6863,Z2353,Z2353⟩,Z3430⟩,⟨⟨Z966,(R (R Z4845 u78 78) u120 120),Z966,Z966⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5792 u109 109) u120 120),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2582,Z7076,Z2582,Z2582⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1760 u106 106),Z5842,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2661 u123 123),Z7137,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4020 u78 78) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1169,Z5182,Z1169,Z1169⟩,⟨Z1959,Z6314,Z1959,Z1959⟩,⟨(R u53 Z2820 53),Z7463,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z523,(R Z4540 u120 120),Z523,Z523⟩,⟨Z1347,Z5453,Z1347,Z1347⟩,⟨Z2145,Z6725,Z2145,Z2145⟩,(R Z3208 u128 128)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4773 u78 78),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5687,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6909,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3805,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R Z4893 u78 78),Z1070,Z1070⟩,⟨Z1815,Z5962,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7194,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z334,(R Z4176 u120 120),Z334,Z334⟩,⟨Z1209,Z5233,Z1209,Z1209⟩,⟨Z1976,Z6394,Z1976,Z1976⟩,⟨Z2882,Z7576,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4636 u109 109) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1379,(R Z5534 u109 109),Z1379,Z1379⟩,⟨(R u111 Z2216 111),Z6760,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3325⟩,⟨⟨(R u65 Z849 65),(R Z4793 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5728 u109 109) u120 120),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u64 Z2470 64),Z6964,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,Z5086,Z1108,Z1108⟩,⟨(R u68 Z1853 68),Z6042,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z7260,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4309,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),(R Z5309 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2022,Z6478,Z2022,Z2022⟩,⟨(R u57 Z2952 57),Z7662,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u13 Z653 13),(R Z4680 u120 120),(R u13 Z653 13),(R u13 Z653 13)⟩,⟨Z1447,(R Z5559 u109 109),Z1447,Z1447⟩,⟨(R u124 Z2274 124),Z6823,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3384⟩,⟨⟨Z915,(R Z4819 u78 78),Z915,Z915⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5769 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2507,Z7023,Z2507,Z2507⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3886,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R Z5138 u106 106),Z1129,Z1129⟩,⟨(R Z1919 u109 109),Z6156,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2762 53),Z7434,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z450,(R Z4474 u106 106),Z450,Z450⟩,⟨Z1315,(R (R Z5393 u109 109) u120 120),Z1315,Z1315⟩,⟨(R Z2077 u120 120),Z6602,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7764,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨Z669,(R Z4754 u78 78),Z669,Z669⟩,⟨Z1508,(R Z5663 u106 106),Z1508,Z1508⟩,⟨Z2357,Z6870,Z2357,Z2357⟩,Z3462⟩,⟨⟨(R u4 Z973 4),(R (R Z4851 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5810,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2602,Z7087,Z2602,Z2602⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25138 ok25138)
