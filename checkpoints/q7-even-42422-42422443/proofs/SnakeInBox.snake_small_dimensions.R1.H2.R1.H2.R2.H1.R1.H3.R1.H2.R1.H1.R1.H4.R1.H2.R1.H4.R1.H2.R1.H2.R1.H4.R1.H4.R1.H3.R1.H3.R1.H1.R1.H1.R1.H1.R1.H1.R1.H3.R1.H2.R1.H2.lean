import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544902529118) (lf 846777891324133432) (lf 90117)) (node (lf 88255274414891845003001860) (lf 15435874309) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705583) (lf 1144037459110920246) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961617) (lf 108861046964236) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1006739467) (lf 3424565) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 1008893184392478750) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 131956428636256) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487591464) (lf 81370168901652) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 11543347244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573321) (lf 9371972927815693402198) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735143) (lf 101165136543766) (lf 8523735143) (lf 8523735143))) (node (node (lf 6241624085) (lf 11543814188) (lf 6241624085) (lf 6241624085)) (node (lf 34638441930791) (lf 9371981913024715604014) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120967257) (lf 1859678) (lf 8120967257) (lf 8120967257)) (node (lf 8389566517) (lf 108862389141536) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204363) (lf 3482023) (lf 936852082894962748) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 126452763508812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 675618015739559950) (lf 1859747) (lf 1859747))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 103915460059301) (lf 113260301500446) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 138555109113976) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 7010555462912068419604) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (node (lf 797232803100295312) (lf 9150548925446248644652) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 679955) (lf 9298276031209849946212) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 792721498568917018) (lf 1974385) (lf 1974385))) (node (node (lf 34636696870935) (lf 963869285229969460) (lf 34636696870935) (lf 34636696870935)) (node (lf 136901614280873) (lf 139650057355316) (lf 136901614280873) (lf 136901614280873)) (node (lf 9150593986187843141784) (lf 666609716973174796) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523800679) (lf 7231952429390097743908) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 122887) (lf 3293463) (lf 12751454270) (lf 122887)) (node (lf 7046766629) (lf 1035953267547095140) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 8855446063959214129210) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 6936768483318561112078) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187857) (lf 3457359) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 8412643126002923978782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 1144037459110920268) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941707) (lf 891794096388620308) (lf 1941707) (lf 1941707))) (node (node (lf 3825475609) (lf 3408249) (lf 3825475609) (lf 3825475609)) (node (lf 12148170899) (lf 1135002771930923054) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262711205908) (lf 81370505003028) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1085498367650955440) (lf 12616957978) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 104464343359638) (lf 125353251864630) (lf 104464343359638) (lf 104464343359638)) (node (lf 105016045559979) (lf 13825065014) (lf 105016045559979) (lf 105016045559979)) (node (lf 761933) (lf 6493974566855176880140) (lf 761933) (lf 761933)) (node (lf 13872496543863466033208) (lf 101166210285606) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 79791760605869320014184452) (lf 3326247) (lf 118761215164496) (lf 79791760605869320014184452)) (node (lf 3020251171) (lf 783713200205316126) (lf 3020251171) (lf 3020251171)) (node (lf 8486466157489772093574) (lf 123159127523406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 972855591146553358) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3178841) (lf 11879456909) (lf 11879456909)) (node (lf 97318524510375) (lf 8855473070163815612446) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074416623758) (lf 9150593980134220103758) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7315693613) (lf 10066542614) (lf 7315693613) (lf 7315693613))) (node (node (lf 4093911067) (lf 3441023) (lf 4093911067) (lf 4093911067)) (node (lf 103915996995749) (lf 1008901980485681198) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 972878682836893752) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007251) (lf 792721501656055840) (lf 2007251) (lf 2007251))) (node (node (lf 123156108083344) (lf 622597) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107765) (lf 963883575726948406) (lf 8389107765) (lf 8389107765)) (node (lf 12913288357932668928030) (lf 96766418878476) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1007675) (lf 103365904662576) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 286731) (lf 115457101795695841518534718) (lf 114361557975096) (lf 286731)) (node (lf 125906229436579) (lf 16643981317) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216672799) (lf 1117024657037197366) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709823844560) (lf 118756651761676) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 11476770955) (lf 3424567) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350181) (lf 1144001175226859550) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 126459138850916) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915977) (lf 6936696429023057936404) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83572884127876) (lf 3408231) (lf 83572884127876) (lf 83572884127876)) (node (lf 62125695688721) (lf 125355869110316) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595473) (lf 9371981935014948159574) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735087) (lf 103364159832086) (lf 8523735087) (lf 8523735087))) (node (node (lf 10478164998020239884300) (lf 1080958477495304236) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 34638307581975) (lf 1035926877187260468) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 6493893502061884063756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980582645) (lf 118757993938976) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597587) (lf 3211529) (lf 120958896275516) (lf 1597587)) (node (lf 783718705347707014) (lf 963883575726948359) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13624713411) (lf 1026922976333365306) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 9529671694) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81605370651179753903570950) (lf 3162439) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318390243469) (lf 126454441230366) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 1008919572671742028) (lf 51132458639373) (lf 51132458639373)) (node (lf 893027) (lf 7969822183543728963604) (lf 893027) (lf 893027))) (node (node (lf 7895918115861830975622) (lf 3457393) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026295952) (lf 8855464070661142249516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728707) (lf 9298276032309361573990) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 972865486348091418) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 52231030431771) (lf 1080962875541815348) (lf 52231030431771) (lf 52231030431771)) (node (lf 136351858458776) (lf 8855364995867386429492) (lf 136351858458776) (lf 136351858458776)) (node (lf 1802450) (lf 82472767504396) (lf 1802450) (lf 1802450)) (node (lf 7986798647) (lf 104464611000356) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1171591) (lf 3522845) (lf 936856480941473860) (lf 1171591)) (node (lf 11342766245) (lf 1144039658738401380) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 9298239979323086733370) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 101164599672846) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957263) (lf 3342673) (lf 5435957263) (lf 5435957263)) (node (lf 26941189349391) (lf 9298086841542593069086) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 1117024657037197388) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958059) (lf 118757188632596) (lf 1958059) (lf 1958059))) (node (node (lf 10805780631) (lf 3187075) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 8855274920576303972398) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 10738229280) (lf 48934106587207) (lf 48934106587207)) (node (lf 958547) (lf 13153894426) (lf 958547) (lf 958547))) (node (node (lf 1318945) (lf 138547391594550) (lf 1318945) (lf 1318945)) (node (lf 104466222637226) (lf 15435874358) (lf 104466222637226) (lf 104466222637226)) (node (lf 16913268957) (lf 7969714092754625363980) (lf 16913268957) (lf 16913268957)) (node (lf 136905641238745) (lf 104464745218086) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1646727) (lf 3440941) (lf 120960775323736) (lf 1646727)) (node (lf 3959775267) (lf 7600842271570151194654) (lf 3959775267) (lf 3959775267)) (node (lf 5436416071) (lf 136353267253326) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 9530228750) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027202705) (lf 3244383) (lf 14027202705) (lf 14027202705)) (node (lf 97318524477583) (lf 9298275992726942973982) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 9298185947122674466894) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177957) (lf 7969714098252183502870) (lf 16175177957) (lf 16175177957))) (node (node (lf 6241345557) (lf 98964972404743) (lf 6241345557) (lf 6241345557)) (node (lf 101716973625493) (lf 8265069182209072152622) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 104460249186366) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 7010609512704666730528) (lf 2023603) (lf 2023603))) (node (node (lf 3422855203) (lf 13825531982) (lf 3422855203) (lf 3422855203)) (node (lf 139100906021037) (lf 1117005965339246646) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051105) (lf 101164465455116) (lf 53332690051105) (lf 53332690051105)) (node (lf 14020088513050675216444) (lf 855780692532379696) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 548899) (lf 17114775742) (lf 127555697705016) (lf 548899)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866543) (lf 1144052852273938486) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709555343520) (lf 127552744914956) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 909820592747806859) (lf 3309881) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 90671650296583557193433100) (lf 7896044219945569435678) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 139653278580836) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 7969714097152671875092) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237015) (lf 3211625) (lf 1237015) (lf 1237015)) (node (lf 11216124826914660876304) (lf 138550008840236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1008921229322158224) (lf 9298185957018279116896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175194319) (lf 936831192174034966) (lf 16175194319) (lf 16175194319))) (node (node (lf 52229017165851) (lf 1008901982968873006) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515577) (lf 113261777895476) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 6051198665889813790732) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549813) (lf 127554087092256) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 106501) (lf 3326217) (lf 891817186132803646) (lf 106501)) (node (lf 1035923583015338118) (lf 1080981567239487574) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8338874188302428700867) (lf 8412643141396086767674) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 8117288046444081840142) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 113810124955787) (lf 3375437) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304007577741) (lf 139648580960286) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 1117005965339246668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909411) (lf 846758100114833428) (lf 909411) (lf 909411))) (node (node (lf 1253401) (lf 3359091) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 98967723868206) (lf 3959857203) (lf 3959857203)) (node (lf 5973368853) (lf 666609717308719116) (lf 5973368853) (lf 5973368853)) (node (lf 132507057856721) (lf 10737680410) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 52231030431759) (lf 442373) (lf 52231030431759) (lf 52231030431759)) (node (lf 1531963) (lf 9371954894725486215220) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 846753699786342412) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 118758262374436) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 139271) (lf 3178789) (lf 127556503011396) (lf 139271)) (node (lf 11879653541) (lf 1117024657037197317) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 15033172044) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777063) (lf 104463134605326) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 3473749) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994319) (lf 8855401012569777553438) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 8486466157483194499150) (lf 131405666967751) (lf 131405666967751)) (node (lf 1071986468854513834) (lf 127553281785876) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12416393365) (lf 3416479) (lf 12416393365) (lf 12416393365)) (node (lf 31339638464533) (lf 123156980039726) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 15235055652) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 120952588042266) (lf 974899) (lf 974899))) (node (node (lf 10625756950164884619280) (lf 12483354682) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 33539064504365) (lf 17046683702) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701903) (lf 6789140486433576091660) (lf 69825498701903) (lf 69825498701903)) (node (lf 1121531563521933528) (lf 114360350015526) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1646725) (lf 3408175) (lf 127558113624156) (lf 1646725)) (node (lf 11611234467) (lf 9150368773764572102686) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 125358687682646) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 720657306387431444) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3422724115) (lf 3375457) (lf 3422724115) (lf 3422724115)) (node (lf 131403519221903) (lf 7895990184446622285868) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434513) (lf 9150666037728258162766) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676909) (lf 87970996813846) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214764557) (lf 10603446277) (lf 2214764557) (lf 2214764557)) (node (lf 134702322458773) (lf 8486466139891008454702) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 15235416144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1108019663920054450) (lf 7305766425083811184672) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (node (lf 138551150198964) (lf 1026938369496236086) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332555800609) (lf 846753702068322316) (lf 53332555800609) (lf 53332555800609)) (node (lf 139104127525053) (lf 108863462883376) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 107764756545596) (lf 1335429)) (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (node (lf 139650796044462) (lf 123157785346106) (lf 139650796044462) (lf 139650796044462)) (node (lf 811075) (lf 5903633721598635327502) (lf 811075) (lf 811075))) (node (node (lf 774698310208405636) (lf 3473723) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307602444) (lf 9150422816960100646942) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214723) (lf 139653412798566) (lf 5302214723) (lf 5302214723)) (node (lf 136905372803241) (lf 6493992585651732906004) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 84022336846697872777953286) (lf 3391851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849705) (lf 1080958476085723180) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898621072) (lf 9298240000213807661152) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16040911023) (lf 120956346138646) (lf 16040911023) (lf 16040911023))) (node (node (lf 34636831121423) (lf 12080685108) (lf 34636831121423) (lf 34636831121423)) (node (lf 11511025036863824265240) (lf 126455917625396) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454570696) (lf 7010429357724455305228) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523817079) (lf 6789194542823244169252) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1155205) (lf 3162391) (lf 972881979425620030) (lf 1155205)) (node (lf 3825541159) (lf 1080987064797626464) (lf 3825541159) (lf 3825541159)) (node (lf 109964384813188) (lf 8412679170193105797178) (lf 109964384813188) (lf 109964384813188)) (node (lf 134705543946405) (lf 6936723447322287325198) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7600770206283894702214) (lf 3490125) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 6936768500368374268044) (lf 1116979577060163614) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 1117010363385823308) (lf 52232238784583) (lf 52232238784583)) (node (lf 811051) (lf 104463537258516) (lf 811051) (lf 811051))) (node (node (lf 5972893719) (lf 3506547) (lf 5972893719) (lf 5972893719)) (node (lf 3959840787) (lf 1008901980485500974) (lf 3959840787) (lf 3959840787)) (node (lf 5973254165) (lf 15234875406) (lf 5973254165) (lf 5973254165)) (node (lf 1085498367919587536) (lf 855785088431357978) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 105014166282391) (lf 8926101558) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550600218) (lf 1008908577555300406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057741) (lf 990868890009681932) (lf 68725987057741) (lf 68725987057741)) (node (lf 2039929) (lf 96768163708966) (lf 2039929) (lf 2039929)))) (node (node (node (lf 139269) (lf 3211559) (lf 118760544075846) (lf 139269)) (node (lf 15637815465) (lf 1144050653250650119) (lf 15637815465) (lf 15637815465)) (node (lf 127008023109831) (lf 16643981388) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 107761669537806) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715087) (lf 3408215) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943850287122169894) (lf 8486529181489698734110) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 9371909873022863589454) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194637) (lf 891795194289274902) (lf 7584194637) (lf 7584194637))) (node (node (lf 14564139161) (lf 3539325) (lf 14564139161) (lf 14564139161)) (node (lf 93091568025196665124454420) (lf 136351119769646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 11140882470) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 679987) (lf 15570108442) (lf 679987) (lf 679987))) (node (node (lf 1008894837821472912) (lf 1026922978548154426) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 68723570860077) (lf 131948912148534) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232641437727) (lf 7010510422517748121612) (lf 52232641437727) (lf 52232641437727)) (node (lf 1121531562716496056) (lf 127554489745446) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1384601) (lf 3309873) (lf 1384601) (lf 1384601)) (node (lf 12550791339) (lf 10603642910) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 138552827412566) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 855765297221812244) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 927836086473244716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 9372081009808703979598) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 91269531746326) (lf 7584211047) (lf 7584211047))) (node (node (lf 6241394701) (lf 963857190736281630) (lf 6241394701) (lf 6241394701)) (node (lf 9002839869819446395028) (lf 9298167915131978907694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 14496325720) (lf 6510288983) (lf 6510288983)) (node (lf 991349) (lf 855771896439357472) (lf 991349) (lf 991349))) (node (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 1135024762163740726) (lf 34638576148527) (lf 34638576148527)) (node (lf 106389051217826615441096736) (lf 7969876222341210996748) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 139104060407996) (lf 120958090969136) (lf 139104060407996) (lf 139104060407996)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902529086) (lf 8560136028093227171896) (lf 90119)) (node (lf 99517145063587) (lf 15436128358) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705567) (lf 1144039658134208566) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890961569) (lf 936825694615896076) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2885787659) (lf 3473717) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131685) (lf 1035914782559354910) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 136354475212896) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 9932324884) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 204821) (lf 3457381) (lf 204821) (lf 204821)) (node (lf 1450033) (lf 113261241024556) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 8855473100950141190230) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927759) (lf 7305757412386998288406) (lf 7449927759) (lf 7449927759))) (node (node (lf 6241624077) (lf 11543830572) (lf 6241624077) (lf 6241624077)) (node (lf 34638441930775) (lf 9372080992216517935150) (lf 34638441930775) (lf 34638441930775)) (node (lf 8120901705) (lf 15571116136) (lf 8120901705) (lf 8120901705)) (node (lf 958565) (lf 936836689732173856) (lf 958565) (lf 958565)))) (node (node (node (lf 1335435) (lf 3514795) (lf 114361826410556) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 136348368306252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 138550948364346) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 82472901722126) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 3547567) (lf 25840603750411) (lf 25840603750411)) (node (lf 95119232770189) (lf 117658348077086) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 139654620758136) (lf 1663171) (lf 1663171)) (node (lf 9150666052579047833768) (lf 96766955749396) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118208171548823) (lf 3375473) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961229026328744) (lf 8486511174787770613804) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761491) (lf 9372081021903331885156) (lf 1761491) (lf 1761491)) (node (lf 62129454063665) (lf 846764694902669338) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52228882915351) (lf 1026919680013271092) (lf 52228882915351) (lf 52228882915351)) (node (lf 136901614280857) (lf 927840484519936052) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454455960) (lf 81373255860236) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523800663) (lf 101166076067876) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 188423) (lf 3326231) (lf 7674737355146901635140) (lf 188423)) (node (lf 3825606697) (lf 1117018060839911524) (lf 3825606697) (lf 3825606697)) (node (lf 56630151028807) (lf 9298167921729048674362) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 7674638246268285353998) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1140973581) (lf 3490127) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 8486430102297896402974) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 1080990361923141708) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941675) (lf 108861583835156) (lf 1941675) (lf 1941675))) (node (node (lf 5972959257) (lf 3424633) (lf 5972959257) (lf 5972959257)) (node (lf 12550824099) (lf 102266258800686) (lf 12550824099) (lf 12550824099)) (node (lf 12544308438262308438036) (lf 1022407285433204758) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1085497268139327664) (lf 990896377800671258) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 104464343359630) (lf 126452763508790) (lf 104464343359630) (lf 104464343359630)) (node (lf 103916399648939) (lf 14362001462) (lf 103916399648939) (lf 103916399648939)) (node (lf 1024093) (lf 6936696424625011425292) (lf 1024093) (lf 1024093)) (node (lf 136905775456473) (lf 103365233573926) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1106053) (lf 3244331) (lf 120960238452816) (lf 1106053)) (node (lf 3959791659) (lf 6862972508620426952734) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489704943750) (lf 125358150811726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 118756785979406) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3227993) (lf 14026940557) (lf 14026940557)) (node (lf 105015240155307) (lf 9150620975343705309214) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071970524325265550) (lf 9298167932724164952142) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389501005) (lf 7010483406417541988374) (lf 8389501005) (lf 8389501005))) (node (node (lf 6241394715) (lf 3473791) (lf 6241394715) (lf 6241394715)) (node (lf 103915996995733) (lf 1026916379263598638) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 12348842040) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007219) (lf 96767761055776) (lf 2007219) (lf 2007219))) (node (node (lf 1335331) (lf 1089612) (lf 1335331) (lf 1335331)) (node (lf 8389107757) (lf 1008919572671742006) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 7010591487311040937996) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 7231979457584931782704) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548875) (lf 140204310388927) (lf 118759604551736) (lf 548875)) (node (lf 125905692598437) (lf 16644087928) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216607263) (lf 1135039055815114806) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013430876934635680) (lf 990868890144440332) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 13624254603) (lf 3473719) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 102265185058846) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 131956697071716) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915945) (lf 7010483405318030360596) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 810731505810817156) (lf 3424615) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62125695672337) (lf 126455380754476) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353737) (lf 9150666042126304673878) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449731119) (lf 104463671476246) (lf 7449731119) (lf 7449731119))) (node (node (lf 1302559) (lf 837765197128482862) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855654) (lf 102266661453876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 78074720927756) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114405) (lf 120957017227296) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597603) (lf 3227913) (lf 12617236540) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1026933971449659399) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 1116994970222952506) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 6493974567954688507918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 96217938927759) (lf 3227975) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577765) (lf 131951999451166) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1026933971449659468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007725) (lf 101165002326036) (lf 1007725) (lf 1007725))) (node (node (lf 963853893275631750) (lf 3482023) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1080961228892078224) (lf 9150666019036560490540) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728659) (lf 9372081023002843512934) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 990879885126008858) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636696838159) (lf 1116991671687872519) (lf 34636696838159) (lf 34636696838159)) (node (lf 1116994424494424216) (lf 9298086853637220974644) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1802442) (lf 720652908340920332) (lf 1802442) (lf 1802442)) (node (lf 7986667575) (lf 7674728330355460833316) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1237127) (lf 3359007) (lf 114362363281476) (lf 1237127)) (node (lf 11879653543) (lf 1080990363332509798) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 9372026955618059157562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 846754801579950094) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3375445) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994343) (lf 9371873817837565493278) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 1135043453861691468) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 990873288190951444) (lf 1859787) (lf 1859787))) (node (node (lf 12416393367) (lf 3219847) (lf 12416393367) (lf 12416393367)) (node (lf 29140480991253) (lf 11677564974) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 15235022880) (lf 48934106587159) (lf 48934106587159)) (node (lf 958515) (lf 114355518177306) (lf 958515) (lf 958515))) (node (node (lf 6509830175) (lf 139646903238710) (lf 6509830175) (lf 6509830175)) (node (lf 103366643826858) (lf 16107044918) (lf 103366643826858) (lf 103366643826858)) (node (lf 53332690001999) (lf 720652912501719052) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905641238713) (lf 891803991993270310) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1187973) (lf 3457325) (lf 14496284760) (lf 1187973)) (node (lf 3959775243) (lf 7895990176750040891422) (lf 3959775243) (lf 3959775243)) (node (lf 5973286983) (lf 138552290541646) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243913) (lf 127552879132686) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7674638256168252850316) (lf 3277151) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403519221927) (lf 9372062969021915398174) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434573) (lf 9371972923417646891086) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980517101) (lf 8117288050842128351254) (lf 16980517101) (lf 16980517101))) (node (node (lf 4093861901) (lf 8925921287) (lf 4093861901) (lf 4093861901)) (node (lf 134702591025301) (lf 8486430111093989425198) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068102) (lf 15235268670) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1859795) (lf 8117414157129253093408) (lf 1859795) (lf 1859795))) (node (node (lf 11208532131) (lf 14362001413) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 1135020364117164086) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690018385) (lf 7010609501709550452748) (lf 53332690018385) (lf 53332690018385)) (node (lf 114852565098911132447113276) (lf 104465416306736) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114710206) (lf 7231979464182001549372) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 16912449543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866527) (lf 12482871354) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013430876934635680) (lf 6493920524759159963662) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 8264979101420431556638) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 131956831289446) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 8117288049742616723476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 47830836387863) (lf 3228009) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524526761) (lf 139649520484396) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823360086160) (lf 9371972933313251541088) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175194287) (lf 114359276273686) (lf 16175194287) (lf 16175194287))) (node (node (lf 18144022421519) (lf 1008901983103090734) (lf 18144022421519) (lf 18144022421519)) (node (lf 66524279136309) (lf 117659824472116) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043033) (lf 6493920523659648335884) (lf 136903762043033) (lf 136903762043033)) (node (lf 16443547829) (lf 6789149506826970382372) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 172037) (lf 3244303) (lf 7969930293024530235454) (lf 172037)) (node (lf 1384489) (lf 1080981567373705302) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 8855364999165921312826) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 720654012013346830) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 113811198697611) (lf 3391821) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915460010125) (lf 927828389892030494) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 1135020364117164108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909387) (lf 103364025614356) (lf 909387) (lf 909387))) (node (node (lf 1677910037) (lf 3391859) (lf 1677910037) (lf 1677910037)) (node (lf 3557187603) (lf 7600869301964008489006) (lf 3557187603) (lf 3557187603)) (node (lf 5570600981) (lf 1022408384273760268) (lf 5570600981) (lf 5570600981)) (node (lf 132507057856689) (lf 11140382746) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 86441664369572614550798350) (lf 1089590) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638576115755) (lf 9372026952319524274228) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 855760899175301132) (lf 6510321741) (lf 6510321741)) (node (lf 17114783975) (lf 120957285662756) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 204807) (lf 3195173) (lf 936857580453101638) (lf 204807)) (node (lf 12416524453) (lf 1117024657037197319) (lf 12416524453) (lf 12416524453)) (node (lf 127007486189767) (lf 15301640268) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288167) (lf 7305793436785970806798) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436088337) (lf 3490133) (lf 5436088337) (lf 5436088337)) (node (lf 61026184060943) (lf 9150548917749667250206) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858267791) (lf 8855401038958056620110) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 720658405899059222) (lf 1941613) (lf 1941613))) (node (node (lf 14563877013) (lf 3441021) (lf 14563877013) (lf 14563877013)) (node (lf 33538661720085) (lf 125356003328046) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 1022413883576811558) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007667) (lf 14764703770) (lf 1007667) (lf 1007667))) (node (node (lf 123705863954585) (lf 102263507484730) (lf 123705863954585) (lf 123705863954585)) (node (lf 4094124085) (lf 113254932774966) (lf 4094124085) (lf 4094124085)) (node (lf 53332689936415) (lf 7674584201973245181964) (lf 53332689936415) (lf 53332689936415)) (node (lf 1121531563521933496) (lf 118758396592166) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1253521) (lf 3440943) (lf 15570108510) (lf 1253521)) (node (lf 12550774955) (lf 98966650126366) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 126458199326806) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 792714901499101204) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (node (lf 105015105904783) (lf 98967589650476) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418185) (lf 9298239990318203011150) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980484269) (lf 6125057705276382412822) (lf 16980484269) (lf 16980484269))) (node (node (lf 4093911061) (lf 10604290078) (lf 4093911061) (lf 4093911061)) (node (lf 6936804533563976614036) (lf 8855401021365870575662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270018969750) (lf 118753900347480) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2007157) (lf 7674701306558673305632) (lf 2007157) (lf 2007157))) (node (node (lf 12013854883) (lf 15033171973) (lf 12013854883) (lf 12013854883)) (node (lf 138551150198956) (lf 1035945568885194806) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555735073) (lf 103363488743436) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104597410012) (lf 936845485825196080) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 7969885255928744820796) (lf 1597573)) (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (node (lf 139650796044446) (lf 125356808634426) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876195) (lf 6936651389728249266190) (lf 1876195) (lf 1876195))) (node (node (lf 79174300680324) (lf 3506491) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318390292645) (lf 9297996769550045495326) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214667) (lf 136355548954736) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579048063176) (lf 90169885884436) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 84023517438318590189256710) (lf 3441003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849681) (lf 7896134299634698403884) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728595) (lf 9372026976508780085344) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 1044917583902130198) (lf 17114718415) (lf 17114718415))) (node (node (lf 52229017165839) (lf 12080701492) (lf 52229017165839) (lf 52229017165839)) (node (lf 94300641405253634983526424) (lf 131953475846196) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1008925627905540248) (lf 7231790286609372577804) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 7010555471708161441828) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1220741) (lf 3211543) (lf 118760007204926) (lf 1220741)) (node (lf 7046766631) (lf 1080987064931844192) (lf 7046766631) (lf 7046766631)) (node (lf 1026930679425286276) (lf 8855401027962940342330) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 7674593210272011567118) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7600842263877932630150) (lf 3539277) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707709976289488486564) (lf 1134993975838081054) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 1135024762163740748) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 7674728321559367811092) (lf 614443) (lf 614443))) (node (node (lf 2214797333) (lf 3539315) (lf 2214797333) (lf 2214797333)) (node (lf 92484965266054652776169490) (lf 1035923578652377134) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241689621) (lf 9530466318) (lf 6241689621) (lf 6241689621)) (node (lf 1085498367919587504) (lf 12348489754) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 105014166282383) (lf 113258623778870) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178115550791936065562) (lf 1026922976333217846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510321741) (lf 76972122390540) (lf 6510321741) (lf 6510321741)) (node (lf 66527500640313) (lf 7010591501604692099110) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 204817) (lf 3227943) (lf 13288325190) (lf 204817)) (node (lf 15637881001) (lf 94568603549726) (lf 15637881001) (lf 15637881001)) (node (lf 7896134315035445444742) (lf 16912449612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 891790797853736974) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456911) (lf 3424599) (lf 11879456911) (lf 11879456911)) (node (lf 91277957943850287122169870) (lf 9150611968144450551838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656582) (lf 8412724217184495861838) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584194605) (lf 936831191234068502) (lf 7584194605) (lf 7584194605))) (node (node (lf 3959676955) (lf 3359103) (lf 3959676955) (lf 3959676955)) (node (lf 103916265447603) (lf 138550143057966) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 11141079078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 90170691190816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123156108132504) (lf 1080966174076698682) (lf 123156108132504) (lf 123156108132504)) (node (lf 8389107771) (lf 136347495530550) (lf 8389107771) (lf 8389107771)) (node (lf 69825364418591) (lf 7010555458514021908492) (lf 69825364418591) (lf 69825364418591)) (node (lf 1121530463204868280) (lf 7231952435987167510576) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1646745) (lf 3195187) (lf 1646745) (lf 1646745)) (node (lf 11745452171) (lf 86866519310366) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 139652339056726) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 936830091722440724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (node (lf 8781442908838841073806) (lf 963864884029079596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 8855446079352376918102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 7010555464011580047382) (lf 8523751535) (lf 8523751535))) (node (node (lf 6241624097) (lf 94566925910060) (lf 6241624097) (lf 6241624097)) (node (lf 9002857884217955877012) (lf 9371954891426951331886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901719) (lf 15235481688) (lf 8120901719) (lf 8120901719)) (node (lf 8121131061) (lf 104464342564896) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576148511) (lf 1035951066443415606) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517664) (lf 8560172032700990390284) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1139544861982818492) (lf 11811930160) (lf 1139544861982818492) (lf 1139544861982818492)))))) (node (node (node (node (node (lf 286727) (lf 14093884496544902398014) (lf 103366441533496) (lf 286727)) (node (lf 99517413499043) (lf 16107044869) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638307647519) (lf 1117019159478976566) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709890896033) (lf 114358605185036) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1812062219) (lf 3506485) (lf 1812062219) (lf 1812062219)) (node (lf 26941055131661) (lf 1116979577059983390) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 138553498501216) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 6493974571253223391252) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 434197) (lf 3506533) (lf 434197) (lf 434197)) (node (lf 62125695688749) (lf 117659287601196) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353743) (lf 9150621006130030886998) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449927727) (lf 7969840199041750106134) (lf 7449927727) (lf 7449927727))) (node (node (lf 10478164998020239933460) (lf 1008900883457245228) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 31339772698647) (lf 12080037940) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901657) (lf 5903597691702104670220) (lf 8120901657) (lf 8120901657)) (node (lf 7852564533) (lf 114359947362336) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597579) (lf 3383707) (lf 972880879913992252) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 136348502523980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97322144410151951708749891) (lf 139650460008506) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 64328477483045) (lf 720654007852548110) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 43433863667727) (lf 3359043) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460059277) (lf 123155906297886) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663115) (lf 139654889193596) (lf 1663115) (lf 1663115)) (node (lf 9150666052578913616040) (lf 7010591491709087449108) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 118208171532435) (lf 3408241) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855234388183685070992) (lf 9298167914032467279916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134467) (lf 9150666050922397696102) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 855771894291628058) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 34636696870927) (lf 1026919677798285319) (lf 34636696870927) (lf 34636696870927)) (node (lf 101716906541208) (lf 963869282075770932) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832787659) (lf 6124994649384040972300) (lf 14832787659) (lf 14832787659)) (node (lf 8523800631) (lf 7010609514903689986084) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 319495) (lf 3391773) (lf 891820484667686980) (lf 319495)) (node (lf 7046832169) (lf 1117018059967332359) (lf 7046832169) (lf 7046832169)) (node (lf 56630687899719) (lf 9371954898024021098554) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 792711606051405838) (lf 1892455) (lf 1892455))) (node (node (lf 2214731791) (lf 3244369) (lf 2214731791) (lf 2214731791)) (node (lf 1433647) (lf 8855364983772758523934) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 1117019159478976588) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958115) (lf 936830092662407188) (lf 1958115) (lf 1958115))) (node (node (lf 5973155865) (lf 3449251) (lf 5973155865) (lf 5973155865)) (node (lf 12550824083) (lf 7600896323561772761134) (lf 12550824083) (lf 12550824083)) (node (lf 12544308438262711091220) (lf 118753900298266) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 974965) (lf 104459913379866) (lf 974965) (lf 974965))) (node (node (lf 855771900802154638) (lf 131950321729590) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 855787295844221098) (lf 15033172022) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8389369933) (lf 7010483400919983849484) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456441) (lf 7231979452087373643814) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1187975) (lf 3375405) (lf 13959413840) (lf 1187975)) (node (lf 3020251147) (lf 95668115193886) (lf 3020251147) (lf 3020251147)) (node (lf 1646665) (lf 126457662455886) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 990869989656068110) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879587985) (lf 3277145) (lf 11879587985) (lf 11879587985)) (node (lf 97318524510351) (lf 9298239963929923944478) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 9371954909019137376334) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 7305631311597431685142) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111373) (lf 3506559) (lf 1812111373) (lf 1812111373)) (node (lf 103916265447589) (lf 1116988373153185838) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 103360737558588) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 7010591498306157215776) (lf 2023651) (lf 2023651))) (node (node (lf 2617548835) (lf 13825064965) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665325) (lf 1026933971449659446) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051161) (lf 7231952416195958210572) (lf 53332690051161) (lf 53332690051161)) (node (lf 14020088513050675347548) (lf 7305766433879904206896) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 286739) (lf 17114775790) (lf 120958627840056) (lf 286739)) (node (lf 125906229469349) (lf 16643981319) (lf 125906229469349) (lf 125906229469349)) (node (lf 11732412989545260630046) (lf 1135043453861691446) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709823844512) (lf 120955675049996) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 11476787339) (lf 3522871) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 837756397210255390) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 136354743648356) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803301) (lf 7231844334202947633172) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 98966046916740) (lf 3457383) (lf 98966046916740) (lf 98966046916740)) (node (lf 11215841098488869093392) (lf 131952938975276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353681) (lf 9372026971011221946454) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 107762206408726) (lf 16175194343) (lf 16175194343))) (node (node (lf 18144022454295) (lf 11678031918) (lf 18144022454295) (lf 18144022454295)) (node (lf 93696104730989123407855638) (lf 7896044232040197341236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930391) (lf 666609712409772044) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114357) (lf 1044923081460269088) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 127555966140476) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1117005965339246599) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13624729795) (lf 7896134307331279798330) (lf 13624729795) (lf 13624729795)) (node (lf 107598382910851810972958756) (lf 7674566188674247294990) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 113810124972175) (lf 3260743) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915728511117) (lf 136350046027806) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 1035941170838618188) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893003) (lf 7010609506107596963860) (lf 893003) (lf 893003))) (node (node (lf 963857191877664902) (lf 3506545) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1466419) (lf 9298276000423524368428) (lf 1466419) (lf 1466419)) (node (lf 6241853523) (lf 9298276037806919712880) (lf 6241853523) (lf 6241853523)) (node (lf 132507192074417) (lf 87967238717466) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52228882882575) (lf 1135006071070359604) (lf 52228882882575) (lf 52228882882575)) (node (lf 136351858360472) (lf 9150548929844295155764) (lf 136351858360472) (lf 136351858360472)) (node (lf 14765670602) (lf 792710503452590092) (lf 14765670602) (lf 14765670602)) (node (lf 17114800375) (lf 108862657576996) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1368199) (lf 3408159) (lf 972885277960503364) (lf 1368199)) (node (lf 12416524455) (lf 1117019159478976517) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 13825065036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563297027211302) (lf 103363622961166) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 3391829) (lf 3288473613) (lf 3288473613)) (node (lf 26941189316623) (lf 8412679154799943008286) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 1144050653250650188) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 120956211920916) (lf 1859755) (lf 1859755))) (node (node (lf 14563877015) (lf 3375485) (lf 14563877015) (lf 14563877015)) (node (lf 33538930286629) (lf 113261375242286) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 1022408385884373028) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 13959299098) (lf 974947) (lf 974947))) (node (node (lf 6509830169) (lf 12482723845) (lf 6509830169) (lf 6509830169)) (node (lf 104466155454634) (lf 16643981366) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701911) (lf 87970325725196) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641107641) (lf 108862791794726) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1253509) (lf 3506477) (lf 127557845188696) (lf 1253509)) (node (lf 90067113590792198824411146) (lf 8412499010814847860766) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047028807) (lf 139651802185806) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243881) (lf 7305586274501646270484) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 9372080983420424912926) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523155985) (lf 9298194954321929224270) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177901) (lf 720658410059857942) (lf 16175177901) (lf 16175177901))) (node (node (lf 6241345549) (lf 1105925) (lf 6241345549) (lf 6241345549)) (node (lf 103915996881045) (lf 9298086850338686091310) (lf 103915996881045) (lf 103915996881045)) (node (lf 972895731106496662) (lf 15235317828) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1859763) (lf 846764697184600096) (lf 1859763) (lf 1859763))) (node (node (lf 11476967587) (lf 14362386518) (lf 11476967587) (lf 11476967587)) (node (lf 103916332548268) (lf 1144027563506122806) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332690018337) (lf 7231970430594467725324) (lf 53332690018337) (lf 53332690018337)) (node (lf 14020088509751603462204) (lf 107763951239216) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1138821) (lf 140204243271870) (lf 7674701321951836094524) (lf 1138821)) (node (lf 8412526037914533249156) (lf 16912539772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551768223) (lf 113262180548666) (lf 140200551768223) (lf 140200551768223)) (node (lf 827491) (lf 666610816484802574) (lf 827491) (lf 827491))) (node (node (lf 5167521805) (lf 3391803) (lf 5167521805) (lf 5167521805)) (node (lf 90673421238059478307651596) (lf 8412553054010376405022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167996995) (lf 136354877866086) (lf 5167996995) (lf 5167996995)) (node (lf 136904835899561) (lf 720657310548230164) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 47830836371475) (lf 3342697) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318524526737) (lf 1008900880974053420) (lf 97318524526737) (lf 97318524526737)) (node (lf 1080987069898670224) (lf 9298194964217533874272) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114718439) (lf 972859989193064470) (lf 17114718439) (lf 17114718439))) (node (node (lf 34636831121431) (lf 98964972421172) (lf 34636831121431) (lf 34636831121431)) (node (lf 66524279136297) (lf 123157382692916) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930377) (lf 6789068428839538032652) (lf 136904298930377) (lf 136904298930377)) (node (lf 1135043461982748852) (lf 7010510435711887654948) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 303109) (lf 3260687) (lf 936853182406590526) (lf 303109)) (node (lf 2751782949) (lf 1026943867054456839) (lf 2751782949) (lf 2751782949)) (node (lf 6778626117) (lf 9150512904345811009594) (lf 6778626117) (lf 6778626117)) (node (lf 134705812644005) (lf 87970459942926) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 113811198828687) (lf 3440973) (lf 113811198828687) (lf 113811198828687)) (node (lf 130303739076749) (lf 963857187447865374) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1144027563506122828) (lf 1695823) (lf 1695823)) (node (lf 909355) (lf 8117423157731438084116) (lf 909355) (lf 909355))) (node (node (lf 2214797335) (lf 3424627) (lf 2214797335) (lf 2214797335)) (node (lf 3959873587) (lf 11677384750) (lf 3959873587) (lf 3959873587)) (node (lf 6241853509) (lf 936826794463068174) (lf 6241853509) (lf 6241853509)) (node (lf 132507057660081) (lf 96763331870746) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86441664369572614550765582) (lf 442375) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 94905178124558541550665770) (lf 12482723894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402717) (lf 936825693675929612) (lf 8389402717) (lf 8389402717)) (node (lf 17114783959) (lf 11006623780) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335879) (lf 3227941) (lf 114362497499206) (lf 335879)) (node (lf 15637749925) (lf 1135043454465704056) (lf 15637749925) (lf 15637749925)) (node (lf 127008023060679) (lf 15435874380) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 7674728318260832927758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3539285) (lf 5436219409) (lf 5436219409)) (node (lf 34637770743823) (lf 9298122870339612098590) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 9150548944137946316878) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194661) (lf 792716001010728982) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416458905) (lf 3473789) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025198314593337380) (lf 126455514972206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 1022418281623388198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811091) (lf 127550328913946) (lf 811091) (lf 811091))) (node (node (lf 123705863954577) (lf 927843786745823290) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570860085) (lf 117653516156982) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 90169349013516) (lf 69825498701855) (lf 69825498701855)) (node (lf 1121531563521802424) (lf 120957419880486) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1384593) (lf 3457327) (lf 1384593) (lf 1384593)) (node (lf 11611234443) (lf 810734799445983262) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 131955757547606) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 828743699054936084) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 105015105872015) (lf 8264952087519248678956) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 9298276019115222040654) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135039063399366828) (lf 7305649325995941199894) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 6241394709) (lf 10603446279) (lf 6241394709) (lf 6241394709)) (node (lf 9002857885867424759972) (lf 9150548926545760272430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 124809066037336) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389599349) (lf 7969849211738563002400) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013887651) (lf 15033475168) (lf 12013887651) (lf 12013887651)) (node (lf 138551150149804) (lf 1080981565829988406) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332287299617) (lf 8117423153333391573004) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104597409980) (lf 114361021104176) (lf 139104597409980) (lf 139104597409980))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 891816086621175868) (lf 1138823)) (node (lf 56628003266595) (lf 17046757502) (lf 56628003266595) (lf 56628003266595)) (node (lf 1144019321196232862) (lf 126456320278586) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892579) (lf 7305586271203111387150) (lf 1892579) (lf 1892579))) (node (node (lf 94567463469188) (lf 3522875) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915728511147) (lf 9371783745845017919518) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 138554572243056) (lf 13893198019) (lf 13893198019)) (node (lf 9150666052579048063144) (lf 6789149498030877360148) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 84023517546404981246148614) (lf 3457387) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030833321) (lf 8265069181109560524844) (lf 132503030833321) (lf 132503030833321)) (node (lf 712787) (lf 9372081019704308629600) (lf 712787) (lf 712787)) (node (lf 17114718383) (lf 10067099670) (lf 17114718383) (lf 17114718383))) (node (node (lf 52231030448159) (lf 98964972601396) (lf 52231030448159) (lf 52231030448159)) (node (lf 11511308765289750265880) (lf 136351522422836) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454570648) (lf 7674512144379207122956) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121147479) (lf 7674638258362913259556) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1351813) (lf 3227927) (lf 120959030493246) (lf 1351813)) (node (lf 3288670245) (lf 1135030260460388448) (lf 3288670245) (lf 3288670245)) (node (lf 125357547602052) (lf 9150548933142830039098) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074085041039229092) (lf 747675609777618958) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7600842271574581174406) (lf 3359055) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707655931444491223180) (lf 1144001175227039774) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 1026943867054456908) (lf 52232238784527) (lf 52232238784527)) (node (lf 109412288176133264657432618) (lf 882786897133862932) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825410069) (lf 3252619) (lf 3825410069) (lf 3825410069)) (node (lf 12550840499) (lf 1080959575597170734) (lf 12550840499) (lf 12550840499)) (node (lf 12544308438262711205956) (lf 1022408384810631188) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8892402629997261095088) (lf 855787287454646298) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014031999119) (lf 117653515976709) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124557991190806554) (lf 1116994970222805046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402717) (lf 9395453964) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164312) (lf 7231952430489609371686) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 335889) (lf 3260711) (lf 127556637229126) (lf 335889)) (node (lf 1400875) (lf 774706002426953758) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 17046683724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 108861181181966) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940559) (lf 3473751) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943850287122137102) (lf 9298185920734395400222) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936862535504150670) (lf 8486511193479468286030) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389501029) (lf 990874387567820822) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214813717) (lf 3383707) (lf 2214813717) (lf 2214813717)) (node (lf 101716973740197) (lf 139649654702126) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 15235153968) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023669) (lf 91270202834976) (lf 2023669) (lf 2023669))) (node (node (lf 123156108132496) (lf 1116994971095728186) (lf 123156108132496) (lf 123156108132496)) (node (lf 4094074925) (lf 138546787221558) (lf 4094074925) (lf 4094074925)) (node (lf 69825364353055) (lf 7231916387398939181068) (lf 69825364353055) (lf 69825364353055)) (node (lf 1024123) (lf 101166881374256) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646761) (lf 3375413) (lf 1646761) (lf 1646761)) (node (lf 12550758563) (lf 927828389891850270) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 125359358771296) (lf 14027399367) (lf 14027399367)) (node (lf 108807456308923179341512744) (lf 972858889278275604) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161207443) (lf 3375461) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651726) (lf 1144008871808253996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461298454544) (lf 9298167937122211463254) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211023) (lf 792716004097916950) (lf 7584211023) (lf 7584211023))) (node (node (lf 4093812749) (lf 837764097616855084) (lf 4093812749) (lf 4093812749)) (node (lf 9002857885867424645268) (lf 8855473078959908634670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 14764761180) (lf 5973401625) (lf 5973401625)) (node (lf 8389566565) (lf 107762877497376) (lf 8389566565) (lf 8389566565))) (node (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705591) (lf 1080987063388209206) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600452128) (lf 107761535320076) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2089087) (lf 127555160834096) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155659) (lf 14093884496544365527102) (lf 104465953177656) (lf 155659)) (node (lf 125905692565667) (lf 16107217008) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216672815) (lf 1144040757645852726) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709622460577) (lf 972854491634925580) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9597722763) (lf 3408183) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 1134993975837900830) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 139653010145376) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 6789122476433113088020) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516071190675) (lf 3359079) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688745) (lf 123156845821996) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573265) (lf 9298194958719975735382) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735119) (lf 846759199626461206) (lf 8523735119) (lf 8523735119))) (node (node (lf 10478164998020239933452) (lf 1026915281966759980) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 34638307680279) (lf 963869282075590708) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769417) (lf 6124958620587021942796) (lf 66526963769417) (lf 66526963769417)) (node (lf 958517) (lf 972865486751203360) (lf 958517) (lf 958517)))) (node (node (node (lf 1335443) (lf 3178761) (lf 118759872987196) (lf 1335443)) (node (lf 127004935774371) (lf 963883575726948357) (lf 127004935774371) (lf 127004935774371)) (node (lf 13356277955) (lf 1008908577555447866) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 990869989521309710) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81604190059559036492267526) (lf 3260741) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511141) (lf 125354929586206) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 963883575726948428) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 7231952420594004721684) (lf 909421) (lf 909421))) (node (node (lf 711652314142883974) (lf 3441009) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1080961229026328720) (lf 9371954890327439704108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 9298240003512342544486) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 936836688792256538) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 52228882915343) (lf 1035926879268028468) (lf 52228882915343) (lf 52228882915343)) (node (lf 136351858458792) (lf 1135006070465986612) (lf 136351858458792) (lf 136351858458792)) (node (lf 14765670602) (lf 7010438364923710062604) (lf 14765670602) (lf 14765670602)) (node (lf 7986798679) (lf 103365099356196) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 581639) (lf 3490077) (lf 108864805060676) (lf 581639)) (node (lf 7046897705) (lf 1144039658604183652) (lf 7046897705) (lf 7046897705)) (node (lf 56630687883331) (lf 8855464078357723643962) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 96766553096206) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473615) (lf 3260753) (lf 3288473615) (lf 3288473615)) (node (lf 26941189349415) (lf 9150512888952648220702) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364581849158054887438) (lf 1135033558256894028) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958091) (lf 114359142055956) (lf 1958091) (lf 1958091))) (node (node (lf 10268893333) (lf 3473785) (lf 10268893333) (lf 10268893333)) (node (lf 837768498751226002) (lf 8264979110216524578862) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 1859610) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 12751192090) (lf 958563) (lf 958563))) (node (node (lf 104464276177038) (lf 136348368306230) (lf 104464276177038) (lf 104464276177038)) (node (lf 104466222637234) (lf 15301640246) (lf 104466222637234) (lf 104466222637234)) (node (lf 16980386013) (lf 7674566187574735667212) (lf 16980386013) (lf 16980386013)) (node (lf 136905775325369) (lf 855775194974240806) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1253511) (lf 3391789) (lf 127557308317776) (lf 1253511)) (node (lf 3959808043) (lf 783713201681711134) (lf 3959808043) (lf 3959808043)) (node (lf 4899528773) (lf 131955220676686) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 120955809267726) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027071633) (lf 3162463) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155303) (lf 9372026940224896368670) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523156041) (lf 8486529207877977800782) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315497005) (lf 7674566193072293806102) (lf 7315497005) (lf 7315497005))) (node (node (lf 4093861909) (lf 3539327) (lf 4093861909) (lf 4093861909)) (node (lf 103916265447573) (lf 7896134300734210031662) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 12617277500) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 101165807632416) (lf 2023635) (lf 2023635))) (node (node (lf 2885984291) (lf 13825515598) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021045) (lf 1080977167783411766) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 828739303558807564) (lf 53332690051153) (lf 53332690051153)) (node (lf 14020088513050675347516) (lf 7969849220534656024624) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548883) (lf 140204243271870) (lf 12348801080) (lf 548883)) (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911243935) (lf 1144050653250650166) (lf 105015911243935) (lf 105015911243935)) (node (lf 123709823778976) (lf 9396011020) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 13624270987) (lf 3227961) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 7600896314765679738910) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 138553766936676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 7674566191972782178324) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 98966248267908) (lf 3539303) (lf 98966248267908) (lf 98966248267908)) (node (lf 11216124826914795094032) (lf 136350985551916) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898670280) (lf 9372081014206750490710) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114734831) (lf 891795195900248086) (lf 17114734831) (lf 17114734831))) (node (node (lf 18144022454287) (lf 11678048302) (lf 18144022454287) (lf 18144022454287)) (node (lf 93696104730988573316399126) (lf 12080218164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509721) (lf 5903624713299868942348) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549861) (lf 10738188320) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1089541) (lf 3293449) (lf 882809986878046270) (lf 1089541)) (node (lf 1035923583082487942) (lf 1026938369496236039) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14161600707) (lf 8265069188806141919290) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 7969714093854136991758) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113811198713999) (lf 3342663) (lf 113811198713999) (lf 113811198713999)) (node (lf 130304812916909) (lf 138549069316126) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 1080977167783411788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 8117414150532183326740) (lf 892971) (lf 892971))) (node (node (lf 963857191810515078) (lf 3539313) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691421747) (lf 9372080991117006307372) (lf 3691421747) (lf 3691421747)) (node (lf 5973368901) (lf 9372081032898448162936) (lf 5973368901) (lf 5973368901)) (node (lf 132507191877809) (lf 1044923081459761178) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52231030431767) (lf 102263507337270) (lf 52231030431767) (lf 52231030431767)) (node (lf 1116994424494424216) (lf 9298167918430513791028) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1720522) (lf 828739301008424972) (lf 1720522) (lf 1720522)) (node (lf 16712130791) (lf 114360215797796) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1630343) (lf 3244321) (lf 13154107460) (lf 1630343)) (node (lf 15637749927) (lf 1117019159478976519) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768226848774) (lf 14362001484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 855762000834707470) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957261) (lf 3424597) (lf 5435957261) (lf 5435957261)) (node (lf 61026184060967) (lf 8486466131094915432478) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300559) (lf 1144052852273938508) (lf 114912858300559) (lf 114912858300559)) (node (lf 1663147) (lf 9932881940) (lf 1663147) (lf 1663147))) (node (node (lf 10805780629) (lf 3391869) (lf 10805780629) (lf 10805780629)) (node (lf 33538930286613) (lf 117659421818926) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 1022418281489170468) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 14496235546) (lf 974931) (lf 974931))) (node (node (lf 6509830161) (lf 12483338298) (lf 6509830161) (lf 6509830161)) (node (lf 1548349) (lf 16912449590) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 6493992581253686394892) (lf 53332690001951) (lf 53332690001951)) (node (lf 136904835801273) (lf 936839988267057190) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1384581) (lf 3522861) (lf 14764720220) (lf 1384581)) (node (lf 11745468587) (lf 8855220868584682405918) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 123159664394326) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 82473304375316) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (node (lf 131404458762415) (lf 95669054717996) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 9371981930616901648462) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 8560009908611962896406) (lf 16980484325) (lf 16980484325))) (node (node (lf 6241624091) (lf 136348368306183) (lf 6241624091) (lf 6241624091)) (node (lf 134702859460757) (lf 9371873826633658515502) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108004270019068054) (lf 15235334214) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1728691) (lf 103364830920736) (lf 1728691) (lf 1728691))) (node (node (lf 12013838499) (lf 14362001415) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 1008923970718318646) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332689952801) (lf 7969840193544191967244) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664395965) (lf 891809489551409200) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 104466221613116) (lf 1204357)) (node (lf 8412526040113757855876) (lf 17046683653) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 105015844126878) (lf 117660227125306) (lf 105015844126878) (lf 105015844126878)) (node (lf 843875) (lf 81373390077966) (lf 843875) (lf 843875))) (node (node (lf 5167751181) (lf 3440955) (lf 5167751181) (lf 5167751181)) (node (lf 90673421238057828838834188) (lf 8855274911780210950174) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 138553901154406) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803273) (lf 87970862596116) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 47832447049751) (lf 3359083) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 1026915279751970860) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906933904) (lf 9150666047623862812768) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911055) (lf 118757322850326) (lf 16040911055) (lf 16040911055))) (node (node (lf 52229017165847) (lf 12080021509) (lf 52229017165847) (lf 52229017165847)) (node (lf 66524279136281) (lf 125356405981236) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930329) (lf 6936642381429482881036) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543)))) (node (node (node (lf 565253) (lf 3326223) (lf 114361960628286) (lf 565253)) (node (lf 3288670247) (lf 1026943869403299936) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 8265105217603160948794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 90169483231246) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 6420178585566483398790) (lf 3457357) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884109) (lf 1035914782559535134) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139655) (lf 1035945568885194828) (lf 44535523139655) (lf 44535523139655)) (node (lf 811083) (lf 855765299369590804) (lf 811083) (lf 811083))) (node (node (lf 3825410071) (lf 3473779) (lf 3825410071) (lf 3825410071)) (node (lf 3959840803) (lf 927837185984872494) (lf 3959840803) (lf 3959840803)) (node (lf 6241853461) (lf 9530269710) (lf 6241853461) (lf 6241853461)) (node (lf 132506789224625) (lf 11811553306) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88521357582479) (lf 1105974) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 927843783054671926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794717) (lf 972854491231764492) (lf 794717) (lf 794717)) (node (lf 16577781975) (lf 6936768496512700645414) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598023) (lf 3309861) (lf 972886377472131142) (lf 598023)) (node (lf 12416589993) (lf 1144050653720461432) (lf 12416589993) (lf 12416589993)) (node (lf 118211393151171) (lf 16107044940) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 882783598598979598) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956877) (lf 3359063) (lf 9731956877) (lf 9731956877)) (node (lf 34637770711055) (lf 9371954882630858309662) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 855766396733440022) (lf 8389533805) (lf 8389533805))) (node (node (lf 14563942553) (lf 3506557) (lf 14563942553) (lf 14563942553)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 936839988602601510) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811059) (lf 770074) (lf 811059) (lf 811059))) (node (node (lf 88521290481808) (lf 963872583764852794) (lf 88521290481808) (lf 88521290481808)) (node (lf 4094124077) (lf 123151745384502) (lf 4094124077) (lf 4094124077)) (node (lf 69825364418639) (lf 6494001588452941152268) (lf 69825364418639) (lf 69825364418639)) (node (lf 9187586568371679461560) (lf 11140841510) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646737) (lf 3244337) (lf 1646737) (lf 1646737)) (node (lf 11745452195) (lf 837756396002263070) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 136353804124246) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 846758097832853524) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013707411) (lf 3473761) (lf 12013707411) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 11543167020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 9372062995410194464846) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 90170020102166) (lf 1957999) (lf 1957999))) (node (node (lf 4093911053) (lf 10604306462) (lf 4093911053) (lf 4093911053)) (node (lf 9002857885867424759956) (lf 8855446057362144362542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 118755510960216) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 8117423164328507850784) (lf 8121131109) (lf 8121131109))) (node (node (lf 8338730055520019054755) (lf 15033171975) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 1117010363385823286) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 7674728317161321299980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104597278908) (lf 118759067680816) (lf 139104597278908) (lf 139104597278908))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 108864268189756) (lf 1204359)) (node (lf 56628540203047) (lf 125353251864652) (lf 56628540203047) (lf 56628540203047)) (node (lf 139650795946142) (lf 131953878499386) (lf 139650795946142) (lf 139650795946142)) (node (lf 1859779) (lf 7969669057857863204878) (lf 1859779) (lf 1859779))) (node (node (lf 94567664820356) (lf 3309887) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390292621) (lf 10603823134) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 139654083887216) (lf 1695947) (lf 1695947)) (node (lf 8855486620552901755048) (lf 7010510426915794632724) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84023517546408279781031942) (lf 3506539) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 9298086849239174463532) (lf 132503030833297) (lf 132503030833297)) (node (lf 680003) (lf 9298194966416557129828) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 127553416003606) (lf 16040714415) (lf 16040714415))) (node (node (lf 17044242358287) (lf 927840488210939956) (lf 17044242358287) (lf 17044242358287)) (node (lf 11511308765289616048152) (lf 138550545711156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 7969660049559096819724) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147447) (lf 96768029491236) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1613957) (lf 3277079) (lf 1044939574134685758) (lf 1613957)) (node (lf 3825541157) (lf 1144037459715145824) (lf 3825541157) (lf 3825541157)) (node (lf 125357748953220) (lf 8412724206189379584058) (lf 125357748953220) (lf 125357748953220)) (node (lf 8707908163813707907236) (lf 91268994875406) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600842271574514024582) (lf 3440975) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709976289488486540) (lf 7896134291938117009438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104534087) (lf 1135030259721961548) (lf 52232104534087) (lf 52232104534087)) (node (lf 1958125) (lf 107762072190996) (lf 1958125) (lf 1958125))) (node (node (lf 5972893717) (lf 3375481) (lf 5972893717) (lf 5972893717)) (node (lf 12148170915) (lf 1116988373153005614) (lf 12148170915) (lf 12148170915)) (node (lf 12544200349672228290580) (lf 936830092997951508) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1085498367919390896) (lf 990895278289027098) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87971601760398) (lf 117656670355510) (lf 87971601760398) (lf 87971601760398)) (node (lf 105016045559987) (lf 622646) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389369933) (lf 6125039685380314759180) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466164280) (lf 8560118003799113007142) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598057) (lf 3309863) (lf 972891875030270032) (lf 598057)) (node (lf 3154485291) (lf 7895981169550786134046) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 117661569302606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 114358739402766) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715085) (lf 3490135) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943849737030778894) (lf 9371972897029367824414) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074416656526) (lf 8855446074954330406990) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7315693645) (lf 1044917583901573142) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214813709) (lf 3408255) (lf 2214813709) (lf 2214813709)) (node (lf 101716973740181) (lf 927837185985052718) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 882806688678707256) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 7674638256163890004000) (lf 2007267) (lf 2007267))) (node (node (lf 1008894837821472912) (lf 1135009369605242938) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 68723570810925) (lf 139646433067062) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913153249393488019486) (lf 7674638245168773726220) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1040507) (lf 7010609521500759752752) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7379454317793767374980) (lf 3391797) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 963857187447685150) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 126458870415456) (lf 14564270279) (lf 14564270279)) (node (lf 108807751456828358694338600) (lf 990873288056193044) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 945853788350218387) (lf 3391845) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8781505959783715618958) (lf 102266124582956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 9371954913417183887446) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210991) (lf 96767089967126) (lf 7584210991) (lf 7584210991))) (node (node (lf 6241296397) (lf 11543085061) (lf 6241296397) (lf 6241296397)) (node (lf 31339772796967) (lf 9150620984139798331438) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 15235514460) (lf 66526963769431) (lf 66526963769431)) (node (lf 1024117) (lf 891800693458386976) (lf 1024117) (lf 1024117))) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576082975) (lf 1135030259721961526) (lf 34638576082975) (lf 34638576082975)) (node (lf 12986944727638820388896) (lf 891789698342109196) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 69826975096895) (lf 7010609525898806263864) (lf 69826975096895) (lf 69826975096895)))))))
set_option maxRecDepth 524288 in
private def p35160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c63d8858d0fa147be30d91ee9217242c4a288bea3df1e2c346863aa3db24ac48151eb951647a62048bb4a3cf0ff453c51e58e021922415c93d10560182524c4fd149201828e0c061238207f28f1c901128a254a8f0c14b00fd477e2b181c4a3bb472c8e487d491c3238441cc9491071476e2cb807ea39305548e4493392a224cc3ad430f80c220ac49e8877061d4766077811aa3af053409351cf88be138a5c1c50d00fd2d065a091cf170547564a28888a3a71e1449ac945126a1d6a43fc95110fd238e49e88e2a38f471c61151d1a34e22628e7c3f9182147363d38555223a19228e5c1572393039403f51c787fa2f3a5a0c3fd08022d028e2c0e700fd470e4658540a383214c4144a49905624f44624855927a2152523ca47149201fa8dfc0dd00fd46f60ac807ea377323c3728b08a373098c1ec83b8a36f0c5c8dac71305f946ce3b385a6a33b16ac2d486c72339453638e914ca3631ecc38a880ea35f1f841fe88f8a31f1eac8c748db928a236a8d6c15904ae46ae074807e913b228c44e51a99116469e495890ca2371f841fe911aa34b1f8419a83fb0769468e22c865aa343256c44988038fbe200c3a883b4a33f42ec4a6519d8ece20528cdc07d065546663fa8763078922ce459919792a223ca45ec95d1179447e30b911e9bb70a3c6ed51958f421c04400519381b602e28c8c6cb0ed616b28c7c117071d46362248648a31716ec3738097216d46260b181751cf1461e04b843509614616243807ea0ff13943318738a0f341e41e5907f23070d0c1a29142905b20b403050798d9e09f413f9078911f24f4447489191da22428c0c411102545fe32a86a0904b2094432517d8df620028bdc7130e7d247648e86bca2f31c3c40651778b8e42943fb5175822e3c728b9c4491cb545c63da880c903b20744a7516f89d61ca28b6c825129a1f9a8b5c2790da145a605a84dea2cf0f143b48814900f1f7c403516584fe0f2a8b1c707100d45863878812a2bf1c4487c48f98f4a2012411c82311f1457637d87a5100116762bc85568b33166403d859c8ae7104c40a432784b20c82191c32700ea0c8a2b6c5730ece15b28adc7090fbe1e942038802a2b31c4436851578942127401651558fbe1f9441091538fbe1e843808802a2a3185c326514f8dc61fb63bf87eca29b1044407514b849e092431e51498c3a18841154917904a245c35e51478fd6451635e894d12ba245a8a1c4a5094600b28a0c3e90de60aea89fc6650c9544f68918960a277187c310802ca2731e8c2eb8800a26f255445bc92b116d44d636d84eb0926025c25751338e4e44c64a78951124944be8418922a25b1bec895c7df100544a630d878f0dde18f2893c0b504f2103c17e512584f20bf2410d11512b5130630b88951132207441088711212247416f864d09821af2439c87322472514485512184be0c1416c511f8892193288ec90d1256237288dc3350769446613383350779445e28e855490031f7c400511592ba2532889c92b10e9444605f80bd004201cc094510f809a08a438c90dc905b2484416510d884e1172328c04d0ca20bac115437d807a09240f5821486e70dcc3b1837ca21703940f05109809a092c1738228813300e41568098a20f148c2d440f981f203dc3b85105867a0f12881c03b0f1a043a880c03d04de07b4195868d042543fe3b4876f0ad543f601d815100fd43c632a848121e1195e30e86570da143ee0f58212a1f309cc36850ed84de43b2878c04d21e143de20b871d083543d61218398a1e701dc03a806521e308b4015845ea1df05540eb50ed8e320bea875c04f090201fa874cf910e463e12873c2ad065543961d683a50f1a0dea871c3650749438601c809892331af4325891912a22422429c94b10a5436602690d8a1bb092486e50df82aa077a86ec04d03d608b286dc2e700054366116801900fd000e026824b045d0006005800300020184225882711532524454484d912a254442641b387fe02940d950d783f60f7440f50d58dde1e3c3fa50d38fbe1e942048808a1a3122c03f50cf8efe1f7c3d1851d219b432c3f5894d104a224c49883b50d721d6a865c6a90d5e1d6c1da8935128a225a864c0f50219428e3ef84032146425c404481f8b8210d43c180970c2a18bc480881f10d222d4863c2970d7612c2862c0730b35247e45c86bd1046247a861c51d0af21552860c71f09c542fe291908b0b5e42f6251845ca177257444950b98fbe0cd43d283bd212e200a28ad09f0bed143e28780770a2942de27490b5892612ba0eec1dd0b5d40568098deb094e4052859c4e90bf942c61f99016852f1b9c14b50918c2a1e143709090a15f0cf41bd50ad83820bb40df50ab8af217da854c61b0c75429e41e893d10650a4e0fc8303052542963b085aca1471f7c201815b07ae098c1dc50a1890a1f4284fd08311e14276291909b893e169a84cc7810dca0f7c3f3509792be42564a88894852f025c14b509386620ed2848c1fb0c5d423e27485f6a11b121c351508b893e422629185ae87531af44af895112310e9e1d48079074d421e19a83baa10b109c23d878b0875420e4ae895aa103208c4b2507f8b5a41f63b783caa0f716cc29e50798b5a0776294852b0059076e0ed807303b941de2168462a0eb172c249844909891a76039807906551a6e34d807d0d39) (ReplayFast.packedGroup 6 0x2e204fc039013d042e01d810a824f012c093410f8076043a31ec61b0c79190630d86408cbf187432f465d8c3a197232dc61d0cb5084601e8210842f00f410b4215807a085221cc03f087110f601f843c887700fc21d443f807e10fa84cc7dd213118fe30d863e8c87186c3215221809248828f7c6e923dd47f637691fca10b00fc8424dd5851a0a246ea4817902e004a915c0d508d22922914c0b7011a489e04786d0a44b32745ad830516211b36366827f04fa1dc4292c5250a4e00b2911c6cd0d96024489d50818e02192a461c7df0e0e132440490811185488606e84cf2435487613780dd01c60bec86e82bca17b133485e521b811e02e290bc78b0c3618f43e982531f2d482690485d70bba2b52904cac9240f176c66b52058f161a343e851a38f621c4430e86872345480e027856ca3ff124c27484c8a3b70c7c6a751cf837618428d0ce51059a3f22671cce30ba2173466b4ce399c6175c67e463b8f16428431d51979e6e45b60af8de0a2933aac0ae8f3aa1b31ec42b787610fa910be0918593085d1f6e01284a1239d10be3d8856d0ade11f4217845c8fb31f643ae87daa063128405880909f8b055c0f04fbb8b2a476a6dcc15d02e236e27d4c14d02961f527cbc7d10fa605641d24f958b2e184277ac5930ad93bce64b844918f13bae7628e1509763b02718ce4f206a12ec8184d559e563bac0cf8e309aa72abc0e58c849a9f1c44284873e8a071c4434b85030e71353684188fc9a87436417c4d3d8c2e1c143d48d3c9a671b743be8267080234ca4a7d197129d34f610f864a9a671c244adc7dd2341224e2df89d2904b2094449490d8ec2157c3ea487390e60b6243ac77d0dba1f9e3ee87e687df187490b42dd84e60af200dca110fba00fc8f782dd23fa006c4fe899913021b743be89b307de273c13183d910ea225450c9203223522563d6880e90eb0cd48fe898107b2098c01f91ef13fa1df436e87dd07ee48121f7c9b3007e47bc4fe877d0dba1f7413c833d1d3e0f3c90387eb129a25744ad83cd00c6286420789732412434c3808a030c3a1ebc43a401b85ba47f4508803f23de00f41a489fd13020f7c0fd83ef05ba006c50c80638f5a453200dc2dd04f247f41a4801b112a006c036834900de0b7401f91ef13fa47f44c081fb074a26cc13c806b007a01c47d48fa307023e5c8ff90d90ec61a1c3e9401b80da0d240378a1105ba00fc8f789fd23fa26040fd83a513661b743c0806b002e018c01e8071081e049c00d890d0c3a353c6a190d9070a353200dc973002e01b4031812713661854035801b007a01bc03887af0f62280c86c845f13da1c0408b85db1de63bd4869864712c647b4315490d85ba103c4b98a11007e47bc4fe91fd130226cc1ef86dd0f021f7443a8a030e024824869916d12b521ae495886a912b1da48ff48758e261a1c32e82e7241519367d38eb306a2401216eca110fba00fc8f7803b007a0b743af861d0eda21d432689fd131a273c501920713321b743be837b06f226cc1e7839107f20cd410f87a90fd60e2c8ea895290eb018c03782dd229218740358039007a2634501864d13323a7c1f289b30642260410f8d531a660a2c6a6464d85ba1874501898d00c601bc8a4806d007600f41a489b3074a087c6aa8d3d06a2353216eca11007e47bc01d8063003200f403782dd24361ff432689fd131a273c4cc86150e12099c20082291366106490b87a5066a280c10f8fc51f2a189c3258909121a254449588951116446c1c583cf07220dca326d21b0fba00fc8f7806b00c6006403789fd131a266430a86dd0efa1c2474f822913660f3c1f292170f4a101c19089811406097c903821f0fd625544a6892b12ba21d4486895b05be193432588090986198c4f387110e753a7e01d803d0f1a42ba444cf211d0a05946e042dd942200fc8f7806d0076018c00c803d00de0d2411483a5242e486c7dd888913fa26344d98a03080e087c74f921d13662634501821f080e1e943fe806300de0064114841f03760b7290ec039007a0f3c1ef898104e60b0216ec6dd0c2a280c4c68781007a487438487dd00da01ac01c803d04e60af418181e1240e1fac4aa894d1256257443a890d12b60b7432688090882130c4f3921f8e2214142704fbb8ffa01b41a4806f074a018c00c8229007600f420c898d139e26cc5018401043e3a7a444c06d069201bc1d28063003208a401d803d13fa26344d98a03080e087c4448e9f9f763a7c1a88f94911326cc4c68a03043e0cbc36e87fd00c601bc00c82290f0200f420f8889243b26040fd8f969113101c3d287090fba00e401e8273057a0b0418183cf240e1fac4aa89531256251443a888905ba0e3c0508111037d1fa63ee87e8a127099c849521b943248663d69178a42f1a1c3d791f4a42b0a743685213a416484610c830305b1483e74b920d9b9a0594798520b8d0e1c3439d52098bba176c4f3908b13d946863f39115a22a4682460c92b1181481e2e289e29b8736c46e181651e4536c60ae81711b6148161da9203a2da224a2aec55d0ee148063f0826707f20ed2481c355120624ac44143ef87de3e9a8ffc3f5078947f601c803d062e09bc15e51fb8d921cfa8fcd113113147de17282ed07993efe38885050e71203e387880e9f2700f401f8f931f7e189c7de51f58e1a19728f9c5b32155)) (q (ReplayFast.packedGroup 6 0xeda977c14d02592d2620283fb16914bb6126822ea2cf1afc3619166a5d71d743b188150d920f12974c1cb1f0d4b9e0aa83aca5cb01cc28c52e382b60eda970c33d06ed4b7e3da88149e2b3c540c98e60a5bb052409345fd8baa1c1c8b184e90bfa47fa96dc20f25b31bc432152d784c60ee296ac51d0a794b4e3d18579100a427c2fd52d184e60f122fec1990bf94b3e19e8770a59b1dfc2bc87e9129e17ea965c279083d4b264af881d0fc94b1e36e877d0fc94b1604680bea58709cc88252c18112438295fc20505754af60aa807ea2971ebc8a54187908e061a95dc45909b54ae63bf87a30af223ce47985faa56f1a143e852b58ee24ace2158438a5631ecc957c7151019228e45188c491e723cc478881d21064ab63f286a710014aae33187d091af10d436f87830a3a14f446888cb23da235c31485552553198c220865aa2971a148a5529b814a39428a5c65b0cbe1afc38c914b253608a2953c663254b15dc3de52a390421f9a950c1ef04214a7e4698956a53b1bd4368529b83d618f294cc42708b54a5e2dc923b09d248ac4ab52958fce467c1db52938dbe15e43c1851d0b6610d429e84ab252322dc468523782b648da947c5950d121f42946c24f04514a2e0a883a4a51307cc11452878a723b3a942c3e10fd54a0e3bf923aa503072c7c7527f8dde1e3c3f9527d92a21ef493dc8fb127d49e67c48f810aa23bc231dc6930c7549de3ef84030662202493ac93312bd49ce13c8300a4a31bbc92852718f12487424687d4a4df20744a051478926451a936d2690fa149ae014845ca4d3096c34f52678eee199c3df526585fa0bfc13b822ca4c721e4414526182a2042a92fc2790789497635f90a8a4b7199c8dcc6df237142fe85f9072a4b31b943f5507b886a15e428e878320f5495e37790a8a4ab0474929c839103549463c790a8a49f171c926c5a724971b043f952498e3a491e3d6880ca48b1e9c4b18961234e236c49b85550cc615dc3ec52438e3a45c2920c71d102548fe314923d8a7a234c482523b8b7248e637187e4928b13a44a2523784ce0f6c3f5919f077148d606e80bca4671c6c8b852318afe41aa917c0e703b148ae41185f6a15716d485551478fba099c1ed9146a45338d40ca8e22a43b1e243e951e584b21a7a8ecc7790b021ef28e6c82910f20c428e4c5230b4d46e621a8628a31b1b743f551218de60c8a88cc57f0f79444612c86a2a2031eb4873c71b1019438e28e88bf917e236c2aa50cd81b602f2865c25f1201137636384dca17f403c3dd906a822b109c22f41138226045440b881aa17315ec3de44c18e161302849c0472455421e3ee90cca10301249145075862a4872217c067085d1f6e00e87da9b63185c8e6495d84a24402355c6ab219518ee30d863a92a31e9c8c6494b809e42fa40fc6e7103d25261fe90b8928b1c0c83a49438c2e4202486c767121924f60b98db092771f8484949398086476249bc61723c924c612b91c892571f848dc492982960e92490c6ff22412476025911092370fe488c48f98fbe23e248ac25321c5244e07090e687731f841dc46298c2a18a2324c6170c9107fe01a81fe840300d410041fd806a07f221bc037086d0476021811c8237010c08d411f8086047a08cc0430231029e02080a6815301040544223808a088a112c045044908860228220920f1f84843444d808e1132225c0470895113e023844e900b1f7c402464b8c2e192a433c95110cd21164a88844919b254446648ff92a223fa417c95d105d10964ae842491f7257448348d792ba235a425c95d1095229e49088a690bb248442e4835924220d2463c921118d22b649088ac802724f400948ab927a244a42dc93d10b520f649e883c914724f4455488d91462232437c8a310dd2126451884891bf23ec46f48d391f6234a45cc8fb1171211e47d8846920324ac48e48ef925624a2476c945128522064a28880919f251446748e7928a2402450c8a111dd23264508914915f228446448a5914222ba44fc8ed113d21e6476887890bf23b442f485791da215a19dc94b067520664a58818902f252440b487b9292239a3adc93b0eb5218e49c875a906324dc3ad482f92621d6a35ec91b0d7910964528424867721ec19d426d90c609b2030c83100c120a64178060904f20a4030481b904e0182009c81b0025206640c8012a45b10d436f87830962024c16081f90c5d44fe37c8617227d458e3ef9162876b1f841da43bd8fc20ef21dbc7e1076d0eee3f083ba8fcb1f743f247eb8fba1faa404c7df101118ae30a862a8c5b1854316462f8c2a18ba86bc6e721ad42f602790bca437012490d51db8dda476a8ebc04b23ad464e0249192a3eb18748fa51b784de46da8c0c71d230119461258650a21f0924887409981c202628a5c61b22954436027910ca28309cc8a051278e3e449a89cc707227143ee12490faa1e3093c8784229809a08a2115c04d045508b6026822c84630134118445f809e117a231c04f08c51176027845c88b7013c22d4461809e118283bc04f20ed08be026822e842700f4109409d8072027204dc039013507de31081f68863187c218410d80760432084c03b021102ee02480ba817f012405f46618c3a1982864c03b219104a602581288257012c095412f809604ba096c04b025902f602480bc816f012405b40b98092) (q (ReplayFast.packedGroup 6 0x4ff4095834101fa1dc2a48ce63008a38fc0238e5d022a3964a4890dd21e238dc3208e6b0c4e28bc2bd8a44a92343c4a48814b0fb1524609590f1004e1f64a47c24d0459523607a81470255522e32a86590fa152262f68e68a90f07ac108548581c243827dbc2d71f6d197e12582590cbd4a36330928d0cb5520e321825521512d7e27a84ef16bd506e3bb941aa81f16043cc940f0bf5520639a872f0da151fe0258049038d51f68c19478a8f709fc1e5547984fe0f328c1c76f230509fe367827d04fe0772a3bc0e51f8951d621a9438a8e71e9489553458f124d12a38c70d0d0e1ce2a37c6eb28db0f9c9754743a54620023a0c7430d7e1d024a8c61712a151ae0a481288ae71c6c2b954698fca49bc3de5467804e08a2a23d4470e49519608b8eeca4fb1bf430b866924f9518e0a5812c91f723ec4a6546192aa23bc3925183a30616baa2fc5230ad550861029420a8bb11643db856aa8b7124c2625459a1121b3c1e654578ce21ef2943d04f250e41aaa2ad0832329259e44e89672255514e24f84daa8a350643de544f8f7a49ec324487f90fe2502a26d12b0d6a0ed2a25c88111da24d41ab85310f8151263df944791da249aa22c6830e1a1ce2a21c1d30b1e1842a20c70f22e150fe3dd853ca87b4acc21c84270ad550eea1b84b0a87318a4255943791722412850c43f090e4282a1ac487087d50ce197882ea86349843ea542f8d0a1f5aa16c4492272175c4b188c1098950ae374868d0c7a0da43ec5429872215dc3ea54278df61b6427a8724a84b098c1da490f8dae170c48754238ed20dd2a10c33d215e0dd40a88108a83f1da41e5541d91fe24929ced39d12c1506e3388628a83323fc4a05417a10644aa497c86f125d50562de83db0fd9504e3b387d6a8231e041ea87e6a81f427c40053098de24c22a06c5b5121f1dfc3f2488d9a7a087c487888d071d4a2634592890cc1502e07d80fd27031f243e187708243009c01081212701502607c93fea80f04aca02c0fd01f61dc2a01c08701ae026a007c00f000e12ec0549401889620de4528836a62f1a7c98b86a4a7ff053c08453fd829609341d548618c8e088c22788a510c14fee01880cf103518c6318843aa7f3055406c9184a7ef1cc439586d0a7eb1ba435053f38c021cfa9f8c7930c851386452884289bb137427053ef8bea41aa9f6c6a300f216829f5c48b091201f403d83ad074a1e343e853e981d214629f3c0730b414d2e03c934a801b04640068220a7cb0ca412b82590fb14f8e0aa81e0a7c31c849e853df890211829ebd3d720b14f560ab93d527bb01dc0f053db8e3a10544094b218b0215e459053d98bc607829ebc5531e2d4f560ab85a0a7a71c8c83953d181ca0ca403c81e0a79f037c7e253cda6de04242d1878d01f144ce36b9132a79701f419453c98d821b3c15d53c78de61e443fd53c5a34e20c29e1c1ef04294f061248228a77f18dc35253bd8ac604aa9ddc63708754ee641a88eaa76f1edc2b753b5810e035c05c4803a10642ec40153b38fc24ec4480889912c6200a9d8c74d0eae4ebe89593ada12e0ed29d5c0892753038c04d53a7893e16ba899d1330fc94e963bf85b50fd14e8e0c98135272603cc419883d0235461601f9184a743106405a841aa73f148c2b7539d91da1efa9cdc6a722554e66417893ea72f0cd484353958ea20ed29c9c08501514e4617a841ea71f1c4426f538d82a20dea9c5c0db05da42029c4c07b00fa0eb29bdc07526f54e1e0a583aca70b1b949c1c77f0fcd22864508842a70314942b7537f8f42454c89e8936a6fb1da43b7856ea6f701cc1d642db84ce0b6a08ac47b02294de60f281fca6ef0f4c1ee8afe909b0bb406d832083670ffc13381b3109a0ee29bacc5709d2319a9b9c33d25970f2c96583c6a6e34c942048bcaa6d709cc9b59344a6df054c087536d84e60f229b5c76307954da604b8188a6cf0d141e553658af204149b1c51d0a814d8606f809ea6bf0524096535d81b202f29adc7170da14d6606b809ea6af1c2440453558f220f9c19e87f50d860f2a98fc10506ad16762bc851d0b3a1e1c082931ea6a7090441653518eea1fa29a7c3e324b14c4e28e9312a4b31dfc92c534d8dbe4c9a9a5c07306510cee19d8826a6931e6440253478f121f429a2c6f307d21fd29a1c403183d4d0637987f4a55715dc955533f83f210cc321533d8e2e1edc22c865a8f0b07ec3c2862aa677102447c533988164cd299bc3d512754cd63848806a6671dfc3f452eb8f221fd28b3d2eb22ce1fd2998c7890fa94cbe3cd8934a65b09bc15f532b84de0bf2994c26f0da12c663718b18a64f10d4317488fa2ae1b421cfc877111e0e7a992c7e510422012991c8cd12bd1b3636683caa6431edc3b852bb8e2e4aea8a5c78b22954c0e3c086e526054c7e2a0931d919a236298dc7ad10214c6637287e4a62f1ebc3304b7d8e122df2942c78125094c5638390d2a627045c2abc57b0aad4c462bd853ca61f045c224855aa61b051c093530b867a0f2a984c20f0c792c663728b18a60f44f469e53058f52087c69e91a9a3520e2a981c3df0fd54c0630b87a912694bfe19e83c698970fec62550cb8e16432a97ec6630cb94bee1f087810fd14be6417894ca5ef20ac41951ff814a1c2c8ff52f5822e1eac2cec51d0b3948ee3ba923aa5e71b3c15f52f1866a) (ReplayFast.packedGroup 6 0x2947108e610aa2396a103c20703ed18be4aa91ed0c5d16b629485aca4fb1e9c2bd927ca8f31dbca3c55558eea1d0aaa9c27501215546133894899c7338c68e50579cc2417c25d9056aa9f420c89c551788de108c25c951691cb20b44728588aa9b1ba431e554b8736548c08c554988b653d422f496f80f225baaa3c2a30da154a62119528aa8b179c2ef554380f201d40eb554183ca0882a9fc03708de20b2a9ec47f00fd53ce04294f2aa771f1c3e680f8aa7311f4269845a85871234a9c42b985721b0c161553982ae53b2a9bc02121c154d632a822caa6705641d655318902117aa97c21106e20852a96c0df013554ae06f90e0a773109c23d84388bc3032425e85e701524ee42f0552988d2112aa93c25b00fd54960ab80d903bd548e4488840aa4309341d2551f8102030c054551d8d1a1ba439d551ba80a04a2a8cc47f08b5545e2a9844aa9674ed420794b2aa2b095487550a7a14e53baa89c71b1025544612d83aeaa1f122430385a0aa1b07bc1a354fda9fa0422a85c0f90211542623484b909f5541e039950580ee168aa81c07300ea0d6c1d25501885210eaa7fc93312124542085c10b29fb440c07c54fb8f621ebc22f54f986ba0852a7bc5071f7553d638b865ca90f022404586d0a777121c9dd42498492521aa79c4bb015153c60cf82cd014d53be0cf9392a9231bb4a4854ed8072037c03f44cf899e135436854eb8e362052a74c41504514f1e1f593c689b31ba47df42f189ae136436842e585ca0bc436853bf8aa2046a14cc07900f61954351429185221abc14c4635890e4efa1bec63506f9539e41488910731539601a8139008611e49a954e3804a02eaa70c1530211431603b90c4840308d40f28200a9bf096c129863c9c6f034471b54dd8e62144a046c08d05ca02ea868c0e921a1536e01b8471105953662418438a9af02140534d8d86d64c2249ec93d1b1a05846cb54d585760b04070809a91ff23fc48453a3818a4e8a8f5d1eb184a2f441fd8ab0a3d747ac1fe840314f1534e60c94d187fa2f12a67c13301de0462a66c61b0c3a323464594cb8cd23222a64c03d00720b02a63c1530b454f7603d93dca98b121421d54c3828e530607a8108a97f03940a781e0a97b105440a467f884619fa9c6c3a7271a0eb28e0c1e5238152ee06d82ed065152e600e8065013552de12b83aca96b526c08454b3810e02eaa58c83f023552be03a8073075d52b630287f2a957171c3f954a9829e043aa53c3b7030b0614423889a8cff153433f54a58cca3252a51c0c3105952865cb8435171d527e2419488a93b0e4c5e2549b8042026aa4cc1350235525e04d80210215525605684dea927072c555523f8dbe10d491f5491863e1cfaa44c61b0c3e10ea9fec48308754ef618e825b0e754c260a8810ea4c7120c842517f92be42541db508581c6146271bc82b03a134e6931830c94b347947cb4a4581c6144251ac6cb0ed616ba506c317083126ae18b873a934b096c1d2496f80ea0782455c0e90a2d228e37d87992255213e3c9930880a3010c0288e228cff11d42f584b90896228c27d46599052224487a46398d7e1b0c17e4633915a23922b3c1f3068d0dc637890a880ab05349de405388fe167a028c051008e397402985631cc601541b88e170c723964842842700ae1e4c31985671cd518e61b88e17008e397402985630a72398a1b8c055008e397402985631cc601440228e3f21920dc41b5878d0f2638dc72480571cb218e4735824f22fd18e63dd86271489015e213843a80ab011c72e80530ac6398c7348051008a38fc03e8455090211f423d90dd045a39ac72f8e591c6e009c2f586270a72385c86493ff0f26184451a4053808e39740298e6300aa01ec23d812b1cb203d429c8e1680ab014c73180471cba011471f90f11cd6015409581471c2e14e472c842708710156028802901ea385c02b85670f2610ec02a456780a2011471f93fd1c921eec4d5853906a2396471b86390875015e0238e5d210a015629c8e5880a7011c72e80451c7e43c47358051029a11fc095859f01ea1e3484287cd0f16385c72c8e4906fa38dc1a88627134901460228e3f008e397469c8051029a158c23f812b0052501432c845e80a3011471f8051049a093c3ec8e491cc6014c73540519a72011c72e80451c7e014471a814900ae392402a812b004e501432c822c80ab011471f8149008e397469c805503e608b4a4583ac80af014471a81491cc6011471f80471cba34e402b80e71cbe159c2b494051cd2049c2f581d513ed159e09590f30cb250121afc49f09bd015e0288e350292011471f80471cba34e402b822d004e07cc02a812a80af398c0228e3f008e39740258d390caa1964a458e6b280a1eec095896f08aa01fa02ac5670ad21dc2028ce63008a38fc0238e5d1a7201542b385690ee207cc028822d049e093473587d11c92014e3dd8a0c80a3011c72e8e691a7215a42b387710a8e398ca4480451c7e116432a948b256239ac02887bb1c924ff41ad835f1c9a05cc70b405180a2014c02b8a590b1228b447185dd03a1015673180451c7e011c72e94910c8a195432c948b00aa39aa0e8c84f03a1015669c94052912011471f80471cba0144029805700aa524c72487bb025604bc03d81470316385c0e88539109e396445584270cfe188c21d54938296)))) (q (q (ReplayFast.packedGroup 6 0x1c7c26f566b8cc610cc8545669883e4b0ab33c279081e0f22b32c7af0cb5598e3b187690fad59862498900a28f1b8c3859146acbf1eac843565d8f7a14bca0d565b82ba1502b2cc04d009e1982b2bc6cf05792176110885d107d4e5e3cf9396acab1e7c197944aaca7087c49056518df219a43cd864aac9f00cc01b8542ac9b19a43cd87beac4f185cb13564b80e6526ab24c0f90219591e24f85aaac8b13acab05643893e45a2b20c0ab01d558fe3cd8648ac7b14f4b1dc8d310c558e630b8703120158de2918770ac6b1c0c48b50b98ef242e2af2c7792bc94c4628e9310ac571bf4b155633aac222e444256318e3e127c368562f886a506ab16c71f09b542e63ce90b8925f24bc394489f913e2102b15c4eb0e49507637e86710daa10d4275941b283a1c92a6ac20f2c260094a6a5629a9860702b13c7a7126958969dc928cac47444c47782d90e4e4bf610c92fcac43198c42755b7867e56dab0fc7150f661972b0ec57b0a81586e12e8900a8971de4a2555b784e256dab0cc26f0853186c37892db0852584ab0bc03d00720ae2b0ac2190cb958469f896110c7910ae21596108aaf1e742ab5613a5b6213cb08c4870871583e3db91f4852b025c3738294ac1b01e40398320ac17124c25856099d1605946e256078dce2402774c257064138be77481ad1c5d392e7258f070336386a725c1970326392ab02c273067a0f941e552c387ca4b0a8b7c6fd22dd49ee10f927aac0709fc8c183caac031b3c1e54d298ce234a2affc3cd0d921b3c40a95fd8ece16baac6c6170f52087cac655fba6965772afcd487013557de36a867128365074393442988521b42afac0e1013d57ce214843c8ff71fec1e555f18d0a1ebc32e55ef841200b2ae8c20903ed56feae595d1087122be20795be89f7018445784faabdb1e2c342914b2bd74ee432055e980ee579e03d81d6abcb1e742bd87c0abc7176498955e180fa167aaefc6c70b5d577607281d6abb70afca01932aabb34ee485484812ba5464e03980ba976704145d942f985f2464c18055d7a1fe475c2ba55d58872574ea4186a321515746ae5807d090e084431e527b8f361be4334864b24f61efaae7c3ad06f149f63bc927cab9b02d40e155cb8c86520c108525da4ba196aae4d1a722a145a638f9168ab8f09e420783ccab8b1bb439f55c3a226222a908c70d0e7a48448fa54238eba508a95fc271257d57063318726ab7f09e488255bd815a13728a1c0f502510aee38983170dda1cec15d866303f2450aaddc3030e81450e36e877d0c550d063b78341228616baadcc5a90b5614ac252802ca1cb00f4037803b00da43941b9538da71a0dd2adbc20503ed46963f3919f234956d6338939da73a228a439c21f10e6569aad9c6df0c2a07ec12f83dd122e219414b55b18cce34f2909d21307dd56be13786ed0da156b63f388212675457e376849f22bd45de3fc86c122ed5126a248726ab57008c13894d4a3331bcc1399198ab5321bc4ac52a3a54644aa5c1c50b170546a63d4821f2352569a99bd411233e4cdaad3c6651a79509619883d325c50f4619883d1284956961c9879f0f7d044e0218112a9ff185ca7f43a98fbe0ea2964c6d72591566e36b959aaa9704dcaa5486188da2182944c769251116762db859ca59b16d496652d38b9a4b4a4b3c7a512cd0e760a2839ca5ab1dfc96a45e1810a1782aaac7992aa953c604294f0801f0324007542b8f1a50aa090c06d02414c3607a930ca85b1c1ca1653ed891a4fb2446c7a911194ec635893b0a6271eac989559d866a5672a39c6fb28e5471602591c4a9e70324a7953bf82724efa2d6c4a30b59537624594dca77b1bb49de53f984b64fe2947c5d52675499e3d7928ea3ff1e6c93346198ba647fa212c61908490aa607082a8ab1f0534ac7557d84aa55f2318c48b0c61134624084d0aa1f055ca8754b381ae52caa7cc25329f118d612a8634aa6b093ca9a55a3890a10e29bcc23526f1506e36a941a92a31c0c4a854458dd251129b5c3e926d556862e1934e96331b5c58c53158bba4c524a1c7a1128524e60998938926f1e8449b491b8fc2246a489c25712250146020805080af11ec02b5489890a522296dc79325b54a6623d9298a17b11f485e510f83d6443a886c47b221943ee01e90faab3f1c7c05a830092cf0ff44b3911aab3b098c1fe83b48753185c1d49152a5934b24a39556d868255b2acdd2a328e5566618b932cab2f0fac9755595a772196aac9c6a70d5e4ebaac8c48d0b4546f612b91bc85530944154832aab1f1594095558d9266221c1c5436b82a2043c1b5950aab1711d406a881aab13038c04f55878912167a1cec7bb0739561603e807b0452009c09555838f1618f2913c7110651023606d80bb011a489aac0c7110e7a55fe36084deaafb18dc10a557b8dda1cf2abcc6c90d9e138aabbc0e703c155d635f86c9057555ce2148438aae31ec42ba556f81ce3f12868c25921a1193e073851889a3193c268845caadb0cfc01653c183d64f02ab5c42729b155a606e8510a38b05248e254bd8e3a52f2ab3c33f0682455aab2c2e52ac7036c84052d58b7e4b52ab0c4930955557e8988728aabb4a1419792f8aab71d843b387d4921b15b43d8890d0ad5556638e880d0eca1b429f3c14f03ad0bfe03b93e685ef0bfc36482f68ff71b0c3fd55578bb2) (ReplayFast.packedGroup 6 0x124c39292a90989596e375878f2b29514630b9450920f596c4834f65a0ea3d92b8cd405025d5726ae488dcae1f208489c56fb8b92441ab78c5c31d495976a0182bca8a319a4b50541b8b860f6cb2f526585ee093c9325167829604aa870c6e92de13d9624585109e7314b449a4ea98e0e505a752c6fb2591378e3bc86712cb9358613183d92dda467c1da480f8ce25144a0d45578f7227d44fc8bc52e1e155c4078b95074e0e4c0828de31ac2321c2048407154a2d44b8a95c70b3231bc3b187690eda15ecb248ea89ac31ee4b878557101e2e540828bc5065e0e4c1d3877922ce46c4b5983cf18fe166463783570c2e14742bd8d6110f9378e3dc970f0aae203c5ca8105178a0e4c1d396fb1d4a0fa4a54810d021e3d9479c802100e6057c8708de2adf71ee42ab8bc525fe2e541d38393020a3a940868345078d203e1f391050d8651b22abd70f178a306419a8557190e0ff44078c8111465c0463e86ef21aa0f3c81f480f98322f142ab8c8707fa1ee440796faac0f1f8413192df8926581a407c557190e203c96f970f0dd630645e283fd0f3e44ac418903ea5bf1c24380870716a231fc63080b508b2127c8604831879e0f4c418503f92be42544b08881178a0cd43bc959d160e565c81f480f8aae321c552880f0bb6177492dcc6f2116318281fcb9507264c7a7e3c77924b5237e9789425079e20c69758b94901f2f1460c8557190e0ff482045579832155c40796b318dd203e8d88c7f0c2e2f1419a87e10f3e1de428e8831234e5c622abcc190aae5b5c408876711bd155e5e285570f6a4b7c8d8880f16a231fc64083f9043e19a481f8fc72e37093c1175719a2c24f6c6408b512e2f087cb2845578fc21ee42cc855718dd5c3e4fc89f528fa5c3ab8ad18328b15c3eb878c87178a30641fe8c850b86172481e57118fba24cc49a895f12a64e6ab87d70f2e223062b89c8112bff1da4aff571193ea27e4a3e485991b220743bc8858ae1f2f1419a96b318de147464287dd0ef246c463f93012e1b254c19c48df98de2a942ec93a718c1155e5e283350af614743cf87791ae640e4431882f11be24fc2ab83830f815c2e3348648ad431de428e96a0ae13187434d8d82ad1b1474b46566b91da233c3bc85452cd61ef2b45c82f119624fcb45517f8e0e056c20185dd22fe2022addc097086a1b848f688b710d646e425982950cc61394add57078f3a470a9d7c4010e12099c9d7570582b6100c8bf912aa3871de428e857b105e470ab81c263160d1b6e36d86d916295c0633886150f321f7c3bc896312c247b4476965d12695bfe05a871f22d21b3c17e56fd8e0e3182b78c6830e7549663858493122d24ae1ec892b24b124de05a81c490b35b9c62844bf8b864bea24dc4e50991126637490a88673170cb7843378e02185c20091a707660ce419b89010936126425f881922a224dc42c823b04414e6e9cd87e4adf71664637857b20755be638385dd10015bde3338942a54f4cf4953945cadeb1bb415f56358c2e58d28a8c70122a15bce13383ba8cb3090c32c56f187b61fa2b77c79d0af6147446d88ed0aaa4aa485c56ed87b24e12b75c33125f25042b74c0d901715b9e2df9238adcb026c15c56e38dbe450ab70c78f0c795b7e8b896dd8d8e4222b6dd5892bea1cfab6cc7b50ee15b5eb5990f722e15b5637587f29257467c49556cb8dce5b2aaf7d6952bdd5b4e1b08770ada3120c26d5601ac0242225d8ccc11a26435c5d856cf8b924272b66c5232d0b5a1484456cb8e0e124c9d952df8e3a4b7a8a1c391086a1de447388cf264e46e40fc87bb06e604042a24147828e450ab64c4590f6e1c5c946561b903a48e2acac70d2b2948b645b91ed0c2a1b7cb0d922cab2b1a0caca90a8a87702d417b485186720cdc40b885103f94f2636f84350dd61c4c18b932904de12449e482bf03f2024ca1d9326ad8f50d421f84830e715b1606f93e2abb709bc37683172bb5402e3dc85470af61664805475b8fbe1d6ab61c7092255596e0b1965aad771c24b5d56c18df61b5c95156bf8e12505ea0b894cad7b225cb5e475ba7621d6c49a889d2d7b2584a2653b18d724ec2b5dc70716d145ae389916aad73409c80c85391d6556be38995aead6f12042b656b584960c82b59c7b510214f2e03b93caad6340349848ecc9b733e2c6dc8eccad5f512c4a94d619ac250ca0d9c15b03655ab68158e4d035a3c22b40d68107995aae20995fead53120c21f5253a4a6046ab53c41529d536ae0be8daaa6f74dec9f155059f8a055ca8252d187d24b42b52c41124bd50ce3cf9432ad471c5432d56a18f3a4e6485c53298de628d4994569f890a10fab4ec91f2ac15a6e3da94bcad3323bc47b56978f1e1bbc321523d8b6616043bc962f0ce248f48f6874f128e1ef2b4ac03f007a190aaf7d5ef2c215a4e3da856aa47b1de421a923d2c5d587628e961cad2307ac15e42938f260a4ab47c7bd0a6a18a2a1fd1b9086a50fa997c617265d0a4e374873d052618f2b46c57b2d1742e4b35853cad131c4c20f5687a90e0272b42c3412d071b2c3b8565f866a1dfcb2f568184e60fd2b3fc76f274d0d0619f8340acfb55b43b8567b8a3a589ab3cc6b90eae0ed2b2fc51d2cbd59de2c696758f624e7ab39c3cd07920cf41fa56718aee0e443eb44378c4e10daa09c761282559be21a9560acdb)) (q (ReplayFast.packedGroup 6 0x47b4466932706a615128a1c58122861f02ba6c77b2b495d2e10295aaa67f4cfc14b54578eee515a655c4ef09ea32aa5d1c16502ba12c4b5e8ba2ae87409cb98d08b0b315bf67b285810ef21e7c3dc83350fc2151c2e6851d0b325cc48d756bd8e0e1744a075633a80606fa9cec41903854c861eb83d3161a2e6c926c6f32b2d45de2e39176a4571c7c99541ff83ca07fa85ac0970dce42d25d4c79f0eea5542111c66912a107fe42f8857044647fc0ff442997520f3c3bc963307fa1e7c19a8a0f14261d6cb5e95932caa148428f88ed173e48ac2148c9d0df6228cb80896712c6323c135826911de4e744274429879e1de4b198ba90f3e0ff419a922b2d7a23b49d78b5b0e2610a415d85810f7a198c37689aa88532ea41e787792c661e7c19a93af16b61c4c1fe9655173e5af44738c5b24561bb413783170852323c8dc934d1f8e198c0fc8c970e7a0af430e850d2bf148ae1d883f297535bf45d450e1ae862cc25d4d3210ef20f3c1fe879f066a2ea41f590e1057616043ad851b245616c4ba586fb0e0e319a915c791249943863c8877907fa1e7c19a85c70eb6146c28e90e10e0e259c131910716092ea699083cf07fa1e7cba682bb0b0259545d48b9b172225942e884ef0b6e48aaba6c3fd0f3e0cd42e396bd2762441cb9c5321a6425bf61e7877907fa1e7c19a875b2957146c9d35321adfa1e443bc83cf07fa1e7c19a94ab05761604b5e88ed0f7a198c1f583cf2641438658189e713d2317c13189670b4e1c0436584a50946438463253218f221bac3f985b126425d2e1fe89672256098c4b28b031602208c847c5d1211d4c8637b87070e762c0c6268303264152ae37594aaadfb1de41e783fd0f3e0cd4ba482bb0b024ebcb5e965511da1ef459886630e265bf451a95af062e127cabd85b71722139438385d10a2a44aab9cc7790f3e0cd43f09738ae93171c9255739910224d428e9703abc62e4ab7ec3b107d95a3622c8574ac7b174427785f69753228c895870717514f2613193c8ac671e7caa8524b8b5216ac3b0924aabdf1c1c2eb8808abc71de419a9738a643098c990972496db1c245b65551866a0ff4ac987e72e925d2aa59c26f05f54f2637d896691371b04363873a830f061c44d53c5a8060bea990c82505290aae30695870c1d0a6e14d82ab0da14c4e0b58dcc96db1c1c5b652378c2e4f1469e51c38c2a10d4b1e487790ee0c32870d56d2641402e38495509c9f02942ee8e4e9ecb0aec5e248df8ef25a3242cc25f060a0a522abc5c3246d0aee15d855711be10445a88413154a21643dc81db1eca0f9cb9a8b95074e31841c980a51ece392479d815f296637a246fcc870fbe216415d879f0aae0fdc3dc8f65079e0f9c5ca83a707260cbc6b1900b289631bc4b0908b2dfa44aa42cc8df190e2164b6f8c6e90b30aec2ab88df190e5cd46308413154a321442c95e2a07f17242d34f65857627d64fc89f52c053516139832091bf321415d879f0aae0fdc3bc8c512dce254c4a688db21065c9c8958b510e0e103c6308aa52626422c63748318dd20ef63c995ee857720c41e782bb18320cd43f0855707ee0ef420a8b512562099c63f83b50c2e22648e191a718de5c5ca208c80902f205c9fd48319062435463e82bb0aae0ef420a8b512562314447f8c7e877b20c415d8c19066a155c1fb8aa52dae056c6a2889711be0ef437997029a8b0cd43f0879f0ef21ee42cc8c6f0a3a15ec6a289349bdb1d9c4064831990a30642ab83f70b860f6cb2f96fb18dd0aee60c8557190e106415d8831079e155c1fb8ded18fa186c3c786ef24fe40fc2d88c511146320438993c9160e09bc18b963121c21cfc7b2873aa7935c9413180970dce226445b886b052a0a5c18181f90e7e190c2728433096537b619a855707ee1de4b808c810dd61c4c62886df086a17046f68b07146a565c1378317172a58c439f8393020a3184272963306ad37b62e0972504c656ec44c48318576321c19a855707ee1de486a8c7d2e02320462885c121aa31f421a86eb0e265b1c9e48831160e5b6c04b8dec8577321c19a879f0aae0fdc3bc8c851ac22c1c13782bb18fa186c378963118c21c1c1ed974bab264a8a15dc33507ee358458386dd05760f3c43a92a32e93253435a90bb22350aee1fb85c304de3a949638c8112aa47b415d574786825cf2b94c7792e515d161339710ae87127cba0c71f26515cfe42981fcae7b1874990573ba17624ea852d0a50fe55ce61c99737820a0f4c1ab51c384ce0cd43cf87790a3a24d444b891b076a05bc0b391c291ff56c447f8fc6ae6b127cafe90e6ae671bb439d5711876a467c3f5539d8cc6205c9ce87bd0e4a1c9c1cb83952b15505eb8886a90d62505c3f2480f8ef210d4407573192c235e449a4de38dae1f743bc87e52e5625544a991ed11da378aacdc6fb2b35585638a87b32c295cbe3c9968aac3b1de4b0e572d8dae1f92b95c61525f24b1ab94c393065e0f8498f4cdf8df61c1c66f5727880e5b0ab45c57b0ef25a2ab72c3412643148c990565587260ff419a87990fc25af49d89654a11b4b6cb09884f041e4234012807504b25b92b92c3d72b395c06b8088a2ae47098c4b353bd84a655d49de4bb1843e225c8ea838a964f2ec4593572192c22022b8fc6690f3e448c476965107021efab8ec14d2b214c4e2ed9312a553) (q (ReplayFast.packedGroup 6 0x4934375925716121cec629826307ae0c0c14a420da38650f419a87790fc21e7c41788cb0d6e24d444b887d284614f4219893312821ef43319451288e083464754478f22495c9588c88920f32746458791120d08361068c96a3871adc3f083350ef21e7c49a8897105e21f4a11893312821ef4333877923864ac462a543d866a1de43f0879f105e232c35b8935112e21f4a11853d086624cc4a087bd0cc618a463c97030f22495c63891c3189d508e314857b18f25c0c9268b0507ae4a4688d8ba3154623669ed8b4e8ff3323c374972e841b1e4c35b87b30e2a1de43cf83350fc224cc41796a111b2232c331853d2d46197421984410c821564104820d022e46c4a748aae8d6f18a40ff86b70a3a31ea3bbc5c72d611ade3bb86290ef207fc3cf83350fc231ec62e857b10fe1fe45d086e90f265a2c30b86a90d6e3264341884f21522c4c21980970a7a4a442584d678f1e241e377968a91bf0f6c48347778c521de40ff879f0f720cd43f08c7b193e14742bd87771922237c2cc8d79126a24cc41789531282232caf2853d072610cc5d092db0f262c4cb4596ed0dde329246fc1ff0fc20cd43cf8779193e18a463d857b0a3a1ddc64883b110fe2e843c99423194a0f6c19c8953119e23b449a88df1ace1bc41f954238fc21de464f8c7b0af614743bb8c910b8e49faa0cc5b518b54e6e2e185c118b54aee1fc8a6e8c535b7c3144d618dde5a52459c06f007a00ec03683ad06e521b645985f68c5307fc43692bb10da35843bc81ff0f3e0cd43f083b1194a0f6c19c895512a625348f6888111da42ecaf18ba317422d74389862907e62c4c84486c12db6317404b8df28c531c4c3bc86ed062e586439d8c910cc61b74b9587bd0a5e18a2990c43524014bc6341863e928f255445b920090db07fc3cf916f0576160443f8c5d25e2160443f8d610dd607fc3cf8ba1249a21b4589866323b2251c45b932090db213cb708b1303f2098c1eb829710da22e4990d18b211631b2978cc5d143228746488ba10f224bc4ba38c98a5e3199c7e3941923b14aee2e185c1199d4276291849f213a517430092baa5c702742529088a51b02d4860525389265a72900c4e92ac145de03985129bc7072c7bd4d6183fe327c50e8a190ef21e7c19a9177194a170c19c8de312a6324444095e317421e4cba38c992e3e35845899613094642228bbc1ff193e287450c879f18ba1b648b782bb0b0213d443f880f174232443c8861b2dca32646f7c6f90cd237ba8b7c5c7220d450e8cf8ba2a2370cd41fd92e290ff1de43cf83932bc621fc3e050e18dfa13bc39250b38df21c92846c9350c2a3242805c4330cc649426f7d44723b12ea61c98b3097470cd490047f99922470c62e47778c2a4e64a2b442984ce0ed21c6c6d922dd0d563db968c83ff0d5421481ff235e0ff43cf912b0dee5c9c3dc838d093e16ac2e382bb0b0217343bb86eb0ff218743688ba3211616645828b4f189e0f5c04b827b013a37ba5d1c26f04e25b245a747f986aa07fc8d783fd071a127c2d585c7057617348a9908b18e51dde1aa83fd03fe0e3424f85ab0b8e0aec2c088a308521ee49909742871b0d54214917707fa1e7c0ff912b0e0e454c632861d06aa46bc62689e713d2228c63382bb0b0217342d98c5f0f6e596c631877717221e44b7243558ef20ff43cf8335071a0d549cd85b10b550d5624f8354871b07fc1fe879f22561c1cb939153114610a43fe83b1193a325c5ad8c6b0c3a127cad78b11071a141462d9643271e0f5c04b841b280637aa1c6c3fd0f3e07fc895870718d6422cb7e435587fa1e7c0ff912b0e0e2ea463541ff8ef20e340ff879106aa171c1c684290fed0d560ff835512be42544b084290f3e0aec3fc97251602450c58447f9871a10a486a41ff86aa257c84a972503fe2bca1aac38d08521bcc1aa87730fe90d561c686f32b2e0d521cac7b9041e213c96d94d5211a56ac33193b90d9209bc3df928d0722508a1aac38d0de610a41aa8f650b8e1fe21aac3350f3e0ff44b091d506aa23b43f091d90b02198c3e08397072a0e4c4cb85b717462e5c30a97010cce19dc49a973917362e64290851d2c1e4cf410c8b91071e5af40e781cb24a52e8e2db879f12c223b48ec86630b020e343798a3512ca208c4af909512c622dc1fe83350f1e42a4b358433171e402c9d7959322364bc4598825d0d7658c45d1500b82e6059c859900b21c22e420ffc96111da47541fe879f066a0e4c0ff438d97520e344af909512c223b421483fd0f3e0cd43f0972516221de4a1e8c8f0c2a24d428e8c792b4a316c2e096e2a87b1de43cf820f109e4b6c331848721721efc3de8c79072215dca11943cab4b23b48ea879f07161efc10c8663109e323c8ff95b5192e583c64e438d92be4254b92896111da47541fe879f066a2e7c1c9877b03ff56941c6838b047607fab7ed6fd18f126ae376871313551cf6272873caea31724b23574f89ea1b6439456618df61c9296fc70725bd42ce2e890b2a28716cc36f9142a8b713a4a2d539ba82e146c2d7493f928224fc40e90832735450e4769142911f1c444474355808a010c1c741ff92c223b43e0895f212a22041e99425275e0d543ad835703fe152c4208938acab1b8cb304ba987b62ea2993c7e10e12099c4804777886a1b7c3bb879f072659543e089471282) (ReplayFast.packedGroup 6 0x1dcc3f4894d21065be455355ef8f265696ad28c1aabd75784af14c31986208345f255e38f26318aaf0c761274d56fe3c98b52ab6b20849d255b18412300aad5c5d10baa17342f187930f221d8c55395ab041a571c60d55ab97ca5b3c5f855a5841a2f1aacbc79b0dae19a4a3455638dae594447d87e4aabb1e4c3c88c8eaa4f104c40854f988122ef2690c6690cca3482a78c07b00f253a634f87d8a87b1e2ca1e5451a10646e2a23c68d0e810a1e14384b0a52713a42499292a87b1c3c3d691aca84713d428a48f38b6a1dfc2c0879911e54fe637d85db0f462002902c47f08bd46b6374868d2a3a481431d8739235a1f4a9e2c0e506554e662ee9162a44f122ca9351f3893e4a328e0c4e90b9647ca863c5cd1bcf1e8c8be4a1b89de1b5c2fb894f0fc9221605a91692182140422f48838f32200243fc105086a3afa13bc2772c61216e197878712650b8612581f105c208a2265c8c109951e1611a91c0801b20f442d800c89cf2c4c57f83fd15ed11be06d9563244e02f21cbc12d024e1ec4a0243958f121fca187cff71d4614e47f64293804a008cadf42098412287450c820d2c063092104c3cf041a30941048ca507ce2e843bc887f065e4c7c44288d3110622dc08283e9162631742e0961d18f6422c636918b22de321a130c3dd0f0908261048c9f0eea31742e2923912a623b4440895523da0834612879f2e5258bc5d08c91067a098458983e50de20e52130cc5d0eea171491c895523da58bc648879312a623b4467886b116e1b5c1f1913518da098485c908b18f5098689a8c6d012e198c3348c99267a31ecaf2961d072204041bc81f905220a5c39186bb095d08263ba820d184a4e649e28c5d0dc617141048c992c0a2c4c1f187eb12aa254c8f688b710d623b4130826523323242132c0970dd21e4c341826484c3025c331826119221ba43c98265a15218f421981f9218d098633180970bc61c8450d8a170cee19e440f8627096212cc35d8493052a31b406a933d149231ec1cb95e484134e641068c2527f231742e286e3278a178c1068c2527321dd450e8a191436285c3cf83e30fd625548f688b710d6469c1878c6d0a0a1c441498b5d04123f1c648420984f2025c390861b0dd21e4c8b58491096212bc219846f27e242a40fc82090cc60a4414b888f01aa1ad4132826101da13f432488c50846004a187c77518ba1b8c2e283e30fd625548f682810c2e1f741068c250926432c5ae8fc71922186c374916b061e022c04e430f98ba17141f1809727321dd437187eb12aa22dc24984af09da139c25884330fba185c865894d2c6a097438191a710d60834612833d0e42286c50b879f086a32443c993f1215207e433182910c92192c1e584b9046e0d946f38397061d0a4e12f95b11a7a32443318292a7f3581458953c5841a30949cc8c5d190e1f8c91d8955116e5814589918b2ea231b29dec09d26b2562404584dea733170c5d083e1065e21fc3ba8c5d0dc61fac4a98881263d4e5e18b82bca69b1c4c137831726990afe389826f062e4f1415f534dacba0bea948c31d2779495e30d970886731dfc19c524f8a0a4e3a1cec247073917860d385e0a387031ca78400f88d2003a090c067024146e63d195eea3671e0c9a651518f4245428d2c77f2dcd46663c191b8a2ef0fa48cc50f780924fe20f7c1ef29f14296875807f009213726bec7812ab9240e03a86a48f0b1b843c281fb120535e636f93209acf2e8c8e8971697630cd45d88ba29ac7171c6b187f3214a1d74363880c9ac71afc36091b3101935265cc8c97249a2c2a5d3c3f722c12e962df965e96e30fe453249078eba45e243fc39317411fe624485108eef2044409875d0d7e1fd2314c7b32d45130610f84c08a5b09541b9420d8f3e0cd43f08629041a1ddc296887f07261fe446fc5c10b862e9a3fcc20d0b6249fc3fc487f8af614743bc87b910fd1fe6296851d0eee1de43cf87b9066a1f841d388df120e2e5c30a96a10cce1fe2296c629041a1ddc29685c1174921feaf289411266358c6bc81592bc20eaa296c3930eee083431487790f3e1ee419a87e1074e5c0c6b1887f10fa14b44174907872657946b1939891bf1ddc31481ff18f62e842bd887e8eef083431481ff066a1f843bb85c1256216c49cd8c4f18aa1e44a2896d518ad1dde2e08c5c8d6f203487b8810857701ec8bb420d8576083428e86b70c521de419c83db129a42ec94846b9a78257aa15dc7770d720aec2c08629041a147443f8b928eef1ae415d85810f7218a42cc820d0a3a1adc63c924d160a313c04b8e092b124184b9a84e918bd1ae6106851d0c521ae463c8b93072604143bb46b98c52083428e851b18f21e44927420d8f3e0cd410686290f721ae415d85990b0235e448346b9841a1de43cf8335120e1ae430b86a90fca254c4a688cf217635f45b8857b1af2180c46f8d4896e31de410687e5129a42ec35b862907b64e5c8d28ba307ee46c456793db16e1241e3bc87e110d324d4b8647f9a5622e62106c20d0d6e18a43dc87f9057616642c08d788ff3185c6be92b10b8e325a106c6b70ef21e7c19a87e1126a24cc4178897128221f4a1187c1072650f48e1820d173e359c5cb420da38650f419a87790fc21e7c41788cb0d6e24d444b887d284614f4219893312821ef43318869041a241c38787f90f22))))) (q (q (q (ReplayFast.packedGroup 6 0x100416d4a25987216fc52883c518721b742df843523da46cc30a87dd050e2892529c3e5264e3082528c78d23da0f148cc8663236610d445b8c390dba0a0c3b98fbf0dda2c3c5278a4c850f22dc249828725bd293e35d8286949b0f8cadd46b5900e201435a939489af1b3c26b83008e7b124436086dd086a232425586630e7928b621a9252944b1e346344a23920e0a0a212c4350dbe16cc212455b8b66156a473c4330ab714742ad482792c64ce23ffc6ed2aea1cfa2adc5790a7910962749252870f57242ad436f87b6056c951875125290a0e1b7838714561e343c884250bc617341418d0b2d9e33c2141c283084a1e343c885e30b6a0dbc5948cb10a1e13d42e4906289ef1994571442586de1e343c88761084a28bc670442586de1e342128c6889db13dc25980cd0e5110965158425162e1bec2a383c505061b743c687730ec2426c84e85b1258e25544a9894d23da22dc467908309da44ac8aa874f198a293c5268435233214f42a186750ce604fc47284f7012a12ca276c3c505061d8484d85b1258e25548f68425213a127c58b838714561e341fb87ff104e1c7c4738a230cca46642764a23983a0ff460248e78f261e443af827925864a72413c3c5258e253484186fb0f1a1dcc4138b7f22b63012413d2c712aa469c8f68665227e44cc8cc82cb16c910961b7878d0ec210949d38cf0884b0dbc3c68761104e109440bd3a719a910963c683c50c2a28ac3ef82830dba0dbc37d85bf086a46944aa894d23da466433a8673236600d428e8953119e4b542be83870a9a1e8c3b9972b03d2150c0788853116e124424f8901095612c42128a2d0106205a429c7610b5d209e1b7878d0ec24e9c658436f85060e1c51583c50f1a175c1b78d0b177632e21b7c36f211113b63c6877314462894276436f94560a0c3c6877306de33245118a250b8613b65ed8ea507ee0ff4a3e8c2a86df1e4caf984910d8228ac38383c505061b743ef86150f1a0d242df8435234a2eec4aa8a5114a647b445b9655233246ccab084b1048211dc0f384ed012e2cac0fe922d10a60dbc41381031d7d0a0e51587df078a18543c9878d0f221d8469686d50df6332c21a95e119ea13ac2e0964524a622d445c825d11ce24b48d9838d03f20c0c1418b2d0b5e1b0425295f3057a026c071904a870f1e441c3878d1941302634d9072870f0f144888a2b070e1bec4a6908310021e943c68bcc97771b542df843517764692340c65b00ae413a1c3c78d0d020e1c67846818f1a1e446968a2b078a0d2434043879a2e46ec4aa91ed078a1e344a690831992466433191cd14564654692895311b61e4469687df0ee61d7484e87171a16196c3d1851d08822014b95855b070e30228e6c78d0f22170c69651bb8f1a1e4469683c51223170c96346818e0e1b743ef86151992170c21a8493234a25544a691ed116e595484191b323325584258919503ce090423b8681012e5cfc4884d17878a1e343c88d2d0dba28ac68b940d129a420c8e68cf10e0e46ec40051cd8f1a345c84585991a1615e483551bb8f4a30228a3c7a5179942ae3c68be898a71bec4034c4797462a124a7c4ef281a253c8554c398f1a1e446504c318b8a451a614c0e90a252eee89b964496531e443b08a2e945728ac3ae87612bbe203258bc78d193528be2e4909a94571e3465148c98b7e46648f187ea878b1e343c983c5191919f63d29550878b55743c98763237656943cc83c51eca16d42c0867d0dae50344a9894d12ae23b48418823218e45f4b1e85d5162e2324ae38c39211630c233ed55d0cfa46943c98c528cfb19f4464cb292b7d19f63b995a50f3255741e28f650b02254c47687c123b2091c2da88cf2d16255c411894d210646ec3c98c8b0e1a19143ae95ab11e620042fb96ef02821c1c06984770cfa23240308a2b211628ba594d55d2b4a0f147b287090f322eec895895f103a503436b86d30d5e4e942da8773263225944118961119e258c8898581127e1f048ec91bb06721dccaae85b52d16091c33187930eba2ca490891f509ca08642ff82d905be05040688041239a11cc0b9854496532ca4b028c46977756941fb8401080e1e4c5dd89ff13fa51f258bcac116c62b321e2cb17129a420cad287990f260f14384969d22550f161e295be96c71dcc3b092a6962f2d8caae91a50f26568458b4b63ac0a1e4caae95a5078a4694614911516c50f16aae87932cd61e4c8dd95a52bde254c1e287190eba4274af18c710bb65bbaaf1c7632b8e2a9a1e2c7932aba5694af7894d210609e43cc87632bc61c1c89583f72c32583c1e255b18dae503261ccc39041a2fc2ad2d5a5256246eaad2c7932b61472639986d0a37756948e4955d0f261e443b985c3222a306cb5091bb0fc95a864a6908322b62f1a88ac70904ce10041ed9115067147268e4879319215a762038bc6a37758148dd568d808e01148a8568b806600dc2a251c9ab4a55743c987730ec232243cd87052cb61b1c387871b1916318c334927d18e25a2cb4985772b2e16c48e4568b88821924484881d2cd74694629565b8eba2032af5d26f234956963c98b532b4a57ac3c995b10eba1c7440a55a58f2657acad28411192157aeaf583f72aba1e4c3b985c3191245543718c52abd757acb0cc5c32ab957aeadf955d0f261d8caf595ef24be583e1e795c70f32) (ReplayFast.packedGroup 6 0x1b7432d8761050e17542ee8349000a07f624885ae800b00d425884ab019e13f446288551492001404b81fc8e7b16143e0813d0a8909b62c281030a89079e32d83c504da1d8414182870bba176c3c687910e7a079c6358c7906aa325a39ec2870f221a062048bce84db196c3b082870bba176c3c68791196632ec1aa8cc7165a10245ee41e78d02454a041c8b723da1b7430a8435092659548cc91b30962079c5278679010607f442a826c8d670fdc9514287abc20a1a273d1992172313a143c6b30f220f14141865b27360a1c27389110e7a31ac63292c723c63f1a488c283078a1e4462d8c55258e2cb46588bbe8e7b1e443b1873d192e2cb41fb9459238d1cf614183c5086a1b7c38387df0c2a4b1c4aa91ed116e59547e391b3149e2c2cb028c1d03fe2f22273c73d258e25548f689110bae31cc7e38c4e850f196c14183c50f22139c39e82871223317c61a8c4c850f0a0c3c8865b09ce1cf41e2939b258e253484187990e0e175c89589ed13e2313c1fb947d050d1cf663585d718f1139e3c8939b05061e641e2876309ce316c62692c70e0e2534841912b07ee516460981ff177d139e3c8939b05061e641e286df09ce1cf44888a2f03fe294c8d28bce94a72534841912b0e0e2f02488c7730ec62444ae3960116b60f3c9514a2f9846305475492c68e7b1b7c3cc8615058a1c24895896312be20748d28c6b145e124cb0293271845139e3b183f728b20a1e1fb83c5086a1b7c3c8939b0ffa1f7c1418615238e4b1c5b2895523da22dc8d981f9127e1cf42738287182a07fc5e0473d8f224e6c14183c50ee61d7c52981ff17962cd41ed870d2b5e0c5c39e4a539686307c8db826f062e1bb4b2e493f88022cfa1aad33d28ba4274b8e83548d671acc1fb82830f2229e40ff84071516299496182792ce51ace6628a830cb60a0c3cc83c50ee62d8c52986b31eca16d449f46b38dba151c3cc85e3213a177c55988eb086a46942df8b65118e25544a691ed116e420c8cc912b0cee1acc25884ab019e13f2529c3c516c60a0c3cc870714a644aa5b1c791155d24fe49f8b6315412a0e5418cc585060f143c88aaf154630e62bd8bdb153d2a0e14183c50f221d8c61c83f7155e2a0c0ff840714ca2aa45458cb124be0f3c43a4a83950633148d28a7a998b25548f68fc714f532c64aa8953234e23b4b7b838123fd30e65548b2d85060f1433387990ee61d843ae8b2c986b15ec5ed4c2b83fe2cd25edc435234a4a7c96a4bbd8cce513a5bfc79118f12d96b178b45a3c6469259fc40717692cee841915a965b4dfc8a9844112c215ac47692a496571c4426d4b298b3241aa4dbc1ff179d196e3c88b2b0cb62f3a340cd4d1f8d196e14183c516561a043cc87630cb62444400895f103a26dc59649118e0e1c24594465b85060f1436e8b2b0f321dcc3ae8911177e2f245da85bf234a4c944aa8953129a10048f69083166a466440087190cc61c1cb77865b178211645e14b2d90ea4b1c1e785b121ca41e2595cb2b050607fc3c88c2316561a041418799078a18543c887630ec2571cb0293a716da2cb44048963145f1f7c62d8b5b162228bc6354b2d880e2d6a595c28303fe1a043cc83c50ee61d8c3b086dd16562cb4ae38b3b264a101c5a54b3b8b6216a2596c1ff18252cae36e87730b7e10d48d2932512aa253420388b7210620043598707095613945948c152c862d0a594c7630ec2571c9d38b4c945f097c96f48078b023d92370c6e121951a064038283078a1e443408b29193a19c451746818d022ca64038791155e4cec5e746818d02258c8f6880705060f143c88c5b1f8e325a340c8070f22316c3ae870d12c647b41e28793086a46643318680945f258c8f6919918b5201e14183c50ee6201c488c6dd0f32199c8ca896312c2257c8f688ed103a5a3c9634807878a0a0c3cc89110ee61b74403932492230f145178953122128be1e28a2f14a7257c40e8910945f0a0c3cc875d10021bdc3838a2f2dde294c99d8aa3162f422c5504a539786422c5e04a2f955210245e44a2b88122cea40bc7070e122d12403c79127350b6e24f924e85070b6c2f187910ec2201c5178a2b050630e416d83c50b7a4b1c4a690830f460f6c3b99551227242aa403c80718720f1451582db050616f4963894d2106178c3c687910ec228bc66a85d1235e294a403c2db0f22178cb7d428385b628ac14185cd0ba2178c3c687910ec25bec40b42838f1a2c5c5948aad18720b6c51583c50b7a4b1c4a690830f1a0a0c8ca8c9485071d8cae3875d05061c34b2c8c3905b628ac1e285bd258e2534841878d16562cfc384880710020fdc3d18a0b2e2a31da595d15b16b12ca63c682db0ec230e451585bd078a4b1c4a690830bc61e445de87a510021c1c5178c34962f30e416d85bd0396062c2f1879103b617247c54a538f1a2fda528d437264129362bc936287730ffc1dc4a238b7e5684526895485b71e3451182db194528961ec955085b71e3464183c518720b6c4aa891085b71e3462c8c3905060f143c68a2505b647b48d981f9086a16fc45b86dd0fba18546348b0f0e0e124c37696550962294412e8093272e2d6216dd1ed078a46643318c390b7e444c36e87dd05061e343af87110a0a2c3c376957b06060c5c5ac8a5109220b6a528c7090c2a294c91642db8e1243e426f8c210142)) (q (ReplayFast.packedGroup 6 0xe92a26d44d193d56960aa83a500ea4f8aaccc155221518be36e877d0c5e4b1aacbc5b70b863472abfc55111c935461b393088c4f360c6b686271aa155ee2738ca2aac330941ed8ca491931e0c46450df8376437aaaecc2507f22f42464c6dd119106d616681b4aaa301bc0358320aa7b22a4225545981ca5162a8ac14903ad521637c86fd19dd51660dc81dea89f01dc03a869ea89b2d741828b129abb1c8c6ae542d8c361884153942184a2084aa0ec60303b5505ea8384890a2d126e389849aa68f16349a353ad8d861b2439d417982f23cc40b68dcc82f3058c0bc8dbc90e321c474b81791b4521c60ba88709dd3039477451bf891246fa9cbcf65190521c60bf8dcc90cf219c43853959f16418c2f7906ea6ff5a041e353678d7e55fa9b1c6f10d0a560a99cc6e30eea19a4a309238a5fb1a5c34c807ea5af397c2619054a54f1dd4acb52a5a0ca416c25d8e68a53b1ed42919210a52b48642d1528d892650b2942ce051e9a059476348838e0e220a92fc7150f665962927c47f0912136a916d1691a2e4a328fcc5ad2b7146be3439664a2df0f84662449b8dda0c5c8db873f0142126a8a2c03d2a2928ee23f80550ac600a422d4a319462307c8a28a3b193e32748b78c750b9a32028b7c5c72c8e319c2eb8c749477327c845852322de441c63385d1147228ec68c90e51eca1ec464d516fa2de32728a2ca31193e46bc8fc9144a423012c0278574a3f342242ee849f18cd45168a28aaaa39b0cbc1c9944aa35f451451891aea3770cbca0b51af993e31d42ed8aaaa29b1da4aeb51459462327c60f914528fe281ca3e5145983e103c5e58b5722b6257c40e913aa27f422c633513ba34a315a7b9d741083128c65188f730826307a88cc78b2231447eaf886f10d0a4f04ac151198d0a0f127b9d7351ee54396b0191830fde33c27b9cf73155542ae89d80050ee214a4a10802c9ee7319c2ec96df18e928c68558a31183d28ce2f58f7294635acc8728aab0bb228c4519947ca1cb544c63350cb91f62ef2855cc1f102b5aac3b4876f102942762a685511e39421e04d809f0dda521a819c04f2a79061e1eb8097030e40ca83cc4e91d8935e62d98d78a0eb178c25a85cb09d2143c82f42dfa31e570c16f503387ae4b5a16cc70505b13aa6384895a87531c0413186e7075137ae1fe965e9a9b51544a64d2d82e237aa497c6d90dfe0c1449782949a4f454c89e89429a4b41d428846838d065b8268bc47d08bd342e3d185db10112ef63d38bbc99e7001436584a52cf933c6b4185ae99c3001429187b52d092ec628e87a30eb51d563d088088e9b1ea45d847478c2a1b748a288748d5b25343f644b38eaa1d1c3a68757210d0ee613383b8895b12cc35684ac96772cec4a64ccba34a478c8d9495b92b6332c3a593ac999744ac3a2895a99930ff4a394cc58dae1f9a661c7a528990b661fc8ba3043e47e416c4cbb800a4f04114824d06e932de12a821299630d0c13e83cc995f521c04c4cad800a0dec1bb825325cd31268a68322977b1c0c88f4b7f8f0e04141ac4b3fa6ce0432548c5c50dc64a12541d083225928be002803d00760de2483c00500de00f401d806d2b9d203e5458791841a29e23b9ca91041a29fa35cc5ef20650f163d987150c521ae432e4283a33e10a20f3c6ff0dae1f944aa9113060a248497e9132800b241c002875d21ce1dcc1418b7f0af61e7400283c50f221d740f3880f17b645e4679477385062dfc2bd879d000a0f143c887730eba45e4517880f17b62ef2517c0050eba45e41418b7f0af61e443b98cad196632bc2e19596920f0a0c5bf857b0a3a1e7400283c50ee61d744838a2f17b62a0c2ec8b3f11b623b42aa87bd28ae1104331862922f2330a59fc3c5120e1dcc36e89530b861f92541c3c505062dfc2bd89070ee62f6c5178b3f1505241e00289070ee60f141418b7f0af628bc3c88c9d283a1e440f38cc6967f00143b196ab167d2ef66938a2f19e52cfe002876118921b1c2d385b10e2a2ef41418b7f0f3a15ec1e287910ee632c44078c35167d32c62bd8b2d16c6565c62a4c49acb60012605cc1d041a2f22604c20d1829109630a842497bb19c43338c9296ff00145bf875d2dba20325bfc75d000a45e45bf8283078a31d45b28c4e96c72d8c5e54b45968a305a5dec90700092d8e1068c1e968b08345e14b3f981608346244b2d984608345e74785808a1e12541c1e7156d2056aef881494a7467c43a4a51a5623022517c79d08921c0c5de49f18f3a4462488c7050c911b8630a86e08bf316dc0e585f890ab1b7c8cc85b314a11e3637695988e7b1afc26d43bb82b60eea33cc29f290919de5a291988aaf0ffc2ab465b8e721cec074851089fb036c17496b4800b001414184e784122f42143c20d177d079e0f38283177e083460941e78f22316c2e1800518ba0a0c1e291b10826079c6278a9f177e045c28e879d0af64b1c4aa895323da236c47684e70ab2198c220862883cf1c548b84005850e00140f38409177d079e00281e7078a1b7432d8761050e176c3b984fd0cee426c2d89155122232da33bc4fd000a196c14385dd0bb6329c5968cac89fb13f4002865b050e177462644fd800a196c3b082870bb61e341aa8c4e800b1dcc141879903ce0f1421a85bf234a254c46788ed0e7a25548f691b3233219e433b88b716ca) (q (ReplayFast.packedGroup 6 0x5cb235ac6fb08124b2232cc10513390d5e21a85bf06ad082685d90830baa100c35a4083932a020c32c896b2d0a47f410489b3140e273c5088cc9131320844c4499592d619641f59682931346944f1496b810619640028209130226cc4c4896b14221b944ca89cf1d3e0cf41e785c313421024ad685db22aa27b4b9e8a029343571c4b949958f4a28924b5c9810cb2020cb4789cf07ae020c32c89b32d1e273c19a820907fa26244c0972317621bec38389ed12d6281c8d189e693131e0c3bf89fd0f1e28424b5c2090e021e3c5208a21007200fc21a80971bf924d637d872691bf1bac1ca465981060824036806b007a00fc037807113321e1c32c88df13fa1e3c8f7878b0c82190c3428a11140e0cac35f86c313c6280c2df8d6107ee350a46fc9ad130119664cc808311be27f432c89e291bf00f401f92d88cb300ec01f887e8c47041475f452f87fa0f64ae14357a606478c84843558dce461a185c7af0d0e1f42041c30b1312272c1048a0b01060d544d782632dda25544dc91ed0c2a1f7c61a86771f8e4b7c4df866313864cf44dd435581060c2c4e589892d6226540fd8ccb1371020e041898907c6272a041c2090fbe2624505879913960c2c30a835703fe1dd4162887512aa254c8f6852f0c4624d428d851d0cb25ac44eb85c306aa2754383808313a50d564e983551f8e307232cc989141608243cc830b0c2a1f7c4e583571331188e505839106162624104887512a6233c4aa91ed0fbe1e644e5861506ae1dd43f18759065a28bc46f943f133914be505830b1312082443a895311da1f7c3cc89cb0c2a0d5c31187750fc647fc3e095e50a5e24d41968531145e1e544d3973d134114c6036806f075914be036803b007e01bc298852f075a3a9a1abd09907be0e4c19796ae8617272c104898914161dd43cc87df00da00fc0378fa112a623b418583ab0cb227044d1839307be0d5c3e04659861600f401f86590c7e1ba44cc8fa112a623b4104898914161dd43cc896b13921f024b5c98913960f7c037806d06160eac7d08955116e254c4d4820914161dd43cc87df007e15ec1ab89c3137e27144dc933d0b7e44d44dd435791020e4c197944b06ae14e46af46599f42254c476898914161dd410487990cc61efc4e4899906173e844a988ed12aa23bc4c489cb0dca082450587750f3200f401f806f00e20d2400296b114aa4fc432086e90cc61a8c3df87bd072215dc517876f0616276c4e9857b0df61c944eb84eb28ba2752185c145005e07fc4b589c50b061bec393830b0cb129564e0820d13b126a64c489cb0dca082450587750f321f7c01d803d0c2e29544b1896112be469c476881d21321f943f383cf13fa26a44a187bf0f7a0e441b9899506fe3ce252aca551f43262450587751396295e37283e30fcd295610489891416272c3cc87df12a629544d489fc94ab254c4768955234e08244c48a0b22a61dd43cc87bf12860e044d949a98c2e00f401f86630cd218fc32086e9000a27144d483df2399277e374863e939726048fe8a0704de08244c48a0b0eea00e401e803f0df61b5c4e582bd29920c0c1e78cc512aa23bc39386630ce218fc4fe49cb9312282c37889fd16ca278a4c4c98913c526b60fd803b007a041474d4989935a1e3c4fe8a0b086a01bc03683ad00d6272c4d9820d13120a0419589df07262664b5889ce93bf00e401e803f1f4237941458fda9313082421a8039007a08344c486fb2bee2604181826f0de60af24c4c9db14ae26224e5d1fd1302272cb5889de939710d4037806d075a266401e803f03f63e844e4c393136526b652a89c92d62272c037806d075626b401d81051d5549560219254ad6b474c410923aad630cf448356aba11e427c44151d38ba2220a794c66914813a4630a91d29b933a446e481651e515a8e36b87ec9c67069c0cf8eec9c3338cc0d18e18841308249248a18a8cb173ca3256a18f5a52f24a7c6d7129d4ba62e792e8a5b31e2c96c569d886a025c6ee568f87ce3a7a6cbcd971d12057c73b42098412282a4a7c5cb129d445e2249116841308244efc9cf041a26ca4e4c9c9041a277ab45c79b0cd24762104d1810411295e1f49682930f1b743728986939727244d6839314a908264e5820914ad5a161f28e9eab7f1b94adf523f8f0648faaf5d5eb217124ae2df892a9ac31b5c8aa478f8f1e3582b41c26f0de65322b40c04d00921b3c3638300acfb093c24086550d3d538e1a295c688bb037423e84d329c61172a51c0310082528ab1ecb5d2a17100c5a15475a1ce4ac42305049a6de0014a8547a98f5248da822c6df28e9410e821904909764112821c4c3097a410aa4fc60303c1522615683f483b3053c0ec50fd8846112a42ec85d02313606236882c9af7096c8c24d6f84b643f26b6cd6d293e52243b286c50d961dac30d80570ad6136c6b78d711af6360425c963ca93f527c6b6566b8d8a1b2c26f565f81ce075ab2ec3d90fd5150e28e85429b071c8434f4d5d9b0635746b8565b80ce0782b1ec54d18bd58be3038fc4aadf181cab756198096013c2b8560f82a612242d04d17829e55da30fc61d0c3e345ab00c8070b1150e636f9438abdf036487755e385664d62af0c3fd1685575e39391311989573e0dd81d6ab931db4ae353e781b24f9aae1c3352b7f098cb8855b9849e08b2ad5c07b00fa) (ReplayFast.packedGroup 6 0x6c1308513133200ec01e803f0fba1e041d787e70fca131c2548fab06a63aea263c03b007200f46ce83531ba50ebe27586d90e16124c03580710036098428989a3002a020c05d801900de25544a688c111de1ca43928663075e131c69a844124b218a4163822b1c750ebe27586d90106006403782c9059a49641148d5685bb1e04b964261805e286413091011415098632d8083131a125413083af06060c1436b89990ef600e401e898105720b741e786f10fce27f44a9867111da5d344d94261892a26641308083142226344e789b30dae14ce1fc9336892b006c50343af8036281c880865b1332020c505898d0dae1e04041801900de1bfc11489b307261e7c93d94491406198cb0f401b933200bc50c806f00da006c1d780830032196c3ee8781131a282c24a86630cae27f44dc822b140626cc3cd803b007e0cbc1c99237043e3ef42998e9c8caf195c50542dd807200f416e4657892a198c4bd89b310ea49bcba644958f1e27f44598083003201bc24a865714051256041898d003201bc322822b092922ce041898d003201bc3d9822b140612564d9839309291e3e01e803f13bd196e1308a108caf08a48fa401b84c2284401f91ef13fa278c130801b0dda26ea24ac21f1f250986130808300d601bc24a87890c561fd43798325131a260450383050cad125624a8261007600f432d83731331196e130806d00de22cc1d7449584c201b401e806f0692125432d878f1f4e0d441d590048f1f12541a4806d00de268232dc49506920984036803b00de268475944958692125403580710cb6098431587890fea1464041806f0de60c943c7803d131a27f4503898113c607ec1828966892b01ac130862b010601bc3c487f50de60c9432d8991147212544c2497b933e25ea32bc261007200f4147cfe11bc20a3c7cf426193464ac413089a30f1e01bc03889c90d410986130808307d655444d18657140e09844d183eb134e0f9c1e789d5810626344c0830513a926b60b8815d1b59269e041801900de08a4b0f46a58fe61bcc1f64261935a268c3c78083003201bc038822904c21eccb0f91790d490986130806f135a0f3c4d1878f00e21a844d386eb0e1e1cec18189d58106263450189cf13660b6613382d8934f09844d683cf0106269c505898d1406273c6b389b2934f276c64d820d1389196632c8f2884c30fa44d6878f134e282c4fe8a03133226cc4c0877b0cce0cbc1c982609393486434f49ad93461eb43c4806f00da0e943ea8f970cb61e3c03889a7252a1a7a4d3d2b1134700bc50c499d8b8e0e524c4c21f177925a68218e551cae12e4729465b805e358c50c46598ce2199c52546578dd61c3c39d464b8e221414a294495860a1e3c01c803f092a192c0fd969d1339192e01d80391346287c08280971b25125601d8039007a373c74c80970cb100be4d489c9135200bc24a864b140e020c035806f06521c243fe8039007a195c4c083050cb65a3c4e789b308325c8c6ed8f9a8cb71e3c4fe808300d601bc194803d0cb626624b3c4f51f39195e4d4802f092a020c035806f06521c2401c803d0de6585c8a082bd079e273c12e89671365192e50587990c96258c477808300d601bc0178329092a1e3c4d48709007a281c4fe86d50ce21c9c1828981145e585c8a08999139e0f3c428464b93ae26a21a7c1651e6d0a3601e803f2d2a190436995c0805f26245088657005e01b401d8039007a01bc32583cf05120a34520862b1b2226641d7834f1ba1192e01789a90e1225a4325899892d31e3c4fe89ad005d195e0178657079e12543c78a410c5625a4140808300da00ec01e806f2aa227f41d781fb1f320d3c74c49a1933e0eac4bd499f807600f41a6834f1d3525ee01d803d1f460d4c75549698cae0f3c24a8a411331214619893ae8caf26245088657005e1e3c1408083007a55444cc89fd0cb707ec7cf4657935200bc38484950c9729041f389cf2e4626ca017c989005e2844375864b13aa2602325c9a9005e26243258a111482266450583310f320f4c9d7464b805e2624508862b8dd613363c487f4805f26240178a10892b2624508402f92f626040178494892f0414749449587d20f3c4e7899913520cc49d78799141500be4c083e9139e01c437589810f120e54266897b0f1e0f3c01c803d0cb60af49d68663135210043848267100623f400c806f010608ac32b802f0f4226848cc8a20805f26a4200870904ce4ecc40188fd005e5b0c9d789630e960cc48d3899d12d2268c4d38497092a18ac325821b10a1196e4d48267080201c43758789072a133451a878f079e1c2414e865b0e221b4432b84912765196e4d4826708021e3c38486572766196c9d78331133a124c4cf465b8f42280a32bc01900de020c11589a90cae0cc49d787a113421b7c5104657933a1b7c4d144cd8e1a1a1c90587af07de46bca38829d0fa2195c30084cd0cb525ee1e789a90e120fac1f3897d04ce259c4bd4a418dd64baa517c08300d601bc1f583292c2d28963bf96f093db0414b0e49bf880226fa4ebd15b13652756a648273139d272e2e297109393101c4d949c38e1a46ba4dfc2671d51256e1ec895a93731ba44dc4989931226ca4ddc357130126260418989131926e601e803f25e126a6041898c931326248ad49a1807e47bc1f78a40932b0cbc748496b9042)))) (q (q (ReplayFast.packedGroup 6 0x393ea2a88ca9c77104c8b0499d941e282471d897f0de6267271dc789006a27842e3927f0fee27ec1e7881e9c6f1c4ca8e4e138dda476c6d28fbe8c5b1b543164def83a6075403f4ddb92a244f489c4db18e0211242eb8db089b31a3426c4785880e1e126ebc7b128bd18be01a80370c5d0ee61ed83b88c5b00d401b86650c59374e27a84ac9ba350dc8484dcf806200dcb054dbf8efe242a6d6c1a1026e0e0c08c952321e9005600a91be9b4b005497e4ce1802a33826c3c015215533ce00a8cf29afb00548194d67802a43926b0c01523f1357e00a943c9aaf00548d64d43802a4292447c015111d34d600a960297070054b8a4b3b802a5b3256bc01528f90d0600a834095030054a3d4a55802a2e0a529c0152389293e00a956694970054ab64a47802a53da521c01528f109fe00a827e948300548684a39802a460a366c0150d99149600a8524945f00549114a21802a3eea50fc01523b9286600a91ca926300544984a11802a455a0eec01503b927f600a90ea805b0054016407f802a01fa3c2c21f13f90a2e1458784941737cc1458fa6940f1c3cb444a038efa46324fecbbd227a46e24f3c22f25da093c3ec49e38ed61d9c3b0971893bf074c7ca49dd8a52148c23149db8e0e1e8c2e58801213e47024ecc015091246aa0ccd229035606647784119826e0462412c8252781077e0aa81de8a5f1b942974261866209823a3c7dd0e8d1de63b7914c84db1de41364785806a1e124ebc6df2cdd1abe3578a4e93ab1bb49a642bf8dda0afa4d3c77d134d155e3bf8556916716dc4594201808e08021a9c4eb06a5274e205950a939f1b94b2e49c981b2437a4e3c78122dd27163bc931089af1c7c26b49c18eea558a3a6c3f90e9926663c38998930f17344c3472781ba1c9a250c46721f90a3619e828c80db12840364235846a55024ddc7ad2a4d20562098814937300149704795800a4b3a1bac00506e90dee002837a86ef00141bb4753800a1e5219bc753066d26ce3c195ba935f1f746be49a98f3637ba4d3c7dd2e55268e37894d490e71be443949a18fba59524cfc40b1c9d2666198973693231e1c98f498d8dd256524c5c77b28651e4e3c9961090c308ec43049878b6a4ae24c2c6d92c89260600a848d04b2472a4bec2431c6d0df6002837c92f706b409980ef0aa6002ca58497392f62aba0d8c9731ef63e3c0d88e3492f72a2c1ec8a5a92e725cc82081991cd125ce0ce819b1ca1259e4b38ab10ba631b24b3c5d50ba22a82490c3e307c22bca485cb3b2471241e1ed911a91bb230446e48b38f0e4d921dcc15b0771227e78c819f1ccd2266027804b0a4655c2449cf0f09763c4243ac0a522e5219e1068aac904b005438990dd0f5e1a1c4d5824921f600148d6478f82a6531c3c787b10b351e3e0a993cc86f300141bc41dfa95e077a3a4c807190615e45694225802a489a100c46d00e1002e41a88ad0152002c22541e583ca080433382248e4f134c05c465ba17a5202206c119113e103232cd58901360ac4a43465784be0c144908867052918a603b80750d45131648584c48a8b00543b387d12ab6096c95e453f816a1c7c20792728a6300cc0188d8e898f054c82444a98dfa23bc46084eb2551125647691d50f3e0e4cba6838b0cc658521a9c4930dfa1312146c00507ca0dd2059cad715020ff4549408392524e1c002839680e300d49a9406f8272046a036c27b01660242035c5450e9214fa01fc01500fe46f412c87d2807b005407490d1237a1f4a01dc6e90d1a560a01cc42d2a6100be00a804b23c1006e1c194ce80331afc36482c0802b005400d8083131a273c01d8531003200bc0418039007e28644c689b3066a0fe401e839123524ac4501403d8072020c4c6801b007726cc32d8019007600f41b983cf14a62e8a01fc02f143248645034039802a273a00cc01500360014041806b0072006401e803f00de01b44c589d927e2190496d86e9045226bc4e9897d064a276c182807113ba1a1460e8097043e375a038c015010601b44c5803f0036276496d897d007a4fc437489db060a1bfc00286410cc6196c3ba8893226501b600d803f00da4b6c4fe406d803600f401f806d27e227f2036c981092a196c1ec84a90cb60f644d48083003201bc11484c7124a01b403883f9174622744ac87e70eea0d4c521407193821ba44e2406d80360014017806d00d601bc03887210dfe0c14393828d0cc6291c521961f0cb1131e32d9095103a2e8c3f38775138d12a600d8015000a00f401f89fd0c821ba434289d5140d125632d801b007a00fc36993f1130d0d4e01e803f00360014320866327e21ba432d874b0eea10a464d88990d0a469c4e28d3d1495005601780151431005e43589550fd9005600d8005007600f485783e5067a020c4838495002a104c44a898d06a6260200ac49500da005c093801b00d6001401d803d215e075c00a8083016e0cf4483806f003208a41f28039131a26044d98973060a281c1f789e31406025c10f8d871b7e064c6d2449580360cf44838083000a00ec01e90af07ca5544036806b002a125405b81d7220226344b989e7014a38ac01d80391b1205c47094495aa4e006c19e87ad120d0ebe12f83d7052a20945d1401b8036278a130c78107aa5d1200dc26113ce006c4d44353860a281a00dc4950cb613ac36c806b00e2) (q (ReplayFast.packedGroup 6 0x4bb43fa80910aea0d6c1b281f70a491efe3c487ad0f7e1fca505c23f04863e7a147c28f1baa282a144cff51f5e402414490229f631e243d687d524e2491c363863ba11241221a7c34f1bc118de82a90a88207435437787ad0f12040c31b921d29be0d947cb41038f5a43540ed94bd0dde18ec3c4803b22524f4408187d520925acc923841303721b242ba82bd0ede0de41f6410380a2076c0c593e30f9e039c8308ff720b238247648e631f6211a401881032a3e08f497b505582aa190c1b289a49f6b01440c5861b0c6e50247da8ff51c0a3ebc76390551cbe00c411e813f08d643f27dac5eb1ff63ed411e803521e943f641588332a3d43d623a805103163b3c09f882b106639a4a8f8e0e85bf087c2ec844905bd43ae10f89c0a1cb1a6c240910d2ba5437e2418518a1a33e2c0b48e969aaf1e2c6ab50b38b1a1842805c6d911de22dc255900b0e49246e611891b179d00f63d7803ca15f183430490ab82aa039c1124cc384de186c37886d092b7098c4ad488ba176420c19a83fd19851aee00296d289974c1c8ad42df814a1c2c8c782df11161aec2654589827215442c4401580920052852c0c312f508460f68210a13f03cc23a880711c10bc614e82af05e1082e0718483029e4ea4ac494b900fe009410593fca133038c2418510a12303a439b848b0a2519460f58651090e18dc87d95010535412ea02946aa093055c2cd50438fba5baa819c8b3253e4bea719c18f1c653ffe28e8faa9fb707dc0164eb1886a3ac27e3c5b7218e4c8c5264fbf8af2431c2e685149f7b15e486385cd28453eeea1290971a153aa69b78ea89f57170491f4fa58a3a1eac9874db39cf23c940b88db29eef3ddc75a815d1e85389e0f9822c9aab04446aa818d0326389a7d1cf1d0706403a7d0c7a50f421e8c5f94f9d8bea3d327a8c3f908022f7a765c617180d350eade8d429d03036c03f4e0b9d2e3a0c0af8da29b773a047058da102d236ea740cecb1ea205fc7404ecb82ca05b476541878b76056c0e581869f3751fc0e381c101b201fa7ccc5c70c1910fe026824f00fd0eee767815d1f1d06160e5815b030a0eea02bc0572da210fa4bec14112f93e569b794309d631474b1d85429d535924984810f0f5e53c26e8cd79086a37426e2c6ff0dfa1be45b544518f621164228926c9b3305f40bb8e94875f0c141d74d2d9a5a37147b4817d1d1534b669681731b312dde9f7906496d32ddc2758b689be337c475881711ed902ce05984031d513e4e763904b0a7241826e9c4f51ba53ce62a788e09e5317448324f119e6e3d343918f589e1f02d431c4ce597c60ff46724ea99d52300275dc1af1dc13aa61fd8c44968f1ec45a34b7b8bde17b48304b47ad6e1f4259ccb39188a30041fc8b7a96732ce45a3840717712ce620083fd16713a3621a8e8c9d4f01f403c859a9d3f1c1c40491b90eaa1e945f942f385e6488436847fb800a0cf41f387fa9d3b198cb384e9b8f020f5433e4e9987a621421a8cfa51ffe0d447564d2d9a5a3ab2733c5d50396503a72bc4a3094a00b272ac33f0425393e29196d89bf3128c6794de580e60e922a4c79d224623b499786490a921ef26e9c3dd125d366674581771b31373e1c9879f0f8124be12f892e995f01ec9724b7d84aa096c1bc4a178db213d48594a0fa3de3242504c3f904c10d364b590c685130a241a68af288ab1c0437d8b7c840f09c4103402f849600bc00184552b09281601880cd1059238609c858911c201ba500c5d12d5527ee2d8909a90bb17348458b4e814f24fcaf08b34801b315c1828b4a8013186c3c58770800f08dc0068833014e001c004885c93cb07049d081be93c310049ab497f90b6257a4b6c7af0d0a1e2c3e9403d8f121a1c90594712cb248743e8848902b200f22aac7af13861a1c22087d10aee15523aac7010ea924b6465887d0f0e04144cc94290a811efe35f880c860f1bfc4aa895311de588c4768725060e0c243df87bd08ea23f60a294e68a131424a4a48b984b2092c8fa48b589161462329c65321b9005e37183e30b8a005c14b44ad812e22dc435933f0959211e2fb96990e4918be01880371bf637943dd8df8872b22cc3c383948c5b1a3439c43958a3a58ea035c997140227cc50485b70c5e283c1ca89eb0f6227cc01b803313c218b44fd8847140a1be436c8dd309ea22d445c88cf125a01ac2bb87250cc649449dc945e908f1bbc01b8d6d0f121ec4b1b862b00761a341b092168c5b00c401a8037006618b48d98a05120a18ac42388b911a60f3c0c484ad0bea01aa317c39513d627cc4f086e30c5e373c84589e48c5f22dc4aa897e872b27cc1ca85b713f600d44f0862d140a18bc507862b236627ec4f0862d140a1bac01b8d6d006223f448288bd1172251425689e509ca1c4439f96c7195e37f2316c62d286e374a1cac96d13e6395450786ef1c9e285c3d683951abe16c450289e11ba622c445e894521ce27926e9c031006e374a727c5cd0af2393c01b80330b6e01aa72ac9f30066395c50b85cd232a39544b0497f8dc616e44bf4e579cae254c90c95b11409395e0198e55919e1dfc2da8a4c92ff25fc3f64e538f5a1f524e6c68d109d26760718512932f2674729897f87c20f6c1f18997139a58144bf4e53933a1dfc2e189e10dc6394c3f589e512a6233ca55964e9ca71b8c6e791370fd5) (ReplayFast.packedGroup 6 0x351a068c0d11b0905d6868815d02ea3d4a868d0d11e61382e7059271241949ce0b281671be549c6705815d24df05c46de526d87e60fc4153953306f1496678f8eff0e463c4a003cff51fa240247898e5f018e04dc003523787120e1480351099e163be41c08f009c5b442471645678f124d021cfc39f18a10d1e6ee906683eb159c1a381f505f51fde3c487f6a453397c7a6819f1e25227e44f8f52a44f0bb486652239f1640a40b08f52a42b027c49e51ffa1d23c440c68b6916f61c8c78f51fd9bc238443918e049da33b4475145a1995e1682768ced10e463b1a831c00506ce1f4a29dd0631ff21c8c83844879ff23a8c29d8fec83270ab4afa418f890e063c71481931dc13e5e24485189dcf1dc43e9835b1f2d18ce12a92a0831f063c3194db981b600fa438c8711b7138b67738e2d033e3c9a8fccea30e463b425bdcb7b1e6d47d67c28ec702ba3d328f4cf1121d2057476351e3ace60fca8f0cea323bb057479b50e9a1d23d8a73bc17502f6058c73b436186c24a828edd19f2829437601382129e6b2e2c5c2820d173939ce09b8f349b2743747138378935b39cc4d6815f1b2536d60ae81711b6939561bb8e5506e5473613881dc9e57059c7954eef9dde3e340d18f2ea397472ca0c8c50a39716cc2df8c8480d301a4033859a856b0ddc1b9876d05693cd61c280068f231e4455640418086010276ec4852ae5355603e8d549dab01a4033859e9ceb01dc039859e9b2300dc0188d909b2f12343518d5580f2167a31bc6371aaa3b725b0cedf16c2365a6d5d3cb2696167a6cbced5032e063479a49c9855e485249ec93d1392365c6d58e709ce726b47394daf9b5e05c473a51c595160f6c5574e819516072c60c425984b23a028dfcaa90cca2a9a8dec3d307c2308a8d9c36d057946be1258e26997b022c04d4cab9956336c65584eb197946b636092f2a35711fc2304dc782ca371a8c6d18d161d46a620191e8a31b2bdc1068afea0b3416458751878df652128c1c71d05f500367d684f5001945ce1ef8af6856b0ad4aa3516f8d82595a8abc6d70daa323a8a6cc1d0cca306a7aacb4d060a2c0a446cc21192a2f345ac83f911193bce7798c6a9a531b5ca308f549a4334846948d1e9eab1e046624edb854e0c8a6fbc6ef2b95366e01980370062366a020c0470081377676d94cb191936466fb8ddc806b00cc01a80311b213c6e532830514b53b7e76f818d03223c6a76fcedf032e3d528a0c1a31dcd2d863918b609f63137423f914095b713bc27a8c4c89ef13dc56d866915b113de33884f69db719c4a5240d781ae021c7d893b496c32d8476d511ba2362a928a0c71b227b137c24ec4dd093a117a76dcf4b032e3b6a76aced503223bf27a2c18d032a065c7a24dfbaa5e00ac0f595489bef37ec3918df69b83030428c8dc0a26f009422f4b898c8e2e22894c04d049601fa5bdcf63031a3bfa0ccc1991ca23dec0c98f0a96ef2dec5bb4e8180923a02860c3850735390e06180cf1c853d7e128825706e5377e72394f31fe137066e080cb01a6377a6e0cdc1019e3d7a508ca11218136266c48e2b0186370288dc4f509de2aca101c20306f1442672f81931e25084e1098378a1fb2a2c1fe8ab0a1eb094412b83789b13032c0628d88a1df307460a8951182d42a636b87752bad42967d08808801b00345805059860a2d6282ac7192cb13ebe7808f3b033e39225b4cf4d1f0a2d860c68f12873f13ac630430d84860e7c1864b5f8e422d7c5b48b6088f7013c23d807e89e713cc27c8c5086f7389c86e837a9c3b01347d74041808238726c2c0c7019a36127dac0ef02393ec6a5e80ba9c6b034471a4faf949600b40f5837a9c6b031c71a4d81808e36027d6cb07060a2d427cfc0dd21bd36b60798dac9f27029c5ae4ef78de23b263c590a89cc71bcca9682bc9c67010c019881b1072166c2a389389c4b03640f04e19897653cc41b84a09bab07ac8844dc3829a35f2227c551277e1384227439985d2092c114401b82660e0c00d952307311de61a28778927b27240bb893c9b2f059c0b58d8e9393370c6cb497b8f7e5822003c2cd000d1efe0af815d1b4518de2438e330c6706340c88e208b13130c4bd4487890e38cc70c44879c4a3b4c0d68f2c885743147e2428b8d7e491a081c42b0ee102463d687890f7202442f18103297a20348bc81d503a61afc362871510221fcc3fa94ad281206ec0dc86030faa1f444f393e5122a096c4d289fd069249341ad93610ee210ac7c985250c861a7c23284870516411c72c8dfd1d7e3c34852904e890f38247318ec91e2e4164852906a8517121c77f8e6f1dee36a477c80d5027e0a2a243c139090e15442c486330941121e7f88e011f5a3f3406a828a820702443d687890f7e180c8bc924725621f543e886bf0d8a055487787f500ee540ca2787712566245432140919f6205543d687890122203435f86c70e1e1c543fa863703c2513c03b863b0fa102460ed8fb10f5a1e2404884331ada50247d8815503c2039c06f87ad0f121f4487b91012562443408185252509040e7d8815503c2037c3d687890fa24ac48bc848724d2440488680e501ce03047d890f722021eb43c481031f6a3182292d2a5097a12e472e4091a2021eb4a5e81550f12121482496b31f8a491c95889c9037201d403280df0d7e1b24363910d074a))) (q (ReplayFast.packedGroup 6 0x3674845839e915302043e48593072e1ec43908db51ec2422c454839f16d122a688d91f48a63063c4bb40818a621c84040908b282d14c604095071c5614c241bd359038d14c6a838fc508e7397c8fe4081a20e02043d885930b92148c3c481e100ea3b9a09dc18b03b502063d891070e4211cc2af808121d23e5c03a85310b9102063908591220e38cc84284730ac61ec47b585471f2e143c06080dd096a3a14040818b149e48742e44081906e04ec6f08ff11fda020472348379c22417482880811cd504ee6cd8e7b048a3804000813b1b463afc70b80818942020441b80a8800301444158001103620cc45480a909423962742d2330f625a7c76e878b0fa63abc5274dfd9bfa05c475f4e019d8605c47004e3388e6157c88387b11ed647a42e487891dce01d4715c09b1b83022c84445318f123b9a239c7b11ed6164c2c885471f623bc40c6872121d242142398f211d0a24e441f88351b823e5c28780dd096a53bc71544739b9a03342988e971f2224e40998245107e38cc6c084731f024ee47be4fb18f623dac39085911a9642149064f8d9f2e03740df4f6ba0c64dba7b0d08b0a1d284653e85d115110c5618a8a110e4645025b8c77522650d562e0835484634bb4118482587f62dc2284c7110a1100f6375803c809b01344124f3f8dae43826cbc0df1b2d3cbe0998fb48d071bac3414dd78b1a375a795c767098d3c9e0a494589dab1ec49a34751a53a338219bc751066d09963738264936717044d94a238f06288a1b7c40306dd13b636c84ec83cb08ec0f24eb98df24ce259dc0051675293e3e68eb893a713742ae84df009e293a1ffd63d13a60ffc6124eb98b260e5a757c1c3037e157c2b18125009606f40f984e30d8a1dc2749d4c3037d07ce1df81f3273907d61df81f527393a263c586950fa539fe95993b90ae939de073851699e7013c2b08cf29cc7398c1f6455d89ba59ac2ae4dafac8e486c2d54dab891a1f0c2cf4d55a0ca4f4c7fd473d9aaa45bc39e4d859d7205a47a34d5da25a44bc49a4d55a2de0af436484da94233e347b087231f050c567908f2f0e463c9a189c315062601fa0f9c71f2af228440f982fa95b72b6c6aa8d5d1d26058473f4d5d9cee05bc7384d5595b636140b98f2a95b72b6c7448e771d5d2b6e6c28f6b02ba3cfa118d3c104620cfc1ba439f95b60e7a29dcb0718324f245e242ab9caa085a06bc0d702a60aac880871b0b3e127c927418d831a3cc477881a31f1d06366d7818d03223c720bcc1791f1638340af8f528557035c29d859902a63b541559587291a1c849588d5d1b563bbc0c785b11cea35548d5857706564a54926810e9dab14ec6ae87211b56035c0a992709b574f6c6d54d5d8a7639d406b8153296a35726cbd49b27fd357629d80d702a6561c39092b11b2e47f46ae8e5fa1d2057c7884d5d8a76035c0a987212562365cac38d5d0b32180c55bc4c70ece16a252ed5d30d350b6652e8a7b14ce2adc5468abb07b20b626dac15329f914ee92380d70d8a1eb426340d7a5621c8406b853b1b6a4404a8992ef037a3ec26dac0d71cbe1c8476a8dab1daa36d4390853b1d1e4ac46cb8d4a9dab035c923814d0256009c02580210d8e077272fd3db25dd168672f8f4c8a77035c0a690092b0e40246da929e8563123488840d78a76168406b872101c2027c04d82b1053e022caac8daa8b4349b439080d71daa4a842d092b10e42365c8ff4ed581ae14ec958872125423b54a018fb09dab1c8429d92a11d1e3b549da92b12356149294ad2292529035e880872125423a3c06b4525a4522a8206bd1010a761eb406b926d256246ac76a818f0a4a2a82952d1e11ec5149629291f4a54305d4936c53b01be055c76a81d6a453149496b92a4800f48a4003522787e60fc415983789e27032406a8e46800f3c4c0034ed58a76500c0df8db58a76489c29d80df20123b546da809aa44f180c9e74ed1a44216aa6dac0231ac128162368a048a7736d42cc8d630e4236d49508d551b56460476886b70a761da4936893c9ddf489c92090cc85e70bcc8404edf9dbe3bba950c7211b6a4a842d0926f0e4236d495084891cea144a950cdb525621c846cb853b23d14a7e3078598a52b2b2456392a7158549c673a81d6a3f303340678ff48a7736d48fc853a9c870334721453b9b6a543c0ab8ed125621c840eb95dd0c5214ea768cdb50e4239d42cc8ed109121804289926fa1ce1d9c84d4ed1a5624f6c6da87211b2e36ac8f4872127b636d46d592b11b2e1664a8786030a7747f4768817f0a753ec67d885a1891218042d0520d8f7e49bc74151f98c064f52352c6a507e147a68f490e89b5347f476881651e2136266d481711cdd03460688d889d1f18042874e7b88e611b48234141827605047554e5f9cbe069c8324daf9dc2065c7ab4d959b5e057c0ae8d949b6b36d480486031c15371e7a98ecd02ca38326dad0090b9202447054d9d9b3a39ec6da8f269b3b371c6da815f1b39371e6e38e8ea013491c36385aa9fa30f5c1ed8b109e273c4c7e883852011392e7258f6ea3d347f40b88ed0a1a3008cadc4f5d8b82314216fc40505bd381670281711d8d3c8e7b38ef1070a3d726c2c1811cee05a4791417582ea434476681631d0535fe0f88228935b05740b98f40911326b44444d4ba1d23c448f4815d23f1351e6bf8d4b02c6) (q (ReplayFast.packedGroup 6 0x48a46194425807e164c3d8859106c21e242f3947727390d861e78001193a1dfc26b8c1f0cfa2f2a104d0411ef617bc81b41a5800232020ccc4132d6500feb6f85230c4e164c3d8859104121bac3c49637211606640d2879507d20efc01f85fd164e1f7cb5d81b398a231845a88b95160e10a463e41a583321ec431381a504121bac3c4908b2c6e0cb490583cf03662a9463f8c1906c231820d9cc8703331ec431381a504121bac3c481db2c6e148c2c98591036610943ca83e9072e0efc01f85fd0b261b7c0cc804915ad1b7e3ef873d153e299452d8aa714e61c1c214c4932b6510962c9862704121bac0d2841b0bfa06cc8458967084a0ffc21445fda4161c4c39d873f0d32005493244298c4e069410481b30836422c4b3842503b6072c7bc44258f621e24b1b832d0dd6482c2c983cf0e7a2a7c5458aa909d2479c3d0861709261c1c3aa88c312c6257c0509607212a296c21491b714c906ce3d8862704121bac29185930b2206cc3ca83e9007e1b7c62e8ba11626374464841b38c4e069410485910b261bac3d888df0b62482c1e786df19322ac461285d3039610940d98c911c6e2d72104c209034a0f3c6438c85154a1dfc8e58c512d9e1b8c63087eb129a125e8419315178908263f98523034a1ec41e7857710aa17548e596cf0412125c9d289571046072c2fd44978f2a472c5cf85c903b6131c6a98496841321fc9d28955129a255c46090830412208c60a85fd182521fe2ea8c2318d6316c27485f7041223c242ac3cf0aee2abc2da93a512ae208c54f96cf211e2a823f9c627079e32942da877f18ba5b3c63686e309d21fac4aa88b713ae48042198a0e8e7b1bac55089770fe51b7e50e8854834b189c0d285232112226451c873c8c471f7c3d0927523291426654843519b507be1d0807e834b189cb7d87b1098e1e242c881ef0a4658dc62881a52d3e31f421a850907d6188c5ca450993f2280a0f7c6272df61ec426387890b261644291963724220694b4f81ef149e0fac2848c4d18c621fc5c845098dd61c4424f85090dbd07beb7d85910c4e148c3d887892c6e0694375920b098e22ac25a8a4f07d627543a093ad0fa61fe407181ef05792756b4f85d10f6258dc34c93c31c4e275405384191d6e40bc08294a0949f1ec4291921114070d041f649d387fa2f02455c6270b261ec42c88c87143a30942db875f0dd61e249058c990a4658dc0d28c91084a215663687f38e22353c36fcda50e75109662e84350dbe185c3f0870309d2215492984250cc6099c4d58b5c834b1ec401d91ef034a39fa212cc5d0fc22c4c01f8263084a32423afcc870b6e309450e87b1079e0fc41f98ca5139a3244501894d2176148c6fc8bd12b5e2e8c5ae473da702226a36ec89917051a761e78c1f19022aac62b85b70806524c0ad8187294e2c3408283eb173518ee0828ece8c4f22643d896fb0f1258dc26b84c7068200045cd810518ae32048458f6118ce174483c461b8d0a3bda2bad4931f1d15763bf867c89af000464f44598b8656845018b0888af425c4f043618f4245fa01fc78b0dd200fca6f8e8885cb15043ac8b7e85631b7458441f5865e264201fc03b0f1647bc1b092b480031c84000803f0c3a50b40fa82b11ada10cc39092570c4e53320fac001007e07d4a168d711ada10cc3b2861b0c3a1d7c39085910b26179c8f2966b0c4e32aa01fd6fb00021c84a3b803f0d3a5bec3c485930f62164431d81f500020b942f3871f0aba13744e984df009e116418991af07da0efc26b42e580025bec3c4803f0e420c8c15787f2807f18ecb7d80010e421fc401f85750e7a0a74b18403f8002164c3d885912df61fbc2f387f10c7607d439082e509ba3b6c191804f08b2115c1f5803f00ea10e43218a589153362477842e58e3e127c172835e8d3b15d415683eb26de21c231dc69d2df61c84000857507d64dbc156863a8f7f486c172473da6964f2c2d146bb8f7e3d5a34ec7b10002064c263863ba8ee07d46cd45f3a9a6321a2f3c0491b7115d634e95072336168a233c6d7137d0bbe9ca82ef1f0a17a483242ef8bce17cc7c742e385c60bbc368434f8dae557cb5141f58e420004244908b1155000651a8000834b049435d4081a3420b2c1688e3e800300040ed81a5010200040ab95910f921ec4883848d0e4217243f881e1289e18ec291894b2c6e3b742ba8643024a36d20f9c343067e0fb20d2c0810002055cac887c90f9e1ec4883848d12da1a2cb7d81e100ca18ec291973d0d9e37e42528d672786398a0a0c34f1d4503ae05d80eb0342069471140eb9c5206ac77040bb9ca23c2c0cf8f468003000405d95071c5502ee0408001091a531c7054035a112422c25280ba801b029caae8f928003020400088a9149e04942af804b0f921ec43b8940303864224b6f83410d8e07d2000ca4f2986483c4548a4f0ac6530c0408593091a1c84000803501d6003412a8d431b3500366ce8721073e02d439e800c81d7293ca618888806b03747cb40019152293c0928563220e530c2af804b031602043e487cf0b261234390854701a2070c0f98e8f01d601fc119869504aa50d401a8141245238147008469000107ce3d8923303e61dc2226c42308ce11326dac2550d764dac1b046bb8d7654326cdcd9b073e3e126cdc39f1c09293e45496330f6236d445487211f1a) (ReplayFast.packedGroup 6 0x1bec5bc877d187e53444ad8d5d16120c0c9954c0189e60fc42f9901693ef1b2c3d7861d00d22ce480b83f1000a0e8c1d087d1280e1a247cd46cb8f5e01a43ea800507e2405c6408b390d96471c68e47438f062ec2365c06913ee1dfc3658cff188a565c6008d130a3a1eac19a89a68d971bec52c86d716f24a8c3a186630d96504c9d34b798df6296436b92a3198a1d0c365895511de24d4392830309ca5bfa55bc5c90b5127de3d7878b285d27ce2598c3093b309e46a2406980d2166249dc9ff2c0a219a49bc713062e5712444ceb31ede05747a047f99f5a320222bc40108ae24ea3f2d1971ec514ee29d8c80862702d4189450987b65a8a279cc8507b63062189c71f06264caa215cc61071a3142034c06901ae486464040699d4e4314034850909e610ac3f285c90f1218ac3b688890ff21c449d3849f007a2724294922d064122269b58a392b8e0c823fcc509085613cc03490c50fca172437587f928e246ac31581930f121db449b8f2b111125ee4bd8db2926f16bc5f78da5029a070485684188fcb16a48c88f2b0fc924a649481be911331bc6cc8c6118fe11247bf8ec102e237fa39dc3f107e60cfc10283788a1313cc2158069218a3a9c194832b215a0534a618dc30b3627643f291f3091a121477b85c90f124d0415684d71b3a483c7008dfd09721422279c42b09e607cc2cd814d037e2224a0186eb02a615dc39d84d6911307cc2cd8153218a17243f2d191126d0eee1dd8f5689e71f943c484f30edb1dac3b2876c89e743147cb8c8109e6054c79594fd274e1f0c6cc8d5489e727dc4f9842b0316352c24687cf0b3605340df940311123674279920f12fa365249bc87116f216aa3f2c42b156e16c40348c6f190e321464087a30dae1dfc3f2894d210645f489689371a8f0fdc56b4ab782ea351c55b473b98de31446cc851d0e22547439d8c7d0cc63eaa6cccc6f190e175c6304d199a3237c249bcea7218a31bc6438c85190230643d185d70df61b5c3bf911507b631849518b5107ee47cc6e189369a3336646e581731b412ff668c85c317f91db63b68cf09b6b00aca8c4ce5818e39ca5f7c6c10d8e1ce23e9c7690fa51b2e3658c370bae30ba365cce50cfa175c5f74621a80e04ac31086cb004207726cdd13910420ce26c4c7610ece1f4a68dc63922f533ee1cf8c8097fb346c67d8d1917fa37ac6204d71a07a3c648068ff91b5a3d4a5bcc6c10d8e57e20cacb79032a3de26b6c54f0a9a3b920d7ccdb1e4a06bc7694d67a7161bac8904c8b873e4dd214cc481053210fa5eecddd19162f7464d4d53848609148014d4f8af231e22c0c5790b01145e03d80730a2d16062c08cb88ebf1d7c5384b7796ee353a66ecf9d1e612dde5bb8cdc9a9f2ddc7c442ab84aa0aaa6a1c4832565309e24195728e6b15e462f472fa4421cd43979564893b12746139580893b1c4426f95810d0e12725bcc19516f10ffe1ff80a715611c9e39380252a7134ce11b8d389a2b03a439b88b48ee31f2c3e2877099bb3e3c2f58f8499b7068c0d48ee28fe7127c8e687f2915722ac63d85cb18d904661c18118832b41040ca8f1c99830d041bb4c27890213725dcc3db08cd2a4e6138cc103fe2f5a059c0b3188a2a4c2048bb89957346468a84290cca3442192c2510536508487d832503da567a5bccf2d03423bb2507ca0f16f132a624f850e98c71c7c661490380ee240a625cfa110012de65e58c4b15cd1dce3b98ad296d73e844024431890611f421842b18dca0ac25b1c801232a1c1c3848b6a964f09346bf4a9d8d860bea531cc7d086a314252cc7a30f4a2fba527d3c9178528fe2bc858118ed28f69bb83d715e516ce2d98581140128de1e98b90941f307c2018aaa94072d1463b49ff990a0f845ca49f98efe1d0a4eac70719b927462e28b1483df0e8c0f7499392422c441ee8b9e931f3f4457f83e3184525deb31837491e31d8443fc7670fa117962f2887e91872d0c1ed8b5a915717442e68c5e913315e45ed45e9848a20b22f2c5e50bd121fe7c590690bda41ba433cc8507c62c1a2f8c1f9007517a67c785f120d517962f285e91f1121565758a9d041a2a223f9c6ed22b11d7e530820d14c51cf62078b828dbf1b04363873e8dbb2d8c64d4203867e080a35dcc9b17960e4c5cd469d9eae383c0b28ece8b2729e44338a8a8b233ad47a181651be9135e35d8e951b96059479644cb9c063b140b28f4a88532ffc68a84cb16f10d8671182cd1df10b8e38884e283e712342448740834b2f041c98b90807f28d42c987b10b2200fc0f987892c6e069421484d706c207ce0f9803f0b2616440d282e313f20822171c1a524320b8c2c88593007e07cc0d283f3079e0c5c1538209132600ec51e89d1147e34cc51b46278092013c26e41a583e606922fec20907e907ce0f987b12df61e24b1b84d7877e1b72171c7b10a461e541fa41f3adbe07cc01f85930b220b8c214c89904110b8e17183618f121ec4527963685c707cc01f85930b220f3c17183f3062e0d82212c319063601fa1b0c2a7041200ec50a89d1131e34cc4ff431f84120fca171c75f03e5082618e831f00fd07ce00087b106c21e240f99637193e0cb434e41f3807e164c3d8859106c21e242f3800109ae1094291963711324fa4a3b83132c860fb40f98df91ac21fc417191df085208241fe8bca8853)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c98d83f725621eb406b82210b5616c41fb83db2d4625548d3826912a2198c42987d084d3506c5e44221a8362f02009c353002631ea0a2c6170fba1b5c3ba86690f363314854895512a6469c47788ed2ca21924392964d0f7a08dc22184f1096e0514414890110be099c134820d0441004e1a98c7906a612a40348339002630ec6168c1d187a461c36b87750cd2177c04ac5c32e59004e0098c9b03fe2fd2009c3db0316461c30d85850efe170c33e87a10c2e0f6c36b89bf2d4625544a688b7234e23bc841968d232a454c2ef86690cda19ac4cb833713f2147c2908cb9226a0e344d0809504d609a402d801310ed177e4a69083232a255447791a70f42192425c96608b0b1b5c1ed8cd51452289c33495550b86142485485df254e27044aa887b0b0a08dc477958b2cc1186e68281ff17e50ce660b89f718ea0f6c30d86d70e02185c1ed877f0b860ce433e8955116e23bc5ea84eb1776581c434898493ef0f6c3bf867d17e50d4e1a98ca509520d4c4fb8c2494b317142758eb893f31f743bf85c325f214224fbcc990c2e1e9c344833517a124ee80e901b0a9e3c0a1a9c93b193a12a449d8c6b0bae44e44b188c1192e11241a98c5a93ab55cc2d7493b9276307c254893b183a1c0460a91391bb6257c331881d138e27544c7914d13af213c5c549d58bae1b5c3d189f8927712a449d89cb97960ff4a0d493b87b61e8c8c386d71276175c4fc493b87b61dfc33e8bc0895312a463d8c79127630ec1ed855d17e926de3bf89a38cfa2f0a49dcc1712762f0a434d66117e210cc4348afa92770ff4512461b8efe19f45f044a98952186c65248698cc63bda30dcc252af6327c63685c30a12255445b8c5d226a13ac4c28b1313ae10cc30d8c908e332e8c5e844a990d2308c25489b7194112a661187af193a31ac2eb913912c6471c38c83cf1fa20f4c5cf88b718b64e6c27584a913ae1b244d18c8e8e334ec462d86d9092612a4993871916b521a64348c1f182a272489c486990d20ff449d4869a8361e8c4348d9b17cd21a61ed886892b3083c9b1493b9b362f0244ec6e31395216e4e4912c812b1b5c2e2849309d60e3489a84af012a34e22a4c1052e0d13ce2eb955481571ebc3c5914b0d0a57b44b692672532094c6fd4069815620549cb80ab0a9213cc03487890f5a5a843e88e530cc630641c8931b07ee2f145a88c7f066a4c122a4d2b101551256197849489e702ac40a84f286ff59341bf854889e74e5c05584f3190a3064b508b51178a2e8c44e8959067110ae3b487d4815702ac64341b382ca12ba055c42b036602acb02885b07ce296242dc8672ea232146378c5118c21714341d70f229d06ce215885b0dd602ac0d995c929c6103c49d916a836702ac215885b0d0627dc52c83cf03651a0e3758711093e4e9c2f9876b15061b420d9cc6f0f4627544b1886b16a22c1c12f96bb0fbe2f146288c6103661e1414b8c7f03f21a0a541c3c114b318ac9cb49f78156216c9a2939690b702ac4fb8a5907ea599c4ff975113aa257c40e885b270a32124fbc0ab13fe10ac52c893513a227544af881d190a27d62e1933293ab5aec3c1912a93a35724a71840f2b5e24ee65886da926b457c3b593a690b72c9457a89d125f510ae055842b12760f9c4fa442b98de320405587a31276216c215887f881e17ca36dc4a509462752215c93b272e1e2403487f913ee0fdc896896311de1b6c2158935274e198c43f49f78be602aa4ead681005910ae3fc842a90b71e8c3ef83e904e645dc59f83cb07ee1dbc89693a712be143c28e8b9510b60e7c0828d3e927731bc64080ab0f4624ec642892d8df61b5c3bf92a30f070fdc2f9d47f15ad14ee8138f090a9e40aa055cc190156321a1d4c783208902ae63793970a7601a4055892d13ee1bac3c4862b06160f3c2f98713075202d48f99643093e140c3ed804f0c3e09dc0ee43a995060ea4b91870113a90ea65eb8bfb17c6124c1d44a83962a2c8c58e8ddb20fe4a324fbd39716721e24185841913ce2d446288b0718fe2f1404b8785043e31846ec89cd8e224ef2496c53b015601a451a892d2b5e127c9cb8317146a56bc38986eb0f120c2c4d587430dbd24b692687a3172a3a645a8453b98de4e5c4968b0707ae14ea496c92d015617cc3798a3504de58c44e6485b978a216c5ca49cd99be1e8c89589cd12c61ebc38c8c811b32314463084a98db212a24e6cc8118a2318463f839f251924b66378b5108322ce4034892d06461fe47f38fe90a9a153c7f28efb277252347f185391d4124b6055924d0f463a645ca4865ae7624b23fbd1d117791a9635287f68e871a5c69240ab983202ac3a18cfd1a3a4e5c5ff83fd066a13cc4458bb110ca1e1c3c18baf1a2200ec4e681f9164a098c14b8cbe8e87321c1ed877f0cfa2f12055cc8701560fdc3a18c41186e310c37d87a3225627264af881d121d256e3bf972c8e87321464080ab07ee0f6c36b86fb14b21d0a214ca83129902ae9cb80ab190e13cc2f990171ad641041f983f112b610a4671849f0e3e02d44e4932a92b729645fe88698df61b5c3a1c77f25451b2e3c09042885332acb1084288d131f743bf851d10d102ae03487af09e61b2c4fb90550e32300400287d10cc61a2434281ef01561d0c4ad8c808e8733f468e8c4317fe34448e383350e85256e64386d714b2) (ReplayFast.packedGroup 6 0x500c8a59665251219849e08d7f0da21bd415c83f103de0de4a4681c0844f1c5c3d796590c02291c1138d6084d7127c38b87af2cb20d7c26d80b108a607741138def0e2e0d7c056849f0f5e596405881dd044e288430842278f5e1a2c11394f4814f004cb9a80a7184a029c19241459b124e9a053c01300d209ec28281452c861414313871104d613644ef8e1318260fcc9de8419014e263c80a8057abe6015a135c77f04d6062c32585c30882304c91c8953129a233c46d88ed2106305c28e8c21168657942bd95eb2c3a5b0c12384430ab10516009806904f61414b21841907b6029c2549115028912ce28280b526ce189c4ef849d0a061092254c5050c4e277c70990b086a71b8c627427b84f6309413d8325802601a41928c7a869f07bc3ea432597a20c945ae80b528360fdcb2196470c0a070a192c3f928350c4e0a5940684f709ec60f89cb18e909ee0098069069e305c3d183530e3e127c8f99643009e187c23e850704f60f3c1f0898f176a304c5c58cc304de289460d963107ee2d945ed86771e1e0c4c1928c210aee198c1d1897684f71dfcb2184e523e6013c24f871f016a1bec36b8cc52d8225541fb88ef0e520c0c78782fd04ee09ec0ee434f87b626dc1ed818b0f460d4c8f996430882187c9dc877f0cfa3314b60834f179a2efc4a9857b0b861474af588cf11b623b43e085410ab219ec221c10500350d3e1a996430a0e139438f80b507b61bec36b867d198a5b045df895507ee1714477834f2cc20c0c3318f0f245650ecafc8ec907e62bdc87d828e86a7029c42d426b8f321e8c61e41b38f461e9c64c4013802606cc90c822122c20fdc8bc879725624f6c90c8443182e0f6c62f8b4f04d60d4c6274443a5624f6c90c8443182a30745a18bb51842304c10f87750b8a2ef4b0d8908888745e48b083f70f2e4ac49ed921908860f6c13587750952185c2598bbf1696087c3fb8ba2896730c4a0d8b3489532d5404a8c5484d71f745e68c590dc609aa221c3db169a2f046348c4d04ce0cd43ba889c8367004c03481b3184606cc2218ca488b7170421a89b311a22712221c1b30886088422d8c7889371c4c376831713561cfc33184e52871116e8e38c5b18d646e44b1895f23da42543898bcf2e4a2c4418b89ab2a3a198c8cc8c8e888706cc6118419036632941108c79238e2d6c5b6826718b631ac8dc85d70926258c6b49113264e1b4c90982bf979e1e1464b4223a56627520d9c1b30446309415f845b0936305c6108c1518260fdc3d187750bae1b8c2e29324857f305c22183cf07c2263c5c586ed062e26ac95f82bf24161a64116449b8e260f3caed898e88b7305c221cc130b8a1a0c60a43c58bae0c1a111c1b30832309460986e30b8a305c1e282230efe230c4858bb4878b30545a1851d0bae1e8c49f91b91ad22ed44b089af0f0a236c5c58c1d000a15521d9c5c312150b8612f8a2284471b8c40b8c2109e630520d9c1b304460b8463d433991923402170c2e107b6313c2e2877f0e262f0c2978b05062e26aca8e8663119231c2170cbc303fe31da111c1b305c255ec1ed87dd18ba1b8c2e2877f0a3a1fac4aa895318da088c19c83352c4e326219cd1a7180e185c38189512c0e198c4d58afc84471b8c2e283db0efe1fac4a9851d0e261f7434387af2cb226ac6ab82230f560cd4846422395fa088c60142e185c206ca183c88310424d42170c7a307b61f7417086e30b8a0c1c38385d709261dfc28e87eb12aa2534460908323720fdc24d83f31aca26841d9882e860f17141ed8deb17810b861ed85c31bd62efa0d9c1b3169e06cc88a8c7a836706cc183422384c6288a0d9c2e1044644540d9833918b906ce88a83db18ba1b8c2e2849319461dd461887eb0c2a1d5c4aa8953129a06cc648438d866215220d9c8b7119e42eca22961d2de613940d943538eea0252170c2e1044644541c643398efe0d4a19bc8c919d50b8638687af2cb2355c17091150efe0ce404a8c3107f218545e342e18e1a1ebcb2c8d5713861a1c1f7861d066e1bb4b99947105c2142ca4084a308b50e363bf833906a7025461883f91d950ce67a8941b17bd0cde13383db066e2fb465a83f917490cde1ed85c31bd62f4c5f28a2315f10c1e5a68d9b16b9088e88a8c6c828b30ac5ac409587b617144f9401380260254611814504432cb4650414598f2327492386f725625a843f08c9718d62d6c5e78c5b0c2e099c10f86d909261af48918bbc812b004c04a8c1704424ac463a83db18e61be46398c5f18ee27ac4f781448443491cb50931b0d8e0fdc1ed85ab0b6212cc62f8c4f169e1dfc61840958026088460f8223012a10548d88c1d1842305452c8c12812b30546108bb5168602541838c1c812b1dd419b895301290cde8d883f70f661c543ba879d11da12545c585c30af642e40f394570cc62bfc4278c1a860f49f46104223a5623074b508223182909a63c587d084472ed45a18c13043e432c8d242218026088436e822104d2088c13483350f56083464a86170d1109ae6348b59192a099c1fc84c11745088e1ed8bc117922f343ba822311f63312134c3db23620fdca0d91b107ee1ecca5e87150dae2f344da8b3513621e743ba8267266e33145c28307000a198c33883c5178d088698d83f727b60f6c1108c670efe170ca0d84b3167a30c45ec4221a48e)) (q (ReplayFast.packedGroup 6 0x14fe2e687a3020a22cc3c388cb1f8e420c60f89e116ad13c613993a707d241f2259c54d0aa63c120fac49f096628d41708a1d18f613c40fa86eb0e2218ac36883d184fe0fb20facba105c231ec25988b311aa212446590bb11a221ac08285b716260f7464f81f5184a0f4462e83f710b24da45ae81c92b9907d664f8b1303ea2d7442c8c5c89e32c4c5d08ca50b7a13c498144b38a7e12cc6128ba107a631ec170849f2e8222cc5ae88cb21761c622aac049009e0b8a29fcba105c232942de903318f513c622d8952896711541f48a1d1a69116e46788b288ab0b841c7c5e32ea10b8617084f100d10b8600982db802e02c405ac4132a2502c60348013002e02c405a82e10be60b6cb0289cd18f22c442078b5b04be32842828627274e14ac2948d3504fe40c462d8831079e116c64742e18026005c05880b50be6581465283f703ea2d6c1c782e107671d9c9d3438f993a2f3c64b8b5b1622594c889896322b50b8630e87172cb22c4464e83f7067a127c69a827f18b64ef41e790310da2195c0ee86f50432574205ac0b100d2005c00982e1071e11541d9850501691156009833d002e177c0fa835f09662d5c5ac85f30c921b5c37d87750d6502d605a853f22d2487c8788bee871f55ec170c013016201a400b82e1071e0b6e30f85050be64e9c16d864b0a5248148e7438f802e004c1c78017002658142598b57169e243c4a690830be60fdc22a44b389660f8c38486230aa912ce586868315ed0b860588069002e004c30d84b309b258145ae8b1318ba0b84648461b80260e3c2ef8c9f16ba2c4c1f18c5d0a3e56822efd60500250eceb02835f067a00142aa85df16b22bbc3ba83e3274e0ecc5a58767131a30d45a945df8be6170c324933307ee5afa0fac40f016a449c0fa853e88ab1e8c203d12d0cd90e3e20780b5224e14fc96181f584964f140e140b18026005c0fa8ca518f22e7c1c7887f192e2f3c5ad87df274e146c3c380b0871f2e7c5e7832f0f461f7c38b861d142a2e7c24f827f1a6a1b4462d83f5273604143c386f1191e185475840b1843e101c3808617065e1e8c058893329fe221c2a9838e83eb07d403480170026177c22a85050c4e24d41fa8d3488ab186c22a8b9b125a0d7e3d1835e88ab155422a887f0cda14864af881d097d11563d187810c361e0cb6041f580d2005c0fa85050e16189c4ef8e13124107d60fa80130c42148443f84548a43148433580128a43005c00985550f021bec36b80130c361482310c1f5002e004c38b87af2cb218843388a392b8d1886009801703ea1884335c61b0be60fdc3358b848c43186c3c085550df61b5c290c7830a4107d603480170c4207d4385c5050e22189c4ef8e13021e0fd49de86e19d661a2e9398f408c3f1414a3883ef0d0e1bb49b384fd0e8107d65d08c9f18f618840fa89c68aab59fc30f43b38f060ecc38085210dca1b8c49a8b0087672d545e483b318a9115622a861b076228c42aa8c4a8d07101c51246718c361554336cbcb22b62d5a335c77f2b3519863d589948c430f845d040178026205400b458596b6101c5e740b18e12101c19793012e4102ae1f08b92802f004c03480170be60fdc20780ab194a17cc20783f70fbe581463c8c6b142a316c5ad8b11237234d49cd8493057e258c1e788b710d61b8425b8660815732943ef8c7918d62e7c5ad8bcf0f4646e49cd81050a3a0afc19789611d22233c647961d0156328200bc0130b0a188419e960518da571c62e8b5d16261924abd849301621c2c12f8c9f002e1d1c0fc803b192118860098585067a187cb02833d0c4244e44af881d13ea19261e783e30c91188619e86208b0b16142efc0130c3631ec5d084bf03eb254c44087810fba2f44abd939b0a3a07d43d5832f134e4c041c88c9112da32622c2c0130c3616142f983f70cd61c1c5c9878117861e942ef466ba272257c40e89f48b0b186c2f9877f07ee103c2c28b3716ce2ccc2e1851d0f4a46ea2c2c7090b0a329c1d98be08b0b16142904661993a0994647464993062a0230fd5c7189e2d3c30f8bc28c4717cc58c83f70efe1482310d5c7189a2d345e0861fa73636fa30dc3cf07c2266c69a45df86a64a8a2c2c6e3189915564af881d27061b8c62b45498042464a290c7a32545147ead4885889f7033c27d44f3860a2d3a278c5c72c8d004e00984c1ae9201a225bc5c122690a1e1438c588953185c311435f8f321e945fb427b8c2a28b2058cc6d162613ac49740a789022fba009c0a7184602c4009910104f5089e7b78df302be3d02058c0a7002601a405882212c86127c11386050b55089eb2191f3009e127c280871f016a089c22f87db00560772113d6430a0e089c1af434f800a0d3a1afc35f016a06fc229d4c31c150d7e05a809b274e06fc01091672ab50ca6706902902fa3b32192d34b148102c6058827b814e0882135d53109b902c60348013016209ec30296468163004c0348627014e09ac24f827b03aa074c5a08419064a279c1af8da527ca0ca49d387610ece556c31089a5038e56dc05881dc8887451415e435f91e24e9a194d22507e63f447ef43258c06591a13dc0a7168210640e181c12986500c4bd426b8e2e1ebcb2c826b0a020c946f7827a864b089c3d7868b29ea09343ec427b84d6141c28084190a0a127c38b87af2cb2187419481c309a6) (q (ReplayFast.packedGroup 6 0xc04148824903f600ec6384343807a31cc3d0862b079e2e4c3758c1707da115c5a78713062e26ac3a1873e85c3073463d81f518be2e4c3dc91d312c223b451f845517850afe0e6801703ea0d342f182bf18ee31d417080d70122143c5bb42e1869a073463a81f51156317c27785e30a1e419215fc7b9039a07d42f18c5f18ea13bc2cc8a3f20c2178c28741cd85c20afc0e6834d102a15e479a9219171e2e6c06b907485c30afc1a681cd0b96005c0fa881505c21e243d6880d0d8a592431d42e18b96178c2cc857905c245e42878c8b20bd0b862e585791aee35cc3cb87b305c20e54224833118390afe1a182bf174207341a680170f46172c2db8579071a2e6c01e8b99171e11248718944871b13bc7df4343869a073415f8ba1173a15fc1a18b8e807b1c3401e42bf869a073445988cb210644e445988cf11ea470462e41b38b7606ca0e6c1f5057e073440a8333982a31a41068bc0857f07340fa80170f5a52f45a687891722205440886a5182a0fdc2d88a370a3a21920e6c1f5069a2e440c58c6d0f461f7c45587350b6e14743c388b3020a0b842ce88cb119e234c7e38441210623d46338801100a0afc2fd89c30d621c240e68c6910c6262c1c6833308190d362608017869a005c5c940ab8cd25cb48988f3e802f0d345cf81f5002e0e3c2e5834d076a2e64224834d015607d400b85e3102a0fc45c583db203a46ac4ee846308c241dc812807700f610c40f090210bea3db21dac34d015620548d88b8b170a0fdca0d438f83ea2e441a6c34d071e02ac40a8a02871f0d3463c81f5002e16f405588152d42486460b8b4f18ea1b5c5048bc2869b0d340fa8017071e172c055881507e246f41da8c9d243232845e783a7072640021dac0170b96035c6a79024871f07d4635834d83ea13c400b40ab81562e4c0558b9f015607d400b85bd174222ac5c8913912c2257c4b288cf103a208c9638b97129e2e6c1a68b9d0eea15fc18385fb02e629321a6d1ef0efe239a1a1c5bb140106ce274886d231502ae0d981f5002e22acabd834318be31e463b85bd01560c1a1a1c1b32af607d400b834318d6328489c877b0afe25844768dcf179d0d0e2de878125f6254c4a688ed210644e4634857f1b9e2f02170c8b3263a430a15fd195227231920d9c1b3237a07d400b82e10b6e0afa170cc7b18f2305c3c089a2857f07d40d9801711560afc1708c6b0c3644e2170c7a325f625348419139100a274c60a42bf83ea0f4400b41b383ea005c2db81b3081e09e40fa80171156571c1e482e10ec61da4b3983cf057e27441a1834d18d6325c6ed83b50cc61bc490b434d8f024bec1a6894d2a9e319a1a1cc6d194a326464f87810e0613bc50d92ab1a510b863d79055081e538c2f195c714860d0c36d903e836707d400b88ab0b6e0b840d982bf98f631e46398d4d25f506ce0fa80170b6e06cc45582bf071e4bec4aa894d234e420c5b18c6d17a22d744c48c98857f22ac1e88b6b12be207497d8c6b057e2d6a1e8d03319490ed66528bcf191e1f7c3d1832f0c2a0e521c7c58519490b860fa80171156178c3d7861d156e1d84b2483bb0d3a4f3cb6287d483eb07d4170838f102a3cd21c7c1f505c20e3c63b88d917860ed405a8c16876b0e4c1e98ba307f21d3444b849518e50e3e0fa9513076a07d4170835f08264ddc1f6838e876b07d417083d1076a07d41e8853f06be0b8422d8a350de61c6c24f8c0b0da209d42b986dd0aaa1fca2b9c77b0cd227c44a088cd1165116e0fa83d1146a1bcc92f871b093e1b4413a91cc876b0d7c5e6832f0ae62c3c1ee88151842098c22d83b507ee544a2b9cbcd0a7e30841e9845b17464f6c5ac445b88b6225a29fc4130ae61da496843d183ea0d7c2db81f505c20f445ce8b9f07662e142b996a717162cc41ed8ba3233e4d421e8c2e107a2280c1e882e103ea0d7c11084f18b6e40ca22ac77b1b9d0f4605a81f486bf02d400942e1a20207d622a871106be07d417085e3093e15544e683d10dd6166451f86230a7e173462784f11609188e6ba86d104fe0fb48128621a6ee28f45c5453f96263174278c0971c1111560fa82e10bc60d7c2cc8a3f20d655ec2e68c4f18ea2c1427a809720c2562470443d183ea0b841af83f513260e3e2f18599147e409a1afc2e103ea0d7c1c78455126a178c24f97410b3228fc83585cd18ee0f445c9435f871e07d417085e3093e13c422a97410a7e0d7c5d68b8d03fe2e1a1afc49f2e82178c278835f07a31e641e8435f893e5d042f184f1187a2dd41af8e9889e313c4ba8438faaf607d6170838f03e9187e374862c8bbf46f45c583db173d0f4660b8e99169d0e3e24f85550e220e3c3c486eb0c561db436883d10e22127c2aa87890eda1bac36882750fe515067fd851b9fae403c7348ce51e3907d60fa82e10a82115428d85df18ea2e4c5828c1726ee293a2efc3ed0bc6173429f871f23e6590c9de847d195e193c0878d188a371e242f993a72c8e103c28d87670ed616c4b24861f0bbe2e4a30fc61f160a313c63a8dd3169d187e3ef87a30b9a187c5e5810511661e1c1978d412c75187e863861b88b625822a0c49f03ea0b8422a87892e8213c429f8c171726313c63a8b4f07a616ec37d840104ce2144082878710061d3c3cb887d1196248c4cc85411d3a509a29fc5b70a7e177e5cd8fbd171d) (ReplayFast.packedGroup 6 0x74c1948611068a012406e81231daa096c24582250b023bd4269842f0a2653749054123868a0ca400b803503a6195c11d893d07e20fd41399677024606f44d283cd0ec647c21a2c3291f32005c01a81d30cae08ec49e892907ea094c8b790888653005c01a81d30cae1ec411d87470f121f4412d8581273d08ee00b823b0c5a184211dd403002e00d411d83a70f6224a412d87d10f121e02157c6db20c108ee9848034842f08ec6c041d3874e00d2085c3f10bbe042c37040558b0a55ea01ac0352e920154845801680ab0abc01a801703a625bc9ee82e106521ec43c482f1143e1f5437586ef2ade00fc10b80548653005c0e994a905c24f744b782af06525acc22194ed024620da194c1d3002e54149ee81b90c5d074e157801703a60ca432b92e31c15074e00b87b5033204840e98e0a8653005c14e8344855f0ca400b80350de60bc420682af071a5acc221843181be38aa206c017006a1bcc17882af2d6658a41a2c0170ed61db41dd42af855e0ca6ba48034863b1ec42c69330855f00d49b58017006a1bcc17882af2466127c7b942f18f621e24266803f0fa90abe00b829d2dbe4e5cabd83331e6a174431d429da1924dbc087807b0c5d0a261c48fc083ef07dc9898f3083ef05840bb8dbc83a70fb431086711111060e2188b8e814f3d9c79d815f1bd1015622a8288806b029c01a840d00a9029e00b8035014e0ca407285df07e2432471586e0814f00d486483f10fb500d600b910703060fc4194803505e20fd4a4480a70c06005c2b6804f0c460d1415785f3211228e4b9e81f6814f0ca40c1801707e200d405393d105c21cf2053c329014e0fd418e8017006a039414e910703a6180c302856d13fa2fbc84440a7814e0bc431c40a7802e0a7401a86030ada181484480a70c5d0bc6a548035802e0ca40df90ad01b600d214ec01706520a7432b86f521b251dc3a6429d802e510419482f1053a5224221c0170d3a1db41a6429d88860b84194947712de039400b829d002e51042ef877a88870bc4194844307ea0ab47054443ac6624f2178c329297e005c194844307ea06fc18b936f024215b43b282f10a91110e00b832926de04842b687650f6e110c2ef899313fe09cc32d8b7688873dbc3a790048653005c88380550eae0fc4194840d837217ca194c32900aa103430286030eae0fc41fa8273002e0ec40ea81d30ada110c3de869d0ada18bc51884811b511ef6a54805488871bb422187408eaf01540c181b90eae43243708329802e10343de805483071fdc4014181865220240c181811b45200e88380168c73200c31c816f03023a0a3fbc7f7081a015400b86030ada013c69a48099be605fc75948039e823acc0b490288fef177c02a8017081a1ef4a5486e08f7b075471542d799422e7c1c98bce80ab005c20687bd07e20b5c02a90b30c5a382a02ac017081a1ef41f882d70fee382c3b5862d024a184402a908b034a500c91447f7802e10343de83f105ae06fca018e0a85af04843b495c705ad1ef600b87bd081a1fdc444899304e60f2c3b4876f242234d23fbc0172cce0b5a3dec7bd0bbe103400b8889219204849b781c1037e1ed430893a101ba43249b786110ada11f428947bd8f7a43243edc5df11111ef62068017037e500c49e812126de1edc308856d0a16252a3c0c5c902e91dee8159005002e1db6324957b0ba2422c0d2476ba2923d9a3abc5df26da264a3a7d02b204e17b4324474d8b922b6a3a3c5c910e1189e4d681671e610b5e864810f0c4e4dbc090944305ae15b23a1d041207617ac81b473582c23a0a38cc7f50d824222385c5eb0db71c8c83646399d9a3d4c0b390288a7f1b6c7fa44f18c7213c222ec53f1b910b5e3db845c810302047f58fb905ae391a37ac03f21b11b6e7f88e471fda386479b46cd8d8647ea362c71126ce1cfa359ce6d02ba3b62358c46b08e2411a335cf4f02be382214ec9d9283e19aa0fbc29d054e0efc0fb8e568d4b07c4b484683907a01ba338c10f021a01cca9b466d81c657e2335c56f0c461dbc36646578f620482327d57b0ba20692324cc83293a2e52317c5230ada15bc3db894a8a9304342a4810e85a30b2c168462d9b824ea2313d0c9037d0d46809835129410ade15282b70da1149e82c8c9a868b149c1a280fe8c471d743b0856e8c3712f49c9459d966a2ea45ac44f184de13c415e45858f32451a2c0c123074915ce79281691d151556317899685330a6432a86288a7f14fc6cf815f1cf914fe0b8815d1b6d13c6995910f05ed13069e0910f224912563428ec8838f10640e3445b9ed23cf40ae8eac83ef0af486d81f685a30b4471c445798420e4c5da4455991633ea218cc5907262efa0d2c1a518d10486087810d26de0482206d6fb002d0f462098894879340942a88f06876b3edc720438f902a004a1c6d0c9029e38940e3434d9d563cec0b28de8868701d46f2410b829e042a0acc1590b350c0638995da85c30194b2d42d5ac1a442a15fc94511ba0732148c581012e2c820faccaf2aed07363d39116802f0d3415f81cd002e07d490c8c7683eb005c40a81cd1689005e2f182bf039a005c0fa8c5f115631ec1708c770c5600f41e78c7306864d146278b050f421f7c3838b93092613a48c586e7012e22c445d9083117a58d443788090992097416a83f701422d3c8da87130606)))) (q (q (ReplayFast.packedGroup 6 0x1f646d281310e56268c34687312d8e1cdc3dc80050616265c2828461069e1d9c3b485e3016216bc91080d1113a382c30e80a70fca0144a6186b1048620a244ec0730e4e106cb02889c825304a4308852308a6256e14e884888a7001429183410b5e5cf436086c7217a19b4229856c911f1ec400287d506b6266a424ce0b0b5e038c65e4215824e0e5c013893d0b5e00143c5821522de0fd2214c42912b504a62f180b1111e04a42d888d910b6256c4a690831a8e2122447c5e301620676447818c8253178c0588ab10c22067415d85e30162063498681288e4f16bc910818e840f31ec2ec8c6c833b178c0588ab12af6178c058820708364e9c3ab89e30339081e30885e30162141c28084a3147234d456b93a70eae107c3b087670a56278caad871f00da0d3c3e8802d031e4e441fa825b040e1c9c98b41298252382c01093a8803b28d400e49d1946a4fda310ca350c4119b651a866c868b28d41a242b7946a0ada189ca350625272e51a8d668fe728d43f94771946a1dc2397ca350e5d09de51a8276937f28d4a8d49bb946a57e2179ca3505e526de51a9686936b28d4a034103946a040a4d9ca35209526c651a8e4e935f28d47544651946a1942041ca350105196651a8658853728d414d49ad946a3caa3c7ca350f1d131e51a84c6934728d4843499b946a58da1cbca35072d11be51a846e933328d4b244995946a56ba046ca3501190dae51a836a8f2b28d43ca44cf946a133a4c6ca352a75262e51a94fc930b28d4a404983946a50124beca35281125de51a940a92cb28d49c04941946a4e2a49fca35210103e651a80f8926728d487c46d1946a1b42497c75519d924b63d8834e92530f6c6104923880a2f4238cc719223a25422c2c5851061239e4738ac4921f581445e49099042314a483c3fb283502e61f9921480e71d5c0d8819d025e04b401080730171239e5618ac7157e0dfc53e48ddac2610f246cc75915c92356221876a8947009401584a303b921ee086810f005221ea3a5c21f1df11d1624f962c86df0f6c1b787450e965c1243dc07b08711d6643d8bca870f1d641c348d18bba317a1e2caa1155e2a8c1e28aac919b500c04e809f031e00840398128918715ecb0e810108b922f652d83e3155d22ee33195ea8f1b1bb4137831723661e3243ecc79179e3bcc64b8c6b0a3a491498a477b957a299c53a8a8d156a10043bd40f7946a0fd443e92cb01ee10ac49e8343210d228e24986e30fba2684b1a861515b10d564aa88b706a9227651a800529860e5ca31812f00f24372070ca352806038404e874121a20bea43ec6c9140e59ca3cdd2a70a9a1e6a1bfc7752e5a254c47687dd0df219a41bf89c08f371e6c43e488f828e1f6a07bd2cb26e603dc930842a91133874adb48878bc602c44dd80128f7f433451a80db0f7d220ea61810f021a01cc010852b274e02e40c7487d8df25c2a0cdc87d1c5e066c0cb8e1e90fb3c547c3487b955644ec4a6908321764cec4838a3090ef148c3ab486f87e6263c725486d820a2e72434c49f2cd90c5676f818f147247dc5bd8b61062921961ed8c1e90c71d5c26b485ba38a1576545855d14f1212637d9473109244aa428c5dd240d1d366a581938476064c70544f389e62c12217cccd09d633da0d7c1950e9a06bc7a28ed6833b06540d78f45033a10ba424c7a314fd20de51a87c506d520c65688bcb15ca506c54b482f87e200d2414c8e512fa49e2127c24f1b252096898962a902f2fac5d5839319e92026451939917d1200e54c83fd150914a62ee85db17c109ae24f93a709be4d9c29486c904d51fde0ce81ae8fb71d5c70547bd955a15ec55147998bb610245e1478194720d041f8477b8662433a215c76308551db655783e114e51d962ef845a8e9f1d3c55e4757a8061d5a135c1f704d51d5e0c7812d2c9604ba3a7cadf11922bb218ec5cd24610bc618e82f0864b1cdc19245098b8614223a6c19119b510b6291842c8e6b04dc39a47478b9e4bd239ec33d1b0d0e1e3d383868a8b1d842a2442d885a33ca227c46b089d1cd611c90c08e3317647d246f588063eea36dc1b726190f661ec95be807f163401f4671802e075a00fc01f00ce0422070c0e1210d07fe56381ff14f919ae38782248cb752347054657a61a382a31dc83f00dd18b64038aac8c4f302463440ab8eea02aa310c72d23910a268848383051107fe54781ff159516162c28b49179518763358f888b0b2f2c95d8a968b0329e44128a8a8a93029c221ca73155a0e4c53c442f9dc6369c0af8ed6881b10343cf87a515d51036542879915110ed666e8f4e803b008c00e802104ea223a1c6c47d14890d16376870f2bf2038ca48432989ee042a168cfc9246e3c2a11dc8890c4e1cd474b422795ce2b941838ac4844b1d049fa873e83ef187424f935a83a701d403c94968247000406b410b9c223e440af8f58806b07dc1134017802e00d4091815503a6042c16889a51da9042e00b81d30f6200d4091815504760b442c681d5044a012c09281b9036e269451791f10ec64dfc08542d1806a5694091423b802e10c409142258f6215b4311856f009e2d1c2a241bd85a20ed2091c0350246005c0de858d074d06f600b8035024606f41d3803f0f9a1c620dec01703a6195c091858d007e1d32091c017006a048c12b85812cea0e9a091c035002e) (ReplayFast.packedGroup 6 0x134305408fa58a023c05f4351ab26222c356431f802e1fec009431586be02c2005c0c90976002a16cc77528d108a636682fa840f013416c80d70452081c55542d9812a1f8c103804d0b6208a420682d9156223646a3842885b31f8c42d88548557403c7b381971e01081e04a82ab009a39d430082070b262b5c7058a0713450aae0268229a5de0632103c153098e26b46d581f397de16ba0d7c1f30cd50256026858d0fc6221c026858d012a06bc300822925de035c5e88c7b1562045c103841f15ad081e1558207031d0aae26387c3062908a62d8877f0452351c75242298b621dfcb96894d210608a49fc8a7884534bbc0c68a7e840f500c4544095835e0254026858d0fc6221c1d88a310b1a15dc977820722024ac49248c75179608a45378ac515c2262488e81cc845345d45e542078eb2327a0d7c04d0b1a1f8c443804d040e4ac43f182290b1a4ac4977841b05561f8c0d7885a840f01342c687e3110e0f1402687e3040e08a6114956123524712114c41b0b1a4bbc11482ab81c22ac2114d1a90ab9081e04a804d0b1a081c2d882291f4210a2114c04d0836163455892ef01c1081e20d92ef0fc6283c0708830838b09047d34095812a0fbc4e186870f5e0134300858d0b2a165ca3887410dda22e421284fd04524d9c6da41958e2244f2070c1950fee06ba04ac0e115ae02520e0caa114ca29e45548aa30f0a2ac2070c04d0b1a165c2ca80e1084a025490c86010fc6107c69a85fd000a07145f785af0ece179c0e041c58f8609640e0c9b5037d038604a8ad7009a165c30087410f86262c2c692190fc6221c3668a07083e57140708e0a81a303441034095809a16542c680950c96128c22f4095809a163490c85970b2a18043f185b109ca0aac18f8425041202545f795fd2bea1f8c4c78303038a1f3418985e7038221bc25183ff05b2568c80a41c59b1216ba04ac7e3131e4864331868d0d321f243e787c304b226d44c5886f038a39541ff80948557013430085950b2e4864272858d0e821a643e487c3136a262c7cd94470e821f3c34c86630d9a1f8c90c85b1055624dc1ff835107e21ffcb7a93c312ca21dc8e2809486a31f3c90c8cc107fe1f3c1a0922712f50aaea1a86630fc60fcc4c782b1055639543bf87eb12aa469c25990ef06a246a48f344e5883610643898937084a1d043668da501c2590204ac77b012a232454a40958efe1dec4648ac1012a29b2259cc911192317222ec005271911666058c9487931bb4499434f9006100ca7c8a98868b10ac1bb4301a07240bc29c8eb6850f24dc4ca9221236d08565a18b35041a2d62094ccc914f101362e3804c811f023c368410b850e304a083d24d002d03de1828b4281731c3c1a296da814f0cc408294a680f31474330404d809a01cc40a85e30026338400b40738c22013495885b101ee5b7c251846300e6029c286870f243245e48b089a30ece105c2d786cf244201e439391c50ee60f24180821480f34c34096812f017201e40138317045a460a053c5b1078a0aecb6f92b10d6e0d3c096876724821c7439385af07ee1dcc41881290d82309c085866d014e506c542407389464ac4b6f8463230209fc69a8a39079e01cc286850b0e1e48648bc843913461d743b385af0d8212942598aa30cb6116403c822f08c608546a88549020e0db47ed445994aa520c22c8ab515a629fc5678a6b11fe2b3222cc215155e1164272421588ba085426b4459821e581422c8953119e230a272ca7115c62b1c55c8ae9150a453c47d898889675b7c32d872680e748d4b6f92b109ca0aec096818f09662abc0398aad0af64f5c83544b3a5621eb492386bf0d8e16bc3b0955b1a861f449f58915134a4fc493443c9927612cc1e443c58f5a1ada1a7d235057604b40c785850ebe1dcc6e2812911ce042c1a783db0a12099c0718cbd2b122674a6c8955129a16bc24590bb0ec20dc45d188a314f50d3e3b9810b07b614244a9894d119e42ec4618c4682532a6c574820d150d042e53b8c1d06fe2a62053c1290c3a00d405383f107e61eec96d869b02150c061f8878d07e501ce55a8ad300e62b4210ac54f0a9a1acc6b640f7ae6a0132039ceb9159d013602685e3078a02c2026c04d155e03dc308852300e61c9a07bc0f70a2601345578ca10b0241ac2bd8c7881ef0d3c30885231bae59dc23e94c3042a143407b892d06010d3e308804d0a260d3c55788510a0e140444188628a0300141d185008a0f04b43ab84d70e4e1d9c4c5450190a21f543d7887c869f013455786110a0e14041a788830fb50d3e1d9834e8b03176c63c4513809a329210ac52321160aec289899d185201d410a445387de252a1e2c61108a6005a026c04d0c22148c4ad861108a6013207bc92d01ed0c061f885af197a24f207bcad7129603dc20f8687135501362f180b1009904a67058d510069013602686110252141418085b1033a16942c08d35079e0f122d2c7bd20d516063b985d703fd0c06026957a81a3176c4684073a9862122026c5e30162034430881290a0a142c286804d0fb24c242d283f1083602e40398765060216022d2cad71a6a107c4d583f4809b1cac4d1804d1ade16941f8893c8b4b1f2c3e2827f13a2169451c8cf0809b1cac39887372ab616bc3679221105e2b5c07b841f2966013415e40d18c2204a4286850b03de)) (q (ReplayFast.packedGroup 6 0x145258cf0822b19941d440b5a20202d4919835e816b079ca8984152562439c91980b5179e2cd45e68261179102d691980d72562544c20a80b516b6328463c8c97043e19a42bf8fd32e3641b205ad2332a2610541fb81e7016a04542d8926e822b0cd49588115192a113c5aa4115822a31dc8758b4e822b1b5c19a80d725620dfc5ac8533043e2e74165811517ba1a6c4468a510a9e41b208ac84f25b6198cb8d8115111a3f5c2a98fcc8597149c29f41e7816a0b2c0f392b12466308c5da8c21062a30741bf8c1683cf0b2ca89841507ee02d43d68c2316860b7457f81e718361b5c5a18bb52232503460e89552226594a18ac0b50b7a308a0f3c30504be02d45da8c230e361df44398c1d0b7a079a16ec0b5182602d41659513082a2d0c37f8c230dae2ed42dc84f5062a307416e87250cc64534427801685bb249c4929123103a569c69e82dd1836198c4eb431589ea16e45a186ff0dae1c6c88f8c1b258e25544a988ef119e1c94331933d20f6305a184c7ad267a035c3eb42cba2020b2c00b80b518420c2460e87b3297a2d0c8d883f70eea1c6c18a85c32d92079c0158c1315fe584c5b28c1a861302d45da83150b865a6c4e0821f16850b2e05a8c2284c319a437f86d70eea19844e0972d16e24a9c02282cb0436254c184857f0b0e098447689bd11fa5932330c76713f5196e5c98bc3072631da30ec04f0946118a30dc7872cf517862d585a90d8e37b22b5c7091a150076376801d0fe512ce2ee8707014a12ca2a6d1ab27be1f4227dc4a709f506467b38f3b0322403a2a4cc8d172e0e4c5e3453f86460052271c03f111d121e17689ca88f715242b292ee889f1b5c3ba83db05070a0c3f343898a9a4ca218fc7b105e200fc291856b2b56252a0a0d2250029047e23a93fa814308e41c29254813f541c01f90c4803f2fbc5954015803e3d8c00a809e803f02847fb81c9003e1f948f094e10f1e008403b809a81f350049c940a18cc2005400f8ffb0bda2a9200acf37002a3d8c8b686b3014200540df94c3254a00567fd831f1dfe113c0c5801f02823fdc0ab8f3701e611ec723804901b200540dd8d7d00fe3fd47f58ff1090a154c7f69517114a210c08c8939023e3f74751838927fe36347dc8027131a03e4a4787b70b3111ee0a08ff7063e3bfc00f847b0a8e154c7f8847f209111ee05081411fee062c23d8489090a11fc29f447b863e3bfc79b80f302823fdc0ab844f0316007c23d807f2ade03047fa84bd272620cc41e811b127204dc7518fdd27fe2634a63447b863e3bfc79b80f30316007c02780651fe2130c23d883f09c64f8c7ee447b906a22b4a8f94f3094237847fa847b1fd9050679b831f1dfe062c00f84871fea007c9ee8d170281121e2a785eb213d113e243844f1ec5138e18f8eff026e062c08d85531ff5121e8cb807500fa007c3258e2b1fea01a42fa8ea71fed11ee00f909924c61c4432d444f803e25ba0a0c01f0c96050221fc349002d0c7e00f814903c2014c06f8140813f007c0ed405381ea4ffa00fc053220e007c77f8053013e3fdc0a6804b0256009c6b0409f803e3bfc04f94c31d450c3e245843e813f014c29b8ff880b7091c6c0405380a63fdc301801f1dfe530c9524053803e3bfc0258577009a18147fa84751ff6014c06f940300a2391c78984bd1e6e02140d380a9106654b404f802127fe3a8c30e8033027e3f740b38fe10566282c415405382821ab400fc11100b63d8c3588661003e3fd43008ffb1fee153c026804909c606fc4bc401f80a60c3c02d86b1003e0132029c31f1c8e0c3c02d8f6302a63fec79b84bd2746151c2a98ff129c2131c23f8053005253ea18fd40300b61f92187cea300b647747b1405b8d6e3fd479b80f300b6180c7fd8ff70346153c037883f106a0c7c751830f02ca3784a9680872772377a18fc05b0c063fdc7fd854f1e6e03cc0d1806f107e20d42f186b71fea053c00f8d971bc247e418f80d90c36391a18fc4750272010c2a7806f10724fec119883f118e238418f84a71fda11ec8c28ff11ffa12e4337844e863f08cca8484ff1fe219ec4fe8ffc80b7121c751814f1ff23cdc35b8ff50bc63fec0b68de101be1c9c02d854728063fe479b8e470bc21ff418f81d68e4f3fd425e86b280b7068c079954511d223ac41e88350236016ca7786b2890f3fe479b86b71fea3fec0d184871fe212e42a99545114224e2243c1012772121a35bc6070c0a3fdc7fc86b70a6a3fb235bc605184e16aa358c6b11ec51acea018e468d633fe40b18f368d5b530c77f46619ff6064479b465b81c6268a325d3a92b12421452286ed003918760aa80df1d463cdc0b48ff92d8a180c0eb8017061e026c01288dd013d182e12d89fc8bcf224c71045c59c1e37342f68e088b4b1c4c52a84250e7d1616286949088a716343d8858523e21d842d287d902aa00142b595ab2a42114a2d2c58d0f6216148f887612c3214222c9c5dd0b01161634b86871296375a2c0c9691dd614e482b43fba1fa10241fd8c248abb0e3c18f452d891a01fc12d852c8a9b1b1c92345499306475a28bc5170259144e2c680d68a130134306450781f23e52280cfa9137d13963ba85c52631138e02592028993260c09744ab88664ee4255849109c63e7c26d44b38992230441344298f62266a206c3e7002d0c7e18f80b0817f) (q (ReplayFast.packedGroup 6 0x186b5c8c270906437c28893b905c5011e2f580688023178c00b92ff0025002600485e30c0600442ae92ef002300243019106801305240668009002204949174011801212245298f41019a15942b18547029240ac09381b70372393480b820100224ffc75940119c9a062c0738489203e04040238015018e0044236902d0a5a005a023d01f04ae1c9c7af912903ba197c802902d1f8619341c08b88802300cc72680850466011c05480f910660044415813d200a096c12b824d205a06f44308fc280133d040668563203e151c815902308d200240c581b71c9a032470c80f920321084ad14009a05603342b1901f204612e423480470abe15942a3814923ae11ec986802901f60014759803301663c9c00a80d50012406425088a501ea077c802807100c103d601989770f9a354c8028061827a0182004c485298a00242d140b3a056407c81184b91e82405cb5983c7035202cc07a952509b903d65088acb07fa2a3a066c14902563d0406680f524e63aca100d02b096a130c51d901e819b037c0a481e080e3401411c8243048e08fc02d8fc31fc240b47d382a12031016e802823f00e23e9a018c0e70a321c84a018df30062134c80f902b0aa6135402184b501e6068c08d8841107e21e445684a120320804802828f0e5e005412080cd202e016c179873120590a3e25a84d3203e40ac2a980f30346046c41f88ad0942406442088790e42500c0dd901704823454816846d08961084a6c42419be600c400a80cd048636b402d8311069240b43f2828e84031d640cd902d002a0914502413fa8063932038d0050472090c1238fc31fc21944816404588fe41242b18f090a8e055c268902b0bea35f46f980e701b2408c72696ad097a547c419883d1272131c759402fa04637cc067815501ca00bc816860b0e6e1c9c80f9019204e129c33f902a805f229c8118df3019e066c0aa80451f4e109c01790271d665394a608f08808b095c3458eb306d24a2a017c8a7019e066c23280e50482109c813813f29ca528c03882011e123934022901f1f860ba4017442788ca11fc242901f2032108c253843685cf11ac238901f084e4062150c4330e4e5ae4393902701ca09440a780f5228a16e47848f4128ce407c81182e905ce154472680eb1c3107b60f682a1196d077612881dc8b3f0da498444e18f5e1edc2cf41d183a25802226d3bf09c211322cdc6051a2d13462cd87b10b4511362a8844c81c7038c03341f1884e134431895350caa07c485e86d083a3238c0e847e7849607723f2d57d00564eea07cc4c301f10cae87a832a83b331bc2ed8c8682e704cc019804308d655fa05dcaa502e6076c05d897a82e7076c5529403036102ee98680e103b2036405d416782ce05840b98e788fb7029463043878ea2005a16fc2df022e176422483868faf1b6441291a485770aecb2f46b981e63ce2334d1650d7118a6302804c8c230fac3154487a6de52a43084461a6b254ac0df428b851651b20ced60d2bb9051ea3292ef1f0d02be38e924727b602bc61187d7033a1bac05c8d6315161c74920846103b6051c0c744618dd6121c179873e828f076c2a381471c1506766b187d70a8e06740ed939708c24ac49f68629116a2dda0cec1db18421f5c2a392b1183a19a40ce8a968e8b41b478f854f20e511860ed8e811f2102be61084610fae151c3ed8c150e3a20343d993db24de081c25186050e8a21a422f80af2bcd1f6e3ed9735185d1f6e9ed87d70a8e15fc59485cf151511863eb87db096a151c38e880d0f663074224905b08c246ac9ef9389217d1f6e3eb85d927b62a2a3ebd243182d1f262cc831c8e5327248634571a986131c087810d0ae201ec93545739eee46242b941679e4a059c74544af8baa4a020c2c26707a60cc40c2430391de22dc36c84af0e52024c181932c8f77236c0e642f381ba0bca1c4c7130c56018c1c483ec8f1b138c31547858d9a1d649d647818a46441c2d786010dbd1df636486c301ba24fa0f3c6030129012602481e6803b012400e477b8092355a296c0490a5902fe02480be8b4b01242d2477380922cea284c0490a11081e024820680e70124039404d8092013204ac04901291d96024878089470124251475f809233023acc04921550c9602483248eaf01246f741ef809207ba212c0490849082602482088bfb01242fe473d809242ba39bc0491af51cae0248e128a8b01242a2472780922602384c0491b491ae6024873c8d6f012456b46b380923582358c0491abd1ab60248d34877b01241de466f80922e0a1a0c0490681181e0248a548beb0124a7642c380920b0a13fc04904fd16e60248a408a6301248c242e1809228820eec0491431066e024893080ff01240ee402d809200b2033c04900fd019603290390bea40d2032c5ed0d71013e51f819a809725bc9ee86a280930194024804f009613744f440658096013c02492288097019c032804f009614c417085e30c0e18142b6855d03ad0b8617085318092012c2dc85308cc3104c00945b9809601240df4143826a050c78b4587a0d6427482d45158a2a2002050cfd9026e0282114c713045114fe2a88e60897738f425d8fce8a671dc4a8845278dc6251ca06444f8f5a4cc21d4c5230f6200221bfce4509763fca1afc323289a005218ac92919410b7696383db183509868a187e883cf) (ReplayFast.packedGroup 6 0x36c4674411b9a1e3ffc69141198c02046430180950aee114c44384d72bea2334a23874115aa2b7455d86631ffd046626389ad0f8607ca088c2070c1d03e63328d5c81df0ff419a87a506a1037622484c5131103567ba8ee30aa23dc2069c7ad04d103361918140819733c43e38378819350d4b548740818f1d8c3e9405f82aa017a062c4f318e9030e2df8526816b422c13540b382ce116a054c0170ed9021e1c38068810b1c8405a40838c0218a2037c2b7056901860a5808280bf055ca78405d9f46410202dc28905a1016639385b90c11014e2ed8586808f1a4c3ec4025a8063d4c0bc80251b8e03640a795ce806f20e408f4025a07a371c0bc8e0d02d60094023834906da0d9c7d9900d0db63c641c1900d047e036408880f303420464aa58d711082217c42b803707323f5411a937903ca0b14140832720e1011e0a780d90ce101163d8803f0fa900de01393fe806b16a43b3897c806303640db9514805f0d0c0eb4011805e00440298f6e802300bc01a8e4d0192408c0608011204e00c47598537205218140304035805e030401a8087013500d601886e0805f0044813802f006a032c8114035806a00bc2f18011204e00c481585ed01523dba01ac02f0bc60044813902b0bd6408c01a846508d6011cab440358022409c017902b0bd6408c06e85ed1ede002429d85e31e1200c475981330066010cb5c848329b200d4ab493b90842206c25a953d203d00d6241823300b60554033402f8022002429d8059008a00dc008902700123c240188eb301de5ae429b9029006a01bc470883f100e0134302902b00ba00bc726405d80623acc0048f090b1202ca017d0f7280640b40178245002900d600480351e11016601b8011204e002478480311d6603bc099803300860162022c0370022409c0048f0900623acc07781330066010c0228059903620e40378035806a40aa022c0110062016cb5c40378022409c0048f0900623acc077813300be11d4238847908d60b9c8119019205a407c11d8759200a00dc08e884111224eec3268583073500de0048f09070a07c47e14011802200da01ac1a31e8100460088603006218e2008c0091e12004402280351edd011609d80118022002478480311d660114242847f203e016449c85532055016680c902300123c2441f88ad2a2e40aa022c0112046002478480311d6603bc0998033008600dc0ab90490b46151c3dc811b108220fc448805d200a016439a8fc30fce005406a8243105a11a480f896f008901760048f0900623acc09980330086066c3e78015205a035423b85e880b30d240048f0900623acc09980330086401432681dd002a0354121882d2a7e11dc80c87e52059002e234800a806f3d047b7803102ba3aca008c4891e8200c40088eb2806b065c81540319e8200960048f09004a068c815402580123c24079803500ba408c07380252c5e002478480d3204d00960129027006a0174ab79022804b00d402e9023004a166c814402580123c2409c80251c9a0334a018df3006205b4814403180ba408c241803501ce0024784860500621442012c0091e1203cc01a805d2046039c0a78085006e016406180c71be63f842dc80c52032120c9d4806726c2074c012884f0875031602e9023006a053c2dc902d1082224441d80091e1203147e180f9203e11f40cd9005070a0e7207cc6470899031601a805d2046039c0a780091e12010c894824b08fa407c211844d103219140f1822b05d6196201bc08500123c2409c883f106a20ec079803500ba408c073814f0086535c16280c51fc216e481694e51f4e0944033848308fa406480f80370846113410b88190c8a3f0c0f1822a818b00247848139106a00d402e902301ce053c02191c31f860c3c8168479048a5394a6d94a31f4e40641058df280bb00d402e8f410182036472680c5204e0024784819f01e640ac29d84bd214e01ba062c03500ba037c6f980771e8205b4062902880bb017401a807180e203d64d685a880e3053ca4f405d80123c247a080f30086409c09c847500ba01c46f993fb107240ac29d81a300dd034e29d806e80bb01746f980719b2e00d202ec233006a053c02e84a7203221ec02d853106d20714816405d80ba409c23a80091e123d04079807101a613fc815853b118a068c34140d3806a053c9ec4071806a053c9ec805d204e11d40048f091e8203cc01a814f205614ec0d186b900de19ec41f93ff205a231c038860b2a12407a066c5352031032e2f5902a818b053c30180c4806b3dbc81580350bc617bc2f69023204e12243c740c589a2131a01ac0091e123dbc8158197006a2a940628f65190601a43d884c6806b03140a980091e123dbc8158197006a151c08484c7005203b47a085612932058c80f883f205222b430095a32046406425c9528806b0314815815300123c247b781970212131c014802101da032c80f8553006a52649d4883f2b46408c45695172031032e23f84e12409031628480090a76409c7848f6f2056065c09a8aa500d215b4062902308fa55ac32590191be611c406581d0818b0024784902b032e409c29d813501a611d40e840b3a772407a004d4c3001208ea029c0cb018a04fc6f9400980a600247598f41086249ca023c4d3203d0046325927280134d7c0049027205606dc0dc948d0022011c81180a981ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac455685470036166418e8aa480372ab42bd851d15622abc3d1811901fe175c5508a9f247257ac4aa8953129a198c8d388cf11b623b48418127138a58743e08aab0866091c3cd912d15521c5c9d387610ece19041b8925d0cba110412485590692006a08ccaad18722a9a07fc0ff15621e8c2a38aaf02322ab408d8a9f0f7a22ec093c51d0a7a58742198499000a0414539411b9196233c8418953255904662a3868d23de1364084843325322a7c550857713862aa496a931d0399042600c87d881ff2ac45578aab12d6379a068c3cf238a26e40544095909a52ec17686ed08dd014600b81db2e9200ce087805d002e075caf495430bea00bcaee80d9069a02540198051034e1a72060c16d02d2368a028ce1702ca362a019c0150486039c94280d900a2030400b81db0bc63a0c7148dbd006605f409e817f0022371c1f883f5283a09cc34e8f4f097a11d452484fb0e4236a47a489030c6a1bc415e40c9834e068c71140a3833e39a204ac0170885017600b81d7005e017404a941d0bc1025672987d90f164864958944e80bb043c04a801703ae00bc02e87d90022028c3c490d50c561f543d7944e81471ab42ef405d805e0254aad87d90856005caee95e903b6550c0eb85f501b2039c06880ff07e20fd4139805d0f16028c20f83cc81470fd407380d9126e513c876837d22de16ba02ec7d90cc6556c1f883f504e61ee40608397008a1f543d789970192513c37882bd0ca60174aef82fa80bb107c02e8b35178629e45e880a3179103263ec8663288e1b1449b80c927be107c0e08109060216042058409166d03fe3c487d50fb21ebc2e387892daa49fca2740d1805e025400b81db02321f6421581d701b257742e383f107ea03444868453075259f4a27937f21da107a068c01703b604642e3802f012a1f640eb80e701b257a4aa185f52bba04b407f8ab1016a034207fc7d901ce036405a83f107ea09cc00b955b0856036408d82bd024e107c07f84a30b5e1b1c25282fb0d4a00b2093c4f10982049c040805b14c1049e3cc82d10a51046e36085ae8233025400b81d701ce18240ed4095802e075c07380d92bd2550c2fa81db2bba507408781190236106c20f83b104f206041fa8095077e36ec5188da912ca16ac2d6852b0d8e12948b782fb03d600b208dc017283a060408c86b707e1046600b941d2495044e35f8a9c805f005c01740a18e8a3c7c05090108207326c51890be80cb095416140598b864822029c0651eea28cc7bc403988a600643ec86970d321d5c9af868d286a1a1c331842b023657743968733029e093c1bc837703f207b41e782a70c425834a10803900b20fdc20d894107ce0654029874f024e348c597881f199d014e08180530b26044c3bf82b111924554673411399d2207c58f405380a6313a081c103189e2acc2eb85868207040c9148ac0820710d446489691591036e5538aaf11922a7a02cc02300b102de1fd8a7880b309dc17c40198a12114c00c850500b2039406c849c80b31c4428281550e12075c5f791690231006628480db0032055438488f10c0a07ca020c4530bc6221c05b862a8033142406d80e503aa036400c84530a1218143a0868727be149200cc1030a12039406c80db0c0a016411487410f96075422987c50a021ee4343899727be030490c80190226034402086630bc6415c2f38eeb027204d409d813f06fe05cc11b84ba827f3fbc8298fcb046e11d4472413b8e0611244a88e5b224606ac4b08d0a826b31ec43a8b5c8227486422980d10a12039406d86050e821f2c0ea84530f8a140434393df0b0e317a051c7a1081615ac4b191a71286244410d821d088a111c09a82cd0146044c77e41358a7e3882081c50901ca036406d860500b208a43a087cb03aa114c3e285010d0e4f7c90c813b020633bc0298cd08207040c5c095571a11040e20f85dd1c62267c51540598a12036c30280e50e821f2c0ea84530f8a1a1c9ef8663288e036403a80772432055400c811b0432389c08189a513ce0dec68d85a5079e0fdc36987f100b204d409dd229158504d6693874e80b301640938d2b1a1e33e438c8c10824f049c09a85d90b0104d619b8cb4824f0ce4627410998f631b45e887191931016602c8d270fda253484180d11d3e319202cd2090212258c3aa80591a0d04268f691a71286347c8cc8cc681b7036c286860881b714240aa870911e2049c2d34019803202fc286850b03de4c2200cc15108a6365c9848837220604246a883a128560da418580290c0e006421e874117de066c77495dd091e2214231401981b64a4400c8607023104ce37682c08257142c84884250b2e1f6202cd1b9125d007e2ca85970412114c3078059003d049e304850b0c1a1cf40cd889a823f2abc2df8a9e823b1f7c3d2897f21a5046e2d888df273504663a087390dda3ba2074c03b04a647bca8e861f01d2142c613898503de0a6c1084095812a16542cb81192bba0824afa80f510e1046604a859702321434384889b0b55046604a86df0b55036e38989ab0b0a1c2204ac5c7012902de2068012803f1d045f7801f084a4e3c06d84fd016e0fbc89b409588a6221c3018095023a046408d8c5a823b025490c845318f232942ed8aae8237114c3018095243218042ca85970aee1cac10486ed288e1d049058663023631e428e8fab1a3e) (ReplayFast.packedGroup 6 0x2a9c5ed908b154500ee1fb8715153e006408d811f155e56c44a988cf00361dfc3c586852be23bdc320933d0612092452d8aa306ca0d7452693c12d4a05744958a8a8073006c3d6811b155e006455595b112aa23bc45b85e3153e13d4371877f023e2aa450b86f90cc646fcba7803915421c6ca7584ab07ee3bdc52d8f1b0822049a01cc019153e046c55795b112aa23bc55486f92e9e285c8df8663116e006c37187dd023e030c24990b72c7210cc1428ef714b5006e00c811b155e2a7c556923b12a623b400d803915565a2c08c4039953e006408d8aaf155a48ec4aa88b7023e1b8c01c8aa1216e255c41185e30c5a13a42ff803b086a2a9c219895311da2204467877f0dd2018c8ec8663093218fc00281f9015205c41728a7280c72ab43cf8a7880735cd400dca9f0032046c5578aad0bc61dfc08f8ab100365ad401c403b953e006408d8aaf155a48ec4a988cf0bc61dfc061855b00732a8400fd6cf1545006654f811b155e1b8c3bf87dd023e00ec5538615086a0064556875316ca2aac00f86630cce2aa401c8ab1003648e46658aa312aa25340fc87b7267a22dc55084930e0e266c48b84b104ba1abc0498a5b0eca04ca01cc03b154e0064556801f0cce046200fc11b155e00ec5538677153d006654f803b154e10d4552811b155e1dfc08f806308a62a8c28e801f0cc648fc06d91990aee241400c88d30a860404068401f82362abc552806300722a8428281090e82079c00f4039954a018c2298aa300f22ac43d1803b154e046c08f8a9f0bae00e438687af0d0e235c2bb810880732a94031845300f212d401c81c080f34864031ca9f00762a9c08d8aaf1556018c5dd8aa080c700e45328aab0dfe2a7c01d8aa7086a046c557877f023e25d44b89101156246944858677199625544a9894d0cc619cc33a91bf116e23bc4679083267a13b4551851d0f462f6c2a189a7225a15f40f480f10696100419d4039953e00ec553843502362abc3bf87dd023e00e4539835714b602dc55580631542469433b89530cc646fc99e8a7900f22a8a05bc26f0e261bb424d84910da100e654f803b154e10d408d8aaf0efe047c01c8aa10926018c24d8a5b06aa4c62031ca9f00762a9c08d8aaf17762aaa01cc11b155e1dfc08f91011562018c19e827900722aac53c8ea507ee0f3201ccaa52202141449b8a5b016e0c6418d82e1007202fa05bc03b02362abc3a0866307c6036a031caa522022ac438f8a8b00c602dc18b85052b8902de558811b155e2a7c55591a5129a420c09440639516046c557877f023e03a201dcaa502362abc3bf811f0076018c545879101a602dc5509101093e2ac463180e994b614bc53c40b795161e440748aab02362abc54f80b7109e198c3eb40b781d22aac37e8a9f1516046c557877f023e296c4b98263139e25544a689a1217659e41fb931b016d03a637487130d1a1364074951d02561ce2069caa50076018c545879102362abc3bf811f14ca03fc52d80d3139e1ac422984d9129a2ac41ff8aa328a22a8207fc79102362abc3bf87dd12b24b6c4278aa92772198c6eb8a7915460cd428e87a881a72aac53280631516046c557877f023e2a7c52d89730a3e273a031c03b000a2a9408d8aaf0efe047c54f89712c0a0cf452d88bd263225544a988b710d6469c4678063155a034c532825f10b20a5c14a8aab03f208f4374826527e255342568aa90866198c30b870504da58fc4d0909281a70014b02833d00c6046c08f8aaf0efe2a7c37180d3154626c4b9e8ab1155201848aa40d382362abc3bf811f2302006a031c11b023e2abc3bf8a5b2632255443588bd153e10a40698a6500c629e2069c25f10b20a5c2f88aaa80c7018c551811b023e2abc3bf8ab101fe175c55084d915563a94030c3f70d6d00ee552811b14e6018455880d3015229e41978a79153e046c5578a9112a622044aa91a7020a1dfc3ee811f13220d640fc803b155657b475283811552454430d84411bae2a8a069c11b023e2abc54f877f2472254c4408aad14e65ca453c406194e6046c5578a9f00c21c748d2924712a629e455688812e510186532811b023e2abc54f92b1155204ec38d870f15422aac2758eb9155a1eb43c5851301a61f5434a80610e7a59dc0178206827745c44098aa307ee14745398a79065e046c557877f0fba4ac49238aa908865632093ca8b07b20cd453c4121921e02a2017c155005d046e0938121154615e454f85c102362aac36c84f51f7a2ac406b907515424404556923d13522a9c55486ef03ee09fc407411b8276048455185790bc6046c8bc8ab10b9a04f43e48aac827b1c443758aa30a3a2a7c3bd8503154e5b1c21a8fab209a198c0ac921c827704845518a9f0b821d9c09e813b155504f654f86d909ea3ef455887ad0f662ab44d48aa882774e9c08d41218242422c08d413989460122090ca9f155613d409c8a73020a04ec3da81210bc63b1c919850e827704e45398105153e2aac27a85e3053a422c4b3850f1d8904e654f8aab09ea1b640968aad13522aa43db8772825b1ec43b9411b95421bac08d8ab1025a237c315803d0b8e2aa45528a9f0f42174409a8aa30f1a0c7a09ac51d128a11242bc88be825b046c5588aad153e16cc093d7491549046e6b1944124322a943a492b11546172c55482bf153d04669588aa88037)) (q (ReplayFast.packedGroup 6 0x441a004c0090066008401687b522f2066436e402d80e6002401680bf2886183c2e3807b0b16148c2d7878117de109412c939c80f7162c29186ad274e42243c086c10d8e01ec2fe807d8aca1e52039c02d0042002401986dd0762422451884a51f1e3d5c0af80170776383cb0294c308c100e64c78038805b00b401080330a46441c2d7808d0c064e242b6848117de040c024c3b10db900b60048021288600cc291812503721adc25185af2e92530c252802d00921b7ca5b873b00bb1d7c00b40498d6e1b72010c00928861ec4859877300b9002629180090f6259dc859814925ba128c010804900b90026039930d0066148c88384a30b5e1b0436380090292180caf495dd08721cfc5e58c9b041a28c494340098a4601cc2d784a52e9202fc2b291d7027203ec03e937f07e2177c004407d8a4601cc2d784a5017e159409c83a72dbe00cc20d809b0762033a039c523274e01cc01980a100fa148c30785b10b8e02dc3da96d70f2a0ec41d380cf8d7628c480740b799362f2c20d820d14621ab41e7818d044d028603e80730137510420f80bf0b16163c2128780811b441c301862e80fb036c039d1070c0657a43174033806659dc3908523274e441c25185af2dbe020c36086c7094a01cc026858b0b1e3b7403e808d0e9a4dbc2638005085a1edcae9809b08e61efc0c783288137500c4db818f2c0a48a40ff408d8e4202347059403136e026c0c780751206584c1d588d4811b4dbc26380050f6e297203ec5230b5e441c3908073009a3b742c586c70d82020c9d380332cee06fca01807b08e6005c00283412e7a297203dc1bf215a0232039c5230b5e12943608721220e020c9d380332cee180ca9693b70c4615b4317910d2bb2439403d807d08ca01cc1d685550c5e01f403d83ad00ee148c2d786c10e42188c9db856d21ca57649be84a52a5a128c00b80a1005a4ffc6d48d932b6e0caa050c07d00f60eb42328523276e009c076822d1bba384405080cf20cd01cea96860301065ba4aee8da91aaa49646c88f1123fa121c9ff81a302d603cc721802709ee00441168367014100ce390852301fe4c3488385c7010616bc252807325ba0524a9695dd01f636a405b8033000a2df4b9e95e90d4500ce88385c700e6052401940b78292148c2d784a50f6204e40194073816e03fc88385b10b8e148c9d396df01064c3403990b30e9a15dc33180d117be333c666879f0dae0b62068c6d923ea10bc2758cf901a22fb205bc0ff220e16c42e38523274e16bc25286c70d9e020c9868101021201cc859874d0b1e475c2b280fb027214cc05b865723ea064c3b5940309d6205c08d8a7c816f4c3408c85dd09d602da08cc1a50321042608080ff220e16c42e38523274e16bc25286c70d9e020c98692dd02925ba4a9695dd01f636a4331810902324a14275811b0812289208dc77f144a242c1fb82fd14d1046607f91070a4616bc252952d261a171c9d380830202046456484eb2509046607f930d220e171c0418523274e04042d784a52a5a0464635410982122a1c5f581198bba13ac26541098db21bec94284eb14fa0dbc8d28677176e25345e386b721060ea41fb8808820303fc29193a70b5e1294986810117a6042453d410181fe441c2d885c70a464e9c2d784a5261a040455d8cb3021317741dd952d0d3904063bf8a250d6a0fdc1fe86b7151903fe88384a3024a4224252802d0d82530c3908083002e04b43b983bd0f6e563c2b495f30d360134247952d0eae36a412b820280cf122c073806681e3031400a40e9867e56dc1028375049a117206dc0e10035034e19e8cac81a31e7c16c40c3800a0d6c67840b79d8a3e0c0ae8f4a8153102c491406d84ee01b403f40a782b6029a03cc017002651bc16d406381ae142202acb5d00aa2cd43d2840722561c1c5a6885d21162d3c2ed801b002e02c4a37801280ab454c5aa8c53269220148b18b5716b21e8c5a691a3169d013e027811a8077037c4dd403987e6004200ed57b00760074110805500720cca02ad6b5021500eeabd8c21179a0074110877f062a19f201cd08b0f92280a00ec01d231a55ec01c8a030b3228fc2e6810b012e276c19989cd1c0d007600b85b72af601541f5810b003a0ccc2d987070ba213a44ed88010a2a280c4b18577116e23046bc945b191a1104427820f21fe1a4422e4039a31a4b8c08580972af6383c2e8908b0665006e54f811b155e006400d8039155200ec0318aa322022ac494185cd1a99018e01d80190bc6046cb67403b803e006c90c80391552006408d8aaf153e2ac44b38d4d250500e600f801b0032046c5578a9f13864ee48f78aa7086a00e40618aa08073006c00f89c3277247bc55386870032046c5578a9f267a2264551401f8032046c5578a9f155656c44aa88b7003e15e45518039154e35e458b40398072006c00c801f0af22a8c3d885770f164ada01cc01b0032007c2bc8aa30f6215dc08d8aaf155656c44aa88ef153e2aa450b866304d246fa00fc11b155e006455595b112ae208c4a690830bc62a7c27a811f0bee00e45588967218e007a01cc11b155e006455595b112ae208c2f18a9f12aa22dc00d803900762a840618d79238210cc5538aa3092a148c360903e8077046c5578019155656c44ab8823023e178c54f84f5007246c438a85ff12aa22dc37184ab0076) (q (ReplayFast.packedGroup 6 0x2e4c06b857920e90186ba4939700c2076c940801a80c35d249cb801b0052011c4b385cf0ba6317c5c885230f6a2f043ca862680a71e24214404f80a647ac02783f70eed014e356804f80c2019c02783f723d65d249cb80472d66143c2cc805280cf0fdc030916123d5013e1fb931b23d60fdc1f3931b0036013c031c0291741013e20480291709011eb238063274e013c023908b0fde1d9c280974903b6063403b404fae92591c8458599272e018c3f787f1008e076cb9a849f274e2ddc3b380670da2133c3888caf137e013a033cb7704fe4eac036841d07fe019a036c49f00d901de023801a80c701dcba494c3008e076cb9a8063003501deba4804703b608ea031c6ad08360382029c1db16ed011e24f908b00a601dc05680472b7a137c38b84a308bd011e02980ad00ee005c023809b2116018c3158093000a5cd4ba481f527d2070c20c91f3099a044ca4590f280a75d24023809b211601a4031862b01265cd402981f50a3211f48f9800d0832019a029d749002e026c845806900c6024cb9a849f22d2003420c805303c2053cba4805327c61d7a04dc04700c618acba4809b1f2e422c862409b893e011c03184cd0d7e493c00b924d277a024cb9a974922d24d9c0068419015a3f140f781450f86131c69640638766018a033d03b208217b47bd4063808e5d2400b84e301260014b9a80630faa1f441d083a301860c4c4f293dd0a8a019c06c80b480c75d24023801709c6024c0029735013e3f144f2814d1369011eba4801701360fac049804703924e5c031918d02162ddc04b95890b89026e049804703925d249cb8017000a49343fa86bf277a018c00881770b89024e9aa8016808f5d249cb9735093e041c023809312de54140fa93c522d20054a2682cb063a422c0624093ae92041c9cb806316ee3e24ac48dcd21160a42031d7492e61011eba493972e6a007201fc7a101f100a604d802901425d246418093194500a605083492e92005c00d803f0dde43541e780630052321c60c87df0662056c20183b7112e22044c8839112da0bc463f861b18dd00a601f83492e92018c00b81db003602840e58029184a056c082809c80530d2400b801b039600fc93f80630b6243541e780a1020a00a420180a680535d240ed8e9721aa5d240ed801b0f1243242838d5126de04343d887af008e106c0148c1708be46a406a409d9ce24dbc43d810f076a47bc65740938692005c0ed84af0035018e1a48789007e4d140499749002e076c00d8105016e02740318b06816f0414ba48349002e006c0318c50813b04141a48789007e4d1404986ef0526027406880170036028404b80db01da4ee46d0974900361e2405b8779085103b6698878906925d248f792512d2e320431986fb085202dc637851d023a2f1206dd3450f121bbc149809d2e92005c0ed81cb1b99034637797490692005c0ed801b0142321c0e58b1318ba0a4c04b8105013a363c049c87b021a009c6fb403f814200fc31583cf01264d140688c91162607ec40f8c5c81a30344049803f0c560f3c01e86eb01b6024c9a28af7177e435c5e340db8692005c00d85d50fbe4d1419784090f4a03b430b875512c2036c4408991072a0e441788b0503f631c2076cb0b1912435c62a40db92c222045bf40d1ae9231f4049934501b5024e01f862b079e00f4ba48349002e006c0508093190e31fc60c87a10e020cc48bf86f524b5024e0508349002e00fc315974907da03441e788df0b6200f40ed801b039603b46128c1d0baa1d544b0895f119e211408288b30312305c04987b12116148c2b8841b12f503b61a480170036072c05080d10b62029a068c3f7050e0ffa01fd7490692005c0ed801b014200fc64f8c812926175407683cf249616c406893452686029c60f40d1ae920342076c567161a0f747b6403fae9200fc2b380d181a231f406dcb0721ae3142068d7490692005c0ed8789135e04141a480170036018e0e58e96807f5d241a4801703b6006c3c480a1135e018c3d8803f190e072c648810521423a3462e403f86925d2400b81db003612bc1a480a10f1226bc031803f020a1e243d897492142298c75e403f8f12011401f87b12e92005c00d80d10baa1774630845128bd03463c48045007e1ec400b9749190e517c228896680c75d241a480170036028403180b783b2173c2ea8c7a80c75d241a4801703b6006c0508063190e324462e8c7b20f613d42bc88cf11ea17e2031c349002e006c37d80630396041474b4063ae920d2400b801b18fa3144637861521ae018c58393451831028604d97490692028405b8c21002e006c0ad8c8303960f4c198886d0b6e0614a538b5907ee490205bd7490f1202443d690e71332005c00d96df0a0202dc22a850f019f3674a018e2c816f22541c4841681430d2421f80a10f5a5b7c87393452e92076c00d9219119a115428788831b39028621f97490036026c1a48c830396076c1d3886d11063a5474385d30b9e033a04dc349002e1ee4ba4939700361ee41a483a70136173c2e981cb0f720d2405080b7019f196c91981a4816f5d240ed8f668137072cba481db01350286273801b2e92076c257409b869204144038e9526de3e1a046c73f27e618a203dc6fd0df631b2039c18f0035018e3d1851d0f0e49da019c03300c500b6af495430d45002600480218106) (ReplayFast.packedGroup 6 0x313c3318141059e0b341638d3b1a6e0514068821f0169051637186bd22462f0c69e8c728283356c71f8fcd1fae356416482d30986033466886e31231000eb8d8003113504f63da87ad0f6604e4582813d015a2f0c6398c7718ea1dd493d96050cb504f63da8b4e827704e43da87692a26050409e813b028a2bc452f929b163505163d687b525860e9c32d900682831ed471d8047027f4b0c00b413d95462d3c2028bc28277049c1e641398f661ed46399181169e1c1412f8617015a1b943ee87ad18ee1d9c62784e512aa07f44804135810e040400841338b7a4d3a090c21f0e0a0b7a04cc1190132004207ac025024221c2038c071218a180c07a40a39eae028c78e412b81aa45cc5c241299dc206b4714407780ee371a071d57505721ffc94897330916038a093c2792589049615380868243062c9868636823f1f543ac87d0804f0cf433440238046009c444411da5a602b200ec01d0241016600e8058823700744ff4085803a021208cc01d0bbd045600e82d6821b0074340410b803a0c52058c01d0161042600e9750820f007455b4105803a219a080c01d132503fe00e91e281f7007469040f9803a455a07bc01d123503ce00e956081e30074b7d40ed803a471a070c01d191d037600e83f281b7007450940d5803a2f3a068c01d17f1033e00e8b5a819b007466b40c5803a325a061c01d1819030600e8d2e8173007461140b7803a31aa05ac01d1a0d02b600e8c78814f007465240a1803a333a04fc01d1939026600e83f0801715440054089803a0264156808923c5027600e898e813700746424097803a3282049c91d01c102460488f3506621e74049941112a6233c2e189ec81271aa434440919e6a0cc41ea851d0f0e024495880930f56025c365861708b1025e36b86ab174e326a049c331180a185c3d3868881233cd419883d50a3a1e1c0488c0f0f461d6c00b834e81233cd474d8017120e2baa007c6cd011219e2005c00b001e18ea043c01d07e901ee91a935d0c2501de0608e8302fe36f201cc01d007101b600e8c1707b631e2033c01d0b91014e00e80cc809f03dc57f4047864603c201ec4f90ce61c92014c7b119e10076014801d189e019c01e80470052007462f84ef00a61ff445586fb0b761b642498bc322ba258c45b900b264231c200ec04f002e019c029801d008e5d24287845526aa01b4794833280db013c0968016807b00740338053008e5d2463385d10a1e4dd48324029807a00a400e806700a6276c62b403d805200740238c6680530074023974908aa014c03385b71f7d007603380530ffa013c023801d007a005c3c688ab005231346278c55227215e43dd89608053011c02987fd00ce007402788df002e1e34455862b07d60f3c2d8803d005201b403b8b0280db13a44ed806c803b00a41d8806700a61ff40279749003901de63287011782274cace9097214901b624987070fbe31cc58290b50c2e098c373891e8053014c03680291842011c60a80670b66304a014c047005201b460a8b8b00ce014c3c68c1313b6305a033d74900da3064ba48067160e041c0274067ae92014ca68806d0ffa011c1eb826300ce01dc641820d15265b2c5f14077809e5d24034878d002d019eba483d700a6011c66f97232e922f12029c04f2e92014c043806680db024c0274067ae92014c64340638c7a190c347957280c30d6c2154053809e005c029806100c65d24023850f08aa013cb5080912562491c5bb86bf0dee133409184e318ae319c5e58c7516ae324c24985cb01b9018e02788152e92042c2dd80470666018436e8455002e018c38a87b3297a019c40387510dba035c83a8a0280cf085437e810b0db230845e687e104ce0ebc13d8b0f191a1bcc1f5974b2c4a4b6a031c04f102a5d2408580470666124c2dd80610dba1bf436c8455002e11644d48115191a402c47b91c10ea2280a030c04f102a005c02397490dd6486405c9441249a45e42cc8a3f2562280c3cb810b0666172c7038097026a2c2a029cc5d008e013c00b8053193e0184096957a80c31b6403d85bb18da13a44558c7b252615e464880611626213c331884680c315e40d94053808e31b462e804f002e014c4558c7b0af2041c0d98b1280a71e34abd404f808e5d2400d806700da259c02784550a1e076c0e58f82809f019c023806d12ce018400d80290fc618ac01e83cf009e0a041f583e91a922e445c7806317161e848bf8135065a014c5c9404f80da019c00d804f00ee018c62e8b1328de061c612407780c200f4033804700da259c014804f00ee2e3c5cc875521062e44458918b15e501de033804700da259c027904100ce51bc20d406d80ce0184ba4801b0052011c5ca8c8718c21774383806d007a51bc3088c7f18322c1c3d090a280db011c0279749003601840338c8700da16c4630870718a2124c0148b9508aa320403b8b070de60fac9cc84b312c60c0c5a84077ae92011c027801b00c2019c643806d0b62318462890b5092e22c2036d74918c217746288029172a237c9e38c81160e314c4b188b7096d019e03096df0f121eb428080912e92006c023806700da11542878c8101ae113c1b580ce80db4864030406780c24864030801b009e019c926806d18ae2c341458187183d01b6ba480470a1e0184b6f809101ae2dda033c0472dbe00a45c88b8f1736)))) (q (q (ReplayFast.packedGroup 6 0x9c20880190a1e2d7c0ed91f5261a2da400d402f804e000c00c88152302439cb6f8033101a1ab406b92b109464d74aa195e905761afc36388530c3a00bc016813b24520abc03d857b16cd00be3e887d50d3e00bc1b28792808f16dc7ae4027804e011c88082c52636104c00c85130012006c0248c5f1782045c01992b126be279c3a58c648093009c98d8413008e440416280190a26018c00480032562142402f811f0a9a48a2023c0272636104c88092b100365b7c0238c6118fe2f140908c6e808f009c98d96df0826006c8808048804f205402380ad004e5b7c00d80498032035c0ed818d0a2e2dda023c0ad008e009cb6f80bd154a0e9c324811d0321011e01396df058a58140568019008e012402980150ff2253c7aa4027adbe20540018139000a13243ca80b521ce006406b82c500c6049400a830501d202942958e69004e176458240e980320cf41628c5f1eaa2f041f280e9022e32ec1b0413b824a0052060c921018104e616280192dbe035c40a800321ce02d42848125002a018caf483a721ce00642f08605256251d42d0802d24521c8c0d29010824b006406b88152bf6142208ecaa5058a4d743ed8e48807f1b5401f40ef8b6e399a013c3e5004d004e0568012817b02f403440798bc601e2068c38f0161030e33080b0815f020c033409f81064212024c0d11891007eada928e803302bc00f83b1013e00642da8049193e21940778bca8093006404f801f27b62d5c1d885b50efe21941308bca803f007c1e786ad183d007e518801f009200642f1809f292603c49668ad0803f030c5188c1f013e00642da877f0fd225348418953119e007c43f80ae803f012400f80190bc603c408e85f307ee4cd447c8b3c823b027c00c85b50efe34341af8a4d2c0a2eca061c815183d02be00f80498092062c00c85e303b615d2024c04918ea00642e9913e809300640c59493013e00642bc85cf0b6a17ec47a88db0e8e2f2a00cc0c318ea012400c80af076228c464f809f0efe1e8c2e1937100920ec45188c9f013e1a9c3728801161a257cb02881d097e2e6a057cbcb183e030c00c809f120e31d2024cc81018600640c5809f015e170c9588d0300920ec48c080ad14622f2c5b98cd3043e029408e82072a864d741178e3c823b00947324049818602bc04f8019187601245b983530aad01269248048815f006404f811d024a2f2c48380ae824b047400c809f1796241c5a19735256230cc0908c1c823b0064056800323024abc09c40c38012320200ccc810032030c64f807300121982061c01919021ff40614093a6ba024a088cdd51e45043619e83748143278c9d340598b8601642e080a081eb0a9c1bc40eb8b7a0f6c07740c788561234063405f8f160014284805f2a8657a41d294e88187178c00480b08183021c00840ad8006439a055c9092b61029e0c581db01e2029c9cb81070ece00140c580c0814f029c078818b03b658142de818b00ce233407a40a78156072c00280f10316076c05380ad000603542649464818314040c640ab839603c4055810d0b6e0472055c5d503960cf4b0280050b7a02ac9a7894d21064a3c8ca80c1130e2f0a060c0052e7a2f22055c8f3130e2c3c2148b04812f02ac60e408f80ce16aa03dc0eb011e006c5ac807b179a10140608097018651cc4af881d138e59a45ce40c39946030604b807b01d6581403d8003179a2d64047801b0182439c63480a5001200cc63b886d29524d742ec8e1481832e744e3894d1096254c8ea83e1065e000c00d8c830396044463b80110246076c29196930ade439c5bb838d0cad01ee5ac808f003601ec61080c101862ee460740c182b6099c37f894901821b5c2ab407b96b2023c04b807b1841044620281170b9e06d48c7407b8dae006c03d8c830027105c009408f96b2025c08880eb011e1b5c0858c21179a0fe419a877f0505044600b80eb2c0a30840858ca308ce025a081c00508f503ae39082ca817b104c039407ba3b60ee2039d24100275acc03988112bfe178c009407380364674b59951300e6180c04981b080eb488c0b7817b1e6101cea89818b00c65acc075406380f64d740264003800657fc40580d100e614344d180630a1218040bc400380e61ed406895ff00c6142406b84130c02104400187b30ece006c84d813880e757fc20987b501a2018c28480d70222027cb9a95ff08260344031850908221ecc3d680752bfe104c3da80d100c61424977807280eb3bbc05e8075035d018e08195ff0826104440580d10f661eb43b4875d00c618142f04063aa8657a4112819d04e60f24376960507962fbc09280630d41040eaff84130f6a4d7c06880030f661eb43b3875d076216bc25185e12a8657a401686c12baa180c97387451bba040a09ccbcb16ae324c0908c6681d706c49af80ea81a31eb49cb88150006034409c813b01a2000c3d6857f179904ee0ed92e914f104e640a87ad0f6a0bfc7e280d125de063453c40d1800603443da88150afe076c00d85cf0396051a068c8150f5a000c0ed8aad0b9e4a0205ac8150035023e209813e800746043da8b4f0f6a04ec209973510161ecc09c8b05027a1bb404783c920ee000c0a0849101a202d20a0ce3f1f9a3f5c2618c5e81a30344914832518e6087c53f80a51cba191c73540d199a2087c5f040b58f661ed43cb80152e66) (q (ReplayFast.packedGroup 6 0x3cca46806d1f12213c7c88ef10a9600bc1ed914c805f02e404d80d5066a03142e684a90c4a038200dc051005e004402780f30036005c015812d00d201b42e68f8e80a300bc0088161009e03cc00d8017025a01a403685cd1ead013e00d80170316008ca6188af021a4f04027805b2c0a0072027c0110036005c06a83e32c0a2bda00dc023005e530c008802b0f72006c024804f1de23d9c02880631e460e0c7bd841f05ea063a031c01b095e2f42028c10502360a04961828d0692107c5e282c51ece3bc409b81111e46005417a8e350619013e00d81cb020a581408d4049803647ac20d8de3017500be0118027013200143d684c71ca500ae011802b005e013c011814f03c203649ee896f0bea076c0c580512216530c031801d00925814089841880c7016c17b8081166900be0278023029e078406c93dd12de17d40ed818b2216167c15c8011003a027404082f7005d013e9ee8023029e25bc2fa81db03160144885804f0b3e0ae400e8011013a44144578b2680bb1eb41b5404f8046053c0289103009e01c43d8898a809f10ac3ea87d90ca60dd2015c14f22061eb44be402380c6076c008818b002e00ac00b802300c64f744b7805d03c2442c2fa80d9009e46b403f405d802e0e8c02e4073804e0272031c06715b500ae00e92ff0139008e015802280030004b07405d80ba000a030d60500c2062c00e4061814e006a02fd39716ee03c42cc40598182106202ac2f709de020462f80b70e522dba026cc2d019a2f840758cd8808700140308cf0806f3c440b591fc806703d465640098012000c018c5e301a100b6331884f01f5008601080ad00f2000a010c0931bda041a00fc0330131000e001801b005a068c0108055003e00dc01893e70c0657a478b8e6f0a72088c78640378036000c01681a3034e00dc711401f8042550caf4801b000600b40d181a700aa010c02680c914a618242c68103003d0136021802d0042006c2f085a92c8e1d843b380591366227a00fc0990026021c080801f1c3500b602a8021005a0134051801a809b0084a0193e70d39000e7ab8003003604a401bc02100aa00b6004935e80070084aa180552806036401893e72bde075c09881570086020c001801b009a00b404a8036805b006c770804d1e760e1420f82f51e65000e01093e72806550caf4805500e6000c9588095078a047c0168da88087008406c8dae806f3d3c00a8ee11b7a3cec7a68e830a9e010c7978243006d013675d8f468043015402f8021003601340c785a9220e278a02fc01b0042063c0818099003600840c792ef003600840c7805502061634019c0130269008602a85090042026400d81030319008602a803300420242019c09100aa42cc009805f017e040c0318563010e00cc1e5409180be024402a92ef017d024602a80831da1018e3b1847a80bf063400d405583b6006c0c6805501fa041a02ac0f1025d014e033887080671b24367812704f21df426d4013ac0a0e9c0098053219200cc00d805527ce0aaa02ac0330036581402990c9074e004c7d74053ac0a005c00d83a7002606441a6801f28063eba027d1ad2aa50126356932d0831007e0a48050803b006c00e801f0092014c02780090bc6030a027c05f0dae0fdc09080151f5a013c017830515ee51cc4af881d2819013e02f804f0029014e00d840f0071012600f801b00a6103c05c401f876200e200ec0270071004e00b801d00920024009865b2302007a024c049003a015400f84172486196a02ac1150c92110c00e877f00aa196c51f85cf00c6069494b818280c7038c0138115093e09fc368818300c62f6c2a4405580920074208859d0c92110c08a8523030646944aa88c10c320694033909a80930074b59801d0cb65c4c00fc1151e6a024422b401d803a005c2218b9d2af604545e68e9b0812308407781a500aa320c2ea801f015602f402440ef973a04545e680ef19060f8400f40ef82662e7200ed57b022a04e40d2801d272e002432d913912be20748d28182803b55ec0d28707022a193c2da83070232005c077801c827355ec08a80551eca005c22185d5039623ca099c1150012196c290913881c7024c013c721004d0066071801880a71c84029400f801e0062016c72100590236046801882571e1400c40418082006203cc079003104961e4801882431c841af404b8e42012a08fc66b003104765068018822f1b3400c41098e4239da074c7210531035e3908ca8819f1b7c00c40c1932a006205ec935003102d639082a88163547400c409f8e42027a056d441003102a63908912814b1c8435140a18e260062049c70f003101ee376801880c71ba400c405f8e420c8a02bc3170031004e02b80170026015202bc017034a1674004844300be55ec20f805680bf01cc20b8003800645e401340578126267a02ac0090cb655ec00b844300aa176c2ce841f0152410202ac71f0012196c08a84430142176c02a8f1d022e2f1c02b904f086a060a02ac49f18c60302024c11507be2c3c1c9812a805f00bc02483d100be2534841878300a9017e02f80cf002e04ccb028aee80bf0124017804116a10126024881516b901263c18033019e1ff45ac8aef0eea295c41080548067581400b402f804e00645ae80cf005e02c43948b4e805f19bc013801907ee033c4e48054804f205401781090d6e) (ReplayFast.packedGroup 5 0x304010800c801700040108005003e002c00a823b01a600e200ac6cf0002004c02c400b8782106413780dc800f002403380051b0a40f2002c00900ce000c01a8e93004a0024023400180120014000800b272e001c09180270132076c9ee896f01ba02149ed92b102124f8405280151aaa213c3858346800f00140058027272e0264000801b03b64dec9ee896f031602140dd81b9082a004408492b127c208c405280150a36001c01b93cf0e15006e0058027000a006c0858010803700440058001004600740029397003602dc01485cb0016009cb59806c8053002c0138099000a46c40168001009641ca00dc00b004e0f6c60a800b2362006a011c08503b50076039800a803700140058027272e16f41ed80968017002c06b808e8017001400e801b002e000401c937b0016442c0a783410065002e00080052a0a006c00080230376007420c8005005606e49ee937b272e062c00580292af500aeb21801a8017419478e8e6920d615046aa800b01d2416a014c5cd0ba218bc0264023800a00749cb801b00460034b7f833309de41942e8957a8047000400293972a0a1d0a00ec01b03160014009801d0d6d006e0ed800180ce000403a8010800305d4002939705de00042f240058006001400b801b00ce1dbc0118d892ab626b40ba807700ca0de2011c36702ea5b1403b40058056000c00b80050052008c0178067000600d600b8005006900be0338003004652340df940302f1008e0118e0b004600ac01794772ade25946d4402f804600ac0018017005e0e8cacc81e101ce1dc46d4402f8056000c00b8379000a1f643ea8b7d0f5e00bc10793dd1b0500be001818b003a006c2f980dc804700ac00180170316006c01180df2d8a00ba011c02b0006005c00280230196000c0c5801b0566578c00e81c28047008c0578174805f0de4159801d258203fa011c01b00461f640548d4a804700ac00180170036008caf1877106f1008e0158003002e2df40348023000a062c00d93a719e21dc43d783791b260acc00e80b500aa47d2015c003002e006c1b18769008600ac0ba93cf00ed00ae001801700360d6c3b48043018e0d8c0158e0b013e47d49d3839e8057000c00b800500360d6c02280c72091008e92386c7011d006e011801b00560544087806125fd00ae008801b00460174017801b004600ac079804906d61bec0bd8161013a0a0404c83910f721e5c3d887af0f8e1f14034948d00da01ac0a1884f039e431c07c896312c2257c47791d5212a207416e80b901b6035407b80ed018a038419a838b007e00f4699402f813a006c01180990b3e00ac7ad836b0f5a1ec43d787c70f8a))) (q (ReplayFast.packedGroup 4 0x2c02b807b00760af410280670d65000e00280530016000403d800700061b44007866d019d000e009800b0006005cb0280010142019c008401380020082007c00b0006005cb02800100ae00840074011800a003420c8572801f002c0028001023a004c00680890165002e002800b0022382a005c0030016003ca95808b0b55003e007800b8016000402080668017002c008d3610012019c011400b800a382cac4800a801f00140ba400ba6b2002c04380dd000606fc02f8031017e157c03e400b800e002c98580108017005c0014007800e0004007800b0035001e00586cf0d92000409280c1000e0a940108013800a1064006897a800f000436786c9024a02640058007000a24f414f82a300de0e8c00c400b8d9e002c138827500fd002e00080070006010400b80050026002c06e4013800a001c001801700020104009959905aa0394a3b837706e62574b3140138002045c095956f0689002e364800104fa09e419e896f05aa02c40958212800f1b3c000800b000e004c00a801d003e008e0028076803f007c06e82790786021c36486c3000a00040118067011a43d41904023802a000407280e7022d007e001800b002e4bfc008c09d0021007606f92c0802b0054000801b001f5624007401b800a382a00ac00b000e1b3c00080138026) (q (ReplayFast.packedGroup 1 0x1c00280010042106400680470b21003e005800303b6005cb02896f27ba001c000807b0bea00eca0181490126071a003c00303b6005c00380010142) (ReplayFast.packedGroup 0 0x24033800f0016000c0ed80172c0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35160 : (runProg 6 (evenMask 217) (s35160,get4 s35160 0) p35160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h42 h64 h77 h78 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s35160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3232 u64 64),(R Z7694 u111 111),(R u1 Z4 1)⟩,⟨Z888,(R (R Z4449 u32 32) u96 96),Z888,Z888⟩,⟨Z1568,(R Z5493 u91 91),Z1568,Z1568⟩,⟨Z2491,(R (R Z6868 u64 64) u128 128),Z2491,Z2491⟩⟩,⟨⟨(R u1 Z176 1),Z3566,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1076,(R Z4959 u91 91),Z1076,Z1076⟩,⟨(R u68 Z1854 68),(R (R Z5634 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2691,(R (R Z7065 u77 77) u111 111),Z2691,Z2691⟩⟩,⟨⟨Z440,Z3778,Z440,Z440⟩,⟨Z1181,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1181,Z1181⟩,⟨Z2061,Z5806,Z2061,Z2061⟩,⟨(R u53 Z2817 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4138 u32 32) u96 96),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1346,Z5306,Z1346,Z1346⟩,⟨(R u42 Z2254 42),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z2953 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,(R Z7756 u111 111),(R u65 Z28 65)⟩,⟨Z938,(R Z4494 u102 102),Z938,Z938⟩,⟨Z1659,(R (R Z5518 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6914 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z281,Z3613,Z281,Z281⟩,⟨Z1107,(R (R Z4980 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u117 Z1913 117),(R (R Z5650 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2716,Z7109,Z2716,Z2716⟩⟩,⟨⟨Z523,Z3823,Z523,Z523⟩,⟨(R Z1229 u96 96),Z5162,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5860,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2859,(R Z7295 u77 77),Z2859,Z2859⟩⟩,⟨⟨Z717,Z4278,Z717,Z717⟩,⟨Z1435,(R (R Z5351 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2293,(R Z6745 u111 111),Z2293,Z2293⟩,⟨(R u57 Z3010 57),Z7514,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3428,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4674,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨Z2610,Z6972,Z2610,Z2610⟩⟩,⟨⟨Z334,Z3684,Z334,Z334⟩,⟨Z1127,Z5006,Z1127,Z1127⟩,⟨Z1990,(R Z5692 u102 102),Z1990,Z1990⟩,⟨(R u117 Z2740 117),(R Z7155 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3859,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1271 121),(R Z5220 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2159 42),(R Z6157 u111 111),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z2910 u128 128),(R (R (R Z7361 u64 64) u77 77) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R Z4346 u91 91),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1475,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1475,Z1475⟩,⟨(R u42 (R u14 Z2366 14) 42),Z6781,(R u42 (R u14 Z2366 14) 42),(R u42 (R u14 Z2366 14) 42)⟩,⟨(R Z3075 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3506,(R (R Z7836 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1030 53),(R Z4922 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1816,(R (R Z5601 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2665,(R Z7028 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z372 68),Z3725,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1156,Z5047,Z1156,Z1156⟩,⟨(R Z2028 u111 111),Z5735,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2760 53),(R (R (R Z7187 u64 64) u77 77) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z655 14),Z3883,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1319,(R Z5251 u102 102),Z1319,Z1319⟩,⟨Z2223,Z6515,Z2223,Z2223⟩,⟨(R u121 Z2933 121),(R Z7431 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4421 u32 32) u96 96) u102 102),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u14 Z1519 14),(R Z5455 u91 91),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2425 u45 45),(R (R Z6828 u64 64) u128 128),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7651 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3237,(R (R Z7722 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z899,(R (R Z4457 u32 32) u96 96),Z899,Z899⟩,⟨Z1572,(R Z5503 u91 91),Z1572,Z1572⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3575,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1087,(R Z4965 u91 91),Z1087,Z1087⟩,⟨(R u68 Z1862 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2700,Z7072,Z2700,Z2700⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3786,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1192,(R (R Z5121 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2066,Z5810,Z2066,Z2066⟩,⟨(R u53 Z2821 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z678 14),Z4174,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1358,(R Z5322 u91 91),Z1358,Z1358⟩,⟨Z2267,Z6719,Z2267,Z2267⟩,⟨(R u121 Z2973 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R (R Z7765 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),Z4519,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1692 65),(R Z5526 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R (R (R Z6931 u64 64) u77 77) u128 128),Z2581,Z2581⟩⟩,⟨⟨Z303,Z3642,Z303,Z303⟩,⟨Z1114,(R (R Z4986 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1942,(R Z5656 u102 102),Z1942,Z1942⟩,⟨(R u53 Z2722 53),Z7123,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z541,Z3829,Z541,Z541⟩,⟨(R Z1233 u96 96),Z5179,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5866,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2883 u64 64),(R Z7302 u77 77),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z721,Z4298,Z721,Z721⟩,⟨(R (R Z1443 u91 91) u96 96),Z5369,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R Z6763 u64 64) u128 128),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨(R u57 Z3014 57),(R (R Z7538 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3458,(R Z7805 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z4692,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,Z5582,Z1782,Z1782⟩,⟨Z2634,(R (R Z6991 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z341 4),Z3696,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1132,Z5010,Z1132,Z1132⟩,⟨Z2001,(R Z5702 u102 102),Z2001,Z2001⟩,⟨(R u117 Z2745 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3866,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1288,Z5231,Z1288,Z1288⟩,⟨Z2191,(R (R Z6345 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u57 Z2917 57),(R (R (R Z7376 u64 64) u77 77) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z758,(R Z4362 u91 91),Z758,Z758⟩,⟨(R (R Z1497 u77 77) u125 125),(R (R (R Z5438 u32 32) u91 91) u96 96),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6788,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3092,(R (R Z7604 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3530,(R (R Z7845 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),Z4926,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1825 4),(R (R Z5605 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z379 68),Z3753,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1161,Z5054,Z1161,Z1161⟩,⟨Z2032,Z5741,Z2032,Z2032⟩,⟨(R u117 Z2780 117),Z7197,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u14 Z659 14),Z3911,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1328,Z5261,Z1328,Z1328⟩,⟨Z2235,(R Z6589 u111 111),Z2235,Z2235⟩,⟨(R u121 Z2938 121),Z7444,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4428 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1535,(R Z5461 u91 91),Z1535,Z1535⟩,⟨Z2458,(R (R Z6838 u64 64) u128 128),Z2458,Z2458⟩,⟨(R Z3181 u64 64),(R Z7657 u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7732 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z911,(R (R Z4462 u32 32) u96 96),Z911,Z911⟩,⟨Z1594,(R Z5508 u91 91),Z1594,Z1594⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6883 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R Z225 u77 77),Z3586,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1097,Z4970,Z1097,Z1097⟩,⟨Z1871,(R (R Z5642 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2705,Z7077,Z2705,Z2705⟩⟩,⟨⟨Z493,Z3794,Z493,Z493⟩,⟨(R Z1208 u32 32),(R (R Z5125 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2078 u102 102),Z5841,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u117 Z2835 117),(R Z7280 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z709,Z4226,Z709,Z709⟩,⟨Z1394,(R (R Z5341 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2276,Z6734,Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3359,(R Z7779 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),Z4606,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1706,Z5536,Z1706,Z1706⟩,⟨Z2598,Z6942,Z2598,Z2598⟩⟩,⟨⟨Z322,Z3671,Z322,Z322⟩,⟨Z1118,(R (R Z4990 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1949,(R Z5660 u102 102),Z1949,Z1949⟩,⟨(R u53 Z2726 53),(R Z7134 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z546,Z3833,Z546,Z546⟩,⟨(R u57 Z1242 57),(R (R Z5195 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2140 42),Z5957,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2897,(R (R (R Z7306 u64 64) u77 77) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z725,(R (R (R Z4317 u32 32) u91 91) u96 96),Z725,Z725⟩,⟨Z1447,Z5402,Z1447,Z1447⟩,⟨Z2348,(R Z6769 u77 77),Z2348,Z2348⟩,⟨(R u121 Z3028 121),(R (R Z7560 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3488,(R (R Z7817 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),Z4709,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1796,(R (R (R Z5591 u32 32) u96 96) u102 102),Z1796,Z1796⟩,⟨Z2646,(R (R Z7008 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z351 4),Z3712,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1137,Z5025,Z1137,Z1137⟩,⟨Z2009,Z5720,Z2009,Z2009⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7172 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z586 68),Z3875,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1302,(R (R Z5240 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2198,(R (R Z6398 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z2922 57),(R (R Z7392 u77 77) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4372 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1505,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1505,Z1505⟩,⟨Z2409,Z6795,Z2409,Z2409⟩,⟨(R Z3099 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3538,(R (R Z7851 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),Z4934,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R (R Z5619 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,(R Z7053 u77 77),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z395 1),Z3758,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1165,Z5064,Z1165,Z1165⟩,⟨Z2040,Z5747,Z2040,Z2040⟩,⟨(R u117 Z2786 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4069 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1334,Z5280,Z1334,Z1334⟩,⟨Z2239,(R (R Z6670 u64 64) u128 128),Z2239,Z2239⟩,⟨(R (R u121 Z2945 121) u125 125),Z7454,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4436 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5475 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2467,(R Z6845 u111 111),Z2467,Z2467⟩,⟨Z3204,(R (R Z7672 u64 64) u128 128),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R (R Z7747 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z917,(R (R Z4466 u32 32) u96 96),Z917,Z917⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5514 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6902,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3594,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1102,Z4976,Z1102,Z1102⟩,⟨(R u53 Z1883 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2710,Z7083,Z2710,Z2710⟩⟩,⟨⟨Z514,Z3803,Z514,Z514⟩,⟨Z1215,(R Z5134 u102 102),Z1215,Z1215⟩,⟨(R Z2082 u102 102),Z5848,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2845 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z713,(R (R Z4262 u32 32) u96 96),Z713,Z713⟩,⟨(R Z1415 u32 32),(R (R Z5347 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2289 u106 106),Z6739,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3000 57),Z7501,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,(R Z7788 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z4658,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5553,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2606,Z6961,Z2606,Z2606⟩⟩,⟨⟨Z329,Z3677,Z329,Z329⟩,⟨Z1123,(R Z4999 u102 102),Z1123,Z1123⟩,⟨Z1982,(R Z5677 u102 102),Z1982,Z1982⟩,⟨(R u53 Z2732 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3840,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1254 57),(R Z5215 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2151 42),(R (R Z6098 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2906 u128 128),(R Z7344 u77 77),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z737,(R (R Z4322 u91 91) u102 102),Z737,Z737⟩,⟨Z1471,(R Z5424 u91 91),Z1471,Z1471⟩,⟨Z2362,(R Z6775 u77 77),Z2362,Z2362⟩,⟨Z3052,(R (R Z7577 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3500,(R (R Z7826 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u68 Z1015 68),Z4727,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1808,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1808,Z1808⟩,⟨Z2659,(R (R Z7015 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z365 68),Z3718,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1151,Z5042,Z1151,Z1151⟩,⟨Z2022,Z5724,Z2022,Z2022⟩,⟨(R u53 Z2756 53),(R Z7181 u77 77),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3879,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1313,(R (R Z5244 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2213,(R (R Z6445 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u57 Z2928 57),(R (R (R Z7397 u64 64) u77 77) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z806 u78 78),Z4398,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1509,(R (R Z5450 u91 91) u102 102),Z1509,Z1509⟩,⟨Z2419,Z6809,Z2419,Z2419⟩,⟨(R Z3103 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3550,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),(R (R Z5623 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2681,(R Z7059 u77 77),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z422 65),Z3762,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,(R Z5091 u91 91),Z1177,Z1177⟩,⟨Z2047,Z5752,Z2047,Z2047⟩,⟨(R u53 Z2807 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z667 14),Z4088,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1338,Z5296,Z1338,Z1338⟩,⟨(R u42 Z2243 42),(R (R Z6685 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7458 u111 111),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z864,(R (R Z4444 u32 32) u96 96),Z864,Z864⟩,⟨Z1564,(R Z5479 u91 91),Z1564,Z1564⟩,⟨Z2476,Z6858,Z2476,Z2476⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7684 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3233 u64 64),Z7695,(R u1 Z8 1)⟩,⟨Z892,(R (R Z4450 u32 32) u96 96),Z892,Z892⟩,⟨Z1569,(R Z5498 u91 91),Z1569,Z1569⟩,⟨Z2493,(R Z6871 u111 111),Z2493,Z2493⟩⟩,⟨⟨(R u1 Z181 1),Z3568,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1077,(R Z4961 u91 91),Z1077,Z1077⟩,⟨(R u68 Z1857 68),(R (R Z5635 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,(R (R (R Z7067 u64 64) u77 77) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u42 (R u14 Z453 14) 42),Z3780,(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨Z1182,(R (R Z5116 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2062,Z5807,Z2062,Z2062⟩,⟨(R u53 Z2818 53),Z7250,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4140 u32 32) u96 96),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1347,Z5312,Z1347,Z1347⟩,⟨(R u42 Z2256 42),(R (R Z6710 u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7476 u111 111),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,(R (R Z7758 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z940,(R Z4502 u102 102),Z940,Z940⟩,⟨(R u1 Z1663 1),(R (R Z5519 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R Z6916 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨Z295,Z3620,Z295,Z295⟩,⟨Z1108,(R (R Z4982 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5651 u32 32) u96 96),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2717,(R (R Z7117 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z526,Z3826,Z526,Z526⟩,⟨(R Z1230 u96 96),Z5173,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5862,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2878,(R Z7297 u77 77),Z2878,Z2878⟩⟩,⟨⟨Z718,Z4290,Z718,Z718⟩,⟨Z1436,(R Z5352 u102 102),Z1436,Z1436⟩,⟨(R Z2294 u106 106),(R (R Z6747 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3011 57),(R (R Z7521 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,Z7797,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z4682,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1771,Z5570,Z1771,Z1771⟩,⟨Z2611,Z6976,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z335 4),Z3686,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1128,Z5007,Z1128,Z1128⟩,⟨Z1995,(R Z5698 u102 102),Z1995,Z1995⟩,⟨(R u117 Z2741 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3860,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1279 121),(R (R Z5222 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2161 42),Z6178,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R Z2911 u128 128),(R Z7366 u77 77),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z4350 u91 91),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1478,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1478,Z1478⟩,⟨(R u42 (R u14 Z2367 14) 42),Z6783,(R u42 (R u14 Z2367 14) 42),(R u42 (R u14 Z2367 14) 42)⟩,⟨Z3086,(R (R Z7596 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3521,(R (R Z7839 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u53 Z1032 53),Z4923,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1817,(R (R Z5602 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2666,(R (R Z7030 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z373 68),Z3727,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1157,Z5048,Z1157,Z1157⟩,⟨(R Z2029 u111 111),Z5736,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2761 53),Z7193,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z656 14),Z3884,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1320,(R Z5252 u102 102),Z1320,Z1320⟩,⟨Z2224,(R (R Z6529 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z2934 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z811,(R (R (R Z4422 u32 32) u96 96) u102 102),Z811,Z811⟩,⟨(R u14 Z1520 14),(R Z5457 u91 91),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2454,Z6830,Z2454,Z2454⟩,⟨Z3158,Z7652,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3255,(R (R Z7726 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z903,(R (R Z4458 u32 32) u96 96),Z903,Z903⟩,⟨Z1573,(R Z5504 u91 91),Z1573,Z1573⟩,⟨(R Z2502 u111 111),(R Z6878 u111 111),(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3577,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1088,(R (R Z4966 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u68 Z1863 68),(R (R Z5639 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2701,Z7073,Z2701,Z2701⟩⟩,⟨⟨(R Z490 u106 106),Z3787,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1198,(R (R Z5122 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2073,Z5811,Z2073,Z2073⟩,⟨(R u53 Z2822 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z705,Z4198,Z705,Z705⟩,⟨Z1363,(R (R Z5327 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2273,(R (R Z6730 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u121 Z2974 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u65 Z33 65)⟩,⟨Z966,Z4531,Z966,Z966⟩,⟨(R u65 Z1694 65),(R Z5529 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,Z6934,Z2582,Z2582⟩⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨Z1115,(R (R Z4987 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1945,(R Z5657 u102 102),Z1945,Z1945⟩,⟨(R u53 Z2723 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3830,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1234 u96 96),Z5187,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5868,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2891,(R Z7303 u77 77),Z2891,Z2891⟩⟩,⟨⟨Z722,Z4303,Z722,Z722⟩,⟨(R Z1444 u91 91),Z5371,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R Z6764 u77 77),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨(R u57 Z3015 57),Z7540,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3460,(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z4694,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,Z5583,Z1787,Z1787⟩,⟨Z2635,(R Z6998 u111 111),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z345 4),Z3707,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1134,Z5011,Z1134,Z1134⟩,⟨Z2003,(R Z5705 u102 102),Z2003,Z2003⟩,⟨(R u117 Z2747 117),(R Z7167 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3868,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1296,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1296,Z1296⟩,⟨Z2193,(R (R Z6346 u64 64) u128 128),Z2193,Z2193⟩,⟨(R u57 Z2918 57),(R (R Z7385 u77 77) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4366 u91 91),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R (R Z1498 u77 77) u125 125),(R (R (R Z5439 u32 32) u91 91) u96 96),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2406,(R Z6790 u111 111),Z2406,Z2406⟩,⟨Z3093,(R Z7615 u111 111),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3531,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),Z4928,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1827 4),(R (R Z5606 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2672,(R (R Z7036 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z384,Z3754,Z384,Z384⟩,⟨Z1162,Z5055,Z1162,Z1162⟩,⟨Z2033,Z5742,Z2033,Z2033⟩,⟨(R u117 Z2781 117),Z7198,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z660 14),(R Z3915 u91 91),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1330,Z5263,Z1330,Z1330⟩,⟨(R Z2236 u111 111),(R (R Z6598 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2942 121),Z7449,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4433 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,(R Z5462 u91 91),Z1544,Z1544⟩,⟨Z2459,Z6839,Z2459,Z2459⟩,⟨Z3183,(R (R Z7659 u64 64) u128 128),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3261 u111 111) u125 125) u128 128),Z7733,(R u1 Z18 1)⟩,⟨Z913,(R (R Z4463 u32 32) u96 96),Z913,Z913⟩,⟨Z1595,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1595,Z1595⟩,⟨(R Z2506 u128 128),Z6889,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z228,Z3589,Z228,Z228⟩,⟨Z1098,Z4972,Z1098,Z1098⟩,⟨(R u53 Z1874 53),(R (R Z5643 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2706,Z7078,Z2706,Z2706⟩⟩,⟨⟨Z500,Z3795,Z500,Z500⟩,⟨Z1209,(R (R Z5126 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2079 u102 102),Z5842,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u117 Z2836 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z710,Z4228,Z710,Z710⟩,⟨Z1398,(R (R Z5343 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2278,Z6736,Z2278,Z2278⟩,⟨(R u121 Z2981 121),Z7490,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3385,Z7782,(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,Z4608,Z970,Z970⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨Z2600,(R Z6943 u111 111),Z2600,Z2600⟩⟩,⟨⟨Z323,Z3672,Z323,Z323⟩,⟨Z1119,(R Z4991 u102 102),Z1119,Z1119⟩,⟨Z1950,(R Z5661 u102 102),Z1950,Z1950⟩,⟨(R u53 Z2728 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3835,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1245 57),Z5197,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2145 42),Z5978,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2898,(R (R (R Z7331 u64 64) u77 77) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z729,(R (R (R Z4318 u32 32) u91 91) u96 96),Z729,Z729⟩,⟨Z1458,Z5414,Z1458,Z1458⟩,⟨(R u42 Z2359 42),(R Z6770 u77 77),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u121 Z3036 121),(R (R Z7563 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3489,(R Z7820 u111 111),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),Z4711,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1797,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1797,Z1797⟩,⟨Z2648,Z7009,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z352 4),Z3713,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1139,Z5026,Z1139,Z1139⟩,⟨Z2010,Z5721,Z2010,Z2010⟩,⟨Z2753,(R Z7173 u77 77),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z587 68),Z3876,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1305,(R (R Z5241 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2207,Z6402,Z2207,Z2207⟩,⟨(R u57 Z2925 57),(R (R (R Z7394 u64 64) u77 77) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z791,(R Z4374 u102 102),Z791,Z791⟩,⟨(R u14 Z1506 14),(R (R Z5443 u91 91) u102 102),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2410,Z6800,Z2410,Z2410⟩,⟨(R Z3100 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3539,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R (R Z4939 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),(R (R Z5620 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,(R Z7056 u77 77),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z398 1),Z3759,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1169,(R (R Z5075 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2042,Z5748,Z2042,Z2042⟩,⟨(R u117 Z2788 117),Z7202,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4070 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1335,Z5281,Z1335,Z1335⟩,⟨(R Z2240 u111 111),(R Z6677 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4441 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5476 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2469,(R (R Z6847 u64 64) u128 128),Z2469,Z2469⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7675 u111 111),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,Z7749,(R u65 Z23 65)⟩,⟨Z924,(R (R Z4467 u32 32) u96 96),Z924,Z924⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5515 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6907,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3595,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1103,Z4977,Z1103,Z1103⟩,⟨(R u53 Z1887 53),(R (R Z5647 u32 32) u96 96),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2713,(R (R Z7094 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z515,Z3805,Z515,Z515⟩,⟨Z1218,Z5139,Z1218,Z1218⟩,⟨Z2083,Z5849,Z2083,Z2083⟩,⟨(R u117 Z2846 117),(R Z7290 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z714,(R (R Z4264 u32 32) u96 96),Z714,Z714⟩,⟨Z1418,(R (R Z5348 u32 32) u96 96),Z1418,Z1418⟩,⟨(R Z2290 u106 106),Z6740,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3001 57),Z7503,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,(R (R Z7790 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z4660,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1762 u106 106),Z5555,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,Z6965,Z2607,Z2607⟩⟩,⟨⟨Z330,Z3679,Z330,Z330⟩,⟨Z1124,(R Z5000 u102 102),Z1124,Z1124⟩,⟨Z1984,(R Z5678 u102 102),Z1984,Z1984⟩,⟨(R u53 Z2735 53),Z7146,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3841,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1256,(R Z5217 u91 91),Z1256,Z1256⟩,⟨(R u42 Z2154 42),(R (R Z6099 u64 64) u128 128),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z2907 u128 128),(R (R (R Z7352 u64 64) u77 77) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z739,(R Z4326 u91 91),Z739,Z739⟩,⟨Z1472,(R Z5425 u91 91),Z1472,Z1472⟩,⟨(R u14 Z2363 14),(R (R Z6776 u77 77) u111 111),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3072,Z7579,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3501,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R (R Z4908 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1813,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1813,Z1813⟩,⟨Z2660,(R Z7019 u111 111),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z366 68),Z3719,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1153,Z5044,Z1153,Z1153⟩,⟨(R Z2024 u111 111),Z5732,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2757 53),(R Z7182 u77 77),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z602 14),Z3880,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1315,(R (R Z5245 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2215,(R (R Z6447 u64 64) u128 128),Z2215,Z2215⟩,⟨(R u57 Z2929 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4406,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u14 Z1510 14),(R (R Z5451 u91 91) u102 102),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2420,Z6820,Z2420,Z2420⟩,⟨(R Z3104 u128 128),Z7635,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3555,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),(R (R Z4954 u91 91) u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,(R Z7062 u77 77),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z427 65),Z3763,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1178,(R Z5093 u91 91),Z1178,Z1178⟩,⟨Z2052,Z5798,Z2052,Z2052⟩,⟨(R u53 Z2808 53),Z7229,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4130 u91 91),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1339,Z5297,Z1339,Z1339⟩,⟨(R u42 Z2245 42),(R (R Z6686 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2950 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z882,(R (R Z4445 u32 32) u96 96),Z882,Z882⟩,⟨Z1565,(R Z5489 u91 91),Z1565,Z1565⟩,⟨(R Z2477 u64 64),Z6861,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3209 u125 125),(R (R (R Z7686 u64 64) u111 111) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3234 u64 64),(R (R Z7696 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z895,(R (R Z4453 u32 32) u96 96),Z895,Z895⟩,⟨Z1570,(R Z5500 u91 91),Z1570,Z1570⟩,⟨Z2495,(R (R Z6873 u64 64) u128 128),Z2495,Z2495⟩⟩,⟨⟨(R u1 Z186 1),Z3569,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1079,(R Z4963 u91 91),Z1079,Z1079⟩,⟨(R u68 Z1859 68),(R (R Z5636 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2694,Z7070,Z2694,Z2694⟩⟩,⟨⟨(R u42 (R u14 Z459 14) 42),Z3782,(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨Z1186,(R (R Z5118 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2064,Z5808,Z2064,Z2064⟩,⟨(R u53 Z2819 53),Z7252,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z675 14),Z4162,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1349,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1349,Z1349⟩,⟨(R u42 Z2258 42),Z6716,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z2955 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,(R Z7760 u111 111),(R u65 Z30 65)⟩,⟨Z941,(R Z4504 u102 102),Z941,Z941⟩,⟨Z1680,(R (R Z5520 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2575,(R Z6917 u77 77),Z2575,Z2575⟩⟩,⟨⟨Z301,Z3621,Z301,Z301⟩,⟨Z1110,(R (R Z4984 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5652 u32 32) u96 96),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2718,Z7119,Z2718,Z2718⟩⟩,⟨⟨Z532,Z3827,Z532,Z532⟩,⟨Z1231,Z5176,Z1231,Z1231⟩,⟨(R u121 Z2123 121),Z5863,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),(R Z7298 u77 77),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z719,Z4291,Z719,Z719⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5354 u102 102),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u109 Z2326 109),Z6751,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u57 Z3012 57),Z7522,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3452,(R Z7800 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z4683,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1773,Z5571,Z1773,Z1773⟩,⟨Z2613,(R Z6979 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z339 4),Z3691,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1129,Z5008,Z1129,Z1129⟩,⟨Z1998,(R Z5699 u102 102),Z1998,Z1998⟩,⟨(R u117 Z2742 117),(R Z7160 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3861,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1280 121),Z5224,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2162 42),(R Z6273 u77 77),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z2914 57),(R (R Z7367 u77 77) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4354 u91 91),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1495 u125 125),(R (R (R Z5436 u32 32) u91 91) u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u14 Z2368 14),Z6784,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3087,Z7597,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3527,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u68 Z160 68)⟩,⟨(R u53 Z1033 53),(R (R Z4924 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1818,(R (R Z5603 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2667,(R Z7031 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z377 68),Z3729,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1158,Z5052,Z1158,Z1158⟩,⟨Z2030,Z5737,Z2030,Z2030⟩,⟨(R u53 Z2762 53),Z7195,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z657 14),Z3885,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1325,(R Z5255 u102 102),Z1325,Z1325⟩,⟨Z2225,(R Z6557 u111 111),Z2225,Z2225⟩,⟨(R u121 Z2936 121),Z7435,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4425 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1531,(R Z5458 u91 91),Z1531,Z1531⟩,⟨Z2455,Z6831,Z2455,Z2455⟩,⟨(R Z3179 u64 64),Z7653,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7729 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z905,(R (R Z4459 u32 32) u96 96),Z905,Z905⟩,⟨(R Z1574 u32 32),(R Z5506 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6880 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3579,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1090,(R Z4967 u102 102),Z1090,Z1090⟩,⟨(R u68 Z1864 68),(R (R Z5640 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2703,Z7074,Z2703,Z2703⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3789,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1203 u32 32),(R (R Z5123 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2076,Z5813,Z2076,Z2076⟩,⟨(R u117 Z2833 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z706,(R (R Z4202 u32 32) u96 96),Z706,Z706⟩,⟨Z1364,Z5331,Z1364,Z1364⟩,⟨Z2274,(R Z6732 u77 77),Z2274,Z2274⟩,⟨(R u121 Z2976 121),(R Z7486 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,(R (R Z7768 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z967 u91 91),Z4543,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1698 65),Z5533,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2583,Z6940,Z2583,Z2583⟩⟩,⟨⟨Z316,Z3647,Z316,Z316⟩,⟨Z1116,(R (R Z4988 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1946,(R Z5658 u102 102),Z1946,Z1946⟩,⟨(R u53 Z2724 53),Z7128,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z544 u91 91),Z3831,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1235,Z5190,Z1235,Z1235⟩,⟨(R u42 Z2137 42),Z5869,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2892,(R (R Z7304 u77 77) u111 111),Z2892,Z2892⟩⟩,⟨⟨Z723,Z4306,Z723,Z723⟩,⟨(R (R Z1445 u91 91) u96 96),Z5387,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),(R Z6767 u77 77),(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨(R u121 Z3026 121),(R (R Z7551 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3462,(R Z7809 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z4697,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1789,Z1789⟩,⟨Z2639,(R (R Z7000 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z346 4),Z3708,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1135,Z5023,Z1135,Z1135⟩,⟨Z2004,(R Z5706 u102 102),Z2004,Z2004⟩,⟨(R u117 Z2748 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3873,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1299,(R (R Z5236 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2194,Z6350,Z2194,Z2194⟩,⟨(R u57 Z2920 57),(R (R (R Z7387 u64 64) u77 77) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4369 u32 32) u96 96),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R (R Z5440 u32 32) u91 91) u96 96),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2407,(R (R Z6792 u64 64) u128 128),Z2407,Z2407⟩,⟨Z3094,(R (R Z7617 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3533,(R (R Z7848 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1044,Z4931,Z1044,Z1044⟩,⟨(R u4 Z1828 4),(R (R Z5607 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2673,Z7046,Z2673,Z2673⟩⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,⟨Z1163,Z5056,Z1163,Z1163⟩,⟨Z2034,Z5745,Z2034,Z2034⟩,⟨(R u117 Z2783 117),(R Z7199 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z3922 u32 32) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1331,Z5266,Z1331,Z1331⟩,⟨(R Z2237 u111 111),(R (R Z6626 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2943 121),(R Z7450 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4434 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5463 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2461,Z6840,Z2461,Z2461⟩,⟨(R Z3184 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3263 u111 111) u125 125),Z7735,(R u65 Z20 65)⟩,⟨Z914,(R (R Z4464 u32 32) u96 96),Z914,Z914⟩,⟨Z1599,(R (R Z5510 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6898 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u14 Z243 14),Z3591,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1100,Z4973,Z1100,Z1100⟩,⟨(R u53 Z1877 53),(R (R Z5644 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2707,(R Z7079 u111 111),Z2707,Z2707⟩⟩,⟨⟨Z506,Z3800,Z506,Z506⟩,⟨Z1211,(R Z5131 u102 102),Z1211,Z1211⟩,⟨(R Z2080 u102 102),Z5845,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u117 Z2843 117),(R Z7284 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z711,(R Z4254 u91 91),Z711,Z711⟩,⟨Z1403,(R (R Z5345 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2285,Z6737,Z2285,Z2285⟩,⟨(R Z2998 u106 106),Z7492,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3386,(R Z7784 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),Z4651,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u42 Z1729 42),Z5539,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2601,(R (R Z6945 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨Z327,Z3674,Z327,Z327⟩,⟨Z1121,(R Z4993 u102 102),Z1121,Z1121⟩,⟨Z1977,(R Z5662 u102 102),Z1977,Z1977⟩,⟨(R u53 Z2729 53),Z7141,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3837,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2147 42),Z6077,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2901,(R (R Z7340 u77 77) u111 111),Z2901,Z2901⟩⟩,⟨⟨Z730,(R (R (R Z4319 u32 32) u91 91) u96 96),Z730,Z730⟩,⟨Z1469,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1469,Z1469⟩,⟨(R u42 Z2360 42),(R Z6773 u77 77),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u121 Z3037 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3491,(R (R Z7822 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),Z4722,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1799,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1799,Z1799⟩,⟨Z2649,Z7010,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z353 4),Z3715,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1143,Z5027,Z1143,Z1143⟩,⟨Z2013,Z5722,Z2013,Z2013⟩,⟨(R u53 Z2754 53),(R Z7176 u77 77),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3877,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1310,(R (R Z5242 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2210,Z6406,Z2210,Z2210⟩,⟨(R u57 Z2926 57),(R (R Z7395 u77 77) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z793,Z4378,Z793,Z793⟩,⟨Z1507,(R (R Z5445 u91 91) u102 102),Z1507,Z1507⟩,⟨Z2411,(R (R Z6805 u64 64) u128 128),Z2411,Z2411⟩,⟨(R Z3101 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3540,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R Z4940 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R (R Z5621 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,(R Z7057 u77 77),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z415 65),Z3760,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1172,Z5081,Z1172,Z1172⟩,⟨Z2044,Z5750,Z2044,Z2044⟩,⟨(R Z2805 u102 102),Z7208,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4071 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1336,Z5282,Z1336,Z1336⟩,⟨(R Z2241 u111 111),(R Z6678 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2947 57),Z7456,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4442 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5477 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2472,Z6852,Z2472,Z2472⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7677 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,(R Z7751 u111 111),(R u65 Z24 65)⟩,⟨Z930,(R (R Z4468 u32 32) u96 96),Z930,Z930⟩,⟨(R Z1603 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6910,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3596,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1104,Z4978,Z1104,Z1104⟩,⟨(R u117 Z1909 117),(R (R Z5648 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2714,Z7096,Z2714,Z2714⟩⟩,⟨⟨Z517,Z3806,Z517,Z517⟩,⟨Z1221,Z5141,Z1221,Z1221⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5852,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2847 117),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z715,(R Z4266 u102 102),Z715,Z715⟩,⟨(R Z1419 u32 32),(R (R Z5349 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2291 u106 106),Z6742,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3002 57),Z7506,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,(R (R Z7793 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z4668,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5556,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2608,(R Z6968 u111 111),Z2608,Z2608⟩⟩,⟨⟨Z332,Z3680,Z332,Z332⟩,⟨Z1125,(R Z5001 u102 102),Z1125,Z1125⟩,⟨Z1986,(R Z5687 u102 102),Z1986,Z1986⟩,⟨(R u53 Z2736 53),(R Z7149 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3854,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1268 121),(R Z5218 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2157 42),Z6118,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2908,(R Z7353 u77 77),Z2908,Z2908⟩⟩,⟨⟨Z748,(R Z4333 u91 91),Z748,Z748⟩,⟨Z1473,(R Z5428 u91 91),Z1473,Z1473⟩,⟨(R u14 Z2364 14),(R (R (R Z6778 u64 64) u77 77) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3073 u64 64),Z7580,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3503,(R (R Z7832 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1023,(R Z4909 u102 102),Z1023,Z1023⟩,⟨Z1814,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1814,Z1814⟩,⟨Z2661,(R (R Z7021 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z367 68),Z3721,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1154,Z5045,Z1154,Z1154⟩,⟨(R Z2025 u111 111),Z5733,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2758 53),(R Z7184 u77 77),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z653 14),Z3881,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1316,(R (R Z5246 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2217,(R (R Z6490 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2930 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4410,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u14 Z1517 14),(R (R Z5452 u91 91) u102 102),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2421,Z6821,Z2421,Z2421⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7642 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3563,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z4955 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),(R (R Z5632 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2689,(R Z7063 u77 77),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z428 65),Z3775,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1179,(R Z5101 u91 91),Z1179,Z1179⟩,⟨Z2055,Z5800,Z2055,Z2055⟩,⟨(R u53 Z2809 53),(R Z7235 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z669 14),Z4134,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1340,Z5303,Z1340,Z1340⟩,⟨(R u42 Z2246 42),(R (R Z6697 u64 64) u128 128),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z2951 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z885,(R (R Z4446 u32 32) u96 96),Z885,Z885⟩,⟨Z1566,(R Z5490 u91 91),Z1566,Z1566⟩,⟨(R Z2478 u64 64),(R (R Z6862 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3211,(R (R Z7687 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3235 u64 64),(R (R Z7704 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z897,(R (R Z4454 u32 32) u96 96),Z897,Z897⟩,⟨Z1571,(R Z5502 u91 91),Z1571,Z1571⟩,⟨Z2498,(R Z6875 u111 111),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z202 65),Z3574,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1082,(R Z4964 u91 91),Z1082,Z1082⟩,⟨(R u68 Z1860 68),(R (R Z5637 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2697,Z7071,Z2697,Z2697⟩⟩,⟨⟨Z469,Z3784,Z469,Z469⟩,⟨Z1189,(R (R Z5120 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2065,Z5809,Z2065,Z2065⟩,⟨(R u53 Z2820 53),(R Z7254 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z676 14),Z4166,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1353,(R Z5318 u91 91),Z1353,Z1353⟩,⟨Z2259,Z6718,Z2259,Z2259⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7480 u111 111),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R (R Z7762 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z947,Z4517,Z947,Z947⟩,⟨(R u65 Z1689 65),(R Z5525 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z6928 u77 77),Z2576,Z2576⟩⟩,⟨⟨Z302,Z3637,Z302,Z302⟩,⟨Z1113,(R (R Z4985 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1937,(R Z5654 u102 102),Z1937,Z1937⟩,⟨(R u53 Z2721 53),Z7120,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3828,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1232 u96 96),Z5177,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2125 121),Z5864,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),(R Z7301 u77 77),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z720,Z4294,Z720,Z720⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5361 u102 102),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6755,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R u57 Z3013 57),(R (R Z7530 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3456,(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),Z4690,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1779,Z5573,Z1779,Z1779⟩,⟨Z2623,(R (R Z6981 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z340 4),Z3692,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1130,Z5009,Z1130,Z1130⟩,⟨Z2000,(R Z5700 u102 102),Z2000,Z2000⟩,⟨(R u117 Z2744 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3862,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1282 u91 91),Z5228,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,(R (R (R Z6290 u64 64) u77 77) u128 128),Z2189,Z2189⟩,⟨(R u57 Z2916 57),(R (R (R Z7369 u64 64) u77 77) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R Z4358 u91 91),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R (R Z1496 u77 77) u125 125),(R (R (R Z5437 u32 32) u91 91) u96 96),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R u109 Z2377 109),Z6787,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3088,(R Z7602 u111 111),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3528,(R (R Z7842 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z4925 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),(R (R Z5604 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2668,(R (R Z7033 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z378 68),Z3750,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1160,Z5053,Z1160,Z1160⟩,⟨Z2031,Z5738,Z2031,Z2031⟩,⟨(R u53 Z2763 53),Z7196,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z658 14),Z3886,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1326,Z5259,Z1326,Z1326⟩,⟨Z2230,(R (R Z6565 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z2937 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4426 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1533,(R Z5460 u91 91),Z1533,Z1533⟩,⟨Z2456,(R Z6836 u111 111),Z2456,Z2456⟩,⟨(R Z3180 u64 64),Z7655,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3259 u125 125) u128 128),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u1 Z16 1)⟩,⟨Z908,(R (R Z4461 u32 32) u96 96),Z908,Z908⟩,⟨Z1593,(R Z5507 u91 91),Z1593,Z1593⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R (R Z6882 u64 64) u111 111) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3583,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1093,Z4968,Z1093,Z1093⟩,⟨Z1865,(R (R Z5641 u32 32) u96 96),Z1865,Z1865⟩,⟨Z2704,Z7076,Z2704,Z2704⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3792,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1207 u32 32),(R (R Z5124 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2077 u102 102),Z5816,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u117 Z2834 117),(R Z7275 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z707,(R (R Z4204 u32 32) u96 96),Z707,Z707⟩,⟨Z1367,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1367,Z1367⟩,⟨Z2275,Z6733,Z2275,Z2275⟩,⟨(R u121 Z2977 121),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R Z7773 u111 111),Z35⟩,⟨(R Z968 u91 91),Z4599,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u65 Z1700 65),Z5535,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6941,Z2585,Z2585⟩⟩,⟨⟨Z317,Z3651,Z317,Z317⟩,⟨Z1117,(R (R Z4989 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1948,(R Z5659 u102 102),Z1948,Z1948⟩,⟨(R u53 Z2725 53),Z7133,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z545 u91 91),Z3832,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u57 Z1239 57),Z5192,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2138 42),Z5872,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2895,(R Z7305 u77 77),Z2895,Z2895⟩⟩,⟨⟨Z724,(R Z4314 u91 91),Z724,Z724⟩,⟨(R Z1446 u96 96),Z5401,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R Z6768 u77 77),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨(R u121 Z3027 121),(R (R Z7556 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3471,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z4699,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1790,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1790,Z1790⟩,⟨Z2645,(R Z7006 u111 111),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z347 4),Z3710,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1136,Z5024,Z1136,Z1136⟩,⟨Z2007,(R Z5707 u102 102),Z2007,Z2007⟩,⟨(R u117 Z2751 117),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3874,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1300,(R (R Z5238 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2196,Z6358,Z2196,Z2196⟩,⟨(R u57 Z2921 57),(R (R (R Z7391 u64 64) u77 77) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4370 u32 32) u96 96),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1500,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1500,Z1500⟩,⟨Z2408,Z6794,Z2408,Z2408⟩,⟨Z3098,(R Z7620 u111 111),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3534,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),Z4933,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R (R Z5618 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,(R (R Z7052 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z389 1),Z3757,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1164,(R (R Z5060 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2038,Z5746,Z2038,Z2038⟩,⟨(R u117 Z2784 117),Z7200,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z662 14),Z3963,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1333,Z5267,Z1333,Z1333⟩,⟨(R Z2238 u111 111),(R (R Z6650 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2944 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4435 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1548 u96 96),(R Z5474 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2463,Z6843,Z2463,Z2463⟩,⟨Z3203,(R Z7670 u111 111),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R (R Z7740 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z916,(R (R Z4465 u32 32) u96 96),Z916,Z916⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5512 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6900 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u14 Z248 14),Z3593,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1101,Z4975,Z1101,Z1101⟩,⟨(R u53 Z1881 53),(R (R Z5645 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2709,(R (R Z7081 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z512,Z3801,Z512,Z512⟩,⟨Z1212,(R Z5132 u102 102),Z1212,Z1212⟩,⟨Z2081,Z5847,Z2081,Z2081⟩,⟨(R u117 Z2844 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z712,(R (R Z4261 u32 32) u96 96),Z712,Z712⟩,⟨Z1404,(R (R Z5346 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2287,Z6738,Z2287,Z2287⟩,⟨Z2999,(R (R Z7500 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3390,(R (R Z7786 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z4652,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1735,Z5552,Z1735,Z1735⟩,⟨Z2602,(R (R Z6958 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨Z328,Z3675,Z328,Z328⟩,⟨Z1122,(R Z4997 u102 102),Z1122,Z1122⟩,⟨Z1978,(R Z5675 u102 102),Z1978,Z1978⟩,⟨(R u53 Z2731 53),(R Z7142 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3839,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1253 57),(R Z5211 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2149 42),(R (R Z6097 u64 64) u128 128),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2904,(R (R (R Z7342 u64 64) u77 77) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z736,(R (R (R Z4320 u32 32) u91 91) u96 96),Z736,Z736⟩,⟨Z1470,(R Z5420 u91 91),Z1470,Z1470⟩,⟨(R u42 (R u14 Z2361 14) 42),(R Z6774 u77 77),(R u42 (R u14 Z2361 14) 42),(R u42 (R u14 Z2361 14) 42)⟩,⟨(R u121 Z3039 121),Z7568,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3495,(R Z7824 u111 111),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4726,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1802,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1802,Z1802⟩,⟨Z2658,(R Z7013 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z361 68),Z3716,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1146,Z5041,Z1146,Z1146⟩,⟨Z2016,Z5723,Z2016,Z2016⟩,⟨(R u53 Z2755 53),(R Z7179 u77 77),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3878,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1311,(R (R Z5243 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2212,Z6425,Z2212,Z2212⟩,⟨(R u57 Z2927 57),(R (R (R (R Z7396 u64 64) u77 77) u111 111) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4386,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u14 Z1508 14),(R (R Z5447 u91 91) u102 102),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2418,Z6806,Z2418,Z2418⟩,⟨Z3102,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3547,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R Z4952 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),(R (R Z5622 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,(R Z7058 u77 77),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z421 65),Z3761,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1176,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1176,Z1176⟩,⟨Z2046,Z5751,Z2046,Z2046⟩,⟨Z2806,(R (R Z7214 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4072 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1337,Z5294,Z1337,Z1337⟩,⟨Z2242,(R Z6679 u111 111),Z2242,Z2242⟩,⟨(R u57 Z2948 57),Z7457,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z859,(R (R Z4443 u32 32) u96 96),Z859,Z859⟩,⟨Z1553,(R Z5478 u91 91),Z1553,Z1553⟩,⟨(R Z2475 u64 64),Z6857,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7681 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R (R Z7753 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z935,(R Z4490 u102 102),Z935,Z935⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5517 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6912,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3611,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1105,(R (R (R Z4979 u32 32) u96 96) u102 102),Z1105,Z1105⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5649 u32 32) u96 96),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2715,Z7098,Z2715,Z2715⟩⟩,⟨⟨Z519,Z3808,Z519,Z519⟩,⟨Z1224,Z5146,Z1224,Z1224⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5855,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2848 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z716,Z4270,Z716,Z716⟩,⟨(R Z1420 u32 32),(R (R Z5350 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2292 u106 106),Z6743,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3003 57),(R (R Z7511 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,(R Z7794 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),Z4672,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5566,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2609,(R (R Z6970 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨Z333,Z3683,Z333,Z333⟩,⟨Z1126,Z5003,Z1126,Z1126⟩,⟨Z1988,(R Z5691 u102 102),Z1988,Z1988⟩,⟨(R u117 Z2737 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3858,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1270 121),(R Z5219 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2158 42),Z6145,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R Z2909 u128 128),(R Z7358 u77 77),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R Z4334 u91 91),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1474,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1474,Z1474⟩,⟨(R u42 Z2365 42),Z6780,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3074 u64 64),Z7586,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3505,(R Z7834 u111 111),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),Z4912,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1815,(R (R Z5599 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2663,(R (R Z7026 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z371 68),Z3722,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1155,Z5046,Z1155,Z1155⟩,⟨(R Z2027 u111 111),Z5734,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2759 53),(R Z7186 u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z654 14),Z3882,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1317,(R Z5247 u102 102),Z1317,Z1317⟩,⟨Z2219,Z6501,Z2219,Z2219⟩,⟨(R u121 Z2932 121),Z7428,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z809 u96 96),Z4414,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1518,(R (R Z5453 u91 91) u102 102),Z1518,Z1518⟩,⟨(R Z2423 u45 45),Z6823,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7643,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3564,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z4957 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R (R Z5633 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2690,(R Z7064 u77 77),Z2690,Z2690⟩⟩,⟨⟨(R Z436 u77 77),Z3776,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1180,(R (R Z5102 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2056,Z5801,Z2056,Z2056⟩,⟨(R u53 Z2810 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4137 u32 32) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1343,Z5304,Z1343,Z1343⟩,⟨Z2248,(R (R Z6698 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7471 u111 111),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z887,(R (R Z4448 u32 32) u96 96),Z887,Z887⟩,⟨Z1567,(R Z5492 u91 91),Z1567,Z1567⟩,⟨(R Z2480 u64 64),(R Z6866 u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3230,Z7688,Z3230,Z3230⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35160 ok35160)
