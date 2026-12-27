import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s21135 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 11745468587) (lf 126458199326806) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 936833390257324052) (lf 130305886822541) (lf 130305886822541)) (lf 1974385)) (node (node (lf 11476787339) (lf 918833288956182580) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 1022405086678351898) (lf 132503030849709) (lf 132503030849709)) (node (lf 1720516) (lf 7010591492808599076886) (lf 1720516) (lf 1720516)) (lf 17114783975)) (node (node (lf 117657945956486) (lf 1117010364258517078) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124557991190806554) (lf 720652908340871180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 1153035864554209312) (lf 827491) (lf 827491)) (lf 17249050873)) (node (node (lf 10551816850933027127318) (lf 113261375242286) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 15369576645) (lf 5682272792713718054926) (lf 15369576645) (lf 15369576645)) (lf 1007727) (lf 3424567))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 131956831289446) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 855775192826560532) (lf 14027448519) (lf 14027448519)) (lf 132507057660081)) (node (node (lf 81605370651179753903570950) (lf 131950321729590) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170915) (lf 124805307924512) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 7010483408616565243930) (lf 1777753) (lf 1777753)) (lf 141303956185273)) (node (node (lf 12416458905) (lf 11543085086) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 5903651734897633214476) (lf 68723570860085) (lf 68723570860085)) (node (lf 8707908163813707907236) (lf 7674728330355460833316) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326217)) (node (node (lf 88253503491431971867082756) (lf 117659824472116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 7305604285601620901902) (lf 7047028807) (lf 7047028807)) (lf 1859787) (lf 3457359))) (node (node (node (lf 1368199) (lf 126452897726494) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 8855473103149164445786) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 108857825738772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 679987)) (node (node (lf 5436088337) (lf 15301910628) (lf 5436088337) (lf 5436088337)) (node (lf 103366442524850) (lf 140754334040102) (lf 103366442524850) (lf 103366442524850)) (node (lf 16711884953) (lf 855768597770256410) (lf 16711884953) (lf 16711884953)) (lf 2056379)) (node (node (lf 2214813717) (lf 16912449566) (lf 2214813717) (lf 2214813717)) (node (lf 138551150149804) (lf 6936714439023520940044) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076870067985174806694) (lf 1153035865627951152) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293463)) (node (node (lf 1035920284480454790) (lf 16643981366) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 7010555459613533536270) (lf 15638143177) (lf 15638143177)) (lf 7315497005) (lf 3391835))) (node (node (node (lf 1384581) (lf 95666571755566) (lf 1384581) (lf 1384581)) (node (lf 131404458762415) (lf 124804904730644) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 6936696430122569564182) (lf 1728595) (lf 1728595)) (lf 8389566565)) (node (node (lf 12013723795) (lf 927853682350473292) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 140754334302278) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794263) (lf 7969822190140798730272) (lf 1794263) (lf 1794263)) (lf 1720444884832141374)) (node (node (lf 4093812749) (lf 112161729380396) (lf 4093812749) (lf 4093812749)) (node (lf 17047216302) (lf 1153025967607234572) (lf 17047216302) (lf 17047216302)) (node (lf 136905372803301) (lf 1153029269363392572) (lf 136905372803301) (lf 136905372803301)) (lf 3375405)) (node (node (lf 12416524455) (lf 9372026955618059157562) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 1153040261392826382) (lf 42336231399437) (lf 42336231399437)) (lf 8523735143) (lf 3506535)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 139652339056726) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697804) (lf 792721498568917012) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 13577312605488510795824)) (node (node (lf 1155085) (lf 102263507337270) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 140754333941786) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1153024868766679062) (lf 48934106488855) (lf 48934106488855)) (lf 2039929)) (node (node (lf 2214797335) (lf 1035953267547095140) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648939) (lf 855760899175251980) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859779) (lf 1153049058693939232) (lf 1859779) (lf 1859779)) (lf 3162371)) (node (node (lf 1297054836638023696) (lf 136351119769646) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 56630151012419) (lf 6789077437138304417806) (lf 56630151012419) (lf 56630151012419)) (lf 811051) (lf 3391803))) (node (node (node (lf 172037) (lf 3473791) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 136355548954736) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 972878680487821332) (lf 13893198023) (lf 13893198023)) (lf 9445818464107210014896)) (node (node (lf 7600842263877932630150) (lf 12483354682) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 140754333990944) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495359512) (lf 720660608948895770) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1153058410315186360)) (node (node (lf 1269787) (lf 12080021534) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 1153006176397639692) (lf 4094074925) (lf 4094074925)) (node (lf 57731273252903) (lf 7231952430489609371686) (lf 57731273252903) (lf 57731273252903)) (lf 3244303)) (node (node (lf 125906229436579) (lf 131953475846196) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 6789122473134578204686) (lf 5973352521) (lf 5973352521)) (lf 1663147) (lf 3293521))) (node (node (node (lf 598023) (lf 810742499852582956) (lf 598023) (lf 598023)) (node (lf 26941189349391) (lf 124803965157388) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448525) (lf 127550328897556) (lf 14027448525) (lf 14027448525)) (lf 2023635)) (node (node (lf 11879456911) (lf 16107217008) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 1022420481854636088) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696388745191374874) (lf 1153035864151556122) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 14020088513050675347516)) (node (node (lf 1812111373) (lf 1080977167783411742) (lf 1812111373) (lf 1812111373)) (node (lf 69823216705591) (lf 7010555458514021908492) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642343) (lf 1153049059767681072) (lf 66528037642343) (lf 66528037642343)) (lf 3178785)) (node (node (lf 2751782949) (lf 1144050653250650166) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 7010591488410552565774) (lf 6107553867) (lf 6107553867)) (lf 16175177901) (lf 3539291))) (node (node (node (lf 1646737) (lf 918829990421299246) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 124807320944660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761491) (lf 7969714098252183502870) (lf 1761491) (lf 1761491)) (lf 8121147495)) (node (node (lf 945853788618670227) (lf 1026932874152804428) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 136901614280857) (lf 140754334449752) (lf 136901614280857) (lf 136901614280857)) (node (lf 2089175) (lf 846764697050382368) (lf 2089175) (lf 2089175)) (lf 141304358953151)) (node (node (lf 10478164998020239933452) (lf 125355869110316) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 13356277955) (lf 1153040261258608652) (lf 13356277955) (lf 13356277955)) (node (lf 9150666052579048063176) (lf 1044938474623041596) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457327)) (node (node (lf 15637749925) (lf 131955086458956) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 720658405899026452) (lf 51132727140365) (lf 51132727140365)) (lf 8523735087) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 891800691847462932) (lf 44535523106831) (lf 44535523106831)) (lf 141303419363537)) (node (node (lf 774698310208405636) (lf 112159112134710) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961229026328720) (lf 828750299010629664) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384967) (lf 8560145016600784257046) (lf 14564384967) (lf 14564384967)) (lf 13872496543863466033208)) (node (node (lf 3825410069) (lf 1144039658738401380) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 1044912086343385100) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280644) (lf 1153012775078117412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3514795)) (node (node (lf 11208532131) (lf 8855419035764380090414) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 7674521152677973508110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941731) (lf 3522875))) (node (node (node (lf 1351813) (lf 9060139038) (lf 1351813) (lf 1351813)) (node (lf 130304812916909) (lf 139654620758136) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040714383) (lf 103360267517972) (lf 16040714383) (lf 16040714383)) (lf 9445818463007429755056)) (node (node (lf 1140973581) (lf 1116994971095728186) (lf 1140973581) (lf 1140973581)) (node (lf 64325524332597) (lf 1044959919126413348) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711885015) (lf 792718202986954778) (lf 16711885015) (lf 16711885015)) (lf 2056315)) (node (node (lf 6107389979) (lf 13690830878) (lf 6107389979) (lf 6107389979)) (node (lf 103916399665325) (lf 6936696424625011425292) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777095) (lf 7231979452087373643814) (lf 131407277777095) (lf 131407277777095)) (lf 3227925)) (node (node (lf 8412526037914533249156) (lf 8855364995867386429492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 7674566188674247294990) (lf 14027399367) (lf 14027399367)) (lf 8389533805) (lf 3473751))) (node (node (node (lf 79791760605869320014184452) (lf 11543814188) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 140754333827084) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 6789095455934860443670) (lf 14027432137) (lf 14027432137)) (lf 2056371)) (node (node (lf 14026940557) (lf 16644104312) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 140754334187576) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569883) (lf 7010501426313609642016) (lf 14698569883) (lf 14698569883)) (lf 141304224653501)) (node (node (lf 6241345549) (lf 1080990361923141662) (lf 6241345549) (lf 6241345549)) (node (lf 34638307647519) (lf 7674674273965792755724) (lf 34638307647519) (lf 34638307647519)) (node (lf 108807751456828358694338600) (lf 1153025970560024632) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195173)) (node (node (lf 3288670245) (lf 119859250413626) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 846754801445732366) (lf 13758980235) (lf 13758980235)) (lf 16980484301) (lf 3391845))) (node (node (node (lf 7379454317793767374980) (lf 1080959577006932014) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 16845078548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 6125057705276382412822) (lf 14430134467) (lf 14430134467)) (lf 8523800663)) (node (node (lf 1237015) (lf 1117004866700378188) (lf 1237015) (lf 1237015)) (node (lf 1116994424494424216) (lf 140754334580840) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777873) (lf 7305766425083811184672) (lf 1777873) (lf 1777873)) (lf 17114783935)) (node (node (lf 34636831121435) (lf 139649520484396) (lf 34636831121435) (lf 34636831121435)) (node (lf 14161600707) (lf 675618010907705358) (lf 14161600707) (lf 14161600707)) (node (lf 9150666052579047833768) (lf 140750776664134) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3244337)) (node (node (lf 1400875) (lf 117661569302606) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 972859988789870612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175194319) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 131956697071716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920480632667160590) (lf 1044923081459761172) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132507057856721)) (node (node (lf 918828891648401540) (lf 117656804573238) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959857203) (lf 1130507970812559392) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 140747555438614) (lf 14430036119) (lf 14430036119)) (lf 141303956299961)) (node (node (lf 5973155865) (lf 1135039056419192944) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 6936651388628737638412) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 1153018272636338212) (lf 128108474179749) (lf 128108474179749)) (lf 3211529)) (node (node (lf 1351717) (lf 12080037940) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 5903651735997144842254) (lf 1646665) (lf 1646665)) (lf 1958115) (lf 3342661))) (node (node (node (lf 319495) (lf 112159246352414) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 9298239990318203011150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434573) (lf 104459779162132) (lf 62127843434573) (lf 62127843434573)) (lf 974947)) (node (node (lf 2214731789) (lf 14362386518) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 1022425978204897318) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777817) (lf 1153022670011826202) (lf 1777817) (lf 1777817)) (lf 1007675)) (node (node (lf 102264984453258) (lf 15301640222) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916332548268) (lf 720652912367501324) (lf 103916332548268) (lf 103916332548268)) (node (lf 135805189808295) (lf 7674692308155511570480) (lf 135805189808295) (lf 135805189808295)) (lf 3162391)) (node (node (lf 88858040197222780681601030) (lf 14362001462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 1153011674090078222) (lf 14564270277) (lf 14564270277)) (lf 7315693645) (lf 3227993))) (node (node (node (lf 1384583) (lf 1026915281966759980) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 1044959917650018318) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 693636812161368086) (lf 132505178579089) (lf 132505178579089)) (lf 1126035161941164210)) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 140754334220348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605901) (lf 792721501521838112) (lf 68725718605901) (lf 68725718605901)) (lf 139105000063164)) (node (node (lf 6241394709) (lf 7895990184446622285868) (lf 6241394709) (lf 6241394709)) (node (lf 140200551866543) (lf 1153024868095590412) (lf 140200551866543) (lf 140200551866543)) (node (lf 136905372803303) (lf 972878680756518968) (lf 136905372803303) (lf 136905372803303)) (lf 3211559)) (node (node (lf 7046832169) (lf 136351925076026) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 8560145012202737745934) (lf 14698504387) (lf 14698504387)) (lf 7584211047) (lf 3359079))) (node (node (node (lf 10403029131) (lf 12080021509) (lf 10403029131) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 1022405086409916438) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564352197) (lf 6789194535126662774806) (lf 14564352197) (lf 14564352197)) (lf 7986667575)) (node (node (lf 84023517546404981246148614) (lf 963883579015348302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 6493893502061884063756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1712289) (lf 8560145022098342395936) (lf 1712289) (lf 1712289)) (lf 17249067261)) (node (node (lf 17044242358287) (lf 981880382318624814) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953832472922519257092) (lf 828740400520003598) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1007725) (lf 3424565)) (node (node (lf 3020251147) (lf 138552290541646) (lf 3020251147) (lf 3020251147)) (node (lf 112713566560397) (lf 792718200033984532) (lf 112713566560397) (lf 112713566560397)) (lf 16040911023) (lf 3482023))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 131955757547606) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697860) (lf 84668569567252) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 62129454063665)) (node (node (lf 13624270987) (lf 963869285229969460) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849705) (lf 124804905271322) (lf 132503030849705) (lf 132503030849705)) (node (lf 1769668) (lf 1153022669743390742) (lf 1769668) (lf 1769668)) (lf 17114783959)) (node (node (lf 117657878806662) (lf 1035947770123173978) (lf 117657878806662) (lf 117657878806662)) (node (lf 105016045559987) (lf 792710503452540940) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 972865486616985632) (lf 843875) (lf 843875)) (lf 17249050865)) (node (node (lf 10551816850933027127310) (lf 117659421818926) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 15369609413) (lf 5903633721598635327502) (lf 15369609413) (lf 15369609413)) (lf 909387) (lf 3473719))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 103915728511147) (lf 136354877866086) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967751) (lf 96763197653012) (lf 131405666967751) (lf 131405666967751)) (lf 141303419314353)) (node (node (lf 81605370723237347941498886) (lf 136348368306230) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 137999447457824) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882073) (lf 7305631313796454940698) (lf 66526426882073) (lf 66526426882073)) (lf 141303956054201)) (node (node (lf 14563942553) (lf 963864884028997662) (lf 14563942553) (lf 14563942553)) (node (lf 4094124077) (lf 6789095450437302304780) (lf 4094124077) (lf 4094124077)) (node (lf 1044961022799544484) (lf 140748494962724) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 119858847760436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 693632414114856974) (lf 5436416069) (lf 5436416069)) (lf 1859755) (lf 3490127))) (node (node (node (lf 1630343) (lf 139646903238686) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 9372063007504822370404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 114355383959572) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 111830139851395718072385586)) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (node (lf 101167217918116) (lf 1022431476434206768) (lf 101167217918116) (lf 101167217918116)) (node (lf 1794139) (lf 1153025968546758682) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 2214813709) (lf 17046683678) (lf 2214813709) (lf 2214813709)) (node (lf 1564735) (lf 7010501415318493364236) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1153040263674527792) (lf 1908841) (lf 1908841)) (lf 3490077)) (node (node (lf 1035923583082487942) (lf 16912449590) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 7674638246268285353998) (lf 1663051) (lf 1663051)) (lf 16175177957) (lf 3440987))) (node (node (node (lf 1646725) (lf 837765197128482862) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 124805307432980) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 7010483406417541988374) (lf 6107619411) (lf 6107619411)) (lf 8389566517)) (node (node (lf 14161207443) (lf 927853682484691020) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 124808529150032) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794255) (lf 828750298540867616) (lf 1794255) (lf 1794255)) (lf 1720444884832075838)) (node (node (lf 6241296397) (lf 113261241024556) (lf 6241296397) (lf 6241296397)) (node (lf 139650796044462) (lf 891789698207891468) (lf 139650796044462) (lf 139650796044462)) (node (lf 136904835899593) (lf 1153030368875036732) (lf 136904835899593) (lf 136904835899593)) (lf 3457325)) (node (node (lf 15637749927) (lf 117661435084876) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688525) (lf 140747018567694) (lf 51132458688525) (lf 51132458688525)) (lf 7449927759) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 125358956118106) (lf 11745452171) (lf 11745452171)) (node (lf 1062962225558880396) (lf 828750296124751892) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303419363561)) (node (node (lf 5167521805) (lf 1089590) (lf 5167521805) (lf 5167521805)) (node (lf 797232803100295312) (lf 1022407286104293408) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104419557713788998) (lf 7305766419586253045782) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 66527500640313)) (node (node (lf 3825410071) (lf 1117018060839911524) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 891789696731086860) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 6789149506826970382372) (lf 1859747) (lf 1859747)) (lf 3227907)) (node (node (lf 10805772432) (lf 138550143057966) (lf 10805772432) (lf 10805772432)) (node (lf 56630687948871) (lf 6936651389728249266190) (lf 56630687948871) (lf 56630687948871)) (lf 614443) (lf 3440955))) (node (node (node (lf 303109) (lf 3506559) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 138554572243056) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197967) (lf 101161244229652) (lf 13893197967) (lf 13893197967)) (lf 8892402629997261095088)) (node (node (lf 927837190414786694) (lf 918836587491065914) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339638579237) (lf 1022408385884373028) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549304248486395928) (lf 8560009910810986151962) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1153058410315055288)) (node (node (lf 2080595987) (lf 442398) (lf 2080595987) (lf 2080595987)) (node (lf 68723570810925) (lf 6125039685380314759180) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563847118798918) (lf 8560118003799113007142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260687)) (node (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047094345) (lf 6936696425724523053070) (lf 7047094345) (lf 7047094345)) (lf 9224444023323630321834) (lf 3342673))) (node (node (node (lf 598033) (lf 94566925910060) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 1022405085738827788) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595533) (lf 17180622868) (lf 132505178595533) (lf 132505178595533)) (lf 2023603)) (node (node (lf 14026940559) (lf 16107233392) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 1130506872911527992) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388745191309338) (lf 1153040262198132762) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 14020088513050675216444)) (node (node (lf 4093861909) (lf 1080981565829988382) (lf 4093861909) (lf 4093861909)) (node (lf 34638576082975) (lf 792710506405560332) (lf 34638576082975) (lf 34638576082975)) (node (lf 66528037642341) (lf 846777891189915704) (lf 66528037642341) (lf 66528037642341)) (lf 3277089)) (node (node (lf 3288670247) (lf 112162668904506) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 828740402936217614) (lf 13893214411) (lf 13893214411)) (lf 16980484325) (lf 3318163))) (node (node (node (lf 1384601) (lf 963865986695086126) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 124807857881108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794259) (lf 720658409925640214) (lf 1794259) (lf 1794259)) (lf 8121147479)) (node (node (lf 3556941843) (lf 1026932874287022156) (lf 3556941843) (lf 3556941843)) (node (lf 101716906541208) (lf 127558583386204) (lf 101716906541208) (lf 101716906541208)) (node (lf 2089167) (lf 8560136014899087638560) (lf 2089167) (lf 2089167)) (lf 17249067247)) (node (node (lf 10478164998020239884300) (lf 131952938975276) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 13624713411) (lf 1044912086343974924) (lf 13624713411) (lf 13624713411)) (node (lf 9150666052579048063144) (lf 140750105575484) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522863)) (node (node (lf 12416589993) (lf 136353133035596) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 828744798566531092) (lf 51132458639373) (lf 51132458639373)) (lf 7449731119) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 138553095848026) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758551622) (lf 936836688792256532) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 141303419363505)) (node (node (lf 918813498284261508) (lf 112159246352438) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1080961229026295952) (lf 1022418281220735008) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441649815) (lf 1153025968278323222) (lf 119311441649815) (lf 119311441649815)) (lf 113643491687329514818043960)) (node (node (lf 5972893717) (lf 1080990363332509798) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 140746883760140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 6936768495413189017636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)) (node (node (lf 11476967587) (lf 9298194936729743179822) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 675618015605342222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056429) (lf 3350935))) (node (node (node (lf 1613957) (lf 102263641554974) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 139654889193596) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781587041621250719886) (lf 1044938474622779412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 974965)) (node (node (lf 2214731791) (lf 13691297868) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 140754334023716) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 1153018271965249562) (lf 136903762043033) (lf 136903762043033)) (lf 1024123)) (node (node (lf 50031738740763) (lf 13825064990) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021045) (lf 7010483400919983849484) (lf 139100906021045) (lf 139100906021045)) (node (lf 135805324288167) (lf 1153025969352065062) (lf 135805324288167) (lf 135805324288167)) (lf 3277077)) (node (node (lf 8412526040113757855876) (lf 12482723894) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270279) (lf 720654011879129102) (lf 14564270279) (lf 14564270279)) (lf 7584194637) (lf 3490135))) (node (node (node (lf 1106053) (lf 11543830572) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 124804099375118) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 6936669408524805292054) (lf 132505178579145) (lf 132505178579145)) (lf 1859795)) (node (node (lf 11879587985) (lf 16912449541) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 1130512370738184252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698504347) (lf 7010510433512864399392) (lf 14698504347) (lf 14698504347)) (lf 140754468946156)) (node (node (lf 6241624091) (lf 1135039055815114782) (lf 6241624091) (lf 6241624091)) (node (lf 69823216672815) (lf 828739303424589836) (lf 69823216672815) (lf 69823216672815)) (node (lf 108807751488355205353373736) (lf 1153030368606601272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260709)) (node (node (lf 3825541157) (lf 125356808634426) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 1153024868229808142) (lf 13893198019) (lf 13893198019)) (lf 16980484269) (lf 3424613))) (node (node (node (lf 1138699) (lf 1116988374025961518) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 127558583386132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 7305649325995941199894) (lf 14430134419) (lf 14430134419)) (lf 8523800631)) (node (node (lf 47832447049751) (lf 1117004866834595916) (lf 47832447049751) (lf 47832447049751)) (node (lf 136351858360472) (lf 639588114242846732) (lf 136351858360472) (lf 136351858360472)) (node (lf 2105561) (lf 7674701306558673305632) (lf 2105561) (lf 2105561)) (lf 17114718399)) (node (node (lf 18144022421519) (lf 7896134299634698403884) (lf 18144022421519) (lf 18144022421519)) (node (lf 14161633475) (lf 693632409685622798) (lf 14161633475) (lf 14161633475)) (node (lf 9150666052578913616040) (lf 140751447752784) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309873)) (node (node (lf 3154485291) (lf 119860592590926) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 82469546278932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175194287) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 136354743648356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300615) (lf 140748226035732) (lf 114912858300615) (lf 114912858300615)) (lf 132507057856689)) (node (node (lf 1171471) (lf 119855827861558) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 1022425977802244128) (lf 3557187603) (lf 3557187603)) (node (lf 16577650839) (lf 6493974574551758274586) (lf 16577650839) (lf 16577650839)) (lf 136905775456441)) (node (node (lf 10805780631) (lf 1135043454465704056) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 7231799293808627335180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307497435301) (lf 1153022670682914852) (lf 130307497435301) (lf 130307497435301)) (lf 3227913)) (node (node (lf 55528357437477) (lf 102266661453876) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 6789095451536813932558) (lf 4899528773) (lf 4899528773)) (lf 2056431) (lf 3260743))) (node (node (node (lf 581639) (lf 113258757996574) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 8855419057754612645974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523155985) (lf 1044939574134423572) (lf 44535523155985) (lf 44535523155985)) (lf 974931)) (node (node (lf 3288473613) (lf 14362402902) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447603) (lf 936839988602601510) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711885001) (lf 7010609509406131847194) (lf 16711885001) (lf 16711885001)) (lf 2072827)) (node (node (lf 119857170497674) (lf 15435874334) (lf 119857170497674) (lf 119857170497674)) (node (lf 1135011022429913260) (lf 8560009903114404757516) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394310) (lf 1153024870511509552) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211543)) (node (node (lf 88859811084653856798556166) (lf 14630469686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 7674593210272011567118) (lf 15638012101) (lf 15638012101)) (lf 7315693613) (lf 3277145))) (node (node (node (lf 1646727) (lf 1116987274514333740) (lf 1646727) (lf 1646727)) (node (lf 105015240155303) (lf 140752723230734) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948553) (lf 1153006177068728342) (lf 16174948553) (lf 16174948553)) (lf 8389599349)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 140754334236734) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 1153018272367902752) (lf 6241869901) (lf 6241869901)) (lf 2089087)) (node (node (lf 4093911053) (lf 98967589650476) (lf 4093911053) (lf 4093911053)) (node (lf 12819316910) (lf 7231979437793722482700) (lf 12819316910) (lf 12819316910)) (node (lf 132506789404841) (lf 1153040264211398712) (lf 132506789404841) (lf 132506789404841)) (lf 3227943)) (node (node (lf 7046897705) (lf 138550948364346) (lf 7046897705) (lf 7046897705)) (node (lf 14698504331) (lf 1153025967741452302) (lf 14698504331) (lf 14698504331)) (lf 8523751535) (lf 3408231))) (node (node (node (lf 11476770955) (lf 12080685108) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795126800) (lf 1022407285433204758) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14497235140) (lf 7010555464011580047382) (lf 14497235140) (lf 14497235140)) (lf 17114800375)) (node (node (lf 83573018345606) (lf 981902375437156438) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124558541550665754) (lf 639588119074684940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2105505) (lf 1153025968949411872) (lf 2105505) (lf 2105505)) (lf 141304358969585)) (node (node (lf 34636696870935) (lf 1135002771930923054) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953940559313576148996) (lf 855761998686879758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 893003) (lf 3473717)) (node (node (lf 3959808043) (lf 139651802185806) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 828746997589819412) (lf 130306155323589) (lf 130306155323589)) (lf 17114718415) (lf 3359091))))) (node (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 136353804124246) (lf 12550774955) (lf 12550774955)) (node (lf 936861435992506508) (lf 1044919782924828692) (lf 936861435992506508) (lf 936861435992506508)) (lf 13577312605488510992464)) (node (node (lf 11476885643) (lf 1026919680013271092) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849681) (lf 137999044804634) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 7010609507207108591638) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 1253401) (lf 1080983766262743130) (lf 1253401) (lf 1253401)) (node (lf 105016045559979) (lf 828739301008375820) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 1044923081460252704) (lf 1876195) (lf 1876195)) (lf 17249018097)) (node (node (lf 10551816850382935736334) (lf 119858445107246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412634141899923931268) (lf 6124994650483552600078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909355) (lf 3309881))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 138553901154406) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 140749299908628) (lf 114912858267791) (lf 114912858267791)) (lf 132506789224625)) (node (node (lf 783705509597364358) (lf 139647037456438) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824099) (lf 1044959918857977888) (lf 12550824099) (lf 12550824099)) (node (lf 1549287205854838808) (lf 7674566195271317061658) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 136904835801273)) (node (node (lf 14564139161) (lf 11677319198) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 6936669403027247153164) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062975421309026468) (lf 1153018272770555942) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244301)) (node (node (lf 88255274414894044227608580) (lf 125356405981236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286981) (lf 1153006176531857422) (lf 5973286981) (lf 5973286981)) (lf 2056395) (lf 3244369))) (node (node (node (lf 204807) (lf 139647037456414) (lf 204807) (lf 204807)) (node (lf 1433647) (lf 9298240003512342544486) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 140751447654420) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2056439)) (node (node (lf 9731956877) (lf 15436128358) (lf 9731956877) (lf 9731956877)) (node (lf 103366241173668) (lf 124806381666352) (lf 103366241173668) (lf 103366241173668)) (node (lf 50033349713947) (lf 1153030366593335322) (lf 50033349713947) (lf 50033349713947)) (lf 68726792364093)) (node (node (lf 4093911067) (lf 981896874993221662) (lf 4093911067) (lf 4093911067)) (node (lf 34638576148527) (lf 7674584201973245181964) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454243941) (lf 1044931877553274928) (lf 62129454243941) (lf 62129454243941)) (lf 3490079)) (node (node (lf 1035923583015338118) (lf 17046683702) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 1153018271159943182) (lf 5302231115) (lf 5302231115)) (lf 16980517101) (lf 3473755))) (node (node (node (lf 1253521) (lf 11678031918) (lf 1253521) (lf 1253521)) (node (lf 105015105904783) (lf 124806381305876) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586627) (lf 7305631311597431685142) (lf 6107586627) (lf 6107586627)) (lf 7852564533)) (node (node (lf 12013756563) (lf 963882479369502796) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 1044959922079203408) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2089179) (lf 1153022670414479392) (lf 2089179) (lf 2089179)) (lf 14093884496544902529086)) (node (node (lf 6241624085) (lf 117659287601196) (lf 6241624085) (lf 6241624085)) (node (lf 1597507) (lf 936825694481678348) (lf 1597507) (lf 1597507)) (node (lf 136905372803273) (lf 1153035866433257532) (lf 136905372803273) (lf 136905372803273)) (lf 3522861)) (node (node (lf 11879653541) (lf 119860458373196) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 1153049057485979662) (lf 51132727140421) (lf 51132727140421)) (lf 7449927727) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 126458467762266) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027648652) (lf 846764694902669332) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 132507192074449)) (node (node (lf 5167751181) (lf 442375) (lf 5167751181) (lf 5167751181)) (node (lf 1080961229026328744) (lf 1022408385615937568) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104419557713788950) (lf 7674701301061115166742) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 13872496543863466164312)) (node (node (lf 5972893719) (lf 1135032459349426276) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 936825693675880460) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 6936723459416915230756) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 1335331) (lf 139649654702126) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 7010438366023221690382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 109412288176133264657432618) (lf 3473723))) (node (node (node (lf 565253) (lf 3539327) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 139654083887216) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 140749836845076) (lf 16040714439) (lf 16040714439)) (lf 9445818464107209818288)) (node (node (lf 927837190347636870) (lf 1026922978548154426) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286629) (lf 1022418281489170468) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777879) (lf 1153009475872096282) (lf 1777879) (lf 1777879)) (lf 1121531562716496056)) (node (node (lf 3959676955) (lf 12482723870) (lf 3959676955) (lf 3959676955)) (node (lf 8389107765) (lf 6493974566855176880140) (lf 8389107765) (lf 8389107765)) (node (lf 108203214782563847118798886) (lf 1153022670817132582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178773)) (node (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 7010483402019495477262) (lf 7047159881) (lf 7047159881)) (lf 1941613) (lf 3359063))) (node (node (node (lf 598041) (lf 837764097616855084) (lf 598041) (lf 598041)) (node (lf 26941189316623) (lf 1022421578413490188) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858316945) (lf 140753058463764) (lf 114912858316945) (lf 114912858316945)) (lf 2056419)) (node (node (lf 10805715085) (lf 16643981317) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 101161714286648) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584816600607743361050) (lf 1044919782925369370) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14020088513050138345532)) (node (node (lf 6241345557) (lf 1080983764853276702) (lf 6241345557) (lf 6241345557)) (node (lf 69823216705583) (lf 1153018271025725452) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500738633) (lf 1153024871048380472) (lf 66527500738633) (lf 66527500738633)) (lf 3326241)) (node (node (lf 3825541159) (lf 113262180548666) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 1153022669206519822) (lf 13758980291) (lf 13758980291)) (lf 15906676941) (lf 3514795))) (node (node (node (lf 1646745) (lf 981880385204600878) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 124808529051668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 8560009908611962896406) (lf 1728707) (lf 1728707)) (lf 8121147447)) (node (node (lf 3556974613) (lf 1035940073541779532) (lf 3556974613) (lf 3556974613)) (node (lf 136351858458792) (lf 17181925468) (lf 136351858458792) (lf 136351858458792)) (node (lf 17114521807) (lf 1153024869437767712) (lf 17114521807) (lf 17114521807)) (lf 141304358887615)) (node (node (lf 18144022454295) (lf 136350985551916) (lf 18144022454295) (lf 18144022454295)) (node (lf 14161584323) (lf 140746884349964) (lf 14161584323) (lf 14161584323)) (node (lf 8855486620552901755048) (lf 1153049060572987452) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178801)) (node (node (lf 15637815465) (lf 138552156323916) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 846759197344448532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194343) (lf 3539307)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 139652607492186) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364581849158054887438) (lf 972865486348091412) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 132507191877809)) (node (node (lf 7527046280383705464964) (lf 113258757996598) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961228892078224) (lf 1022420480244023328) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134423) (lf 7674728322658879438870) (lf 14430134423) (lf 14430134423)) (lf 13872496543862660726840)) (node (node (lf 3825475609) (lf 1135033558861054054) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 5903633720499123699724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 7010555471708161441828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3383707)) (node (node (lf 11476983971) (lf 9298239972726016966702) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 8559964868217642598414) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941707) (lf 3547567))) (node (node (node (lf 122887) (lf 1089566) (lf 122887) (lf 122887)) (node (lf 103915460010125) (lf 9372062994310682837068) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 140750105313300) (lf 1712209) (lf 1712209)) (lf 958547)) (node (node (lf 3288473615) (lf 13825515598) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 1130506871703568422) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777865) (lf 7010591495007622332442) (lf 1777865) (lf 1777865)) (lf 1040507)) (node (node (lf 120409073868947) (lf 14362001438) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100906021037) (lf 7305631306099873546252) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608413863) (lf 828759094633889840) (lf 128108608413863) (lf 128108608413863)) (lf 3293461)) (node (node (lf 1368103) (lf 13690830902) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8560009904213916385294) (lf 15638012103) (lf 15638012103)) (lf 7584194605) (lf 3178841))) (node (node (node (lf 1187975) (lf 918828890909671468) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 1022405085873045518) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948557) (lf 7010456384819777716246) (lf 16174948557) (lf 16174948557)) (lf 1859763)) (node (node (lf 14027071633) (lf 16912523388) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 124807186972732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 7010555469509138186272) (lf 120410684874907) (lf 120410684874907)) (lf 1153060609606910140)) (node (node (lf 2214764557) (lf 1144046255204073502) (lf 2214764557) (lf 2214764557)) (node (lf 69823216672799) (lf 1153022669072302092) (lf 69823216672799) (lf 69823216672799)) (node (lf 132506789404901) (lf 936849883737489464) (lf 132506789404901) (lf 132506789404901)) (lf 3309861)) (node (node (lf 7046766629) (lf 126456320278586) (lf 7046766629) (lf 7046766629)) (node (lf 14698537163) (lf 7674701296663068655630) (lf 14698537163) (lf 14698537163)) (lf 15906480301) (lf 3457381))) (node (node (node (lf 1006739467) (lf 1144009971790233646) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 17181728788) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7305658333195195957270) (lf 14698569923) (lf 14698569923)) (lf 7986798679)) (node (node (lf 84022336846697872777953286) (lf 1135019265209892940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1116994424494424216) (lf 5903597691702104670220) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777825) (lf 7969849211738563002400) (lf 1777825) (lf 1777825)) (lf 9445881521099734106302)) (node (node (lf 34636831121431) (lf 98967723868206) (lf 34636831121431) (lf 34636831121431)) (node (lf 1613893) (lf 720654007852498958) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 140751984623704) (lf 909421) (lf 909421)) (lf 3375413)) (node (node (lf 3020251171) (lf 131955220676686) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082885) (lf 140747554865172) (lf 114912724082885) (lf 114912724082885)) (lf 17114718439) (lf 3441009)))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 138553766936676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448523) (lf 855774093314916372) (lf 14027448523) (lf 14027448523)) (lf 141303419347153)) (node (node (lf 43433863667727) (lf 125353251864630) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959873587) (lf 1022431475360464928) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 6789122479731647971354) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369)) (node (node (lf 12416393367) (lf 1144050653720461432) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 7674521151578461880332) (lf 1548349) (lf 1548349)) (node (lf 1062977070778040516) (lf 1153024869706203172) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260681)) (node (node (lf 55528894308389) (lf 112162266251316) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 6936669404126758780942) (lf 5436416071) (lf 5436416071)) (lf 1958091) (lf 3375437))) (node (node (node (lf 1171591) (lf 117656804573214) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 9298239994716249522262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 140750239547412) (lf 62127843418185) (lf 62127843418185)) (lf 974899)) (node (node (lf 5435957261) (lf 14630821978) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 124805710577702) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711884953) (lf 846761398515499034) (lf 16711884953) (lf 16711884953)) (lf 2089211)) (node (node (lf 119859250946194) (lf 16107044894) (lf 119859250946194) (lf 119859250946194)) (node (lf 138551150198964) (lf 1153009474932572172) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870068535266394278) (lf 1153025970023153712) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227927)) (node (node (lf 783718705347707014) (lf 15301640246) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 747675609643401230) (lf 14564335817) (lf 14564335817)) (lf 8389501005) (lf 3342681))) (node (node (node (lf 1187973) (lf 810743599364210734) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 140754333843470) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 6493974572352735019030) (lf 16174948497) (lf 16174948497)) (lf 8121131109)) (node (node (lf 1812111379) (lf 17046683655) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813353) (lf 140754334285892) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369947) (lf 6936804522011184791584) (lf 8389369947) (lf 8389369947)) (lf 1720444884832141422)) (node (node (lf 6241394701) (lf 11543167020) (lf 6241394701) (lf 6241394701)) (node (lf 139650796044462) (lf 855760901188861964) (lf 139650796044462) (lf 139650796044462)) (node (lf 136904835915977) (lf 140749837140024) (lf 136904835915977) (lf 136904835915977)) (lf 3260711)) (node (node (lf 11342766245) (lf 139650460008506) (lf 11342766245) (lf 11342766245)) (node (lf 8043708269824413548682) (lf 891790797719519246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584211023) (lf 3424615))) (node (node (node (lf 13624254603) (lf 12080021511) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 124804636835862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1769682) (lf 1153018271696814102) (lf 1769682) (lf 1769682)) (lf 16712130791)) (node (node (lf 963853893275631750) (lf 1035945571099918422) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 1152999579327774732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248755921) (lf 891800693324169248) (lf 17248755921) (lf 17248755921)) (lf 17249067257)) (node (node (lf 34636696870927) (lf 102266258800686) (lf 34636696870927) (lf 34636696870927)) (node (lf 13758931139) (lf 78071499751438) (lf 13758931139) (lf 13758931139)) (lf 892971) (lf 3522869)) (node (node (lf 3959775267) (lf 119861129461846) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 846761396367736852) (lf 114912724033677) (lf 114912724033677)) (lf 17114718383) (lf 3391859))))) (node (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 138552827412566) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 140747823333396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13577312605488510992432)) (node (node (lf 13624369291) (lf 1116991671687872519) (lf 13624369291) (lf 13624369291)) (node (lf 132503030833321) (lf 1044959918455324698) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106587159) (lf 846759199492243478) (lf 48934106587159) (lf 48934106587159)) (lf 1144050661371723990)) (node (node (lf 1677910037) (lf 1117012563281772634) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 846753699786293260) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 140748226527264) (lf 1892579) (lf 1892579)) (lf 1157564759124410608)) (node (node (lf 1318945) (lf 126455514972206) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 6493929531958414721038) (lf 1630279) (lf 1630279)) (lf 811083) (lf 3359035))) (node (node (node (lf 106501) (lf 3441023) (lf 106501) (lf 106501)) (node (lf 95119232770189) (lf 139653412798566) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448463) (lf 846777889042399252) (lf 14027448463) (lf 14027448463)) (lf 9445818464107210014928)) (node (node (lf 927820697673220230) (lf 12483338298) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824083) (lf 140752723378208) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601495359512) (lf 7969714100451206758426) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1153058410315186392)) (node (node (lf 972878685320454294) (lf 1080959575597105182) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107771) (lf 693631314603229196) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 7010591501604692099110) (lf 1892455) (lf 1892455)) (lf 3162383)) (node (node (lf 99517413499043) (lf 126455917625396) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 6493974567954688507918) (lf 7047028805) (lf 7047028805)) (lf 2056363) (lf 3260753))) (node (node (node (lf 335879) (lf 783720902088310828) (lf 335879) (lf 335879)) (node (lf 26941189349415) (lf 9372081032898448162936) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226405969936) (lf 140751984590868) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2023651)) (node (node (lf 10805715087) (lf 15436144742) (lf 10805715087) (lf 10805715087)) (node (lf 103366442524836) (lf 140754334122032) (lf 103366442524836) (lf 103366442524836)) (node (lf 12765696388745191374922) (lf 936833391063072794) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 14020088513050675347548)) (node (node (lf 6241394715) (lf 1135019264605519902) (lf 6241394715) (lf 6241394715)) (node (lf 34638576148511) (lf 6494001588452941152268) (lf 34638576148511) (lf 34638576148511)) (node (lf 66527500755045) (lf 140749300269104) (lf 66527500755045) (lf 66527500755045)) (lf 3522847)) (node (node (lf 1384489) (lf 1135043453861691446) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 6936804512115580141582) (lf 6107537483) (lf 6107537483)) (lf 16175177933) (lf 3490139))) (node (node (node (lf 1384593) (lf 11678048302) (lf 1384593) (lf 1384593)) (node (lf 131404458745999) (lf 124807186710548) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107586579) (lf 7674566193072293806102) (lf 6107586579) (lf 6107586579)) (lf 8523817079)) (node (node (lf 14161240211) (lf 981896877879017548) (lf 14161240211) (lf 14161240211)) (node (lf 136901614280873) (lf 140754334384208) (lf 136901614280873) (lf 136901614280873)) (node (lf 1761487) (lf 7010609512704666730528) (lf 1761487) (lf 1761487)) (lf 17249067255)) (node (node (lf 6241624077) (lf 119858310889516) (lf 6241624077) (lf 6241624077)) (node (lf 4765294659) (lf 1153035863212032012) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803241) (lf 1153040264479834172) (lf 136905372803241) (lf 136905372803241)) (lf 3359023)) (node (node (lf 12416524453) (lf 125358016593996) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 693636807732150292) (lf 44535388872717) (lf 44535388872717)) (lf 8523735119) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 131956025983066) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 855771894291628052) (lf 1695823) (lf 1695823)) (lf 132507192074417)) (node (node (lf 81000834017446539126980612) (lf 1105974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855234388183685070992) (lf 1022413883174158368) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104419007622332438) (lf 855766398747000854) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 13872496543863466164280)) (node (node (lf 2214797333) (lf 1144039658604183652) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 76971988123660) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731139018789) (lf 7010510435711887654948) (lf 57731139018789) (lf 57731139018789)) (lf 3416479)) (node (node (lf 2617548835) (lf 7896134300734210031662) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 7305586271203111387150) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1958125) (lf 3506491))) (node (node (node (lf 1155205) (lf 95666571690014) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 138555109113976) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893165199) (lf 855787287454646292) (lf 13893165199) (lf 13893165199)) (lf 9445818464106941382832)) (node (node (lf 1187857) (lf 1080966174076698682) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 124805576359972) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885015) (lf 7674638252865355120666) (lf 16711885015) (lf 16711885015)) (lf 1153058409375531192)) (node (node (lf 6107160603) (lf 1080966172666970142) (lf 6107160603) (lf 6107160603)) (node (lf 8389107757) (lf 6789122472035066576908) (lf 8389107757) (lf 8389107757)) (node (lf 108203214782563297027211302) (lf 1153024869840420902) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195157)) (node (node (lf 8412490009117514285188) (lf 139650057355316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 7305631307199385174030) (lf 13490512069) (lf 13490512069)) (lf 7584194661) (lf 3424599))) (node (node (node (lf 598057) (lf 11543085061) (lf 598057) (lf 598057)) (node (lf 34637904994319) (lf 124803965747212) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948559) (lf 5903651740395191353366) (lf 16174948559) (lf 16174948559)) (lf 2056403)) (node (node (lf 11879456909) (lf 16644087928) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680279) (lf 124806918537272) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696388194831515674) (lf 140747823874074) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 114852565098911132447113276)) (node (node (lf 4093861901) (lf 1135026961187029022) (lf 4093861901) (lf 4093861901)) (node (lf 69823216705567) (lf 6936804511016068513804) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500738601) (lf 855785090444673080) (lf 66527500738601) (lf 66527500738601)) (lf 3178789)) (node (node (lf 7046766631) (lf 117660227125306) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 7010609502809062080526) (lf 14698520779) (lf 14698520779)) (lf 15906676909) (lf 3375461))) (node (node (node (lf 1646761) (lf 1026916381478387758) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 15234465812) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728659) (lf 1153009475603660822) (lf 1728659) (lf 1728659)) (lf 8523800679)) (node (node (lf 10182836929063844724740) (lf 1080976069681348684) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136351858458776) (lf 140753059471464) (lf 136351858458776) (lf 136351858458776)) (node (lf 139652608213198) (lf 7231979448788838760480) (lf 139652608213198) (lf 139652608213198)) (lf 17249067199)) (node (node (lf 18144022454287) (lf 138550008840236) (lf 18144022454287) (lf 18144022454287)) (node (lf 13624729795) (lf 1153049057351761932) (lf 13624729795) (lf 13624729795)) (node (lf 9150634525732254580904) (lf 140750239793214) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211569)) (node (node (lf 15637881001) (lf 139651667968076) (lf 15637881001) (lf 15637881001)) (node (lf 100344827885064449117683724) (lf 855766396733407252) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114734831) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 126459138850916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920481182758551566) (lf 87967104499732) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 141303419347177)) (node (node (lf 918828891447050372) (lf 117656670355510) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 1022421579755667488) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 891795195766030358) (lf 118211661586583) (lf 118211661586583)) (lf 141303956300009)) (node (node (lf 5972959257) (lf 1135033558995271782) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 6124994649384040972300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132933) (lf 7231916400593078714404) (lf 130307766132933) (lf 130307766132933)) (lf 3178761)) (node (node (lf 12013854883) (lf 837768490630168628) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1153003977508569102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941675) (lf 3293509))) (node (node (node (lf 188423) (lf 1105950) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 8855419053356566134862) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523156041) (lf 882809985133166612) (lf 44535523156041) (lf 44535523156041)) (lf 958515)) (node (node (lf 5435957263) (lf 13825531982) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 1130507971215212582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2040025) (lf 828747000005984282) (lf 2040025) (lf 2040025)) (lf 1007707)) (node (node (lf 120409073868939) (lf 14630469662) (lf 120409073868939) (lf 120409073868939)) (node (lf 139100905971885) (lf 7674566187574735667212) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143297191) (lf 1153022671488221232) (lf 131407143297191) (lf 131407143297191)) (lf 3326229)) (node (node (lf 56628540203047) (lf 13825065014) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 1153009475066789902) (lf 14027399365) (lf 14027399365)) (lf 8389501029) (lf 3211609))) (node (node (node (lf 1253511) (lf 918828891043889196) (lf 1253511) (lf 1253511)) (node (lf 97318524510375) (lf 936826794463068174) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 7305604289999667413014) (lf 14027432081) (lf 14027432081)) (lf 1728691)) (node (node (lf 14027202705) (lf 16912539772) (lf 14027202705) (lf 14027202705)) (node (lf 93696104703966975552176150) (lf 1130531062436134972) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126020317460381850) (lf 7674638256163890004000) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 140754468946108)) (node (node (lf 4093911061) (lf 95669054717996) (lf 4093911061) (lf 4093911061)) (node (lf 69823216607263) (lf 846753701934104588) (lf 69823216607263) (lf 69823216607263)) (node (lf 136904835916005) (lf 1153035866164822072) (lf 136904835916005) (lf 136904835916005)) (lf 3162407)) (node (node (lf 3825606697) (lf 131953878499386) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 855762000700489742) (lf 13893197963) (lf 13893197963)) (lf 1957999) (lf 3539301))) (node (node (node (lf 9597722763) (lf 98964972421172) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 17181925396) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 1153012774138593302) (lf 14698569875) (lf 14698569875)) (lf 7986798647)) (node (node (lf 84023517438318590189256710) (lf 1144026464598868044) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 6124958620587021942796) (lf 1531963) (lf 1531963)) (node (lf 2105553) (lf 855771896305139744) (lf 2105553) (lf 2105553)) (lf 141304359002353)) (node (node (lf 34636831121423) (lf 11677384750) (lf 34636831121423) (lf 34636831121423)) (node (lf 55530505183301) (lf 792711602964168718) (lf 55530505183301) (lf 55530505183301)) (node (lf 893027) (lf 140753058463836) (lf 893027) (lf 893027)) (lf 3391797)) (node (node (lf 3959791659) (lf 136353267253326) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 720660604922314772) (lf 114912724082829) (lf 114912724082829)) (lf 16040911055) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 139653278580836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 140748494503956) (lf 114912858300559) (lf 114912858300559)) (lf 141303419347121)) (node (node (lf 81604190059559036492267526) (lf 126452897726518) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550840499) (lf 1022435873407041568) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 6936696432321592819738) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141303956185305)) (node (node (lf 14563877015) (lf 1144050653854679160) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 675616916093714444) (lf 4094124085) (lf 4094124085)) (node (lf 1062977070778040484) (lf 1153025969217847332) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293449)) (node (node (lf 55528894341157) (lf 113261777895476) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 7010456380421731205134) (lf 5973286983) (lf 5973286983)) (lf 1958059) (lf 3457357))) (node (node (node (lf 1237127) (lf 119855827861534) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 9372026971011221946454) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 936856480001851412) (lf 62127843418129) (lf 62127843418129)) (lf 811059)) (node (node (lf 3288604689) (lf 14630838362) (lf 3288604689) (lf 3288604689)) (node (lf 846777897163571364) (lf 1044959919260631078) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711885001) (lf 1153024869035114522) (lf 16711885001) (lf 16711885001)) (lf 2056411)) (node (node (lf 119859250946186) (lf 16643981342) (lf 119859250946186) (lf 119859250946186)) (node (lf 138551150198956) (lf 6493992581253686394892) (lf 138551150198956) (lf 138551150198956)) (node (lf 8781695141208057757862) (lf 1153030368069730352) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277079)) (node (node (lf 8486285992611741450374) (lf 16107044918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1153012773601722382) (lf 15638077641) (lf 15638077641)) (lf 8389500973) (lf 3359067))) (node (node (node (lf 1253509) (lf 95666437537838) (lf 1253509) (lf 1253509)) (node (lf 105015240155279) (lf 124804636262420) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855378520966094717072) (lf 6789122477532624715798) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8121131061)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 124807858061382) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369933) (lf 7010591498306157215776) (lf 8389369933) (lf 8389369933)) (lf 14093884496544902529086)) (node (node (lf 6241624097) (lf 102266124582956) (lf 6241624097) (lf 6241624097)) (node (lf 17047216314) (lf 8560145011103226118156) (lf 17047216314) (lf 17047216314)) (node (lf 136904835915945) (lf 855787289467928636) (lf 136904835915945) (lf 136904835915945)) (lf 3309863)) (node (node (lf 11879653543) (lf 8855401027962940342330) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1153030365788028942) (lf 1679437) (lf 1679437)) (lf 7584210991) (lf 3457383))) (node (node (node (lf 10403045515) (lf 12080701492) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 140754333909014) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14497235140) (lf 6936804516513626652694) (lf 14497235140) (lf 14497235140)) (lf 16712130775)) (node (node (lf 963853893275631750) (lf 1080981567239487574) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 693631310173995020) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140751985574048) (lf 936836689597956128) (lf 140751985574048) (lf 140751985574048)) (lf 17249067249)) (node (node (lf 34636696838159) (lf 112161863598126) (lf 34636696838159) (lf 34636696838159)) (node (lf 15369543875) (lf 140747017977870) (lf 15369543875) (lf 15369543875)) (lf 909411) (lf 3408183)) (node (node (lf 3959775243) (lf 125358687682646) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323533) (lf 855768595756695572) (lf 130306155323533) (lf 130306155323533)) (lf 16040714415) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p21135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dda454c80f0e4d219e1ae8ada891719d42458df70a551c8e408872290a7048c358c0d300e119361d08e6d0c9a19142cd86290c4e1aa473581eb01ae1ac443380711b9a010c29e8853122d1ac63588867806200cc5788ab30a1e2b72358c0d70c8a1aa473586b090a72bc4560852915c11ac62cd864d0c8a373429e81eb00e21af435886c111be22a446385e10cde219c140891110a60d0c0fb8325111e36846f848678d7a237c36088a910ce0d341ae888f036e2ada1d0ce6d0c9a19142cd86c1074229dc6d985610c52189c28e86a90a3e07ac06b803300e23734021853d11ae22a44638ab5064a0c8442981ab10fd2ad656b8ab50a522b4a736c6450b36159431383bd0d4d36ce1d08ad91b661b044e94db3864e287253bc3a10ca21b04735856115b236cc56882c114ee0abc4d24db38ac228742b08db29cd7191435381250d5136ce6d9832113a50e861d086451cd312dc35547158bc219bc38a4db59b6a1c621d0c3a10d4a1f8a733c39f1ccb12ac38ec0510e3a1eea3f1c64f08f9154e2a9871a8ea31ee42a9c8030f490e86322859b0c021a2431486270d4e07ac06b83bd024a2bc47328211045e08ac5288ab3004e07541d085530fc620443a881a505520baa1d0c3a1074e2b8456e8043006601c2732c6c1067d24462d3859b1b9a01c401e8272921f243c48880709cc70494038413f8d7e1b0409ec13f003204f2730c2811cbf17cc1374e5b85fa396c2674e5d854e0a941e64e278d7a17f47134e5b8f221e543e44e598d7a1a042fa86f49caf1ae41a48e2e9c9319e472446d38d761b4a3d7c80b0f5d1e8e3e687a29cab04940f580d700e1394e3ca87909ca31e0c727c7f90fbd37c635c83491be11b7e41087870d6a1b7c31e82f89c9b36944094df99c1e16aa5a4c5031bf1085610a8b489c9703240534e4981e60b62723c38b0a5538467168e109c8b051c0ac8bfe9c8730e40ab8cf69c830f2c2014e19877601c26bcc6c108ee0c646bc82a5054e386271fc71d00a111de36085a9041a083c23b47858f961e1271ec46309191c5638a86dc9be7176c36e47eb8fd6163240ac47500491c3e38788148e2b137435b8821104a1c5438788130f8237cc2bd86cc9c77172422a84089c071adc1e385bd1c0538e638a88130d9138de10485aa9c6b0e0c2014e3390461efa708c6b7099613242c18e108dc71ad43714e318d82083c09b83189c5f19cc3704e2d8d66208441287150e1e204c3e084cb099215ec31a86c69c57037c081429188da11bc012428d8522019c14643d78bd21ad433983530dbd0f4e1eb83d3004914be281852e9c530f2c7024e2786b21bd2712c1e303ba147a711c5070a1606fa3f3c7150fce16323e3c6cf0b1a204c41187e68e231c443e34e21897201c270fc5bd09b2365635a8e1f0d8e204c38a87bf1042365270fc3c90bce1ad431986350dba360c2634e1d902e1f0270cc3db1c31386e04381351c330f6401243cd87a20f340124d839b061f0270bc0210275385632c8373810e0dcc07380249c270cd42e9823a8fbb1f744134e118c761b72707c5090a160092706c6710db91e7e3fc879e9c1716d421c83c5011a0fc2704c815102e1fca703cd7b0fe138162ea8dd29c07209438787c110421c5440984d90d8e18d42634e018bb637fe35a86de9bfb14142e5851e9bf70824137476b9bda2082389c7130ed51f7640587dc85df0bbc2c64df9871614ba6fbc7df0ff21ec26fac58d0f8a1fe43f54df38d6e137426386350d9537c614e82f88dbb1ad436e4def8f7e37b641188128ed31fe43b440fd815a02ac00c806501f937ae0de85f9038137a602081bd0bf236c238ec7ef0e39379e1b483909bcb00c40ee819103610246017822f0121378e14f83129bc317cc04c80910b8e01f410585aa9bbf0ec4211845e9bbb13ec27c862c8a6f141c29b85aa9bb706440d74dd980860dbc1e5838e9baf17342e3856c9bab2a6c1ce8a9c885310a41b7838e872f0e5c6ea8395072610841b484029bab0ebc1d88402872f10a41cb4dd38d8208142d54dd18bee373e1e585aa9b8b01046e24dcd808207840384dcb827204ec18884d30b55372610085d51b8f0f3c2d54dc58382008c1c94d098242062a680cd090c0634026e1c22f05293706073846b027536fe28386bd0d0219626dec2351b6d36ee6db80930baa08ea6dcc0cd031536de01780909b6b20443a84daf808236ba6d8c1dd1b6136ce1748561134936c60208191038136be0e0801100e1114622880709b5b1acc3c3878f0e2a1c4440987c70992132c31a857b0d9d36ae06780929b531ad433983550dc915de2bb857d0c860be43ff880b0f15369e2e0858b07e5369641187869b471ad414e8673060236866c386de9b071c3c41245c18b82360a6bfc5010cca16ec6bf4d9f853e0b126cec5050a39366e0cc8275043136662358d978d7e0f3c26b4d958d6a179c1e486dd0c76131a6c9c6b5069e04b419181f705f936461dc86a69b1f03cc0c04d8d8356362e28283830a49362633185bf06561b226c3c8251b0b205c3c44d83811a08726c0c29905f135fe0cf85148fd31ad43df87c10e2a1c3c40988250d8e15d436e42ef902e1fa2176c2ef00d60bb26bec65b0b7a1b226bdc823104135e626b8657063111de26b847508ee00921cbc36f072d15ae032806b052915a62b4806f0ad5) (ReplayFast.packedGroup 6 0x115427083dc96b711a423f4ab5956a13fa574cb5d1872055467b4ab5897e2ad2573c14102aa2c9a56ec11f023a1aaa56bc6a70d5204941754ad388d6196255fcb33181e058c67b4aad99e22eb42088cf2955332a46358179176529ee2f8844b0c591e1e359878694a335ec3e748218a06179433b8820949b19840fd87d5869a1f52410c1b70a591f562f486df8d661b7a3e3c0330f8d1b9633085b70d931acc36444d58a0e2b9a19dc2050479014e46a86b3006619341ca86e511f2014c460887b10a216dc330888b0676229c0fb832509aa1efc46d87871be11efe33d886689ab0a7447c8851064a07dc019864d118219842db86b306862afa19dc88b0066193446086610b6e17cc35985291686236c18e8ad30d9e204c41187bf1042294419d835510690cee104829f063600c41618a4d06761a6c5548ad70fa90cee2d581290cb20cec26a88bc949b2aa45264a518a52236c41a8da90bc22314283867d15b90cee2d586590786118426640538dca23e446a80330c9a00c415488c110a20cac0cf833b0dca014c46d85298cf6389a029c6e5041223e4154839500a62944029805f0552018437280330c9a230447c8851033e0bac445805d0062018c68f8d1b059234446d785590d51014e02f82a900c2235437280330c9a230447c8851033e0bac44585b70cc6017400780530062018c07d852915d2141c5568a7b1b5e0b345554529906a003c02f805301f6222c280805d002600c403080630cfa19fc4628daf072622e42f080f318e231cc6d48529105219142894ae98dca20d446a80330c9a230447c885111160cac2db86630d662b7446285e11b5238e441047638ff21d8a528c64b14a12b762f985590a7a096c56e47df9a3a30d41598d4c8f8f12dc2414789805e00cc22a840c8dcb1b94329871a8dcb2354019864d00a600440188061072a2ba43e386db0dca230443288a710f614042f481fb069a06f4445835d15ce19cc14e88c5036e34c4687850f0a5a1f6c3ef88170ff21e243c18df105a60c7416d82c68dcb1f1c35980330c9a2304432887b0b6e19842f48b4311160c7433983530dc92d0e0188d9e8f8f2d0c0298061002206f457386b30066193401888c110ca236c462887b0a0216dc330867b0bde219c2f2829f058a0c74198830510a216ac0f98ad307861f1a574c8d500661934029801100c206f45738ae916b61b6c02f82a900c20bac0298011037a00c41ae8865114e222c462834d036e2d7a5adcb5b11812d7e6938c210566343a5adc88b10ca23140db85b700a6018400881bd0cc600c45ad8851033e34425adc3530ce617a4359802f00620814120831d0dcb2b4c3678813104620843724ae9872a2ba45a1c8db0cf60d6c43346cb8d661b2a578c1fb1b012ba60298061002206f457382a911aa00cc326805f001e00c4460886511b6222c46285ef036e03ec57488510656067c1a08d0c95d320d46e9805300c613a427588b9085222d4079838b18e92b9e2ac867d0f712b862f8844f0c592b762ac8adb8bda18a23eac02f00621f52569cad309be115445946df8d9237b436f47a18ff21e8256bc02f15ae143c61d8b5f02aa33e256bc02f006630dc677815516b52b4e017803309be10344594ad195822cc40a48c9e958305040aa8b24957f0be43c3ce390f0d29a620588b2949b00bc5348a4d02aa2a5a554c05d00620a7c68482c294ff1ae40fd834505f11f5660e8cd102aa2d0a3bdc2b70faa1fe43bd433b86763472528c341062523e601780310502080411e489f8b3e18b244dc7690f191ffe40584610ffd1d9e4118766912b072455f48678bde1bd2430c0310066342c695850f1a511ee62f6853c8e3700cc240464d8a0a158428e4395872a00cc32784808c8b1fe43ea459b896e11fa2a9c92d09530d544d9448b90061c6c02843e7888a0e862a98050872b0e543228e6d0c9a159c2cd88610c5a0e8424585a50c022aa41f386a509522ad23a4c0511b6a0682393c6610b6e140416182c103320c7428986c909671f4c405881889532b4408a8ae70182033c064828514a2297403a803509520284393880f0e920622254c6bd0d8205dc43343e795ce19142d28aa901821a2457483a9022e11143d288030f7212aa1cac6451cda19342b3859b10c218b41d0848b0b4a15643008689081e2b9c55480c1072a1aac5748117112a2b9c57483a9081e193c322848509521ee440187a5088e0f9c44d849f0192047403843e787be0e446f3801d15ba0f9c6d58a50872b0e5425980710192124444d4395881e0e5444d80c91569169642985a50d5522663da8739901e1ce244ac6bf0d7a13ba358ce4f0f89169609086b08917166c2ac85430a02169401e80430866122c3528895113622623fec8170ffa190a44dcae715c2104452e48998c9e00fc0218645093e23e4574848915c1225601f8a7e8917169401e859b008610cc01f86bf0d7a1914355848b14fe22541668ad0912b0104560448b8942229444d889f112a1784258889908c60e2c24548618c9a39b443087e29023014438d88030ee209f2397c8110e5d218622e86a50c4a159c25e80710b3600f42d3804104da00fc5688ac714fe297456082cd049a218255bc0db01ed2ad625e80709567047c07d44c1898229de22e80708f03202c3c049178cca244640587ff8ffe190a3bbc2b7102e)) (q (ReplayFast.packedGroup 6 0x1e409d4ee583321702771c07f02753b860bc8bac9dbf0c6c15381029dbb0d641048e270c960c6a365c65b0d953b6e03282929db3082418d4ed7878e0fca76ac501101d3b4e2e983350da93b4606f80fe9d9f0a5c16a4ebb8cce3aea766c19f0cca144a3f2c3550fc93b2e14b89109d93162c18047ed86421fb2763c201047d3b16100826e9d8708042d54ec186ea101a75fc67b1d7b12dc353471387a616aa2c6c09d078a0954389858c9d771b1c3b586e09b5b0c9c0988dac9d73161c2634ead8cc616fc75647938cc61e4a75bc5bd1bc13ad63f48e109d670a7c18c4eb18356147a757c677036e2084728ce5105a53ab619586ce9d570a7c18a49e1868e2782754c12f1c5a1b82407c5eb101d3a9e38f88129d4b03cc33c8e3c882f0f2404e85eb082d3a8e14e82fa9b5b36b417d4ea1823e040270ac5cd035d37e60f081c28ddb04dc09a83111bf11ba637686e91c2a374a74fc46908f93a7609082f29d3704b417d4e99853e0b0274bc30702793a5608d80fa9d2706ac2e785249d230c1c1af4e8f840a0c4a746c29f0cb13a2e10483609d130e842214e878e2220ac3704e858cce196c2bd4e838b6e19843634e81810202b273fc2051a1d39f61068e7b841e0a4273cc07b1b6d39de0d3823a9ceb136c265457b8fd2131c2bd85830d8e1dac36e4e738a860e1c29d4e71813a2f6a737c4a10d1939b6235847a9cd71dac3644e6186d20e3a72dc46b1c970e0c2404e478d92393417d4e398bea1a041d983c10a7538d60b68c929c5f0e1423d4e2b83c606f2712c81d0d8d388e70e84c68f270cb4367437986f21e4c02845638cba144228ec5630a39384e16d82be9bef01fc05247e18e1e201a3d9c65d0a8e1a3a3d1c3c908c61f6c3f08e1d0f461ecc267841902f2123a6f6c75f0e3137ae10483129bd337842654de780fe02b26f1c1ab057d37866f786ce9bb70e0c6e6c469095a11ea6e1c4490796173471a4d8980fe36226ddc07f014d36d62a385109b6716f43634daf8b9a0e0c6ce4dab8b961b4a6d1c65b1b4316f426c8af11bde1b1a6c8c0cb01552d7e2e886d295e3118c26c8ae7878e131a569cbb702ea2e5a560c3c9098d2ade06f80fa84ff1c643af827e904716dc3674817819202aa407c1f30f951c361b483928e131c2438647278d661c9a405c6b91cb5020e01e8082901310745af44c188b61302401c02f1bc115e60178dba8aef15e42bb451d8a0a1472400c6751c8d0e5e02183968ff70d246d147f98d7e2b4a3fbc15915cd1fbe0ab8ac08fdb1ae457847eb806e2ada07ec03f01f91f9635a8e2e8fb301e46e047d3819e370a288c5010a2114ae281852a834700ac0d141a1805606821bcc02d06f10dee016837a811f009c04740f9806e03e207bc03701ed03d601b80f481df00a4077409f806a027a051c0350145028601a80a0837700e40dd41b9807206e20d2c02b03490e3601d838c8dc31ad4370452d8a0614b23e8c8170fa11c7e411871e8f9b208c3ec47ad90461eb23aec7ef0eb91d4e3f787528f4f1fbc3f2472b8fde1caa3cdc7ef0f4d1e563f7879a8e17200c385475b90061d6a39ec8030e791cc640187308efb1e543be47658f2a1d923a3c7950e8d1ece3e687b28e8b1f343a247438f9a1d0a3e5c7f90fd51f063fc87f68f7b202c404477990161de23ccc80b0fa51e4e3c987988f571e4c3de47738f261eaa3afc7cb0ee51d5e3e5875e8eab1f2c3aa4709901e1c22390c80f0ead190e40086428e3f1fec321458d8fda1632028c72100a11c6638f80508e2f1c64028470d8e2e0142005c70d00151c2e385800a8f231e443ca882d1bfd0bf61a7813305f6190435a82fd0b1618f42c28dff104a205c3e084ce85f31ae417c43018d720c0217dc6b905f50bfe35c82fe8d8f1acc36346cf8d661b3a366c6b30d9935f63598d7c89971adc26544cf8d6e133a263c6b7098d132635b84c8899b1adc26645138a02144a28ac5010a29106e021841a987700f461d4ab3807e2aca3dfc6bd0f7d219e35e88669b1300f472547b98a0e1ee253dc5c714f51e262e38788872b1aec1ca4d8184023982698c1dd1bd134ae0208dea8123033c0484d298a0a3892693c2051c25347e01f8e2a9a23179c7064d0f8d82378a214c043085134360ee8dda837b01040de41bf808206fa0e0c0410381071602081c48727010c1c9439180860e421c7c043071d1bd635e86f4838701040e141af806206ba18dc6c10635135e35f84d68daf1aec36b4097805e025a049c02f012502a601e80a8815b00f405645418a0e150207fc03f01fd040e01f8102820300fc08040ab807a02aa052c03d0149029e01e80a6812b00bc04a4099805e026207dc03f01f5147e282851e8a471414291453f8a0e14fa29ec5070a7914ee283853a835b00c40d641b3806206ca0d8c03103610e16019838486271b0418943158d820c5218bc6c1062d0c6636083189a171acc6c445218a0a1482292c5050a491b6635d86d88dab1aec36a441f807a107a326c5c30c9923e62e488f898eb010471147098e12002a639c93d01e6280a041c0a50102020c2d54c7189ca04f2239ca2b131609dc4b744718b46083c106865908e211cc012441f8196107c61d441b88360dbc1c84c3b8106029a61bc03d008209b2610c5610d4d08662dd819f043130765ed824d1a6514766c8851c96bf) (q (ReplayFast.packedGroup 6 0x1fbe3f78aff028a2c1a6ebc23b0482033c0494dc580fe383a2a9c55313ba27141a389428aa7154c1a4834f12552ac63018a9c9557041c06d80f4942f152450b4895955622545584be5856a3bca5f0c0c500ee02925efc031005e0902555c1d5039e2aaa3a4c18f0e912ee671f8a5d8e6603ba527c1eb05e5124616282ec87670ecc2484a498c062b1244cc5af1bad03de07b88990949288e2a28a22910f194c24047bb884e18fa3d3c46309911246283850909220e4a38ec3b707091a7626b8a108aa320946c282fa8a731a7c23e44a78ca611f224ec49d02b20574524449995421264525449d949e0554537449982c6298a24bcded04f10bc62b286268537174c36940ff95262a2c1598a6281d70a04314406f81d60a6c15c404d8792132a024c5db0cce37fa000c03700022e5a023c71d094901162c7859704dd000652e8a5b007600e45ef8bbf00de14d429c80010d4e1aa4249869c8003296c52e8039177e00ec5ef806f0a72038c000804d17c10006022850d000200e45df82f1179a296c52e803b17be01bc29c80e30a6a2f942938049008e1a2c2a887a70f76129c7a580fe808b000401c8bbf05e22f3401d8bdf00de14d45f28de51772125c0228be0892f00e45df8a5b14ba00ec5ef806f0a72038c026411f8b9e3672037c039177e00ec5ef8a5d14b601bc0e0801f032e125c6e280fe808b1a2c022404d823e0132037c039177e36c45dc803b17be01bc035849917c2124c1c9802101fd126601c8bbf03c22f340f18be50002128434586af008b221c1598b7e800300ec5ef849900722efc01d8bdf0002127408e811f1b8a2f345f085350d162f92000c2a90002011424e8f4b16fe1edc39780ee893b3d2401c8bbf00762f7c52e8a5b09393d2e0228049023e12ac5f044a780762f7c0228049090a124c2538be09e9300ec5ef83b3075e01b423f846908de03fa24ec0ff0042038c29c8392892f125c24e86589b8b01b40358dc49e8f07840e04f45819e36da715c5411c5614ea7a1c52503d236721bec65706fa120276dc65d1db5035e06780d7080d3d0634c86588c2b188430a85aa9e7f118c2674f3d8ce637fa79dc5ed0ab2189a79cc5070d0a3ce236ac5c506661b5279cc4690cb13ade57884d91d6d18c673586dc8c5f18c42c7862e9e6f171c22a86269e6b140c4004f3382fe2eaa798c11b01fd11de32b84d108ee0c6a797cdef09993cb63638def1581389638885b11c493cae3f086909e531f344094f2780ca03ea792c4d11af13c8e2a5868c9ba3141c6e84f2186ea14423b7c8270f7a1a32391c7230edd3c7e6ff858505f11fd634787bd0fe93c762aa85ed0c4d3c6e3f38760836707a40d94f198c9211b43538f1787760e1278ac38b1a2220a431ac7a10825123631b86330c6a1e043d782d5091a0b6c25086aa9e27150c13a86069e231be43694dd78bb6199c2a58dd71bfd39ee32b87211cf60c62786c4491c8136362ea8d8c9b1f0d546c74f099052209c709c6450f7a144c34781991c253b0e76188289e0f06ac2e7823a9e033c0441347d18a96144c3e8868e9db7152c28847d18fa2201a761c7c10c0d3ac633183210d913a7e2e78eb09baf381c302469d823a1a746e7c0ff01c7038c070865899eb01dc0628db7012618fc0528759879617fc3ac4cf1818e062a206c0db01dd1016206859508091c86152820d06310bc608e81e105e1145e39081b9048a02921fdc51707f60e1230cc5970b521022306c6190c1a16aa0eec3bb0b8e0772677c5c30add334e1da85351bae373c1c84cd180d63b6a004c0f5001206e2559c64908f92a662c7859d08111d662ea8ec28e4b037c559444d8b2a16a411d44258ba61b621ffc3f707fe16aa1fac1d3005600dc0858e3e842711e432c41dd8a2e0e12025c04b19ea13cc67d418d81ca1962040c1dd0379013e28c8572809b124c07f404b87520e7c6798cf1009e032c5d6804b08423c1a025c3a919e6013c0688b3301962eb403a80d719aa019c7888c63074a33bc019839f19e20da402183ad19f201340258399152e2a641ef83f507f611341c78391090a1a1429385310a6a16ac66980811e26023c0c68009031e1c94668873d0a3206bc07b820702f211a4012865901ca3282040c2110426334428c8193035d013e7888c63074a33bc1cf8cf106d2010c1d48cf3075a33e474f8399152e2a6470c81e303d207bc0f68cd319a2337c66a818f059a3c241ef83fd07ea0fec5998213009e2eb421283910a6216ac04080a6809f012c027824d00ea1d640dc4f0986d23c341c24f07875a33e41d28cef073e33c41b48399070a1464668850d075233cc02783911e12149c29a80d101ae334c5998cd5031e09347834f1187320ea4679839f19e20e9467783691e213c1e10981bb1e0e068a789c04b009e093403a81bb0eb3023c39187589e23108424c838e9e1f01e40494e9f897233d41d28cef073e33c41d48cf3073210841b48e9f071d3c362108f089e17021409d4f098722155422f4f078e421d3a31fc077018a029a31cc6390c7e3c166ff8f039b0e0be270cc0331c313c063de868e9dff12cc2884efd816a02cc66b4efb818202dc5d34ef980da01bc1794ef780ce0194179470d875e1c3277ac7bd104d3bce0c781a09de30cbc2df86cc9ddf10442474eed819a0262775c11b02013ba606380aa9dcf) (ReplayFast.packedGroup 6 0x7dc2df87d4a05b0d2c3f6502b9ace35b43458d4ca05316a41ec83db17be0092813c6830cb140967de8b3c8def171437b86d299ab066415b4c7b80620b125e0ccd518f605cc5e05023903a36ca75cc9111c3a3ae231cc6b50c7140866bd8048a017112c80590189e3f1e2c78f46398c72190c4888e531e3f209c78f46398b1218e2058c5f31c6d023e03a80b1011d1b8e2f986e2a03f1af42fe8e36a03b341c625815516d9401e803831aa037155431550198b8e112c7f5501797ae323c0b98cf6880f112c1e58406a02b05845904deb86b237aa809c5f50a75404601980310a49403e2e383cf0811366e2e1862b1b36147a806c5f306c1402e2c98432a0133d2c04b4def9bde3a0a657c307195d401e1028340a00b0c6c18b829f06813bbe07986791dde0612801c149167140062a183751b393ffe1b08e7e9ffb19f429d4ffb8c961ab23aec5eb0f9519a602080430a8106e60dc875d0e7d17662ec85490cd214b27fcc5cd0a413e2621c8f889fef16ec2884ff5879a100a3e8c5dd1fe918f62da819f0a961f44289863d0ef53fd621c8604899b38cc2664ff3828232da7f8c5f50d0214f23d1c38b0f463c7211cc031005e08e27f7c01d004204e27f6c4491fd70f2c2044dc78b8e371a765c66d1d953fa634287b89fcf01ac032828a9fcb30c45ab815519d13f8e0f5828a9fc305840b18ce89fbf081414f8331063139fe1988e7e880334240338e9c87f30fe420085aa9db30d6476c4fdd996e338c0a18b529fb733447e447d18b5e1f427ecc3c70999375e7a580928483375c03c82409f9f033c04c4f818b1e16742014f0d8ba23c325fccf8106312ba67e78bf902b22ba27ebcbd119d205cc6434e17803a385a7eac3a900a21dcc2204b0980d201b40c54ae997f2053464d4abf95d22afc0ac815d16112fe65fc814718113f4e2a18fd18332147a7e7ccd9184605046584fcd985632dc0a48b529f9703447bb4fc19a1a09ac13981e51f8117fe13582690bfe36ea2b5c56b1f93034c0c54fc7810e01e42044f1b811a3c6a2fcc5f909c21a1a40ac6c1063619640c681371029029e00e80a69f8b0a947cf831a8a5f178c1c587a30a5d3f0e17982c29f83032414a4fbf9c9e14ba711ce0d08c6388c4124fbd80f2025a7ddc5c90c5939de0db82d304a61da63b487828407080c73b4fb98a860b6c3474fb78a86181a7dac2091a1d3ece1e785c705c93ec62db86610a2538162ea840a88af0f3c702437189220afa011c02306e23e62228c45708a13ebe2d7854b0c8a1f0476d83e50c09384626e812f1c213eb62e48fab840a08ea7d4cf9f0e413e9e2a58f019e020122761c5db0b5e01242a58ec29ca306dc728880b8a8e2082371c2010b9216aa099c1330dc61b842c285830c76202a7d2c3b5071d3e8e364876b0fc93e86332854b19a53e7e00d801f027537a61e384d91bd13c6e13b81f31e36086a3fac7f50c0d3e7600d82031bad2d06046832916813d3677a80489cd70cac0f982771a1608643b2881e94ef39ac6ff445b88b629da3f6ceb11c9a1fb278cc299063e3a6a669c2df0cda1a3a2c6c5eb0b191bb60f18cd285cb1b0437641d383a60b921cdc39b1e9911e623c8f1888e31b0423847918ce61e4278ac5e71e2918e62bf86389b5b13746d64f9b853a3e6a7ccc5f51f313cf62ed8f3c88eb0f6423a4be583922f927c1c10d08191ece33487b29d7f1bf475f48018bc620027b0c1e91ec1109e2138d9087f70efc1fd4391876a0e427afc3331f05013e0f4804e9e930eec7a44f3583c63d7a76dc5af1db53c762f18f349dfb170c78e4efb816e3bf2730c0c31df51fae08387ea8fa707ac3e947858e022d7a138c70304e1164e03b8784800300d4000441b875e39821d8c3b108350e562c983949a6306446984d0d806234323c8c3490f2237c27cdc1f706920be27ccc6811c553e461518f909d8f0a0476345758aea15f47824e6383d6398a7cbc0d101313e562e886d89ec30eec7b040cb8196109c6dd4f938b9218aa298c0cf1eed108e04380850b550e46298842307213d8e0688f629a5334a40e04f91854200927c7c023035d02060c880809f1b17c41e585c70b550fb62de83c709b20fb2746c6c11d193e2e12c80c901053e261e283ec9d4f1e4c14b8ea69f0f192435542718b8a1b4a134c2710b3e09a27c2c5cb0db13e0e6878f818b2e1b627bfc8251b0a3a8a6d4cd8f0e8e20b46d44f719ee2100a7bec0c71b753dee3f28d8f0e8a20aa23ac01d004211d409c84d69ef303347bbc0791b6d3dd62e381ed0c4a38642014f7383f61fea7b8c5d51b6e10127b7c5c30a3d0636073818c9edb15a46c5c5cd1b153dae035806703153da61ff80929ecf10bc31f4f6582420baa7b1c3fd0125090e21380cb014d08e611c859704853d8628c856e9ebf14d40e04f5d824a0bca7adc0cd01253d660668db69eaf07bc0384f5588d6135a7a9c5611ea3170c31447bf8df61efa422c077018a024a421c845108601c22bcc0790af13d3e006801500e10dae1b583849e9b00ec1b383789e9701ec03e85aa9e9314641c24785818a36da1fbc02f019a01c2131c3370849096612c82630b55025606883f700fa025210fc06b00da14d42b84217842e15f410f404f8776013a38cc71905cb1e141724ef3885e0e3a6f6c1ef03ce147a6f2c42f1b7511fe23484af08fd)))) (q (q (ReplayFast.packedGroup 6 0x1de43be8819101a1b946be868f143a287a3ffc00b08de28cc32d87d112e20c9c15186e51afa287c6c689ee8fa30c9c2df86c910263694577478b8a863a7c0d142a39026369415146b9878e13f61e28a1509c627ea237c00b04e228b446f88db053a1ae417b866d14fe25c419181f715de1e343c586450f3e1d8c3e087ff143e172c6d58f8506722ccc2a187d113de392c6c5838316ba11bc0d484fd1fe91f462da808d0b820664292837519a6285427187d113f5334e26d8ed696bb0e0c2414b339b5e37f477289ee95df0c8c1514a7f801609c4516829d0d7219b42e982630db216244d7831d0cbe29fc3c6878b0c8a1de43de87ff056e361c50f81990a8637f253fc00b0ba61b6418e82a38546250a512c5f304020a0482b823e943b150c6d789ee88cf171c2334577868a002c32d829d0cda28744d781fd0fda1e2c2db85770b7a1ef450f84611c4227ba403c48308da0e12321c65f0c861ff43be8807056e3f4c3474a1d864226ba4c9c50515dd02c636080b0922305547f048d3841a3f12427c6bf1b8d20b62e18ec8880f171c20348018b763b32374c6c10dd11dee32e8f088eef198c753475580ce15ca34ac5bb1d9a067c3bd46398eee201a2c4c2df135d1456340901288cf115431644658b8e189c7ba862c86ff17bc79b4301868e0c0219bc5cb20210bee030803100be0bcc16342d3864e391a151c29d068e3a6a103ce831e52202a0ffc2df12e907f614e8a7e8347287c2a58a2c834307ec17c400b8016395a099c4b30d8d002e00581a1053a19b41a488270f020b644128d8502663e5436b82711f0a1b642ca81a32092213c4b3896b0c7225a20d1c3490db60a7417b846b09ae13ec0948fbd06be2ccc17d41a182661094005c00b064e0cda005c82506920a740058a070342284c416846316b906860d188251b0a41244b788d711aa209c3de81330cda11ac0d0865d143a3a7c103854305b6154434a41a18016281c0d188251b0a41244b788d711aa209c3de88291c9e1914099866d053a1ae417b84e313f211d40d08a1d0a021ffc51581fd0a8e20020fec6bf104a361451285070bda073c6cc8dc90252264a0e7c46b1d4506862358e9f1f72081a005c8251b0a41244b781a310521f040998349053a13844168f730602262c0f8857d0b0a0a8c50e865d104a3614824896f09c220b47b9898b1426234c14e866d0692209c3c082d9026620a43e081a3060207c42be85850546287425681fd03fe162423482a90c8a1ae40e7891105c21194233800b0eaa068428a837508f50a8e3a08f07050228aa103c1ab1d26173c6c6837f1bc63e741518f912052081c12084d6839f1ef43c0866d05a61a3c0da85431d3e28743d98fa7144a3fa451541a3904a361482488270f7a1e041a4866d053a26b416f865f19a60b5416981cf03452d766c28e1d16b903ae2e485f301d53c4e2f884329e0b176c30247238e4609e24c9c6bf06920a747b98301132607c48274ec98bda406a737c62b0806150c7904e219b5e0e0c2a18e6f08f51c4e2f8871281ef043407b42d9807200dc16c4bf38c0a40041f74381890211f41c08e208e833a7c7898f068c730d2402488270f7a20a4322866d053a1ae4280865d1d863e9c44c8edb1362244406182e305c20e942318046890f055c5f941a3904e1ef434888251b0a1de418f8f191e0a0adc31c82b90346121c3a087ea9d4711f42408df1896a0e125aecec9099d1ffe3de85010cba1ffc5ae4d878cbe334a3e5c6b903ee16d43e54b5d9db626c41ba84a108f52cce5ae816702be2cca5aeccf702b62d724d8c65d1e451d5e1dc848085fb0dd424041bb8cba16e428941a3831e068a099c31d06920cdc0dd875709c6284c4a082fd1b0e04ca416c13114251d5e0dd831d053a19b419b831d13f240ec4a043d58be609b219bc66d0cb615d20ddc1bb066e20b4138831d0cda0a744b585db207224820ddc82d04e206ec32f8349053a1d5c27183d48eaf09c40dd865f063a0d243368df1104a3614751812d125106ee18e8349053a19b478f87bd0c7211840dd82df0d221546250847c83770d2414e8271105a06ec1eac31d07aa0cdc4b5855112cd0f5618e89a90aa2268a0ddc82d063a19b414e84e307aa0cdc0dd43d5863a19b41a4829d0c72118413883d50b0a40e449441bb92c640ec49041a38eae1d540dd87b3034520b618e882d1f351546098855100910f563c890410bb6179c1ea89b09fb3136c7ec482d9ca620b472b4df1809237fc2f389b08aeb0a741a485750d9237c48285057908a09b229fc5ed0a7d3dce2f48f72a0ab303c0af8c2e9d9f0b7c7675053840a0a2a828c57514ed37c640985851b4a37c2827c5070bda371a826c29d060103860708102a06b17b481a504b8b621b1a2c6c3510a061632824c3231f3541061a4829d09ae04a482086e0a08f07dc3c84e73878a181473984129f7f038c08147b19f7e1ec2822cdb30ed6344281ac5c3206916360db858ca087080478350419b0e0c022ecc1b70bb140fe3338df29b07360c706503d8bb6383275cc6b70dba209c75c882495df141c2b48aee9eb701e47ad503b8bce40e2782c34d0bd207ec7825039825a0d3c2a88dfe8557144c155868ea06f24443e184c6a06b155431450338bd60f143f3475d87921d7213fc43b04fd40c62e4823ca05f172411f47d5864a) (ReplayFast.packedGroup 6 0x150c08f81a280a3196c15189dd0d8201bc14f805113de16f426f8073144e03b44b8832f0d9e206c40c86450f3e1d8c3de816902d6287c7fb83751e72282475b8a1508d612020b5c08d0b8615540b54169811a150c0b48a1f0b8605ae6ce851f06ea06646d34169811a15342a781690a1e334c27e83f282d3023415189dd053e180436088dd11b219b410b85c10b1607cc1f88f390186282440882e309461a42076c5ed0a0e27bc26f829f0d82237c46d83311fbe17241028dd3025209040d38e1b142a3ce450484631fb2022e388902280e7014403782a313ba149c039897106623f7c2e48205048206640d58db1143e28942a38fb1131a1f3c3e6880a80e701444f784df0b7a0a8c4ee806f0c02196c46f88db11ba2364336832f011a1b3c40d8819103a19143cf87631c9e1ef43a1807313f6113c2f8827f131a03b450f85471f62066c7fb837709c628541e383f102560f9c060808b02d104ae33682e30d26045c089816a81db082404686010d8214142e180b107860fcc1f88375074614946ce81990352150c10b85c10e26030c2c281f903ea0364222852b0f4a0d9c38540738cb601444f785bd09be0cbc367881b1c9e1e7c04683c507e60dd40768a1f0b8601444f784df0cb616f419786cf10361e7c04683c507e210ec21b83f306ea1acc281880f1c9e1d8c300866d00e6287c076c5471e3a3734504408b825e250a039c3750bc614342928d9d0332150c10b852b0a5a0e240e5837b04fa1d7c3cb405188aa014454c84550b8e01440ce808b12e216fc32d832f0546277403786c9102638cc40d864500e626340768a27080a0dd41c18db5143d03b610485c7053e1b042838dd1109e27ec50a8f39141202262318ac080e711542e38051011625c42df865b065e1a2415189dd00de081c364881b1c9e1d8c35986c103e609fc513850700e6188c30c8dd1109e27ec50a875d0a02366c50f40738c8a171c416862b143e150c07685110b523b02028c08b12e216fc32d832f0d120a8c4ee806f040e1b2440c87bd1036393c3b186450b8e11541ef86010d661b0446e88d90cda02242c9823b00e6289c2838f4b1b6e3d1405780cd105a18ac50f85431f6214440cd868d0d1e0e941718e3f00a2122c3a587730ee2111c09580ed0b5239ba095c98d04fa08245e18cd71a7209bc0c4816f195d01ce03785c7011625c42df832f0d120a8c4ee865b040e1b2440d87631c9e022411d859310321ef432284550d861b0446e88d90cda09fc4c68209057209d431185311e8a086c10b900500e63d2c2c281f50332250c12d8505112a287c2a385110f662964572868d150e14ac1d2836705c602dc09587088573149c2e3862b04da150c0da81e3038214b428585e31f1a27ea13fc1f31016208450f85431b3508ee2f985ed0c16263451381f3101608747e88a1e840f25c419785bf08aa1acc36182070b3e175c2cc85f10be617b44fd898d144e07cc28181b7153208ec317854310421f6c17783c9142a138423586871d1908ee04481f304ea14c410d90050ec20d0c3b38252840f25c419785bf0b8e115436088df1e6e18b42a1823b050a09fc2d08803033a1b3c40d8645080a0dd41c1820684ff171c22a862d050a3cdc0f680b10a0e14142b7806d08c908ee0f6854312e20cbc2df85c70d66263414580cf033a1b3c40d86451c9e03b441085a9144e035c2aa8375040f3fdc50f419d89ba10241e78a1481db150c2e38e4f1042289c2838dd10aaa16ac4fd8a1f07863b52045c5c708aa01bc15189dd1cfe022c076862d05020d82076c2a313ba403473f408b80de0a8c4ee83311cfe3f7c46d88df0116285426e820501da17cc2f68613131a289c7838207143d03b646d88df1cfe3f7c0458a1509ba081419885c708aa0d84140823b20863e4c0cc8a1f0a863ec42598e82811740347d9406f8d860bdc1a085890d120bb415189dd00de137426f8a1513de13841e784e31b32282471d89430c7e0c1c68f822f01e6360463c8c811712093c4c6406f8546277436182f7068226bc19682970b121a24176865b0cda06744f785bd0d9e206c40c879f0ef20ae415b80ed04fe28541e382d7141201bc04583f10876139c4fd42d78cb63ada037c66d0b120a8c4ee865b0d120bb44d782f70d860d040ce89ef065a16f4367881b0f3e20643de82970ef20ae415b80ed04fe28541d3806f0f02237446c83ed008e072416b80f7025e37a21f6c66d0b120a8c4ee865b0d120bb44d782f70d860d040ce89ef065a16f479586ce874f196c226869307560e9c1f6444d874a0ea41f6427f840a172430088dd11b2138c4fd827f050208bc4c68b53029232dc183894306a2353a13fc3c50332084469a823d03a202241f983f1074609fa0cec6c108aa067450a83cf159e38ec3718cf506c208bc4c68bcb1a9e093c69a419d865a0a5c35988dd11b22b346aa844d05720adc07681991b16287c2db819d0eee118c50484ad1ab20ea402380bd01862d4c1178d34889b1acc3ba87790e3e20642318793141216dc6ed8a1e85ef26bc19685890d120bb415189dd1a96237c46d84dd142a35e42708a091286347c0798c7e8547002c2378a33064e196c17b8a2d0b620a8c36442f7801611bc519865b0fa225c4193829d05ee19b434487ff05da16244d7833d0aee2b24565898d0dc60a042268199056e)) (q (ReplayFast.packedGroup 6 0x111a1d7c653007600dc54d8a79075e124c23e47ff8b4216443ae8aa114c6110c20481650b2608d454a474183621d04553475d8ffe298a3a0ca5b0eba33c22a8c6530aa1110e32985050a121d041c241b18362110c5408aa1029a298a3aec123094d0ede2828509076e1d72099c6610b6e04ca400c11b1da114ae01f80df0a551ffe2828509076e0e1455083fd0ffd06c632981b109e211f23ffc163149506c60d884438ca613d423e41b1806a221c2d085050b22141c2848a63153a02dc25383b907661c941c28aa11baa2a6c53c83df08123f1c0b28411020e036c54a8091151e06c43d284430c021d0c55387318d3e15a20d8c0290a0a142c398848b01de071c0e882a903622a2a295c50b0a1200bc295425d83be097463a47db819a34223e8c0c71a111f360908fc88f6708d42c947b183da188c2b64727869225f2354c8c110022142323c6470e4e1aa23d1c03d008209ca2dcc6071c1216e23cbc30706791e3e0f181c08f1719846d047878d4611ea21ec43d14611df64ee834513891dd67a78db68ee3141428381ef077615ba3b4c7991032342a3b3c06100ba0a2a3aec3fd0709124e283850909260e4a099c1330a211d6e5248aea8eb31414283874b80d2019c2b6474983ca06ba3a1caa515622a3a3a0c3b908f91cf606f8dc48e4f191c28285070ad2078c35583c10ad905a623481688c53165c2cf86288e271c4c60d815d16251c4e0ac816316791c2e4c2827712cd0c5680383148e13118c74246df871635c235cc3c51e29081e2f382068cd317d434086688d6315647fe4695865a16e2349ce0f0ff1020e12c80828c87024c04c85c91e950956724876904a91536358854c8c73047476842538bca094a30dc5e90bb1184e26c8db28a9b19d42a642ff8f0e0bfa305c5070a0a15ba2ecc6df0bb218dc78145d99bfe18cc36f45c186923cf22dcc5b10d91162619285bf03ee1e3c40e84dd02621b3c31b82fe84a70d140fe81b71136094a0f0c081037a078415f458583d206ba2bdcf4b012115de16282c103ce3a722bacc8902e62f4a2a7cbc702e631fa2a6c5e3169114b623186710af514ae03c80248a3f3a1c26542e586620b9228ec0310585143e030803100be3f0a172c29f18f60b921bfc6ff06fd140e2728a1289fb13ac4f844d78dfe219a259c5471e39128e72686e485cb0b947ef446f8b923b1a232c5c708aa11361e78402888b08947a242e585ca39fa21fc5a9080510f602889c4887702745cb44198cce10621f9c34d07e510961aa89ba88333d344d843f386a626ca1f8cfaf1c450fb6333903f1dea26c21f3c3250ae90e9e6f784c887471ec424743898ce627021bdc6750f450dde2728a1086cf0d0c73f42e586220b9412081a71c350bde30d85aa85df171c058421b8792086a16bc5610c5d0ae62f7867b04ff170c2b08f53184214743138e550d5109f61c184051e86114212bc489198908ee1df8f568437179c711421789ba0222103c6670db907e637c8b5e83eb077c0ca82570379072677a8e0c83771e8420c41a383921d22004c73d0eb600220cec22f0a61066e1dc8033007a03247314199822603745dc416b8b8e1154315411f965e058c605406f8796112c201405180a228cc15189dd0d1201bc50a816b05da16244d7829704e2066419a897108d628b408f8a1f1b56138c72d89fb13de10e4046819b09ae13dc1ed809716a1066e19a897113de02347de84f716a1066636c8f850b8a047c50f416b91be236c199829f0dae098c7ca86d91af225c40cc89ef0b8a04d427084e3011a28b44a18a09020627ec27b80f308722c72037c05114660a8c4ee806f143e172c0b589af06661b620ccc0971f7a083c18c416b80de287c0288a330cda0a5c16f865f02d63e546d78d8b063a150c0cc86390d1d05ae34482a905da0b7c14b8051146601bc50f85cb0d6e19b44f784db1f0a2b3418e864308c2118c5048169895a11f2037c05114660a8c4ee806f0b1226bc14b8271023f197428681a3023e25c4095c3350849047e194869480df0144519827100dd03b61b08d0e80df0a8c4ee829f00a228cc199806f02522fe2037c66d00a228cc15189dd06660a7c7ca89ef0b7214340d1806f00e70f1c73a406f8cba1f1470987c280a3196c36182a313ba1b043448051145a1c1c2d8806f025625c410285d501da1b1c039881b13f6393c6e88a270a9217644c98759131903b603780510d861a2438382a313ba137450a84e11b3204d40768a091286040c0b280f317e901ce0288a2d0b62196c36388190f7a1de440d87c100a228b42ee82a313ba04ac4b882050b6201cc0768d87063a26bc3a0811e82570cbc076c051145a16c432d86c910321ef4037866d01da1a342508b5d023f287c40c87bd00a201bc0768d87135e196c336868f05b60a8c4ee829f0e4d03b62a18daf034501be4f78051145a196c26f8db310361f043b1879f0b62237446c86b900de27ec2718a1501da25c4197808d07e60fc41ba843f087a047c2a181a30c06148c0cc8216823f196c26f8db3103a1d0c40c87bd0cda1a34347812b05c2368402340ed8cb6137c6d988190f7a1de440d86450546277433680731b0e1a3c4d782db053e0cc415f8de3033206ec50f407380a2196c2a181a30f16173c2c489af0a3e0a5c1968cd480df28b470585dd08723e244b8860506ea) (q (ReplayFast.packedGroup 6 0xc401990110a4616b47db4189831209c446a42ad80620ab41578c1e875700c468d82b51859063e19b8211002600bc01880330ece21ec46085bb033e063c59f8d1707860f8453443a1831223521a6c03100663fe217dc01300ba00bc01880610baa0814149823c83930d342904189805e00cc24183bb0066120c25081890f8e0bec2ed803111e2196c0e483ed0a86148c474418987ae0bec2d885db0742062422183ab09be412a1d5c65b0f8e241a0c4c3a1031200cc47d84d90c261b3432d8663063a240444183ab18f50f5e4098d7b05f6176c0c483a107ae383447d43d7902635ec17d85db0026110c43583d7112d0bee00982fb10e217a428e8189074223fc22189048757195c2cd421d865616f43e787d70f321f9c3b28819043a0f8c75642fb87560f9c17d851d002611fc42e884710de067c009884710ba1b0c017803106822d0223fc2fb07ce11fc42c8849065a1b944098d7b07ae212a23fc3e708fe142c68588131af60f5c44e447f865e147404686e5102635ec1eb881b0ec614740f985bd043a067c43b43e785f6004c1d5847f0a2e0f9c423451785f614741d5847f0b7a17a42a48859115a07cc19285168a930bec1d5847f10a20cbc33087d50dca204c6bd83d7111111fe0188d9f063a004c46088650dca204c6bd83d711150bee018847f05f60cc46cf42fb88fe172417d88a700663a4c28e85bd00262304526886485f71b0c0188033063a31ec16382fb0cae1e1c029447f8a3a16f42a4850908fe1fb443d447f8b9211fc18e8bdf040a229a23fc5510a1217a42a4851d0b7a29dc33386710ce6225c451803308fd154633086630a151526009886506a70d4c445453987562302295c5ed0d6114860fd861a8a3b23243c488b28a2f0d342ec43e790de218c42f866107cd142e1d588848a13004c43245058b8e014a1f3c67307cd129e01880330b9a149224ec5db0c0d126633e85590d4d004e3e380128927017c03082f28917170c29042cf866e230210cc26f1a5609a2009c189074222f410c8013059e22e46d188d48903137c6d942198066120c250833704e2004c46088c907da0862009c2cf043200cc0c489010026242c19b83ab12361204514846b0bb6110c48340138312240416782190026246c13883a11452241c2ed81cf878e136c7114013859e14340c4890107be19840098da1120d004e00981ce88870f1c26c8e22859f00bc01982cf088623c2167c219006200cc167848b11d20cdc29183ab11ea150c477865b0bb6072633380330906062425088e503921a32245c02f0066110a167c02f00660b3c221c483077713c420242cf8cba140410c86670776128425682cf100a204c4d8869111de0b6c47c827110aa23d4685825d11010b3e47282190d6a35ec3d68d1111c2138c47384631c7a1b8438f82cf1121110616f8297056d0eee0198482876f35ec81f43b38a9224221d7c4a109050eae01880330b8614921d0c46b0e350e7628089168433236c41a871b0432003c00684610cae11ac45e813b025e137476c84c9114e1c44193881d0b12214447c88c9067316c436642198066235437c8f110432120436b87c71c4e174c32b850f067109ee2de8de884bb00cc28e8657090108660198649090107666508ee118c5075660b90031951074e1998b4283732c1c606814317f906c608a8c28834716dc2df8858831f14043f38761043106260198dcc81ff010401e85a90b3a09ca07ac6bb0d820cf201dc1b901e900ae015888703a600ec0d1803b04ba164444384430b4210240158189021e00a40d883df031e03fc0ac852b07562b143ad8a7d03b2111c01b83a083470624015815915d500ee253888700761a943b8403b84ba164444384a708861684204802b0312043c01483b90a0a141c0ea85690eb215b434f84af0c8e07a4386803b04f6063c0ac8f77159e2abc55e8adf04220acc1ce81a283ab06c42cc859103aa18b213dc0ff005509760d8802b018202fc56141d589e6129a0c4c4a7076600ac44385910886168453581d50812063c2958a5f021201e41ef81b114ca02fc536839d04ba111c3b9874d0f521d7c0c4817314a603140528593048a084413d425d8362129c53285050a0e18043018a750e6229ca0eac02b110e074e1db849c836300ac24e818f033a06c4537815f14cd06c6015815902ae2b520c7c18f0055066e0f78e18831f063c541814114dd063e0a3815914c103fe571815914d903a61d484410ea2129206cc70509fd00ee01d8039157101de275863e80571d0427d87410362221c52a802b07760364074875d00ed03a6350877081b3141428387b080ef221c3a081b114aa00ac1dd865300ee14e4305407795262a3c0eb8a9d0186298c08880290a1214141dd8385007a00cc2d085910a16078c0f48a8d151603fc01c8551153e102403b802501b203bc39987351c7e074c6ea82cd092629e2015c75d0932298c01e80330056041c0c78a78805700f4284850b006601dc0128a63153a2a943ff8a8b03aa00ac0618a8f17c2097c074818f8e7a2a040a68aa081d32a5c545825d151a063c03b80c514c6194c2d1865514f203a4168819d0a2e2a5416283130e9e0ad45f28323132d00ae4228aa50ffe2a2c0ea802b153a0eac1d7848b0f4a1c5c397803d0a12142c0198077004a036453183df094e03bc07f819b0e86) (ReplayFast.packedGroup 6 0x3f7c0d58d8d04810f7617881ed07b90036006869284fb003413e42b9801a0ae21c0c00d0701114600684508917003440a447f801a3eca22dc00d08b511de0068f9088e3003423b445f801a39f2221c00d1cf510560068f2487cf003437443e3801a11c21b9c00d06e50f860068ab487bb00342d243d7801a214a1e9c00d09810f360068e5c877700346bc43b3801a0f4a1d5c00d07990a460068290804b00340124071801a01c21d0c4df09b6284a1cdc05703150e362f7900c86f7021c1ee43538cc2208a1a6c6bd204d0d2e0e18df903c61aba1a2c5010cca0a5c3fe433b8ca619243278fbe866f2b4c0bf817718dd03a60868489082203a2075c0eb01010b1e2f882c6802710e4009432b8cc61a52192c5e306f509fe32e827e833f11a40cf42fb8b8e39ba17cc6b30eed0b3e2118dca858f0f2c80542b58bfa17e2156c65f0c790a6633b8e508527197c765428f8cce3c0213fc6671f4d0976016839a84a716cc7c4422d845a14c2124c32f065a256a123c70f1b0a0a64758857d05f108ee19a8f84843b32645f181731a0d085664c817917c507f60b78b9283e340fc5288eda837f11a4257847c834705dc0bf8c6683430ccc7c2419f808600fc257867f093d062658d83e919290476151893e81d700342f98db10cfa1564075827f1a1903ee218842b0b5502a619f834106160b0a052c11d01f6040424d80e28143156c56d4063801a08ea003c72b0f2a0284003838c80c33d8c241405f8d820a7c79c405d80d2019c2b840538d320632019c5b10063118c26e8f2c805f17743e087a1087239ca009c3c50bba104a008c00d0ca2397471b400f986a05545ac400d801a014c0098865114e003c3e38492801f222c1a9800f00620b1c18e84a303f9003e0068053002601740178011006200cc030800f10c622b429284a70a463a4c2e181bd111222ac426828f115e09dc02f88b10aae275404681b7168d017e0068013001e218c0198053115a3a4c42680310a4a170c45782770bbe148c2a185ad11120d4c32d866d0fea0b6c12e400f80a600cc0078e931181003e0188033001e1494460400f90a202941a9832501520d4c19285090026004403081bd033e1fcc02f8063068a07f4729881f0d92196c007890a80c722742e188a080bf062402f805d00c2018c30085df04ee181c1dd8543121e242c7f881f0833f0d4c6c2870f03fa1b2432d88a2831f13ac1c740a9801a00c401988c10a46170c2ab8253119102961a98031006616b429281a2801f00c401985230a8614942e183530c6e196c0d08a290f1a155c72788a11042244a006c18911b602a402f800f01f6014c02e80311b3e062c0068013014a0a7c2878061002206f4198802f10ca2144445883504ee232426a819f118a02340db8af7165605cc58b40a980a6004c0188d9f06621d9c02f805d001a02940c584eb10ca20d445a809d174e00bc57c815516ed014e0c78013002201840298215015208742a181bf123223d41a6890d0a8a0b3c48a41bf815222cc0df88510026219443d821d0a860d341568e6b1181087602988c90a1202a443d818f0bbe235445986630b6206fc428832b04ee16e20dfc01300ba01840298293031e0bec10e40a9866e22d428482ad06a610e42d9805d00c6014c19b83df08be21ec01880330d66198c05486c90d8e06fc1f58d21056a30fa0dfc02f00622c3415a8b44815310e42d985eb078a01740318053066e0f7c22f8215001a004c054801100c2206c40987a10f82182430285430492105452b83872066145412381bf1775092621c85b3002600440308249049a40cc0de8aba866f062427588da85eb16c481642ad80a6232211cc17702fe317210ec33d0471014e43d818911b6018402f805305ea0d4c29c88cf043a150c286834b114e0ab43118617066e21443b486a8866f00bc018833a855b08742a182ad11161b943f08d86843b0e8446083ab002600440308337043a231219bc01310ca00440308527037e0cda1d5c01310ca00440308681037e231419bc88b05be0cda1a5c5b7002621943f6801310ca0d2c41a43a1806200cc2454353831e235210ec1bd0f71014e0c788d500a6067e0c7818911b622cc37d850480a7062428488db00c2004c00881bd09aa1acc019864d031e1bec33d805315ae17242a188c1118a21443548501033e17940f9821c866f06dc43042ad855a0eaa129c01310ca214413b8252859f06f47f842538026219446288a7111607ec12941f183e20eca10ac18911b5063e3e382cf031e0cdc009806100c6085443982710ae60d4c5af886886a7004c13888710a96062443a84e510da00bc26d86d30ba62dac0468846842b09c410a8501145216bc2ef8189123a139448386b7031e2d7c36986d711e2174c18e83c71e36216a10ac18f03122d7c46d84e500c2018c19b82710ae6063c009805d117a22cc464829309b6152c3698d450ba609dc42841f18a96151c48941d389d617d434084e9071e38aa0c7c1890df2236a0c4c50906a614240c483a11192004c02e8061052617a436d86b5005e00c40f8885103e609dc0c781d3114e222c1ae9047042a34520c7c3371182004c02e8061052600c443d819f1a32063c1948d12831f0c74368818e83e314240c483a10026017403082930bd200bc01885d30472349c11e831d114e07c43c8888a8777))))) (q (q (q (ReplayFast.packedGroup 6 0x306a36bc1590f051b0e05b80c317891aa636186a8801f003c6764623999e312c0a48b6c8aeb0c8c193896e8a2b15d4676418d8c021d8425b85150f1200ac31187710d02063436b456d8ada16aa36bc07909ca04ea0c6c6bd0319188e25b85150ec21e24300802b00f23c3c02e84e50d0214da28ac4f30a2a13c427a87610f1201e47a287408a2b1e3427884eb0ec21e2425b84f30baa145427884f51b5e1d040ce86230dad1e3627987610f1213c427a8f0f019e1d063a0872702b21d423c4c4f509e61dda346c6f10d191e1e0af8c348f07059467647778e264072152c3070da10096152802483770d440dd477380f20c2c09c4771878215c40f48f6c8ed3059439e814d193d1d8627a84f305731d8415c8c4b028e301a3b3c14102ae32fa3b2c5d5045216aa3b1c7f70286051c0ae8afe8ec30ae40a08159199d0ae615c8cac8ebf30d46768141197d1d760b18165164917d60a4814b16b108fe2ea823e817f02fc2fa475b9ae631140a68cc88e630b441668d508593324c63b82c9190515fe39884df0e62136c4a74215842a333a12fc25f102d07f60fe857e8eaf1d5c6568c6f02f633ea3accb4d16de180c5b347578eae330c0ba8c5a8eaf05c471a47518ea23092041c42b01051d46626860318891d3e0b78bda8e4f35cc6a386031aed07f60fe872718251d361178fce83fb07f42bf46378bf203c40ac863683ab1c4c3a64143828607522bfccc71886050467f41fd82b2051c60040f18afe03c40fe8aa88e9b050c683455f8abe01c23a1d005067d1d066808cda8e7b05640af814717f9084e01582128e6b31ac0bf8bb2821700ac0c640038216000a398c94709ba25120cbcdb1032e0b0a361c6c3189205545b5469f8d3e1cc40ae815916051ac63588b7c8e632d2c0aa8c228e570c1c19f45378d7a063409d45158a2a14dc20d843e8e53052c6544727829a32922c8c4770581000e16680028aff03c462c41b98afe33fa0a1c7f71806050c587414f8b2206e40a7901517ed1c7e496832712811c6e6358cf702f632a238cc3cb1c09151649d854512711c5e586815d18850c7e18f832d13b51bee0aa815916c51a7e66c869f18111ba611282330b551b867b880928daf1b5c370815702be3122370cd6902b230ca36bcceb1832059468246d18dc21b4436b8b0102ce305a370c6e102b6055c0af8b0e8dc33f940ac815d160d1b5e0b2891116711b4659889111819193e66681411891191e0ac8147180914de71c85368213042432345378d7a3fc428a864f0a6d1b0e0ac815d16211ac60aa815915f51aa66828b3b02c6306234fc163165912a634f896c869f0d3c254469f92ba0a8c4af460b8c1625b234ac98104ee258a349c17502e62f52323c64717d2042c60546238c46285c50d468d861e1962332c92504ee248232acbb518da05fc67c458397d2303c0bf8b7483b3160c0ec443f8b2e10fa311c54b144515fe66c86031a0900e601b803883472e440d18c8c817f02fc31141d983b215fc5cc817f189d194e3298c128beb17d43114109821e04222fac0c30be9194e60486031831193e1b7838e807300e401a8b848c9b2f240ba8b888c7b2f14659817918f90cde19b8bdb19f605cc64945f98c7a17e20d8c5690361191e088810f020e317a31ec63d02de05b45b8463d97d205e45ba45838afe160c0bb8175170118d631a8bb08c6f32b45db817918dd18d60d18cf2821304540848bea818b00f406280708c473bec7308bc28b7724b41a489428b4716ec2d18b708c3707940f582c28c2f24fc2a589388c271b943308efe801300244b0460b84ee2622304cbeb181605cc5bc4607990632e40bc8bcc8b9f043c2e745f996e62fdc0b98be68beb02d45d843fd87fa3d222f4c6851b61176606d80f88b9f044c0838c688b8b042408b8bf08b7705cc0bb8bee8b7305d45ca45a582e605dc64845a382ea2dea2d0c03b131901be2e3806e86f300b41bc41cb9a5a072c69b433b892a0cea2ccc1df037916460dc815b0fdd16265d58c9f02f231820a7c14b029e2c020dccad10371160e62a8ca102e62e7a2bfc57f02fa05c40bd8b828aff07640b7816d1719000e126800288f311e4241457d978a104469f41bb836e0e2c0dd42b99a0e053460d42558df60ae2031c12101aa018a008c655002106ee04e85eb1c9209543c1858b03750abe08580db055e03ba2b9c1e504560a522b6c193035915a608981170232302a042c07f010a09ba2adc5191f1e3d22053c0c71de610bc053455999ee30e40a08cc0832f065c0e040f181e22aa40b68173174512ae1d484aa8aaf01040f1807083ef07dc82645518b2e163c3d1426584ca107c2d5454988aa13fa29cc29f06662fe21edc4dd0a590f661ec83db004914c605680ab0036019c0de452780561962292c6350f89148e7bf85c085d70194175452183d207bc161451d8eae11f2276cf4b1ed10c860638de4848f0c8412343f389da260a1f8c3c70bb638341f88828813f160c2bf903680770fcc3938976801327a413b897e800b1c046d5400383960024394809f0006001401d451783ca0afa287c1190e31142e1e3861309b23cba284c6bb0bda17142d545058a6636c226ac5610c4d130625b86fd0cf61aaa257c4b7094f11ac23e44a380f204e224fcf1d0fba3442249c5b308722fca120c2971d5d06ae2e782050662) (ReplayFast.packedGroup 6 0x24f23cac929127e0b7c49547839d0207623b8c7950ee22ea40bc8c5e8ee305bc0b68b88810f021c269813a8d63057455f817702fe1e0c39a415d8d6205743b84767826224da398cd330e62324a3afc54f19b910ce5af84328b4b2f642d28cf8828b1d7c3b3814518352086629817317391fb63178cef0c591d765e78c8502f232ea0d6c01b03591c363ae8b0702a22ff2354c7ed0d5230440b18b34886736ac7174407880e0f2c38684328b1f28a44df8955001624ba058c58f016117462e88fec87130e2421e42d185a234b23c6c78d133920566ae8c2d02c62d520b3cc2f197605346af416182c220840b381651625045640a811502a605946034823840a39e2410cb5902c630d240accbf186a05346b548118fe61374407ca2f135a0b7c4e147678ece052c6564145828a301a08acc4b199e052c6b54045808a0452406cc2519b605646a3480b829a2e62125c24b1a7a34941288bc4814302840de4807811a2c9a402c597113d028605081c48a13390c6af44ed984e2d3c0b18d4a82bb05740ac8af28813034427643cd8c3210241e6831a821b1424086460b845208dc2d545cf8c1628a20a4cb57029232f20ffc97703fe262211ecfcd047a05440a68b04847b2c8c0b18bfa822b080408a823c8713199c1c4456992f613744bc45579942053460744878ba617447de421f843e057c0ac8bec843f121c643410d8b9e155c0868be880bb087c29a805c822b3b146988268821f043c2b48114900727344fb82a3136d1ffe06782611bad157e1d48e64822b33840888115182902060408d311bf515762ae855e8ffb352c66e8159184d1e364f582df136915b61d4804685d71e344fb4149829230c20f4c06705d506ce0d981e90b9a15b2385c70b141d1c661c18d8b046a1c6226ac5c309a91ee677682b8863f0c7c4cd8327135905060a08b7c8807118c3dc43d18836100c1e88dd900d236da3facfdd0fea05740a38b228feb1fd464e47f78fee1ff40ac814717f51ff67f98c2a8fef3274671814d1815055608f8c2b19c605545a9411f823e05640ae8b048feb054459747f3934626ec16f8a108cc7198c4d5476b88aa171c20443238646411a13bc27713051b2e26d8cb082c32db46b581611895162e5b08d6f02c630f2265c2070ed61b2a264c4dd011206dc2a642ab8f7a197c2d7854b05560e7217fc6c9102638cc09884dd099613242c5864105fd133632586aa85f3198c19686cf05f2204c2c384cc8fdf0f246fa80888b670dd4736402f8b6600ba249c08d078a124a04cc0991b6e0ffc1fc85c700fa100a3f6c6a919f91fae10490528f9f17cc1408fba8daf1b5c3e78d6a8caf195c3f54003816a000a2abc5090b9e30521dac1cd03ae349210fc3b5043e155a148c29108f91fae22f831a8f4b201c23e417b82f62f5c6478179198105ee3d28ba302f62e4a0c9c1930e911f763ee8ba88fcf165c2cf862a8fc332b45db817d19f51f7664e817d19bd1e8e0b7816d1715187e21880c90c3e020a3bdc54b0ef51cd63d18735202d072619381c88faf196c7d1436d86da1c721ffc0d11f2e39e41ff46498c9211ea3e7c6d71a0e055c62545758aea1f3a32cc6970cb11f560688f0e8eab01a43aa47cf937e27844aa47c78cb63aea347c65d0d1d1ee62ed8d83099d1e2604680f31ef62c640af8b1e8efb31ac67e84891a0515d63c489d686530ba43be4249849225bc19489ac88b315d44af832f13b5114e32486a680e3116422980708897134423e422588963e3480c859f044a3eea3d8c5950b3a18b2219c5f1089610cc53d425f84be364431647ad945226fc16f89a88d631ac45d9411d9256047449647a9887a27444dd800b14210bf6414864505fa35fa04ac0950c3a16aa3d2c17d02fe31623cacc51173605cc64e471b8f2a1c6a3d1c7a302ea05cc5eb47a3991e05dc5c947958f2a05d40b68cc08f2b31640b88c8e849b2e5c1268c76877b0f041de862e8f23275c15189be8f1b26dc16f899e88673e2c219428385060a140384287850e0a240384789869226fa3bec2e700e1096661d8258839316c40e4424b983a092c1278bbe8b4316843be817b02fa2e5a3becba502fe316a2d0cbdb192605e4661403b80761df42d047878f0e2ebc632817919451e1e3c38ba102e6315a3c3c16f02da2e3a39fc3cb1875001e3f580070e7d1dce5b3816318891ca606f8ee68c2735bc64c817f17c506c60ac85a2821f043c0d845d98b6e184a075c04101d514be33a852e881b041c20645c581ca1dca2adc1070bb1142608785c48a0f07a42ad43e78a0e1422187c30f07cd066601481988cab29c43948aa284732f0411c8b8702ea2e9a2dcc6550b4a16e23b2cf4b0ec91e0e58a816317d11dc657a816316e91d963b28db68eb330f40a68cc28df71c9c3a881630eb11aa637d86a88ed308d46de8067035d1d8e7008e070939163e2c7859704d51cf664d8cab0c063292394c15902822a1238bc7170e521cf460b814518051cf639e815317ed1ca638b876902ae1ca238bc717181a1cf461847178ed233a40a08cbc87b30f647aa46a996160574620414382861d8c3548b2102c62fda354c151029a2c020dcc69f0d52180c0dc871702aa05645b241b98d3e1aa430181b90ca6058c59b47618b5e16d44b4475d829a1d72327c64f1a091d0619f833d046a0b0a36bc6d70f0e)) (q (ReplayFast.packedGroup 6 0x1f1c10e85ad09e60b3c2f685508083005c02880150272015426984e309c201043b588230d7e11941fc85ed01ca053c47e866f0261053e07286710263005c02880150272015426984e309c2053c020876b10461afc23283f90bda175c07286dd1052393c463851d1cb6183a020c63d09be005407280550086024c41c89e311c619c42f386dd104a1c3c020813111d9010631e84df01ca01440948041112623ac3648da8829f18f426f801509c2138c02a80430a560b1c04988ed13c6238c098c38b0d5103fe0ab8b7c81cb03fc46f405181fe18f402b8055007a00fc02c805b01ca210c02888f709be03c2028c0ff01ca22941638051123d039644786411b3218f401e803f106e190407884df09c2138c26181d901ca015402180150126278c4718555029e0e2c42b831d026216fc29587d711e5190601e803f106e03c431e84dd117d155607f855506c104c64818d9911d903fe3348043002e005427284e909d61bfc09d80ff0992210441e883b106620fc1c581311989132633484e509d213ac32040ff89ca13ac27486690c7a03fc3208831108220f441d882f099220fa320c05500ae062c00a80170276039446388bb071622da31ec27111ad18d62f785aa8afb04ac3ba455584020a042f98c368aa3010c01e803f118e22ec45b877d07162f740b98c9681ff0d6407f439b807a0e6a020c0430082155429f40ff81fe154442f4411882205cc645451d89c6138445b8f1d11750396021803d007e1e1a012c0e5004a04e225dc6670ede0122255c5551fe10dbe2e7836e85bf26844dc82df1409068e31a86930345111e50d89a505be26f2216ccfb0e9e330a210c93d068e275a1b7c28d000d066e25d851d0906114c0cd8f86855f015c02a818a83b7058c5f141cb885a106a06fc0df1d29001e003880c820b00741b786e0800f04146a38007184904165638855169a30940b18d46800f058c5a680071b710176210841a800f001c27c8d40800f01ac08d8c7d0246350c6128121020a03345e286c30752017469f857d0912001c31e8f5b035b0f7c074405d9a8630941d486c3005234dc63e800107ea34640d6872d0e661cdc02e87391c7e1eac1ef84ab1e1e0b8431e8aaa835b103415782a91a7636f411a81ac80bb0ea469b87330e6e1e6c71f87ab088e072c0ed84ab0c023524344805c87eb036c1fa82b314b9095670f89af10fe13a44d08da11b4619844d582551349112e07883071fad0f762e383cb0be229ec42c86e91e890b1e0df85c70e0a11543208397072a0f74112c225058d0f760cf84ef079e3d540cf84b7089613ba1cdc03f0c6d067e38284550f1e19ec38285ef08ce067c2e383dd019e0e6a0cfc70508aa12dc2a4876b0f62034c0cf8d090981067e22a900f0b8e3fac43a819f09dd21d63828455096e403c54c85c71fd615241ee867f09dd1e3e25b84fe8d5b1e3c7a386ac90e717f437a45bb8b760d541a389dc90e303cc336486f81e62e5a258c4b10319063e274818e87bb377427c83dd0c4d21a656e886881c7038c081434d88d20d323dcc43919191c361b083168da71dec02446c982be1b920a4c70d0291174e2df86c8890f13cc3698b5f090e13d43bb44878ba6121c3dc48538f0219b21dec3bd09351f862e488528e933f9c3a487e090db1f3c371841f1b0119b63368ece85ef03cc4e14267a0421fc2132c26704c900ae01582f6816300ac058460d80561832165c02b059510260158408880f00ac20341b3805606ca305c02b0c15026601580988c3f00ac30f42258056089232cc02b0cb11ba601586e887ff00ac1ff486b80563d0204ac02b01291d96015876490d300ac6e748678056375a041c02b0105219601590088a6f00ac29b426580560992052c02b0149014e015805287f300ac1fc40fb805603ea177c02b05dd0d36015834c8c8700ac321457b805615ea431c02b1f1521860158e28884700ac211485f8056407a245c02b0915213e015884e8dc700ac37144578056115a42ec02b1f19216e0158e8c90b300ac7a5461580561852071c02b01c521560158cf48ddb00ac376430f80560c3a3fcc02b0ff1214e0158dd2859f00ac16745ab805616aa026c12f009921461a889c484830b7c120484d81863f523f4c1ab10911e0e09787e91c5a1f944e046418b8e3cea17fc32705fd0e8e3c1831a837717941c581bb01e606dc32083a28ecf05dc640468d80561af434643b5876a1d9c49642e58b920b92425c4e7126518ae2e1862a8fd3199c32d87e91c210b9673f838d05c92126490832f1281211e68f8336906b04bc3ffce2500991d460e7893084b3205c01580c904b119d618383368c773a4419b4633864e275a2cccd11126909de015859883c709dc4b2419783c6065a2cccfcf04661ffa2c0c941065a24a2263c35512ed0f1e1af81d886030d0c3a840a18b320282110c29d0601064e1108192811713647018df30c660f1c31d808b098d003614f800c813f3ae42c0809e874719d41d140e9816e03a213ec5cd04f91f8652782be8db3121c36c44a381be128a307c8c311a2151c463451f8b0a0b0a24dc5ef0fd9125677e87ec876b04bc09689d085ef126c24a8e8c85a30f1c28f42cb8c1e0bda164c2c905960b420eec5c30b8e077438e862e83970ed40e547518fc205dc0b88ba480c301e403047278e4e05943a846658cca) (q (ReplayFast.packedGroup 6 0x2acc61042cd956639a20a7c14f10b50b260a48f590e2d0a467cf8290855707c41f68375075d06ce19f803d068100462f78010802b00543fc40178b8e005a037c3cb1b5e362c38c81b30bee01ba14dc6ff08cd09962a08fa50a79089e14d81e987be07a40c3822703d2061c3bb42279f7a0ae20b6cb1f02e605b457d80cb164d07a61ef8227011a07a481282b8845b24dc4dd80f313f9089e11384db0702259a113cd0703d30f7c6d581e39612121c3d241c7887a176c4e590471369066e23a8b5f1b56121c2358e6d08661c7458484fe832b078c501410780d2066a082c3490a4503e61ee8508812b184404a40838862020a07bc65f088103be3cc82aa81b7137417c40d187761252060c6b70fdd02f63b288668107032404140b985921cc204cce790131018e2e18863105900de01b885500c613ec5764063806e195442a405d86d20412023c265084d00de0a184fb0c45003e0f4818a8007000c00780b919d9003e001803717a602dc007403795b221540018b59017a003e27c8d6480070efc6b380c119122b6402384891ac600dc001800f186a3d9c19083b0806f0efc6b380c1191212246b1848507520e9402e4003808e12141df80c10dae2f4c6b38c890912358c61a8107005200dc56c80631a9a0fd468e800302f232fc0b08f5b1ef208b41ef85d5044e001c1cb8dd103ae106c7328d6120560de41b28fa4800730d40608c89020e011c5e98485077e1b5c0318d4d07ea34746b384891ac600a401b8ad909f204540b080cd1eb63de411685d5044e001c1cb8dd103ae000c20d8e651a5e04147c086ed2055018e3ed8160808f0efc6b380c1191230d406d810700c6034402381c7094a03dc3db872f01de0aa407c8f650a2903e656c885502c1011e03183bf1ace03046448c35020e00a401b804681a3018c1df8d670182322461a8107005200dc0238d4d077e359c0608c89186a041c25287b50f6e1ce4397855b05ba3e0a031c3bf1ace03046448c3501b6041c1d483a5075a0e7c0688d651ac235b46b186d700c635340ca80f90e761cbc16687df08190b361fe8160832b03046448ad9059a0654697405d80ba35921dfc4f50dad003e42a800e80bb01746b043b18bea32fa060c11501be1b5a05cc0c1017202cc6b28b590f762f4a068c39f074a358c1b48d6080df17341c18f431b5e0f2c2058e4100de03441df87750ae212f424143918c1a3dba0cac36907220fec79a8535032a0ec42d540d783da035a1eed05502b2059467343d98c360a520b8c7dd02e205dc5cd40119bd6171c00843d3884614da1e0c85b06bd0b463a3818703050ab61178e790fa63f8c2f98098801b38c4006423d8502080481841f987a6038a002c3c102563bb45848539056e121c1b987a50262172c002831d1e2207e4156879504790ade0f48d08855b09c421e82d1141e10943f989a312ce26ec02482ad0cbe0a5c4138a0b051e1de42e585431fa20ada168c43d0712061c09783c11dda0f641aa82d11ef605a44f142d189b60b421ecc9b512ba136c40343c189f62d7a0fcc12b04e215ac0c38a29127e2704508812f03f210f42ed8da902d228120fcc27103f20f044f585cf025e1b2a1ebc2ed0f2a1fda1e9cea115650f367f38fc8878f09841b043c18df23b72039c12f00e50eee2b0862a876711e423e43ab825e13743d3439b845218621c0c487094d0df62ac8e450aad0dce243847c804b17bc01242e5865e174a020c5f3053e082436085c90fc20a042378fab0406010402d863f0a4e17a4136413783ca1fb200acd99026e0df400a40259fbe1af42e4803d08460b9429b4015802a00920cdc01503350b9600a82e480c700540314291802a0a42194c0150ab90c3e00a8656859f00541944283802a0a0a143c015050d0afe00a83d8855f00542c84011802a0042006c015001909f600a827c854b00541c0421d802a1142109c0150915079600a845a833f005423b4197802a0fda0a7c01508e104e600a845e8263005422140e5802a105206bc0151c31028600a830e80e300541f1405b802a0dca02cc01507c1015e00a83d680ab00541e94043802a0eea020c015076500fe00a83aa807b1bfc22a803d066217bc2e386bd0c5a189c0f6803f01a60a2c3f583591dba14a442e8e591efa3a740cb8272807f13fc01e83310daa0a7c00a85ef0b8e189c1e0862d03da1af42bd819f1eba00fc72c856f079a101428c80a8807f1af420286f1042500f601e85ef08cd00f61638015053e37ac2f785c7007a1c847ef831901423f9c3a485a9149e12ac15f81e5051601c406b8f610c4d00f601e80150d7a17bc2e3847f08461bc429b403d8f7e0a7c6f58e7f053e3f9c52782c0802f0f742034015906e005c00a803d007e0abc264804300820abc072805700aa016402d857c808704e41e34041855e005c00a803d007e01042798043027218da021c04109e60abc36b804109e60abc01e803f0cea010427982af0735010626488df0082010c2ed86710dba209470e84a711ae384445f40e5802e00540a180e50271010602088ca81cb00f401f805182861b4418386b0808705a445d4041855e005c00a805102761afc0288055002e005401e803f09c6138409c804101ca0b1c382809300860a9439a4043808614ac41d883d0dbe2102072c83711a218f400b8051007a00fc39a834301ca) (ReplayFast.packedGroup 6 0x1042f980cb04da188430a842309a6385c4044041853e0c6468786c104b606446d890350d0a06bc085804080bf017c1748e9880bf07941738e9880b30a7c16082c5024a079c0f2402f83d6145a00bc33f0005004e180842c800b0164013802f000a24f4009893700be05a449a821b126601b424c83951276005c2f0875080db001449e870500bf009c49f8059000a24f4009893700be24d4384810480bf009c49f866700b2004c49b806d1282196c75a8129076a017c2c084cb1095017e4a08027002624dc02f8fdf1276212438a406d800a09c449e4059800a24f4009893709ba0412013c943000a24f401386f71281009e002893d002624dc2748935004e24c46d1878b127e023c49c4027800a24f437f85ef005e152414d80271f9100be002893d096a09c425684b70972250449a893f00b2250c37f80c7005e01d202cc005127a09c44a084b7127e196c256893500260f6c49b402f800a24f42f78013126e119c79b8287050607b44908925051613ac2df81f3019e24cc13e85eb127214040604005800a121c4a08013126e13744a08005002624dc25684b7126a063449f8709128500160098937000a2504017893500b2250c2ed8e0d104a38740368217126501b602c8943000a25040098937005e022c49889351b8624e433083da80b3028c3f88059127e00144a085b11d7e13ac37e854312661774302843500da13fa017c059127e19fc23480a3102600144a085b101aa00bc36640d5800a031a051c0050146031e009893709ba2502051cd7b1c66004c49b80a3126a40f404480c71285028e00289410b62004c49b84e7126636542748942811b04a41da830f10b5016600289410cb616c4009893700b20bfc4964059800a023440980591032250405180d5125204742748934823b196c2d88013126e1adc23180310cd624cc0778dc3127103560028941002624dc046881300b2196c2d8829f069a24d401880c789d624ca051c00512820234409805900eb01d4498408d9282196c2d88013126e13743634059876e250a002c133000a0234498805916bd0236002822700b31be408e400580b2004c29c800507ad0166009813d00b2250c37c8b5f1da607a4498405982520dcc0b487d9126a176c0098937039e100c49883c90ba224ca009c4e5002500be2c0885b0e3d004e0958059002624b4017812901aa24f404689430e3e028a009c0d5011a25042718933127a250c23584e1126a344441488250f421c3c195892910b619f449d838b093e004c2a185451b5e24c202cc0d5127a02344a085b1128624fc383866700061c7c1b68849053e031c1b38058805f04ac06a84e3126624f44a18f551b321384021859d126224d421c8d110d7220a449d802f0cfa0472095c31d01aa24f404689410b62138c49989430bb6138449a86711a2218c441286610e1e24e419c8e5b09be24c2046c08d02561c040cd412b823a023627189331286035449e812b124216d4099893f02c624c40468439078a121c736837507de1e746bd84e10b31058e4a180d5127a396c1558938826704cc3c2893082671c041134107894216ca06ac0d5020b09c44a040d5928612bc49f866708d6196c06a893109c624cc1038829104e191472787bd1c4224e42db84e108ca24d41ba841b0966144449d85430bda14fc0b581f5109d035627184af127e196c4a1893309c224d426f9044818f1fa42c040a3820a24aa047c561096e0d9203ac4e509d224dc6d1893480db13d42418375004e2acc27d81071d7a129c0df82f9011e150c49b8935127a250426e806d12620e0c099893880db2bc404587c512861e7c27582531265009e27a84fb00da04840478027128201d449884df014635d203ac4f509060dd4090806d09f6023c55986ab0fc60e0c0638d75127201d44a084f509f213ec26e800306f2176449b85d50736185c2a383cf0b5624f42f6893a818f13d4241838312720dd4090806d09f6023c03a894115661aac27c80a309ba000c2ec89370a861a2c30b8d99102a24f40ce862e814713ec090812300da009c2418375011e250403a80a3070624e42db8353103619142b1868b1ab9028e0368123011e250432d812100ea120c032806b126216f4367881b1026191471980a3054a11842358ae7126d028e1ba812100ca01b41c28939003a158c049868b1029023e6d58b5f0f4901d618e871f1d321602013c2cd127d003e7e48b091ed6062c0cb83ad09f6003c01380d516be36ac11387550df627a2013c00f09f60eb40c580d516123dac7e487b10c5e20141f38dab0add003e27d818b16123dac0cb800f1f9220540a88007018e000406a80af02c6076c03a802703ae05841a087970422162c1278279011e1db445480a3075e0fa43b943af83ae312c6b98111086e125a0edc1db16fd058e003800116ce2bf458981110052075c27a816116d20d043cb83a904222d84127849682a3058c3118151029a2c4a0b1cc071652058c31143ad89f6003c27a82cc874b11cc26e870a872f28ec26e8a3c86db1604001428586da120a02cc943127224f4369893e80ab07ac14282f900aa016205dc6bd0c69023e05d824f0e46023a1c0c4f509050de66ba8c4702c605345b48f7919950b7627d82dc86d3357c643817f17a10d96382845308f90c8625b82f98e0a0b7616382dd0765045e08b8e6685bb)))) (q (q (ReplayFast.packedGroup 6 0x3cfc27d81471521017e0198701087a176c1c486dc808703bc0248169005a00cc380843d0d6a0e24412810500860cd40028355020e26ac4b6805f0689041641387bd0f5e20a43e08645104a16bc35a81050cba152c76d8fa10a261274782868f134626840e880c305c6001423183f101e6097424741059356281450884630689010e21e8043000a347c0948355020e28140828f7a820f20a43228419020e3b6a082c0f3043d03be0248169005a1c040198389087a098c19985391ebe0a7c0d08f950ec204a468f83431c0204143bd896d13d603bc5024105825225a44ff89e701df3ef4039c78900090126016870100660e2421e8703137e270402480330e0210f438189bf0bb605a44dc89c10d6a0e244cc8073137a04144dd8e0d08c603bc413410583e2041c1f6407380661c0421e8703137e176c0b489b9138200b42e5823b12ba40fc414879f0f8201cc4df84e31cb626dc24989b480e700147c285db0d7626ec0e7812f136a100c03783c9136d012613183331ebe0a7c0d0876106861b4c4de402d82d200cc380843d000a01cc401811d0b760d7c35d802d0e063e1418e81050f220124254800b139e03cc24381f916ba071c27b87b880e700cc0028701005a1c0c7c2831d020a1e4402484a9024a209470e84e31b861ea403981c6824b40fc21e411d8e0200cc381802d1f0a0c740828791009212a421e903f136610f44128d851b260012024cf85063a172c21e8263000a0d3c0248827104a1de43de8d85023a266478c89b2823b10f4005899b01ef361c7e980f6820b10f44ec89c114520d242e085db104a411c6c28124805b00cc380843d0e0600b44ec89c1143628a41a485c10a02176c41488251b0a041408e812592da098c4d58f190009047623087cb03ee0f0c26281290d3904160198701087a00b44ec8703145227042e088270bb6286c14e86b507120e744d58263020a12a2016c0330e0210f435a83890e061e4408e8005069e09fc0248ec311321064414882703ae0ea406184a10c8a3b6c1ba802d1cda2d6c23d87a908c203bc09281310016273c1f889ca82632234287412580663c34277411d93a60a8c4de410593b20c8c4e0410380661c1a076cde7006d039626e812f1bc21e9a035cde7175a0c1c5d540218202040c0358021003e06f413240d58cba197c4d2401788b2005a046c195000d01de26e883480db0a84036403380ee1be435e80331386276c0028347025a13a40fc80590a06130c09e86ef18a900ce072865b00ee1bfc01989b3137e16c427282ff137500ce072865b00ee1bfc27584e909ca02344eb89d1139a00cc4e7408d89ca13a437386ef000a039432d86ff068e0a7406a8a0f045a16c407689a3011a0b4a076c2470efe19b2072c0770df21bf44e08a2f13b213940028a1101ab0a741a38dac818f106c78b853a81830f241c585251e7d021610e87d480ef13ec03b86ef0df21bf404280c109ca13ac002871b10220a7c76c83a2818313ec04286fd0df21bfc377807709d613a427280c10dce1af4085829f1cfe0b6c771800501da031c16140c182521eb440782eb0fe60f2416f8f3f0e222074060832b135503063f982df101e16c432d8030810b02142748d1e810b1bbc37c86e709d20cec070885b062901de27d8077010a1bbc060800509ca03945d48cdf02fe035462f40e589ca04ac06ac72902a9030603b80850dde00143ee8171196a05bc5e44077810a01dc0aa4085810a1bf4176408581aa03043778e7f0dfe1be437e86bd0dce13a437584e502160394687813b1dc601e4082811d010a09cc0ef8125052904ae32681730ecd049677b80a8823b0a3407686650d3d041631c80a881db0a3439a83a5047103961868d9e81ab1bbc06086bd0dce139408580d51a1e04ec15e807902a9035635e810b1e15031e3778e7f0dfe08242fe8fc1035213cc373885b00b6120c28d885e81831bbc14f831b1db239fc37f86bd0182031c2758e80818f076405287f681830a7c76c828d0cca2ba2051cf591dda006c70a885880130e84004408f8576149a045c35710a101c6263898c80bf118417e405589ba0132017c04109fe0a7c020802f0c5e14841608f5d008200bc14f862f00be1a94160402f853e0b04017804100aa17bc6f5808b011e0bcc77c8fe70356172403886271b7e15ba047c29f00aa37ac2f782c1005e0104047828b059e1724178408f80aa17bc14f8deb011600bc160808f1a1e1a34268804109aa0b141448fa9035d023e3f583110f7e3bda045c29f058a0b0401780411fbe0c640c98fe70115015614f82c5058200bc02080551cfe343c7da8fe70b3e064c045c4d505e5015614f82c1005e017c7ae805506c1017e02084fe80b30bdc50340418082017c0458059094d022e22784ee80bf022c373808b00be1bc473f405f80be022c14f82c11dee0b146f5868100b23f8c3788d0f0c523d84324408b853e00f402c86c10a4e0394098813908da022c04780bb0c2a0774241408f883a0dea045c5ef0c3a0f4a03ac16d1671010614f834d008101c614f87e100b601b60d383708083017c14f8371053e01b418c80410196343c1b0838d0d823ce46d8826d005e0792036c059053e2acc0384041853e010403886850412081427b806500be016474c84911fc618a47b08b5a808303b414f831909ee01ac02f86c106e2) (ReplayFast.packedGroup 6 0x360928009005a00f410286c104ea023c7ef83310356216c094810b14361184006813b0cc2284403c850b047e27aa047c00513560cac4098e3309d627dc02a837680132624002803d00122764047817903922722047c12d03f6177c11087fb1ca605cc40f832705ea0ce437289ab09be290c6c68a3480130d6c004403d8c02027a013c3590027002401986bd002621b44398027002d004e019800910e6009c27486bd03f2004c4df842118e6324a009c033001221cc274818d1565002601984e909d6002426b8005023203f46f38ee90ead002601e80090066396427484eb09ca004c4df403d801200cc72c84e909d6130c04780ed017200f40b140b9813a02e40a084dd022103b6261815d007b137409780ed0c26333c400803c8173130c04e80b903ba04460768be2817306ec4df408f8066002472c84e909d6249c0b789511292252c26e80ed1ade2f8c128854d0111004e088894c8013001401984e9031a139427581131cb21af405a80131a3e184c08c86f50b3e06144698fdb038a001c12581cd01720b6c15b81211cfe343c047818b001205fc5ae874b08a5061601984e9031a13ac0898c710169046601984e9016a1394013813c822328ec4c88a3703762902082c09d0066118c1e48105099d032e0b880590876060a016c6f1004d004e4238012804f009c2758033005a1a0433d8683023217f4104800509ca0444135826f036a032c6dd80f700ce06341de8a2113ea14bc507411982320b6c01384eb00661a043418d1f1bce001419b84e50c263dac0e180b9030a13744dd4119804e13ac019867b0d0604640bfcd1f1bce001419b840101b9046601384eb006619ec34185fd0412347c002811104de3df46dd8ef71aa2320c0ba8ce48223139410485fd09d61a046c4827303be234c0e040dd9aa22f340bf8c82804f13ac01986830c961b6c76c808b004e02d60098eeb0b41027e081836e805b00b433d86830d7a00cc04f835909d613940b68a0512ca00144f889fd0cb621b403b8a02813f1bc4019802d0d06192c275809f011602d44ac89231ce225ca05ac0330cf61a0c73f82ed05be354204fc93513060d444dc408b83ce379c18d403d8186004a016c6830cf6084404f808b0bde1a044dc8a01130600cc0f9803d000a0d44016403d8d021a0c500809f130607cc0b685bf0d6626e401e800513c6163427e402d940a26e416f89a1052e090401682990a8609d47a889fe813f192c76c81291bd60c74108867b0d0605b4502865b09ca13ac4fe89f104f6278c0d984dd0ffe280a045c1030115024e07f81c7000501262f985c904021f3c204823c8037196c33984bb051e01243b182e102322132000c115057205443a68eed019a21140038211046a08dc11480930002007403e838100362bb46678c4b17c6348c43380dd016a07440f5809f024637c41dc81970a1a37b40d28d5d0ea6044452e409f98962bb46ba819907320ea41cf83851ae635c41c88dde8037054415c80cd0126006c00c82bf0702045477682370e9a001c422816909ea13e479881bf0fc61d6c4338d090142072c62d809f04ae332a0f5c2a905660adc6ae41e9896e1f6423e41e784123a02006c29f001907961af82ef06c100b62f286771ced00260168008836700b40d94059805a01620f1c02d10210776016839683b700b440741cf805a0c7a0e6c02d0ad1071e0168248837f00b42bf41bd805a1d020d3c02d0e850686016872a833700b43cb40a9805a02a2081c02d02050656016833e832300b44f64185805a270a0c1c02d131505e601689c682e700b45234171805a27e20b7c02d12a505b60168a0682c700b451c415d805a26520a3c02d145505060168a44827300b44d64133805a0cf2098c6a3094d01ee0168091045e01ec3a1412b805a1162092c02d145d0476402807b088903fe016834081ab2ecc08b813d01aa1cd407f844a822f2ecc0a08ba281df03bc0ac880a8227364477484fe820f00dc07841058f8a1f243d08747082e060c21a818709fd03de0658f7d09fd03be5ba814716e50356394815c8187030c0018e970eee18fc394833681870c7436b40b3806e0852050c14d17ea05e45bf409f8002030c6658c07197200a408981d70ad9023626e8782802f00b400b408b851a0232039c35f06f901c6045807080df21ac160405f9cfe02847ef40438256317c5d4817f19bd00b6016804300bd00b60168b5f0086121c142847c80bf00b42438b5f03c613fa024c5db04ce1812021cdab005b1c0c0198701087a00b40b48049008628a4501805f04c60ccc29c8f9512d604a468f89e90db201ca02fc9a9000a0d543f280f310a6209a021c04902d21c040198389087a1aec2ed80ef0086172c7c2831d013e1b74413882b0f021ebc3a2800506aa01bc14b805f05b223345028a1101e639242318ea5025e0b540e6848f1ef60614059811680df176c4d189a1039e04bc4ce840300de0f244cf409f80661c0421e85db07121b740218f85063a00b411d85cb01de00cc380843d0bb60124414879f0f82027c4b68e5b09c627ac24989f6813f20a43e0879f104e176c02f895b1cb6138c4ce8493133d017e3de877901ed010e38080ef05da01240b48033071210f402f8827104a010c3de8e1d1436111c4d289ff01aa1a44250809f094e282a04fc2970d6a118c04f82930b0e)) (q (ReplayFast.packedGroup 6 0x1134277404d979a354406e817d02ee32e406f8ce48083003c03280011e1e0c1c0b04025840a1b047ef83311a1e013406a8085008202440b181050406017c42a8117030203cc02d8025078214140054117840a0cc409c8d0e8123013406a806d004b08141988d0f004a0d82026c331009a0a7c2bb404d86621b5a004c079000a02442e28e910cb2068c11c860300110086392863a8037013408b813d003604cc27181cf027e001436880f90946215401081b11e66318200dc133039e006c1af4117826604a2077c0ef022d04a638b804d826613ec026408d82d213ba00dc6ef000500566838c9902ea35ba008c00d05b61302006c01b001a13943f9400d803600cc2748011000600343c680150265006e0ed843d0f2a02343f9846b0036138c27082eb05be3444412882b0e1e1d14240878d1b2e396c09484470dca3a0c196815f1b1e2662005c3d50015001e3008006817302e4005403f807e002a024c049001506360f2800a807b00f4005411d823a002a020c0410015062e190800a817702ec005418985f2002a06cc0d9001500be017800a830f0d94005406380c6002a0c2c60107b1060e300856a804b00940054137826e002a0c0c7e1001505fe163800a82f321b400541738f9e002a0b8c76b001505be24d800a816302c4005416d8596002a068c0d1001505ae402800a82c740bc00540998132002a0aec7e70015056e3d8800a8297397c0054095812a002a0a3c6010ae5050616b800a81d703ac0054139871a002a097c643001504b60b5800a824b119c00541218a7e002a089c6e3001504167d6800a8207217400540f39f26002a027c601009d03c677e800a81cb2b8400540e39bba002a06dc56100150356300810281971c1400540c38be6002a060c5f1001502762f7800a811317b400540858b92002a03bc5c7001501d62e1800a80db0a04005405788aa002a02ac45d001500c6317800a8037196c33140158f2a076c00a85ef0026009c27580330b8e097c0ff82eb013a13745f14011863a076c16f81cf006226ac32d80550f1a006c00a801103fe171c2f7802d13321e54079801300660dfc275825f0a860bac192809d00ae269a00dc1db05be00c44cc879501e6073c4d5865b00aa19ac43e88790d82118c261843d0a5a1f943628829104e19143d78ea5091e1a2c1c384ef0f2a0d543c681db0cb6103c1e584491b86006c223800b044a17c417d861f1e2501566d081da80630cb40ed400d83b6015400384eb09d20bac16f80311b420ac40064055806604cc026c1cf000500c60ed85bd09b2387c366843d102613a4719808905bd001e00984eb09ca001c1ac803100990056013802d002a001c0c18055009a17ec4308007000a2614026800712ae3bc44098e3307560fca026c007005a1b04005806d0b6201d4002812f009a1f143e187c90e221e843d78747103a1e4c4c089750066004c2ee83c910b60d0c4bb846102d206344c180e3022603cc7778181082603040c38387130e3e647cf80f0809b001c02683ab02d2263a03ac007130901b6003818280ab00b400a8007004e00c64c284dd030500866af8c8706d205d47be8ce8801316e42d240078066001c2758245001612c4089802d0d8200244db84e509d213ac4f88679000a03cc00581710b6212c4009834313e6118c26e83ab025e036c3e187c9133e12343a380e5030221a435386ab030e056c0f782e909fe03c404280748013001c009800509d6091400584b1022613a41a1802d013a1394379803100420154437800880ab00140b689fd09ba04bc02a80d505a21f22018c09d001612c42748013068609141a58031137205b450089fd036e13745de4031801612c400481bb020a2832004c00b096204144dd400789d21b04016803101c60014275800b031a09140898121000e0024065865b00da01dc04e8b9709ca08b2036c00b053e09144f88695136e0cc403680f303c20932018c00509d6002c274818d048a044c176803103b62f3404e81708063091400584e9031a13ac00280c30242001c004865b0b62044c0098125060e000c19684e513462684018899e824b3bac17684e5042a13740f1822d1905030e27280c305710486275800b031a044c6688fdb09ca04040618636820b04bc08240d985ba036208cc0cf05590096016802480f7067403d40c18bc60302006c2550271002e0068a2d0016051c26e80050016130c08c80330006004c74b812f199d0466005814709ba051c197832d000a002c097800d023228b44d4896b005a06ac42d8a1908c20e9a08cc633028d003600289bf0ce60d54005814709ba3aa2005ca0f000a002c272846b028e0484514865b023226fc51683550fca209c41287810e1e0b94240896b140627a443884571352216c73f82b506c1002e09284e5024226fc2c7800b01e615d435f811903f20032092c1210205002e0908a29023226fc4ef800b147d04862578a0e82331384507403f807e0bba088c1671872052c66040838106096207ec18907d60f9458e40ed89f6000a05cc6250172159c2b28561058e0e5425b878f1f0e034c3f582cb06d6166a05cc6a505f1027e2c487a31041023e0ca885b01fd015e0108b96807b0be435282e7097e13c402b862e801b0d7c6494009807a00144c4800913820d440068125011e3cf4412870f06563ffc4d5408f9462) (q (ReplayFast.packedGroup 6 0x36c28f40158002002406585a90b3e169c2cb80010042060400a801a804316a42cf85a70b2e00542cf85970002006c10483cd01c5005600080e3007a13d402a40098b52169c000801500120084011859f0b2e000401680d301c500b601680ff032a0c2410480330046167c2cb800101c500ce30d828a805b008c0168015029202140e3402d819a39e2011c717004600542cf85a70002065407f8309041a083c01682c30286025c1ff807b0ed204b428c843e805b16a42cf85a70b2e3bdc05e81428047005400485a90b4e0004010c00f0226000c01d40158002000c0108e8b0002000c00a85a90b4e0d74030820b059100862d485a70002003c02b4015860a0d7410081948013167c2cb800106fa00247b580e301a6088c3f58194800f000c03b80908003000427d80068013059c088815302ca2ffa003c00101aa00540b48d1f027e001400080070262014c09e813b1dc601e40284007800200540b48d1f09e6009c09f80070066049c004802100463ddc7878823033a08cc02d83f901ae0f1c7fd8e8e8047008400a81691a3e04fc00280070da201440a38083046202a2010c015000200cc1af8022801300540b48d1f000213cc093803300420024011c55300ba2afa004c01502d2347c0028009061a008c0f4805080470054010800109e604fc0038dbb1bee01fc02484e30bfe1a5c1948f9f0d5900260048014804300040198e9100450056002800700021c5c0a1816909e613dc0fe801501de00d405b80d500421a243608823005a0c0c0558ae9008a041c2fc810d029a0564036873d03ae1a8406f4045800213dc0fe80070e2e050c0b480150042208c016830301562ba430186c101aa1a2407780b7006a13cc19d80a50cb21fdc087864f0c8e075c0368652805b00b40024021800200cc03940158002050c01988550d8201ca003c00709ee0002003c00109f6001c032800102862adc09f80050da200cc06a8e910d622afc03f80c90aa60c2c6e08014800f02bc032806700d2000406680cf018a001c0fe8ae9000a03bc0b484f3006a040408681070bf205340ac80d50e7a1a24350806d03ae1fda003c06900ce019406280cd000a2adc0038009060e07a402f40098002008c06a400780ca2adc09f807900d2019c06280cd0002006c09e8fef09a2067c003806f01a9001e09e84d1027e0004019800901a9000604d8005000204fc04e800709fe1b5c3bb88550041001e27a8001000e03347bc8d09008a017603c801b1fde067c0de82ae800f13d4000808f09ea001c3e68183008b0b34007400780020584183858b000e024c02e800501361bec05080a9008a01c2050c001061a0c1c0038f6b00ba001415b8d091dee1a6c0a78f9f043201c2049c16100ba13d40008093011e05840008005000e0c1c2c5808104d201c2049c22b0305017627a800101ee01fc2718290800305a404d82b909ea3bac584805d0fa2029c08a815100021ecc32882c301e9017600282b916123dac0b48eeb016613d405a80a1151204540a88001019a10a402e8393071e063c68485f706be182c05183030586024a050c0a10009000600280b300021d6c0a883df10aa028462d8ccb198a03a45d240ab819e08bc0c280fe813b1394003813c813713e401382b880e7154c039408f894e04f2042ceab025500de01b817a80db00a40ac814d0abe329a030c0570255016634d81190061015e089835c80ab133435782c301b6064c0b64015800a012432c87130029013e68f8ede8093215412181b8808f062c007402f801e009c25b80d8805b0c6c07081d8804f13c403084f709f21dda011c1e90da1007627984a6802f026c02781a28027186c290803080230214100804900da05cc0bc804700160d7c075800e800700cc008800305710046001818b002e0074007800509d200cc00984e51d2e347c01781c70021000e0c58017001e00cc01384e509f22c247b583cd02de000c7cf8e1703a5000e0c58017001e00cc04e8027079a04947768b091ed613e4068816b02de13a4775802d09d600142728003011e008c06380b300aa016407e819080ab137426f89e48007003c18c8003053e071a00bc0330026139404e86bd00aa13e41ad8173002d015609e805509e203cc38b405589fe015402b812f03a90076275802709d200cc04e80ab102e14c4056806900ce019400e8117026d004600882ed0ebd045e340826481bb165404180dc820b1cfc0b840f3832a05cc1ad40dd883e056a02fc0d5066d013e21a8411155901362d185828083171409f8526804b032c007c025040a05a400682ed00be2c2427a84fb09f23bac027804d001e001c04280bb0852356c5e68c831aae01040d68d52801f013402f802509f213ec176800d02d2003c10286c106c2098440a8041046602461fc805a809b009400682ed00be13ec02781691dd60374002400f80be0094007811b05da003400284fb09f2013c0268606809f1b0442a8814809b0094176800d000a0814027808502e6056c05d83610099013e01282ed001a00141028007009e066c06e405f804a0bb400680050d8205a402f80df0122338c0798043060e1d7c0b2860881e7215408f40df800a1dc442a87f48123001436081550fee21540218609060e055c2a7405f9a3e1fda027c00302d21b5c0b084f9019a3d6c2bc85d500b6013c393405b9c82) (ReplayFast.packedGroup 5 0x50012001c00683070016000474c801680030024006800100060d8436080250021003600480070016005400780171d320c3427c84fb00020a7c00982c3001a034c0198fc90246129c00080c30012003c36088d3035e01d40788d290b560374139401781fe071c0764015801a13ec00480011f92048c05c8186801b002c27c84fb0012001c0008031001a05fc0a08015053e39fc16185070b0a3e7c27a8e6c802b001c000800d09f613e40b5800b001213d42668313005e03fa006c00b000e00240078f79002a03fc0e3800d09d90056004800f09f2000427d80310016001c14f82c3002a16147cf84f5094d00560058009053e0b0c0b48001000613ec27c816b00ea06a407880e50d0e084c277400b89ea00047b581891d39002600284f5011e001a002c00b000a001c00080cb004e1e3a002c0090d82001c000800f002a005c77b8f770da2068418680051b76041427180fb0032385c03a80e71d45005e0048017000e003c00a8e99061a068405486c10002001401381690032007c09a810b011a1a1c060842b085e018c2c28d0d024100660b48007004e01fc14f80010276021c271814f003a36240458687006214cc0584005800a0144015804e802f002400780151d32001c05481a100320c3418e86c1000206742c98fbd1eee3f2c04080bf02960f7c03b810300ca001455b8735021208e40d1804d007206c40b4807103ae00a4035804b07a2005c7444019800e05542c98f7700ca001c0028ab700850056176800d01fe071c3fe4009800e000409f835f0aa604f4013816901f22afc26884d3032a0174020860b001202243434007802a001c00080191fbe000c0394019800e00547ef8001000605a427c84fb000a3bac0b9836300761d6401b40158002001c023801a800f001c000818a8013000434c8058800f00540048007032a069c011800709f60542003c143002a065400586c10012000400380950571002e0008002800f164c00a80ff032a0a7c3608009034e00040b4813906c20264003827700163bdc43282c300ea343200ac009002a3acc00c812b0291006600480010e2e3bb403b8f5900fa02ec00c8e950b26001400a8eb3025606342a9875c802b002400d8317002a00840a280238d8200040668139013100860e38148802b071c0a480010036002418c82a70e420c5c377870d007e071c09c86c1000a164c77680991e4e027a004c0150e2e008c07f8023002a0024000802d032a083414f80210286167c2d3859700020ffc2bd815c805b008c2cf85a7000200b41ff811c805b00540ea4023802a008c11481428047005438b40218d42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21135 : (runProg 6 (evenMask 217) (s21135,get4 s21135 0) p21135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h74 h78 h79 h91 h96 h106 h110 h111 h112 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21135 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1053 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1969,(R Z7062 u74 74),Z1969,Z1969⟩,Z2859⟩,⟨⟨(R u65 Z213 65),Z4266,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1212,Z6234,Z1212,Z1212⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z7239,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4610,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1473,(R Z6733 u74 74),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7478 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R u112 Z3302 112)⟩,⟨⟨(R Z728 u47 47),(R (R Z5236 u32 32) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u106 Z1752 106),Z6901,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2727 53),Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z5643 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u111 Z2008 111),(R Z7098 u74 74),(R u111 Z2008 111),(R u111 Z2008 111)⟩,Z2901⟩,⟨⟨Z303,(R Z4354 u91 91),Z303,Z303⟩,⟨(R u121 Z1270 121),(R Z6334 u110 110),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z7298,Z2242,Z2242⟩,Z3096⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,Z6764,Z1507,Z1507⟩,⟨Z2609,Z7540,Z2609,Z2609⟩,Z3359⟩,⟨⟨Z885,(R (R Z5343 u32 32) u96 96),Z885,Z885⟩,⟨(R u4 Z1828 4),Z6925,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2747 117),Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4104 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,Z5828,Z1127,Z1127⟩,⟨(R Z2052 u48 48),(R (R Z7154 u74 74) u110 110),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z4446 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z6448 u64 64),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u112 Z2287 112),(R Z7366 u110 110),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u14 Z653 14),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6796,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2665,(R Z7677 u64 64),Z2665,Z2665⟩,Z3428⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),Z6973,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2763 53),Z3735⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4196 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1164,(R Z6106 u74 74),Z1164,Z1164⟩,⟨Z2083,Z7192,Z2083,Z2083⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z427 65),Z4470,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1403,(R Z6652 u64 64),Z1403,Z1403⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7439,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u14 Z669 14),(R (R Z5115 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z6855 u64 64),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2703,(R Z7747 u64 64),Z2703,Z2703⟩,Z3527⟩,⟨⟨(R u68 Z1004 68),Z5583,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R Z7030 u64 64),Z1931,Z1931⟩,(R u53 Z2817 53),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u110 110),(R Z7070 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z2883 u64 64)⟩,⟨⟨Z228,(R Z4314 u91 91),Z228,Z228⟩,⟨Z1224,(R Z6292 u64 64),Z1224,Z1224⟩,⟨Z2198,(R Z7256 u64 64),Z2198,Z2198⟩,Z3052⟩,⟨⟨(R u4 Z551 4),Z4674,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1478,(R Z6739 u74 74),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7488 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3317⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5244 u32 32) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1777,Z6906,Z1777,Z1777⟩,(R u53 Z2732 53),Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,(R (R Z5647 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u111 Z2014 111),(R Z7123 u74 74),(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z2907⟩,⟨⟨Z330,(R (R Z4372 u32 32) u96 96),Z330,Z330⟩,⟨Z1288,(R Z6348 u64 64),Z1288,Z1288⟩,⟨(R Z2267 u48 48),(R Z7303 u110 110),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3100 u122 122)⟩,⟨⟨Z599,(R (R (R Z4939 u32 32) u79 79) u96 96),Z599,Z599⟩,⟨(R u14 Z1517 14),(R Z6778 u64 64),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2623,Z7580,Z2623,Z2623⟩,Z3385⟩,⟨⟨Z899,(R (R Z5348 u32 32) u96 96),Z899,Z899⟩,⟨(R u4 Z1836 4),Z6935,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2751 117),Z3694⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4126,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1132,(R Z5958 u74 74),Z1132,Z1132⟩,⟨(R u112 Z2058 112),(R (R Z7168 u74 74) u110 110),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4454 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,Z6494,Z1346,Z1346⟩,⟨(R Z2318 u47 47),(R Z7387 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u14 Z657 14),(R Z5008 u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1566,Z6820,Z1566,Z1566⟩,⟨Z2671,(R Z7687 u64 64),Z2671,Z2671⟩,Z3469⟩,⟨⟨(R u4 Z973 4),(R Z5507 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z6983,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2783 117),Z3741⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4206,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R Z6134 u74 74),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7197,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z436 u74 74),Z4490,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1436,(R Z6688 u64 64),Z1436,Z1436⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7449 u110 110),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3244⟩,⟨⟨(R u14 Z676 14),(R (R Z5121 u32 32) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u65 Z1689 65),(R Z6877 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2713,(R Z7764 u110 110),Z2713,Z2713⟩,Z3540⟩,⟨⟨(R u68 Z1012 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z7038 u74 74),Z1939,Z1939⟩,(R u53 Z2821 53),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5629 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1984,(R Z7075 u74 74),Z1984,Z1984⟩,Z2893⟩,⟨⟨(R Z275 u78 78),(R Z4322 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1232 u96 96),Z6305,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2220 111),Z7263,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z560 4),Z4692,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,(R Z6746 u74 74),Z1487,Z1487⟩,⟨Z2581,(R Z7500 u64 64),Z2581,Z2581⟩,Z3337⟩,⟨⟨(R u65 Z840 65),Z5288,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6911,Z1814,Z1814⟩,(R u117 Z2738 117),Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4064 u79 79) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1117,(R (R Z5651 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u111 Z2023 111),(R (R Z7133 u74 74) u110 110),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z2911⟩,⟨⟨(R u4 Z335 4),Z4410,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1301,Z6394,Z1301,Z1301⟩,⟨(R u112 Z2274 112),(R Z7339 u110 110),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3105⟩,⟨⟨(R u14 Z609 14),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1531,Z6783,Z1531,Z1531⟩,⟨Z2645,Z7597,Z2645,Z2645⟩,Z3415⟩,⟨⟨Z914,Z5369,Z914,Z914⟩,⟨(R u68 Z1851 68),Z6940,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2755 53),Z3721⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4138 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,(R Z6028 u64 64),Z1146,Z1146⟩,⟨(R u112 Z2067 112),Z7177,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z4460 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,(R Z6532 u64 64),Z1358,Z1358⟩,⟨(R u111 Z2334 111),Z7402,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3199⟩,⟨⟨(R u14 Z661 14),(R Z5047 u79 79),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1570,Z6833,Z1570,Z1570⟩,⟨Z2690,(R Z7704 u64 64),Z2690,Z2690⟩,Z3489⟩,⟨⟨(R u4 Z982 4),(R (R Z5513 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R Z6997 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2787 117),Z3776⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4238,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R (R Z6156 u74 74) u110 110),Z1180,Z1180⟩,⟨(R u121 Z2123 121),Z7202,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3011 57)⟩,⟨⟨Z493,Z4502,Z493,Z493⟩,⟨(R Z1444 u91 91),(R Z6712 u64 64),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z7454,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,(R u111 Z3256 111)⟩,⟨⟨Z708,(R (R Z5126 u32 32) u96 96),Z708,Z708⟩,⟨(R u65 Z1700 65),(R Z6884 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2717,(R (R Z7829 u64 64) u110 110),Z2717,Z2717⟩,Z3547⟩,⟨⟨Z1023,(R (R Z5599 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1948,(R Z7048 u74 74),Z1948,Z1948⟩,(R u117 Z2835 117),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,(R (R Z5639 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z2003 u47 47),(R Z7080 u74 74),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2897⟩,⟨⟨(R Z280 u78 78),(R Z4336 u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1242 57),Z6316,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2233 111),(R (R Z7289 u64 64) u110 110),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3085⟩,⟨⟨(R u4 Z566 4),Z4714,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,Z6754,Z1498,Z1498⟩,⟨Z2602,(R Z7511 u64 64),Z2602,Z2602⟩,Z3352⟩,⟨⟨Z864,(R (R (R Z5314 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨Z1818,Z6917,Z1818,Z1818⟩,(R u117 Z2742 117),Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4076 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,Z5748,Z1123,Z1123⟩,⟨Z2033,(R (R Z7141 u74 74) u110 110),Z2033,Z2033⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z4434 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,Z6422,Z1311,Z1311⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z7352 u64 64),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4985 u32 32) u79 79) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6789 u110 110),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2659,Z7646,Z2659,Z2659⟩,Z3422⟩,⟨⟨Z938,(R (R (R Z5434 u32 32) u91 91) u96 96),Z938,Z938⟩,⟨(R u68 Z1859 68),(R Z6958 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2759 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4166,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,Z6094,Z1158,Z1158⟩,⟨Z2072,(R Z7184 u110 110),Z2072,Z2072⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z387,(R (R Z4465 u32 32) u96 96),Z387,Z387⟩,⟨Z1367,(R Z6568 u64 64),Z1367,Z1367⟩,⟨Z2356,(R Z7430 u110 110),Z2356,Z2356⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u14 Z665 14),Z5064,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1594,(R Z6847 u64 64),Z1594,Z1594⟩,⟨Z2697,(R Z7723 u110 110),Z2697,Z2697⟩,Z3500⟩,⟨⟨(R u4 Z989 4),(R (R Z5518 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),Z7007,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2807 53),Z3784⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4261 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1203 u32 32),Z6174,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2164 106),Z7227,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3015 57)⟩,⟨⟨Z517,Z4520,Z517,Z517⟩,⟨Z1469,Z6719,Z1469,Z1469⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7459,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,(R u112 Z3293 112)⟩,⟨⟨Z716,(R Z5214 u91 91),Z716,Z716⟩,⟨(R Z1734 u42 42),(R Z6890 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2723 53),Z3566⟩,⟨⟨(R u53 Z1033 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1957,(R Z7056 u74 74),Z1957,Z1957⟩,(R u117 Z2845 117),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u110 110),(R (R Z7064 u74 74) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2878⟩,⟨⟨(R u65 Z214 65),Z4278,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1215,(R Z6278 u110 110),Z1215,Z1215⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R Z7247 u64 64),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4632,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1474,(R Z6736 u74 74),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7479 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R u112 Z3304 112)⟩,⟨⟨(R Z729 u47 47),(R (R Z5238 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u106 Z1755 106),Z6902,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2728 53),Z3577⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1104,(R (R Z5644 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2009,(R (R Z7114 u74 74) u110 110),Z2009,Z2009⟩,Z2903⟩,⟨⟨Z304,(R Z4358 u91 91),Z304,Z304⟩,⟨(R u121 Z1271 121),(R Z6336 u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2252,Z7300,Z2252,Z2252⟩,Z3097⟩,⟨⟨(R u68 Z590 68),(R Z4912 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1508 14),Z6768,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2610 u122 122),(R (R Z7563 u64 64) u110 110),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3373⟩,⟨⟨Z887,(R (R Z5344 u32 32) u96 96),Z887,Z887⟩,⟨(R u4 Z1831 4),(R Z6928 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2748 117),Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4118 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,Z5861,Z1128,Z1128⟩,⟨Z2053,(R (R Z7159 u74 74) u110 110),Z2053,Z2053⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4448 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1338 u74 74) u122 122),Z6470,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2295,(R Z7369 u64 64),Z2295,Z2295⟩,Z3158⟩,⟨⟨(R u14 Z654 14),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1553,Z6797,Z1553,Z1553⟩,⟨Z2666,(R Z7681 u64 64),Z2666,Z2666⟩,Z3456⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1871,Z6976,Z1871,Z1871⟩,(R u117 Z2780 117),Z3737⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4198,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,(R Z6110 u74 74),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z7193,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z428 65),Z4472,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1404,(R Z6658 u110 110),Z1404,Z1404⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7440 u110 110),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u14 Z670 14),(R (R Z5116 u32 32) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z6865 u110 110),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2706,(R Z7753 u64 64),Z2706,Z2706⟩,Z3531⟩,⟨⟨(R u68 Z1006 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1933,(R (R Z7033 u64 64) u110 110),Z1933,Z1933⟩,(R u53 Z2818 53),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),(R (R Z5626 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1975 u110 110),(R Z7071 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2890⟩,⟨⟨(R u14 Z243 14),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R Z1229 u96 96),Z6294,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2210 u47 47),Z7258,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3072⟩,⟨⟨(R u4 Z554 4),Z4682,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,(R Z6741 u74 74),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7490,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3321⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5245 u32 32) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1782,Z6907,Z1782,Z1782⟩,(R u53 Z2735 53),Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R (R Z5648 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u111 Z2018 111),(R (R Z7124 u74 74) u110 110),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z2908⟩,⟨⟨(R Z332 u79 79),Z4374,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1290,Z6350,Z1290,Z1290⟩,⟨(R (R Z2268 u42 42) u48 48),Z7305,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3101 u122 122)⟩,⟨⟨(R u14 Z600 14),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u14 Z600 14),(R u14 Z600 14)⟩,⟨Z1518,Z6780,Z1518,Z1518⟩,⟨Z2634,Z7586,Z2634,Z2634⟩,Z3386⟩,⟨⟨Z908,(R (R Z5349 u32 32) u96 96),Z908,Z908⟩,⟨(R u4 Z1837 4),Z6936,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2752 117),Z3696⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4130 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,Z5970,Z1134,Z1134⟩,⟨Z2059,(R (R (R Z7169 u64 64) u74 74) u110 110),Z2059,Z2059⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4456 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,Z6496,Z1347,Z1347⟩,⟨(R Z2319 u47 47),(R Z7391 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u14 Z658 14),(R Z5025 u79 79),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1567,(R Z6825 u110 110),Z1567,Z1567⟩,⟨Z2677,(R Z7693 u110 110),Z2677,Z2677⟩,Z3472⟩,⟨⟨(R u4 Z976 4),(R (R Z5509 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),(R Z6988 u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2784 117),Z3756⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4218,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R Z6142 u74 74),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7198 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u14 Z446 14),Z4492,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6694 u110 110),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7451,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u14 Z678 14),(R (R Z5123 u32 32) u96 96),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u65 Z1692 65),(R Z6879 u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2714,(R (R Z7765 u64 64) u110 110),Z2714,Z2714⟩,Z3543⟩,⟨⟨(R u68 Z1013 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,(R Z7042 u74 74),Z1942,Z1942⟩,(R u53 Z2822 53),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R (R Z5630 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z1998 u47 47),(R Z7076 u74 74),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2894⟩,⟨⟨(R Z276 u78 78),(R Z4324 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1233 u96 96),Z6306,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2224,(R Z7264 u64 64),Z2224,Z2224⟩,Z3076⟩,⟨⟨(R u4 Z561 4),Z4694,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,(R (R Z6747 u64 64) u74 74),Z1495,Z1495⟩,⟨Z2582,Z7502,Z2582,Z2582⟩,Z3339⟩,⟨⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z6913 u110 110),Z1815,Z1815⟩,(R u117 Z2739 117),Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4068 u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1118,(R (R Z5652 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2026,(R Z7135 u74 74),Z2026,Z2026⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z4422 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z6400 u64 64),Z1302,Z1302⟩,⟨Z2278,(R Z7342 u64 64),Z2278,Z2278⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z615,(R (R (R Z4980 u32 32) u79 79) u96 96),Z615,Z615⟩,⟨Z1533,Z6784,Z1533,Z1533⟩,⟨Z2648,(R Z7604 u64 64),Z2648,Z2648⟩,Z3417⟩,⟨⟨Z916,(R (R (R Z5418 u32 32) u91 91) u96 96),Z916,Z916⟩,⟨(R u68 Z1853 68),(R Z6942 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2756 53),Z3722⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4140 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1151,(R Z6030 u74 74),Z1151,Z1151⟩,⟨Z2068,Z7178,Z2068,Z2068⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z4461 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1363,Z6544,Z1363,Z1363⟩,⟨(R u111 Z2336 111),Z7414,(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u14 Z662 14),(R Z5052 u79 79),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1571,(R Z6835 u110 110),Z1571,Z1571⟩,⟨Z2692,(R Z7717 u64 64),Z2692,Z2692⟩,Z3493⟩,⟨⟨(R u4 Z984 4),(R (R Z5515 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),(R Z7000 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2788 117),Z3778⟩⟩,⟨⟨⟨Z175,Z4242,Z175,Z175⟩,⟨Z1181,(R Z6162 u74 74),Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z7208,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3012 57)⟩,⟨⟨Z512,Z4504,Z512,Z512⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z6713 u74 74),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 (R u111 Z2486 111) 112),Z7455,(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,(R u111 Z3257 111)⟩,⟨⟨Z710,Z5139,Z710,Z710⟩,⟨(R u65 Z1703 65),(R Z6885 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2718,(R (R Z7839 u64 64) u110 110),Z2718,Z2718⟩,Z3550⟩,⟨⟨(R u53 Z1027 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1949,(R (R Z7049 u74 74) u110 110),Z1949,Z1949⟩,(R u117 Z2836 117),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R (R Z5640 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2004,(R (R Z7081 u64 64) u74 74),Z2004,Z2004⟩,Z2898⟩,⟨⟨Z281,(R Z4340 u91 91),Z281,Z281⟩,⟨(R u57 Z1245 57),Z6322,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 Z2234 111),Z7295,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3087⟩,⟨⟨(R u68 Z577 68),Z4722,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z6756,Z1499,Z1499⟩,⟨Z2605,(R Z7521 u64 64),Z2605,Z2605⟩,Z3353⟩,⟨⟨Z877,(R (R Z5327 u32 32) u96 96),Z877,Z877⟩,⟨(R u4 Z1822 4),Z6921,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2743 117),Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4080 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,Z5792,Z1124,Z1124⟩,⟨Z2034,(R Z7143 u74 74),Z2034,Z2034⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4436 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1315,Z6425,Z1315,Z1315⟩,⟨(R u106 Z2282 106),Z7353,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4986 u32 32) u79 79) u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1548 u96 96),Z6791,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2660,(R Z7651 u64 64),Z2660,Z2660⟩,Z3424⟩,⟨⟨Z940,(R (R (R Z5435 u32 32) u91 91) u96 96),Z940,Z940⟩,⟨(R u68 Z1860 68),Z6965,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2760 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4178,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1160,(R Z6098 u64 64),Z1160,Z1160⟩,⟨(R u112 Z2073 112),(R Z7187 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4466 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z6600 u64 64),Z1394,Z1394⟩,⟨(R u14 Z2357 14),(R Z7433 u64 64),(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3211⟩,⟨⟨(R u14 Z666 14),(R (R Z5075 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6848,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2699,(R Z7726 u64 64),Z2699,Z2699⟩,Z3501⟩,⟨⟨(R u4 Z990 4),(R (R Z5519 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),(R Z7008 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2808 53),Z3786⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4262 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1206 u32 32),Z6178,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7229,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4590,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1470,(R Z6727 u110 110),Z1470,Z1470⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z7460 u64 64),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,Z3295⟩,⟨⟨Z717,(R Z5220 u91 91),Z717,Z717⟩,⟨(R Z1736 u42 42),(R Z6892 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2724 53),Z3568⟩,⟨⟨(R u53 Z1038 53),(R (R Z5607 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,(R Z7057 u74 74),Z1962,Z1962⟩,(R u117 Z2846 117),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1972 u110 110),(R Z7066 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z218 65),Z4290,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1218,(R Z6280 u110 110),Z1218,Z1218⟩,⟨Z2189,Z7248,Z2189,Z2189⟩,(R u121 Z3039 121)⟩,⟨⟨Z546,Z4634,Z546,Z546⟩,⟨Z1475,(R Z6737 u74 74),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7484 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R u112 Z3307 112)⟩,⟨⟨(R Z731 u47 47),(R (R Z5239 u32 32) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1761,Z6904,Z1761,Z1761⟩,(R u53 Z2729 53),Z3586⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R (R Z5645 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2010,(R (R Z7117 u64 64) u74 74),Z2010,Z2010⟩,Z2904⟩,⟨⟨(R Z328 u79 79),(R Z4368 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),Z6342,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7301,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3098⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,Z6769,Z1509,Z1509⟩,⟨(R Z2611 u122 122),(R Z7577 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3375⟩,⟨⟨Z890,(R (R Z5346 u32 32) u96 96),Z890,Z890⟩,⟨(R u4 Z1833 4),(R Z6931 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2749 117),Z3691⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4120 u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1129,Z5864,Z1129,Z1129⟩,⟨(R Z2055 u48 48),(R (R Z7162 u64 64) u74 74),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z4450 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z6478 u110 110),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2313,(R Z7382 u64 64),Z2313,Z2313⟩,Z3178⟩,⟨⟨(R u14 Z655 14),(R Z4994 u79 79),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1564,Z6800,Z1564,Z1564⟩,⟨Z2667,(R Z7683 u110 110),Z2667,Z2667⟩,Z3465⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),(R Z6981 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2781 117),Z3738⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4202 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1169,(R Z6122 u74 74),Z1169,Z1169⟩,⟨(R u57 Z2100 57),Z7195,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z430 65),Z4478,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1415 u32 32),Z6666,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7443 u64 64),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u14 Z671 14),(R (R Z5118 u32 32) u96 96),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1659,(R Z6870 u110 110),Z1659,Z1659⟩,⟨Z2709,(R Z7758 u64 64),Z2709,Z2709⟩,Z3534⟩,⟨⟨(R u68 Z1008 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,(R Z7036 u64 64),Z1935,Z1935⟩,(R u53 Z2819 53),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R (R Z5627 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1976 u110 110),(R Z7072 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2891⟩,⟨⟨(R u14 Z248 14),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R Z1230 u96 96),Z6298,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2212 u47 47),Z7259,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z555 4),Z4686,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,(R Z6742 u74 74),Z1481,Z1481⟩,⟨Z2560,Z7491,Z2560,Z2560⟩,Z3325⟩,⟨⟨Z811,(R (R Z5246 u32 32) u96 96),Z811,Z811⟩,⟨Z1787,Z6908,Z1787,Z1787⟩,(R u53 Z2736 53),Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R (R Z5649 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u111 Z2020 111),(R (R Z7127 u64 64) u74 74),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z2909⟩,⟨⟨(R Z333 u79 79),Z4398,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1299,Z6358,Z1299,Z1299⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z7306 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u14 Z602 14),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u14 Z1519 14),Z6781,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2635,(R Z7587 u64 64),Z2635,Z2635⟩,Z3412⟩,⟨⟨Z911,(R (R Z5350 u32 32) u96 96),Z911,Z911⟩,⟨(R u4 Z1838 4),Z6937,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2753,Z3716⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4134,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1135,Z5994,Z1135,Z1135⟩,⟨Z2060,(R (R Z7172 u64 64) u74 74),Z2060,Z2060⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4457 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,(R Z6517 u110 110),Z1349,Z1349⟩,⟨Z2320,(R Z7393 u110 110),Z2320,Z2320⟩,(R Z3182 u64 64)⟩,⟨⟨(R u14 Z659 14),(R Z5032 u79 79),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1568,(R Z6828 u64 64),Z1568,Z1568⟩,⟨Z2680,(R Z7696 u64 64),Z2680,Z2680⟩,Z3475⟩,⟨⟨(R u4 Z978 4),(R (R Z5510 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),(R Z6991 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2785 117),Z3763⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4222,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R Z6146 u74 74),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7200,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u14 Z452 14),Z4496,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z6700 u64 64) u110 110),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u111 Z2444 111),(R Z7452 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3246⟩,⟨⟨Z706,(R (R Z5124 u32 32) u96 96),Z706,Z706⟩,⟨(R u65 Z1694 65),(R (R Z6880 u64 64) u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2715,(R Z7768 u64 64),Z2715,Z2715⟩,Z3545⟩,⟨⟨(R u68 Z1015 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,(R Z7043 u74 74),Z1945,Z1945⟩,(R u117 Z2833 117),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R (R Z5631 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2000,(R Z7077 u74 74),Z2000,Z2000⟩,Z2895⟩,⟨⟨Z277,(R Z4328 u91 91),Z277,Z277⟩,⟨(R Z1234 u96 96),Z6310,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2228 111),Z7266,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u4 Z563 4),Z4702,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1496,Z6749,Z1496,Z1496⟩,⟨Z2585,Z7503,Z2585,Z2585⟩,Z3341⟩,⟨⟨(R u65 Z849 65),Z5308,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z6915,Z1816,Z1816⟩,(R u117 Z2740 117),Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,Z5706,Z1119,Z1119⟩,⟨Z2030,(R (R Z7136 u64 64) u74 74),Z2030,Z2030⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4426 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z6412,Z1305,Z1305⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7344,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z644,(R (R (R Z4982 u32 32) u79 79) u96 96),Z644,Z644⟩,⟨Z1535,Z6786,Z1535,Z1535⟩,⟨Z2649,(R Z7639 u110 110),Z2649,Z2649⟩,Z3418⟩,⟨⟨Z917,(R (R (R Z5431 u32 32) u91 91) u96 96),Z917,Z917⟩,⟨(R u68 Z1854 68),Z6944,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2757 53),Z3725⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4142,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,Z6042,Z1155,Z1155⟩,⟨(R u112 Z2070 112),Z7179,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z378 68),(R (R Z4462 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1364,(R Z6554 u110 110),Z1364,Z1364⟩,⟨Z2339,Z7425,Z2339,Z2339⟩,(R Z3206 u122 122)⟩,⟨⟨(R u14 Z663 14),(R Z5053 u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1572,(R Z6838 u64 64),Z1572,Z1572⟩,⟨Z2693,(R Z7719 u110 110),Z2693,Z2693⟩,Z3495⟩,⟨⟨(R u4 Z986 4),(R (R Z5516 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),Z7003,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2789 117),Z3780⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4250,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R (R Z6166 u64 64) u74 74),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z7220,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z514,Z4506,Z514,Z514⟩,⟨(R Z1446 u96 96),Z6716,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7456,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3259⟩,⟨⟨Z711,(R (R Z5195 u32 32) u96 96),Z711,Z711⟩,⟨Z1712,(R Z6886 u74 74),Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R (R Z7845 u64 64) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3563⟩,⟨⟨(R u53 Z1030 53),(R (R Z5604 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1951,(R (R Z7052 u64 64) u74 74),Z1951,Z1951⟩,(R u117 Z2843 117),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z5641 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u111 Z2005 111),(R Z7086 u74 74),(R u111 Z2005 111),(R u111 Z2005 111)⟩,Z2899⟩,⟨⟨Z301,(R Z4346 u91 91),Z301,Z301⟩,⟨(R u57 Z1248 57),Z6326,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z7296,Z2235,Z2235⟩,Z3088⟩,⟨⟨(R u68 Z580 68),Z4726,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,Z6758,Z1500,Z1500⟩,⟨(R Z2607 u122 122),(R Z7530 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3355⟩,⟨⟨Z879,(R (R Z5340 u32 32) u96 96),Z879,Z879⟩,⟨(R u4 Z1825 4),Z6922,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2744 117),Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4088 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,Z5812,Z1125,Z1125⟩,⟨Z2042,(R (R Z7144 u64 64) u74 74),Z2042,Z2042⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z4438 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1325,(R Z6434 u110 110),Z1325,Z1325⟩,⟨(R u106 Z2284 106),(R Z7358 u110 110),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4987 u32 32) u79 79) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6792 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2661,(R Z7659 u64 64),Z2661,Z2661⟩,Z3425⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),(R Z6967 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2761 53),Z3732⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4190,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,(R Z6100 u64 64),Z1161,Z1161⟩,⟨(R u112 Z2076 112),Z7190,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4467 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1396,(R Z6628 u64 64),Z1396,Z1396⟩,⟨(R u14 Z2358 14),Z7434,(R u14 Z2358 14),(R u14 Z2358 14)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6852 u110 110),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2700,(R (R Z7729 u64 64) u110 110),Z2700,Z2700⟩,Z3503⟩,⟨⟨(R u68 Z999 68),(R (R Z5520 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1919,(R Z7018 u110 110),Z1919,Z1919⟩,(R u53 Z2809 53),Z3787⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4263 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1207 u32 32),(R Z6218 u110 110),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R Z7237 u64 64),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z541 u79 79),Z4604,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1471,(R Z6730 u64 64),Z1471,Z1471⟩,⟨(R u112 Z2497 112),(R Z7470 u110 110),(R u112 Z2497 112),(R u112 Z2497 112)⟩,(R u112 Z3296 112)⟩,⟨⟨Z719,(R (R Z5222 u32 32) u96 96),Z719,Z719⟩,⟨(R u106 Z1743 106),(R (R Z6897 u74 74) u110 110),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2725 53),Z3570⟩,⟨⟨(R u53 Z1041 53),(R (R Z5617 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,(R Z7058 u74 74),Z1963,Z1963⟩,(R u117 Z2847 117),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1973,(R (R Z7067 u64 64) u74 74),Z1973,Z1973⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z219 65),Z4303,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1221,Z6286,Z1221,Z1221⟩,⟨Z2193,(R Z7253 u110 110),Z2193,Z2193⟩,(R Z3050 u91 91)⟩,⟨⟨(R u4 Z548 4),Z4638,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1476,(R Z6738 u74 74),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7485 u64 64) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z3312 u96 96)⟩,⟨⟨Z758,(R (R Z5242 u32 32) u96 96),Z758,Z758⟩,⟨Z1765,Z6905,Z1765,Z1765⟩,(R u53 Z2731 53),Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,(R (R Z5646 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u111 Z2012 111),(R Z7118 u74 74),(R u111 Z2012 111),(R u111 Z2012 111)⟩,Z2906⟩,⟨⟨(R Z329 u79 79),(R (R Z4370 u32 32) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),(R Z6346 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u42 42),Z7302,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3099 u122 122)⟩,⟨⟨(R Z595 u74 74),(R Z4933 u79 79),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u14 Z1510 14),(R Z6775 u110 110),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2613,Z7579,Z2613,Z2613⟩,Z3382⟩,⟨⟨Z895,(R (R Z5347 u32 32) u96 96),Z895,Z895⟩,⟨(R u4 Z1834 4),Z6934,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2750 117),Z3692⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4122,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1130,Z5872,Z1130,Z1130⟩,⟨(R Z2056 u48 48),(R (R Z7166 u64 64) u74 74),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z365 68),(R (R Z4452 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z6492 u64 64),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R Z2316 u47 47),(R Z7384 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u14 Z656 14),(R Z5000 u79 79),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1565,Z6806,Z1565,Z1565⟩,⟨Z2668,(R (R Z7684 u64 64) u110 110),Z2668,Z2668⟩,Z3467⟩,⟨⟨Z970,(R Z5506 u91 91),Z970,Z970⟩,⟨(R u53 Z1879 53),Z6982,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2782 117),Z3739⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4204 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1175,(R Z6130 u74 74),Z1175,Z1175⟩,⟨(R u57 Z2102 57),Z7196,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z431 65),Z4482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1435,(R Z6672 u64 64),Z1435,Z1435⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7444,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,(R u111 Z3243 111)⟩,⟨⟨(R u14 Z672 14),(R (R Z5119 u32 32) u96 96),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u1 Z1663 1),(R Z6873 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2710,(R Z7762 u64 64),Z2710,Z2710⟩,Z3536⟩,⟨⟨(R u68 Z1010 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R Z7037 u74 74),Z1937,Z1937⟩,(R u53 Z2820 53),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R (R Z5628 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,(R Z7073 u74 74),Z1977,Z1977⟩,Z2892⟩,⟨⟨Z251,(R (R (R Z4320 u32 32) u91 91) u96 96),Z251,Z251⟩,⟨Z1231,Z6302,Z1231,Z1231⟩,⟨(R Z2215 u47 47),(R Z7261 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z557 4),Z4690,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,(R (R Z6744 u74 74) u110 110),Z1485,Z1485⟩,⟨Z2576,Z7492,Z2576,Z2576⟩,Z3331⟩,⟨⟨(R u1 Z814 1),Z5259,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z6910,Z1813,Z1813⟩,(R u117 Z2737 117),Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4056 u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R (R Z5650 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u111 Z2021 111),(R Z7128 u74 74),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z2910⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨Z1300,(R Z6386 u110 110),Z1300,Z1300⟩,⟨(R u106 Z2271 106),Z7337,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3104 u122 122)⟩,⟨⟨(R u14 Z603 14),(R Z4975 u79 79),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u14 Z1520 14),Z6782,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2639,(R Z7596 u64 64),Z2639,Z2639⟩,Z3413⟩,⟨⟨Z913,(R (R Z5351 u32 32) u96 96),Z913,Z913⟩,⟨(R u68 Z1848 68),Z6939,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2754 53),Z3719⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4137 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1137,(R Z6014 u110 110),Z1137,Z1137⟩,⟨(R u112 Z2064 112),Z7173,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4458 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1353,(R Z6518 u110 110),Z1353,Z1353⟩,⟨(R Z2321 u47 47),(R (R Z7394 u64 64) u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3183⟩,⟨⟨(R u14 Z660 14),(R Z5034 u79 79),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1569,Z6829,Z1569,Z1569⟩,⟨Z2681,(R Z7701 u110 110),Z2681,Z2681⟩,Z3488⟩,⟨⟨(R u4 Z980 4),(R (R Z5512 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),Z6992,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2786 117),Z3775⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4230,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R (R Z6154 u74 74) u110 110),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7201 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z464 u42 42),Z4498,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z6710 u64 64),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7453,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,(R u111 Z3247 111)⟩,⟨⟨Z707,(R (R Z5125 u32 32) u96 96),Z707,Z707⟩,⟨(R u65 Z1698 65),(R Z6883 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2716,(R (R Z7793 u64 64) u110 110),Z2716,Z2716⟩,Z3546⟩,⟨⟨(R u68 Z1016 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1947,(R Z7044 u74 74),Z1947,Z1947⟩,(R u117 Z2834 117),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R (R Z5638 u32 32) u96 96),Z1097,Z1097⟩,⟨(R Z2001 u47 47),(R (R Z7078 u74 74) u110 110),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2896⟩,⟨⟨(R Z279 u78 78),(R Z4334 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1239 57),Z6314,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R Z7274 u110 110),Z2230,Z2230⟩,Z3083⟩,⟨⟨(R u4 Z564 4),Z4704,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,Z6751,Z1497,Z1497⟩,⟨Z2598,Z7504,Z2598,Z2598⟩,Z3351⟩,⟨⟨(R u65 Z851 65),(R Z5313 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R Z6916 u64 64),Z1817,Z1817⟩,(R u117 Z2741 117),Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,Z5728,Z1122,Z1122⟩,⟨Z2031,(R Z7137 u74 74),Z2031,Z2031⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4428 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,Z6416,Z1310,Z1310⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z7349 u110 110),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z645,(R (R (R Z4983 u32 32) u79 79) u96 96),Z645,Z645⟩,⟨Z1544,Z6787,Z1544,Z1544⟩,⟨Z2658,(R Z7642 u64 64),Z2658,Z2658⟩,Z3420⟩,⟨⟨Z935,(R (R (R Z5432 u32 32) u91 91) u96 96),Z935,Z935⟩,⟨(R u68 Z1857 68),(R Z6945 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2758 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4144,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1156,Z6077,Z1156,Z1156⟩,⟨(R u112 Z2071 112),Z7181,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z4464 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1365,Z6564,Z1365,Z1365⟩,⟨(R Z2346 u110 110),Z7428,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u14 Z664 14),(R (R Z5060 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1573,(R Z6844 u110 110),Z1573,Z1573⟩,⟨Z2694,(R Z7722 u64 64),Z2694,Z2694⟩,Z3498⟩,⟨⟨(R u4 Z987 4),(R (R Z5517 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R Z7005 u110 110),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2806,Z3783⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4254 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,(R (R Z6168 u64 64) u74 74),Z1186,Z1186⟩,⟨(R u121 Z2128 121),(R Z7226 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3014 57)⟩,⟨⟨Z515,Z4512,Z515,Z515⟩,⟨Z1447,Z6718,Z1447,Z1447⟩,⟨(R u112 (R u111 Z2488 111) 112),(R Z7457 u110 110),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3292⟩,⟨⟨Z713,(R (R (R Z5209 u32 32) u91 91) u96 96),Z713,Z713⟩,⟨Z1724,(R Z6889 u74 74),Z1724,Z1724⟩,⟨(R u53 Z2722 53),(R (R Z7851 u64 64) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3564⟩,⟨⟨(R u53 Z1032 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z7053 u74 74),Z1954,Z1954⟩,(R u117 Z2844 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R (R Z5642 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2007,(R (R Z7094 u64 64) u74 74),Z2007,Z2007⟩,Z2900⟩,⟨⟨Z302,(R Z4352 u91 91),Z302,Z302⟩,⟨(R u121 Z1268 121),Z6330,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z7297,Z2239,Z2239⟩,Z3095⟩,⟨⟨(R u68 Z581 68),Z4728,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1506 14),(R Z6760 u110 110),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2608 u122 122),(R Z7538 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3357⟩,⟨⟨Z882,(R (R Z5341 u32 32) u96 96),Z882,Z882⟩,⟨(R u4 Z1827 4),Z6923,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2745 117),Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4092 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,Z5813,Z1126,Z1126⟩,⟨Z2046,(R Z7146 u74 74),Z2046,Z2046⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4440 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1336 u122 122),Z6442,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u112 Z2285 112),(R Z7361 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4988 u32 32) u79 79) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6794,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2662,(R Z7672 u64 64),Z2662,Z2662⟩,Z3427⟩,⟨⟨Z966,(R (R (R Z5439 u32 32) u91 91) u96 96),Z966,Z966⟩,⟨(R u68 Z1863 68),(R Z6970 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2762 53),Z3733⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4194 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1163,(R Z6102 u74 74),Z1163,Z1163⟩,⟨Z2079,Z7191,Z2079,Z2079⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4468 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,(R Z6638 u110 110),Z1398,Z1398⟩,⟨(R u14 Z2368 14),Z7435,(R u14 Z2368 14),(R u14 Z2368 14)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u14 Z668 14),(R (R Z5102 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6854,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2701,(R Z7737 u110 110),Z2701,Z2701⟩,Z3505⟩,⟨⟨(R u68 Z1002 68),Z5555,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z7021 u64 64),Z1924,Z1924⟩,(R u53 Z2810 53),Z3789⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4264 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),(R Z6232 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z7238,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z543 u91 91),Z4606,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1472,(R Z6732 u74 74),Z1472,Z1472⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z7475 u110 110),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,(R u112 Z3298 112)⟩,⟨⟨Z722,(R (R Z5235 u32 32) u96 96),Z722,Z722⟩,⟨(R u106 Z1746 106),(R (R Z6900 u64 64) u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2726 53),Z3574⟩,⟨⟨(R u53 Z1043 53),(R (R Z5619 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1966,(R Z7059 u74 74),Z1966,Z1966⟩,(R u117 Z2848 117),Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21135 ok21135)
