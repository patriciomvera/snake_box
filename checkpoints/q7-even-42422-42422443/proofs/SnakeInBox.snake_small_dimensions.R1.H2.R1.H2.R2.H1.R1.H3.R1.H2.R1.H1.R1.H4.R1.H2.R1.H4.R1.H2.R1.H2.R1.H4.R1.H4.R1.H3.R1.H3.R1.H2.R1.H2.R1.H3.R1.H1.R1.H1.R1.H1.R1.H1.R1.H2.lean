import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32514 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244383) (lf 548869) (lf 548869)) (node (lf 3154485291) (lf 139649654702126) (lf 3154485291) (lf 3154485291)) (node (lf 130306960662733) (lf 124807187660860) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484269) (lf 140749300744214) (lf 16980484269) (lf 16980484269))) (node (node (lf 2885804043) (lf 1294469) (lf 2885804043) (lf 2885804043)) (node (lf 131404458745999) (lf 125358016593996) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134467) (lf 96766418649100) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 8191246169420499304480) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 14362386518) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150620029098) (lf 1144039658134306916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 191323345494092) (lf 7674584203072756809742) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304359002361) (lf 999900284157935672) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 158331889188880) (lf 783720896786710572) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953940561512800755716) (lf 17181728788) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805189808295) (lf 104465416306708) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408175) (lf 1153049060572987452) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1135020364117164086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 1022431476971077688) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 1153049058022850582) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 837765192095219719) (lf 112711552835723) (lf 112711552835723)) (node (lf 450611) (lf 13825343566) (lf 450611) (lf 450611)) (node (lf 52232775720983) (lf 7674566187574735667212) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 1044931881579905060) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214797335) (lf 16644087928) (lf 2214797335) (lf 2214797335)) (node (lf 12685107373) (lf 1022408384273760268) (lf 12685107373) (lf 12685107373)) (node (lf 1576329145188302926) (lf 8560117990604973473806) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3178761) (lf 1044939578966605886) (lf 3178761) (lf 3178761))) (node (node (lf 3020234789) (lf 113261241024556) (lf 3020234789) (lf 3020234789)) (node (lf 127008023109831) (lf 124807186710554) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659625) (lf 140750105313300) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211583) (lf 1153042464039993412) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 17046683702) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 1022439173821022268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974899) (lf 6789140497428692369440) (lf 974899) (lf 974899))) (node (node (lf 6420178585566483398790) (lf 125353251864630) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 8560117989505461846028) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 8560226089090658467876) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738707987) (lf 1135033558861054054) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732696719070832541742) (lf 1022399588314824718) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1144036915261587614) (lf 846759197344448532) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3178773) (lf 140752253747292) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 1035922479812231212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1022431475360464928) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 96767089786902) (lf 811051) (lf 811051)) (lf 3162439))) (node (node (node (lf 598057) (lf 3441021) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 981886980865081402) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 140752723689542) (lf 114912858316945) (lf 114912858316945)) (node (lf 991349) (lf 990888685782925344) (lf 991349) (lf 991349))) (node (node (lf 10805715085) (lf 13691297868) (lf 10805715085) (lf 10805715085)) (node (lf 16644513960) (lf 138553766936676) (lf 16644513960) (lf 16644513960)) (node (lf 136354006220952) (lf 936826793187508238) (lf 136354006220952) (lf 136354006220952)) (node (lf 14093884496544365527102) (lf 8191210143922015158310) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357582479) (lf 13691502668) (lf 88521357582479) (lf 88521357582479)) (node (lf 175925887434784) (lf 140752723230734) (lf 175925887434784) (lf 175925887434784)) (node (lf 128108474179749) (lf 936836688792256532) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211553) (lf 8560226100085774745656) (lf 3211553) (lf 3211553))) (node (node (lf 7046766631) (lf 112161863598126) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1022438072698765348) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 7231862349700968775702) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 3959775267) (lf 918836583665713206) (lf 3959775267) (lf 3959775267)) (node (lf 130305886822541) (lf 114361021259856) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 8560117995003019984918) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 136350046134392) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 138552156323916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836819) (lf 1044912086343385100) (lf 14832836819) (lf 14832836819)) (node (lf 16577781975) (lf 1153042461624074272) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238889312262) (lf 14630469639) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1126004372998078634) (lf 9298276032309361573990) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853197) (lf 8191102044336818536462) (lf 14832853197) (lf 14832853197)) (node (lf 17249059068) (lf 882808892869345340) (lf 17249059068) (lf 17249059068))) (node (node (lf 2617548835) (lf 9371729710346070769708) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 846759199962005526) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 122057602613268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 1153030369009254462) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 11068316684945203691532) (lf 1035945568885194806) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912858300559) (lf 140749837393976) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 103365904662554) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7527046280383705464964) (lf 11678031918) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 9298185947122674466894) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 6789140486433576091660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531562716496056) (lf 7674674287159932289060) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3825410069) (lf 16912539772) (lf 3825410069) (lf 3825410069)) (node (lf 138551150198956) (lf 1022420478901846028) (lf 138551150198956) (lf 138551150198956)) (node (lf 122610245099679) (lf 7305793436785970806798) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293449) (lf 1044942877501489220) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130211) (lf 117659287601196) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575865442438) (lf 124808529051674) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108541542568) (lf 936856480001851412) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408193) (lf 1153035867104346182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 139646433361974) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 140754334220348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 7674584212968361459744) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574514024582) (lf 139646432886791) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93696104703966975552176150) (lf 125358956118106) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 7674701295563557027852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224653533) (lf 936845490657034278) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1270064576834265106) (lf 837765198806204462) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 140200551768223) (lf 1022408384407977998) (lf 140200551768223) (lf 140200551768223)) (node (lf 811043) (lf 87963077918740) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 7674692312553558081592) (lf 3326229) (lf 3326229))) (node (node (lf 96218610196643) (lf 837765192095285294) (lf 96218610196643) (lf 96218610196643)) (node (lf 5167996939) (lf 1044959918857977888) (lf 5167996939) (lf 5167996939)) (node (lf 1941731) (lf 6051252714582900473878) (lf 1941731) (lf 1941731)) (lf 3342663))) (node (node (node (lf 1384583) (lf 3359103) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 12483166266) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027440272) (lf 140751447810128) (lf 14027440272) (lf 14027440272)) (node (lf 2023543) (lf 6936804522011184791584) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 1026932874287022156) (lf 14027071633) (lf 14027071633)) (node (lf 136351858360472) (lf 138553901154406) (lf 136351858360472) (lf 136351858360472)) (node (lf 104576584825608357357961290) (lf 792716007318929422) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358953151) (lf 8191291208715307974694) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 122606352326799) (lf 1135020366399242318) (lf 122606352326799) (lf 122606352326799)) (node (lf 97322144410151951708749891) (lf 124805575901204) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1044961022799544484) (lf 140748226035732) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195173) (lf 7305766440476973973564) (lf 3195173) (lf 3195173))) (node (node (lf 11342766245) (lf 9371873826633658515502) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688525) (lf 1022418281623388198) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194637) (lf 6789149499130388987926) (lf 7584194637) (lf 7584194637)) (lf 3227993)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1116994970222805046) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132620) (lf 17181311075) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 1153024868766679062) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 11543814188) (lf 1155085) (lf 1155085)) (node (lf 97318524526737) (lf 9298185946023162839116) (lf 97318524526737) (lf 97318524526737)) (node (lf 14765719762) (lf 792716007184711692) (lf 14765719762) (lf 14765719762)) (node (lf 13872496543863466164280) (lf 7674593222366639472676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 118208171532435) (lf 15301640199) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107771) (lf 1144050653250650224) (lf 8389107771) (lf 8389107771)) (node (lf 2072797) (lf 855780695753605134) (lf 2072797) (lf 2072797)) (node (lf 3195139) (lf 990895283926433852) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 837764096207568940) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1022431474689376278) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 882806686598234132) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408183) (lf 1153049060707205182) (lf 3408183) (lf 3408183)))) (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (node (lf 11068532865973856010252) (lf 1035947767908483126) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 131405666967695) (lf 891816086956720188) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657386792662138960) (lf 17181311002) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9961593105863866925062) (lf 1035923580733145134) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825508373) (lf 9298276019115222040654) (lf 3825508373) (lf 3825508373)) (node (lf 135804653084887) (lf 828759097855115276) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007707) (lf 7674692301558441803812) (lf 1007707) (lf 1007707))) (node (node (lf 5973155865) (lf 1035953267681312868) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 1022431474018287628) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579599) (lf 1153035863346249742) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244301) (lf 140750777352262) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 9298140892434703007788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 1022407286104293408) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 990906273405468692) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 1153042464845299792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335879) (lf 3449251) (lf 335879) (lf 335879)) (node (lf 130304812884109) (lf 918836586081779770) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523155985) (lf 1022425980218163268) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056419) (lf 8191102054232423186464) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 12482723847) (lf 5435957263) (lf 5435957263)) (node (lf 8120639543) (lf 138553095848026) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882073) (lf 1153030365653811212) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606910140) (lf 6936804525309719674918) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14832607393) (lf 102265185058870) (lf 14832607393) (lf 14832607393)) (node (lf 1144019321196232862) (lf 1022420479036063758) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 738678302235164692) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 7674701319752812838968) (lf 3277079) (lf 3277079))) (node (node (lf 783718705347707014) (lf 1026916379263418414) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698520779) (lf 124806382256164) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 7231844335302459260950) (lf 1958115) (lf 1958115)) (lf 3408207))) (node (node (node (lf 1253521) (lf 3473791) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 9298185936127558189114) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151171) (lf 140753059471464) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 8560118000500578123808) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1135019265209892940) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 17046683760) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 96766552915982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204310388959) (lf 1153049059096592422) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 122608365592727) (lf 15436333158) (lf 122608365592727) (lf 122608365592727)) (node (lf 14161600707) (lf 103360737280020) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 936838887815544852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 1153029269363392572) (lf 3227943) (lf 3227943))) (node (node (lf 11879653541) (lf 119858445107246) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 1022424878693253158) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 8191102048734865047574) (lf 7315693613) (lf 7315693613)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 1135019264605519926) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784583) (lf 1022420481854636088) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 8117504223624242528278) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121270329483268) (lf 94567060602924) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318457409680) (lf 119860592590926) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 140746883809292) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 882802294994272292) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963857191877664902) (lf 15436144742) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499757) (lf 1022399588180606988) (lf 499757) (lf 499757)) (node (lf 69825364451415) (lf 140749300678670) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 882809992380973118) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 112161729380396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 124805710135322) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642313) (lf 855787287454646292) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 1153030369411907652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (node (lf 103915460059301) (lf 15435874358) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439662223) (lf 972880880249536572) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 140751447654426) (lf 958547) (lf 958547))) (node (node (lf 96217938911371) (lf 102258474139655) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716799950966112276) (lf 126458199326806) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 135804250415255) (lf 990888684440748044) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 7674737337554715590692) (lf 2056411) (lf 2056411))) (node (node (lf 12416458905) (lf 1135032459349426276) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148527) (lf 1044959917515800588) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144036915530088654) (lf 1153049057485979662) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3211535) (lf 1044949474571255888) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 846764697520144416) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 140752253059092) (lf 892971) (lf 892971)) (node (lf 3227973) (lf 1153043565162250332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 9298086856935755857978) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 140752723673156) (lf 62127843418129) (lf 62127843418129)) (node (lf 1728691) (lf 855780696961564704) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 1135009369605242938) (lf 9731956877) (lf 9731956877)) (node (lf 466985) (lf 9372081016405773746266) (lf 466985) (lf 466985)) (node (lf 1549304248486395928) (lf 1153043559793541132) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2089087) (lf 8191201136722760400934) (lf 2089087) (lf 2089087))) (node (node (lf 14765490336) (lf 125354929586230) (lf 14765490336) (lf 14765490336)) (node (lf 4094107681) (lf 1022435872199081998) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280612) (lf 846764694902669332) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195163) (lf 8560172056890246201400) (lf 3195163) (lf 3195163))) (node (node (lf 1035923583015338118) (lf 102266258800686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893197963) (lf 1022421580024102948) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 1153009475603660822) (lf 1859787) (lf 1859787)) (lf 3178833))) (node (node (node (lf 1138699) (lf 10604290102) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 9372080998813587701818) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794259) (lf 1152999579327774732) (lf 1794259) (lf 1794259)) (node (lf 7986798679) (lf 7305793446681575456800) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 13825515598) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559987) (lf 9150621013826612281444) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126021967331868874) (lf 7674566188674247294990) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445881521099734106302) (lf 891813893100847160) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581619609750) (lf 17046945918) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11953832472922519257092) (lf 124808529051668) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 999890383049900052) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375405) (lf 1153035866433257532) (lf 3375405) (lf 3375405))) (node (node (lf 15637815465) (lf 126455514972206) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 1044959919260631078) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 882802294054748182) (lf 16980484325) (lf 16980484325)) (lf 3195229))))) (node (node (node (node (node (lf 90119) (lf 3277151) (lf 90119) (lf 90119)) (node (lf 3959791659) (lf 9298185929530488422446) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 138001327194172) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 6936804516513626652694) (lf 15906480301) (lf 15906480301))) (node (node (lf 2885902347) (lf 1294343) (lf 2885902347) (lf 2885902347)) (node (lf 7010555477762724118670) (lf 126457528238156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 882782497342128140) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 8560181050895361425440) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256632912558071889926) (lf 14362402902) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1126004373065261234) (lf 9298276031209849946212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853197) (lf 1153011674090078222) (lf 14832853197) (lf 14832853197)) (node (lf 141304291885304) (lf 1044936280431722552) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10805829785) (lf 6862972516317008347180) (lf 10805829785) (lf 10805829785)) (node (lf 13758931139) (lf 124804636295190) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 107763951239188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 7674737351848366751806) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1144027563506122806) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1044959920468590648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 96767760924698) (lf 17114718415) (lf 17114718415))) (node (node (lf 11611021453) (lf 918829990421299246) (lf 11611021453) (lf 11611021453)) (node (lf 483379) (lf 136353267253326) (lf 483379) (lf 483379)) (node (lf 48934106488855) (lf 8560009903114404757516) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315186392) (lf 140749300858916) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3825410071) (lf 16912449541) (lf 3825410071) (lf 3825410071)) (node (lf 139100906021037) (lf 124806382059532) (lf 139100906021037) (lf 139100906021037)) (node (lf 1576329145188270158) (lf 1153022669206519822) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3211529) (lf 140750240481342) (lf 3211529) (lf 3211529))) (node (node (lf 6778363941) (lf 8412643133699505373228) (lf 6778363941) (lf 6778363941)) (node (lf 963883583311200390) (lf 124807320944666) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835915945) (lf 936853181466918932) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244351) (lf 1153043563551637572) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 1035953265466703926) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781587041621250719886) (lf 1044938474623098940) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811059) (lf 6936714450018637217824) (lf 811059) (lf 811059))) (node (node (lf 7600770206283894702214) (lf 136348368306230) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307581975) (lf 9371972927815693402198) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1153022669072302092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675216444) (lf 1153035864822644772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 50031738707979) (lf 138547391594608) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911243935) (lf 124804099424270) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 882787994900283412) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 140752387965022) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120682653817520134) (lf 9298194935630231552044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 1022435873407041568) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 828744798566563862) (lf 614443) (lf 614443)) (lf 3211591))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328850567594852390) (lf 9298140900131284402234) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027440332) (lf 1022438075651555408) (lf 14027440332) (lf 14027440332)) (node (lf 8389566565) (lf 999895885037682720) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456909) (lf 13690830855) (lf 11879456909) (lf 11879456909)) (node (lf 16644513944) (lf 139653278580836) (lf 16644513944) (lf 16644513944)) (node (lf 1794139) (lf 140747017977870) (lf 1794139) (lf 1794139)) (node (lf 115457101795695841518534718) (lf 7674728331454972461094) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014166282391) (lf 13825720398) (lf 105014166282391) (lf 105014166282391)) (node (lf 1597507) (lf 140754333843470) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040516) (lf 990879885126008852) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244321) (lf 1153035866164822072) (lf 3244321) (lf 3244321))) (node (node (lf 3825541157) (lf 113261375242286) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921869) (lf 1044959919126413348) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 7674584207470803320854) (lf 1941613) (lf 1941613)) (lf 3490135)))) (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 3959775243) (lf 981886979388424246) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898132676) (lf 124808529838160) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 1153022669743390742) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 783720902088310828) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 139651667968076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352197) (lf 140746883760140) (lf 14564352197) (lf 14564352197)) (node (lf 2039929) (lf 1153043561135718432) (lf 2039929) (lf 2039929))) (node (node (lf 87421443301523) (lf 14630838362) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 9372063008604333998182) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 1153012773601722382) (lf 16980353243) (lf 16980353243)) (node (lf 17249059064) (lf 891816092124102716) (lf 17249059064) (lf 17249059064))) (node (node (lf 2886000675) (lf 918828887084285996) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 1022421579084578838) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 127555160834068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 8560226103384309628990) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 11068532865973856059428) (lf 1117010363385823286) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 122609573945543) (lf 140754334187576) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488510992464) (lf 104465416306714) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 11677319175) (lf 1171471) (lf 1171471)) (node (lf 102266595197074) (lf 1035941171509903438) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610110882003) (lf 7231862344203410636812) (lf 122610110882003) (lf 122610110882003)) (node (lf 1153058409375531192) (lf 8560118002699601379364) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5972893717) (lf 17046741118) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 1022421578413490188) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 7674728318260832927758) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326217) (lf 140750643134532) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565667) (lf 9298122878036193493036) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 124809468690458) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 936857579513495572) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440961) (lf 1153042464174211142) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 1135043453861691446) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 936853182742134846) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8560027928508030550048) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 918836587625283642) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 126458467762266) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 1153025967607234572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224653501) (lf 999895885440335910) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1270064576834265098) (lf 11678236718) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015844126878) (lf 124806382075918) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 11811373076) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 8560136028093227171896) (lf 3162391) (lf 3162391))) (node (node (lf 127004935774371) (lf 918829986595913774) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107553867) (lf 140752723378208) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 6125039690877872898070) (lf 2056429) (lf 2056429)) (lf 3440973))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 105015240155303) (lf 136351925076026) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027423888) (lf 140752723771472) (lf 14027423888) (lf 14027423888)) (node (lf 8523817079) (lf 7231952427191074488352) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 112159112429644) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 7305586271203111387150) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358887647) (lf 1153035864956862502) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365609119) (lf 14362591318) (lf 122608365609119) (lf 122608365609119)) (node (lf 13356277955) (lf 124805710135316) (lf 13356277955) (lf 13356277955)) (node (lf 1062975421309026468) (lf 96768029392916) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260709) (lf 1153025970828460092) (lf 3260709) (lf 3260709))) (node (node (lf 11879653543) (lf 8043744282121173909550) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 846767996055027750) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194605) (lf 6936723451720333836310) (lf 7584194605) (lf 7584194605)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 1135009369000722486) (lf 12550774955) (lf 12550774955)) (node (lf 8707854107422429315212) (lf 17181728944) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 7674701301061115166742) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 11543830572) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 797232803100295312) (lf 9150621000632472748108) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14497235140) (lf 6789077436038792790028) (lf 14497235140) (lf 14497235140)) (node (lf 13872496543863466033208) (lf 828759099465728036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 711652314142883974) (lf 15301927012) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094124077) (lf 138001326563388) (lf 4094124077) (lf 4094124077)) (node (lf 16980353229) (lf 936845489046421518) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 999902483181191228) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 9297996777246626889772) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1044959918186889238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 936849882931986452) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 7674737355146901635140) (lf 3424567) (lf 3424567)))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 1117012562409111606) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439695047) (lf 1022425979681292348) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657386792527921232) (lf 140749836845082) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 96217938927759) (lf 95666438012974) (lf 96217938927759) (lf 96217938927759)) (node (lf 4093943829) (lf 9372081009808703979598) (lf 4093943829) (lf 4093943829)) (node (lf 122610110881943) (lf 846773496364630028) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007675) (lf 1153024869706203172) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 125353251962980) (lf 10805780631) (lf 10805780631)) (node (lf 4228309039) (lf 1022435872064864268) (lf 4228309039) (lf 4228309039)) (node (lf 122609976598687) (lf 1153040261392826382) (lf 122609976598687) (lf 122609976598687)) (node (lf 3260685) (lf 972891880533196880) (lf 3260685) (lf 3260685))) (node (node (lf 1026913085091496068) (lf 125355869110316) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028807) (lf 1022408385615937568) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 999913472794427412) (lf 893027) (lf 893027)) (node (lf 3424579) (lf 1153043564356943952) (lf 3424579) (lf 3424579)))) (node (node (node (lf 598023) (lf 3473785) (lf 598023) (lf 598023)) (node (lf 6936768500368374268044) (lf 8043708259921224646714) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 1022431477776384068) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056403) (lf 8560036935707285307424) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 12483354682) (lf 2214731789) (lf 2214731789)) (node (lf 3825655849) (lf 139652607492186) (lf 3825655849) (lf 3825655849)) (node (lf 1549287205854838808) (lf 8191291194421656813580) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153060609606779068) (lf 7674674288259443916838) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14832607373) (lf 112160789856310) (lf 14832607373) (lf 14832607373)) (node (lf 4228358201) (lf 1022421578547707918) (lf 4228358201) (lf 4228358201)) (node (lf 1876069) (lf 747685501624123412) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 8191210153817619808312) (lf 3293463) (lf 3293463))) (node (node (lf 8486285992611741450374) (lf 1035923578652377134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 1022418281489170468) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 7305631311597431685142) (lf 2056431) (lf 2056431)) (lf 3440975))) (node (node (node (lf 1384593) (lf 3506559) (lf 1384593) (lf 1384593)) (node (lf 131404458762415) (lf 9371972912422530613306) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839151123) (lf 5903597691702104670220) (lf 5839151123) (lf 5839151123)) (node (lf 8523800679) (lf 1153022670414479392) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 1135019265344110668) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 138555109113976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967399051474) (lf 140747018027022) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204310257855) (lf 846777896827060280) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122608365592719) (lf 1294448) (lf 122608365592719) (lf 122608365592719)) (node (lf 8338874188302428700867) (lf 124807186710548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1044925280483049492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 8191246184813662093372) (lf 3309863) (lf 3309863))) (node (node (lf 12416524453) (lf 8486484154289517969454) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 1022425978204897318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 828759098526203926) (lf 8389501005) (lf 8389501005)) (lf 3440987)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 1144026463994478646) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 1022421581366280248) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 8560226081394077073430) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 1116987274514333740) (lf 9731940491) (lf 9731940491)) (node (lf 97318457376912) (lf 9298140911126400680014) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106587207) (lf 6051252709085342334988) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185305) (lf 936845490522816548) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 963857191810515078) (lf 1089648) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1024061) (lf 124803965206540) (lf 1024061) (lf 1024061)) (node (lf 69825364451407) (lf 7305739393590442262542) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 891817191635730494) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 8486421102795223040044) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 15235153946) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751456828358694338600) (lf 882808885621522452) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 8191291225207982391364) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 917558) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 990895278759051324) (lf 131405532684431) (lf 131405532684431)) (node (lf 958515) (lf 140752253059098) (lf 958515) (lf 958515))) (node (node (lf 113810124955787) (lf 112159112134710) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 14362214486) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1044931879969292300) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 8191246171619522560036) (lf 2056379) (lf 2056379))) (node (node (lf 14563942553) (lf 126452763590758) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 140752723214348) (lf 69823216705591) (lf 69823216705591)) (node (lf 1004422578034032798) (lf 720658405899026452) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244303) (lf 140751448440912) (lf 3244303) (lf 3244303))) (node (node (lf 30239724216359) (lf 138550008840236) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352521) (lf 1022420480244023328) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 140752387293204) (lf 909411) (lf 909411)) (node (lf 3260741) (lf 1153049062720471132) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 117660227125306) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 1022431477910601798) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1126035161941164210) (lf 882802294725836832) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805715087) (lf 1144016568389681159) (lf 10805715087) (lf 10805715087)) (node (lf 466969) (lf 126459138850916) (lf 466969) (lf 466969)) (node (lf 16711885015) (lf 1153049057351761932) (lf 16711885015) (lf 16711885015)) (node (lf 14093884496544902529118) (lf 1153024869840420902) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120958896832652) (lf 12483543098) (lf 120958896832652) (lf 120958896832652)) (node (lf 175926021685304) (lf 1022438071222370318) (lf 175926021685304) (lf 175926021685304)) (node (lf 107598678076771388835266596) (lf 855771894291628052) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244315) (lf 7674737348549831868472) (lf 3244315) (lf 3244315))) (node (node (lf 1384489) (lf 8412553062806469427246) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 1022424878559035428) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 792723704437309462) (lf 1859755) (lf 1859755)) (lf 3244369))) (node (node (node (lf 1006739467) (lf 102265185673274) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 113263388508236) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728707) (lf 675616911396077580) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 7674728328156437577760) (lf 7986798647) (lf 7986798647))) (node (node (lf 115460667523219) (lf 13825064967) (lf 115460667523219) (lf 115460667523219)) (node (lf 105016045559979) (lf 9298194966416557129828) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 1153009475066789902) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 936849889374634040) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581619609742) (lf 1035953269224816740) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 97926681079912863791333380) (lf 124809334456340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 140748628738068) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440941) (lf 1153040264479834172) (lf 3440941) (lf 3440941))) (node (node (lf 15637881001) (lf 11677859886) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 140752723427366) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 936845489583292438) (lf 15906676941) (lf 15906676941)) (lf 3244381))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 3020251147) (lf 9298194936729743179822) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 124807321878590) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 7231952421693516349462) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9597722763) (lf 1294471) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 13691125836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 891789696731086860) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 8560226086891635212320) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777027746147745798) (lf 14630469637) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126004373065261226) (lf 9372063007504822370404) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16980353243) (lf 7305658328797149446158) (lf 16980353243) (lf 16980353243)) (node (lf 141304291885304) (lf 140749837828152) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10805829777) (lf 95669054717996) (lf 10805829777) (lf 10805829777)) (node (lf 125907840311491) (lf 1022405086409916438) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 114361021104148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375413) (lf 8191246185913173721150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 981902372551442486) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644899552838074382) (lf 140749837197368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 999890383049900058) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 963865986829303854) (lf 13758505101) (lf 13758505101)) (node (lf 3959873587) (lf 138552290541646) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1153009474932572172) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315186360) (lf 6936804524210208047140) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5972893719) (lf 16912523388) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 1022418279878557708) (lf 16980091067) (lf 16980091067)) (node (lf 122610245099727) (lf 1153024868229808142) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 936856486444400708) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 8486430109994477797420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 124807723647002) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835899561) (lf 999903577189629972) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 1153049061109858372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 3473779) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 1135033558256894006) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297806) (lf 1044959920737026108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 679987) (lf 7231862355198526914592) (lf 679987) (lf 679987))) (node (node (lf 7600842263877932630150) (lf 136347495350279) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 9298194958719975735382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 7674692288364302270476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050138345532) (lf 828759099599945766) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1270046982567772170) (lf 1144052852273938439) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 140200551866543) (lf 1022405085873045518) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 936831191234035732) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 140753059053672) (lf 3227925) (lf 3227925))) (node (node (lf 88859811120685952419553286) (lf 1144008871808729132) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5167996995) (lf 1022438072430329888) (lf 5167996995) (lf 5167996995)) (node (lf 109412288176133264657432618) (lf 936831191234068502) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260743))) (node (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 11142328850567594852366) (lf 125356808634426) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912791199888) (lf 1022439175163199568) (lf 114912791199888) (lf 114912791199888)) (node (lf 1024117) (lf 1044931881311469600) (lf 1024117) (lf 1024117))) (node (node (lf 14026940557) (lf 13691314252) (lf 14026940557) (lf 14026940557)) (node (lf 136351858360472) (lf 15435956326) (lf 136351858360472) (lf 136351858360472)) (node (lf 52233044189211) (lf 5903633721598635327502) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304358953199) (lf 8191246172719034187814) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 122606352326807) (lf 1035941174596911182) (lf 122606352326807) (lf 122606352326807)) (node (lf 4765294659) (lf 15233925140) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 999887084514967572) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277089) (lf 1153043562746331192) (lf 3277089) (lf 3277089))) (node (node (lf 7046766629) (lf 8486430111093989425198) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688581) (lf 140752723410980) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194661) (lf 8560027923010472411158) (lf 7584194661) (lf 7584194661)) (lf 3178841)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 12482723894) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 114361021456464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 7010609507207108591638) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 94566925910060) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 8486529206778466173004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 5903633720499123699724) (lf 14832836805) (lf 14832836805)) (node (lf 66527500640313) (lf 1153049058693939232) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118207768879251) (lf 1117012563415990362) (lf 118207768879251) (lf 118207768879251)) (node (lf 499771) (lf 9372081023002843512934) (lf 499771) (lf 499771)) (node (lf 16980353229) (lf 828759097989333006) (lf 16980353229) (lf 16980353229)) (node (lf 17249042680) (lf 936852088397889596) (lf 17249042680) (lf 17249042680))) (node (node (lf 11208532131) (lf 11543167020) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1022424877619511318) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 17181310996) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 1153035866567475262) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 1135024762163740726) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912858267791) (lf 855787289937690684) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657386792662171752) (lf 114361021104154) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9961448974183116652550) (lf 11678048302) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4094107685) (lf 9298194954321929224270) (lf 4094107685) (lf 4094107685)) (node (lf 119311441748119) (lf 7674584201973245181964) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 1153022670682914852) (lf 1024123) (lf 1024123))) (node (node (lf 3825475609) (lf 17046757502) (lf 3825475609) (lf 3825475609)) (node (lf 4228341815) (lf 1022424876948422668) (lf 4228341815) (lf 4228341815)) (node (lf 122610245034143) (lf 8191237152325639897102) (lf 122610245034143) (lf 122610245034143)) (node (lf 3178765) (lf 936857585956028486) (lf 3178765) (lf 3178765))) (node (node (lf 125905692598437) (lf 9371909854331165917228) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 127558583386138) (lf 4899528773) (lf 4899528773)) (node (lf 136355080093864) (lf 999907975236206612) (lf 136355080093864) (lf 136355080093864)) (node (lf 3473729) (lf 1153043563685855302) (lf 3473729) (lf 3473729)))) (node (node (node (lf 139271) (lf 3408249) (lf 139271) (lf 139271)) (node (lf 130304812884133) (lf 1144052852273938486) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 1022431477373730878) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023635) (lf 792724804620042272) (lf 2023635) (lf 2023635))) (node (node (lf 1140973581) (lf 981886982408585274) (lf 1140973581) (lf 1140973581)) (node (lf 466999) (lf 14630649946) (lf 466999) (lf 466999)) (node (lf 9076798001593970114710) (lf 1153029266142167052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 1044931881714122790) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684894349) (lf 95668115734574) (lf 12684894349) (lf 12684894349)) (node (lf 139650796044462) (lf 1022418280012775438) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 114354578210836) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 1153024871048380472) (lf 3211543) (lf 3211543))) (node (node (lf 127005338443943) (lf 981880382318624814) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893214411) (lf 140754333990944) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 792721505414021142) (lf 1941707) (lf 1941707)) (lf 3457357))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 138550948364346) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 140754334384208) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7305739403486046912544) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252850316) (lf 1117004866700378188) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638710399019) (lf 16643981424) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610379350227) (lf 8191029986742780477454) (lf 122610379350227) (lf 122610379350227)) (node (lf 141304358887615) (lf 8191345251910836518950) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014031999119) (lf 14631026778) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624713411) (lf 15235153940) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 828752495148040212) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 7674728343549600366652) (lf 3309861) (lf 3309861))) (node (node (lf 12416524455) (lf 117659421818926) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1022420480646676518) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 7305658333195195957270) (lf 8389501029) (lf 8389501029)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 13690830902) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 17181925552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 7674728322658879438870) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797105876965343236) (lf 1026915281966759980) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318457409704) (lf 117661569302606) (lf 97318457409704) (lf 97318457409704)) (node (lf 14765670596) (lf 7674521151578461880332) (lf 14765670596) (lf 14765670596)) (node (lf 141303956299993) (lf 846773497975242788) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7895918115861830975622) (lf 15436128358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107771) (lf 1022395190134030348) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 990888684574965774) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 1044938479454978108) (lf 3260675) (lf 3260675))) (node (node (lf 12013854883) (lf 9371783753541599313964) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 124805307432986) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 1044936275599491092) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473719) (lf 8191246189211708604484) (lf 3473719) (lf 3473719)))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 1135026961187029046) (lf 103915728511147) (lf 103915728511147)) (node (lf 113813078204559) (lf 936852083230507068) (lf 113813078204559) (lf 113813078204559)) (node (lf 974965) (lf 140750105313306) (lf 974965) (lf 974965))) (node (node (lf 113810124972175) (lf 1135002772535476270) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852040213) (lf 119861129461846) (lf 7852040213) (lf 7852040213)) (node (lf 135804250415303) (lf 882802293383659532) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 8191210142822503530532) (lf 2072827) (lf 2072827))) (node (node (lf 12416393367) (lf 125353386180708) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 1022438071088152588) (lf 8523341879) (lf 8523341879)) (node (lf 140202699579551) (lf 1153042460416114702) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326221) (lf 990906279042711632) (lf 3326221) (lf 3326221))) (node (node (lf 1026915284114751620) (lf 126455380754476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 124806382223392) (lf 5436416069) (lf 5436416069)) (node (lf 1007725) (lf 1044949469739221012) (lf 1007725) (lf 1007725)) (node (lf 3178821) (lf 1153049061915164752) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204805) (lf 3539321) (lf 204805) (lf 204805)) (node (lf 8707709976289488486564) (lf 113262180548666) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 1022435875822960708) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859795) (lf 828759099197292576) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1026922978548154426) (lf 5435957261) (lf 5435957261)) (node (lf 8120639543) (lf 8486529214475047567450) (lf 8120639543) (lf 8120639543)) (node (lf 1549304248486510616) (lf 1153035863212032012) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 9445872513899808129212) (lf 8191183122324250886182) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12617777292) (lf 113260301500470) (lf 12617777292) (lf 12617777292)) (node (lf 4228358177) (lf 1022425976594284558) (lf 4228358177) (lf 4228358177)) (node (lf 57731139018789) (lf 96767760924692) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 1153025970560024632) (lf 3326231) (lf 3326231))) (node (node (lf 1035920284480454790) (lf 1116988373153005614) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893198019) (lf 846766896543399972) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 7674566193072293806102) (lf 1958091) (lf 1958091)) (lf 3457359))) (node (node (node (lf 1384601) (lf 3539327) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 1144016568390123578) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 792711609138135052) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 1153024869437767712) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 963883578881130574) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550600218) (lf 139654620758136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967399051466) (lf 6125039686479826386958) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140203773386943) (lf 855785096081817656) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 855771900802154638) (lf 16644292728) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1613893) (lf 124807723646996) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 828753594659684372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326247) (lf 1153030368875036732) (lf 3326247) (lf 3326247))) (node (node (lf 15637749925) (lf 9298140893534214635566) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 1022431475763118118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389500973) (lf 846773497035718678) (lf 8389500973) (lf 8389500973)) (lf 3473755)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 981897974504865846) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 1022424879901212728) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 1153035863883120662) (lf 17114718439) (lf 17114718439))) (node (node (lf 11610988683) (lf 1135001673023848492) (lf 11610988683) (lf 11610988683)) (node (lf 97318323159184) (lf 125358150811726) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106587159) (lf 792721504742932492) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956185273) (lf 990888686051360804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 917511) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 1022405085738827788) (lf 8389107757) (lf 8389107757)) (node (lf 69825364418639) (lf 7674674275065304383502) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 936853187909517374) (lf 3547567) (lf 3547567))) (node (node (lf 3020202019) (lf 918828889500385324) (lf 3020202019) (lf 3020202019)) (node (lf 118211393151171) (lf 124806918242330) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751488355205353373736) (lf 936852081955274772) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 8560226106682844512324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 122887) (lf 3539313) (lf 122887) (lf 122887)) (node (lf 103915460059277) (lf 16643981366) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606491791) (lf 1022438074309378108) (lf 131406606491791) (lf 131406606491791)) (node (lf 974947) (lf 140753058463770) (lf 974947) (lf 974947))) (node (node (lf 113811198697611) (lf 1089590) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638441930791) (lf 136353804124246) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 140749300662284) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 1153030367264423972) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 126452897808486) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 140754333827084) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144036915530088606) (lf 96767089754132) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260687) (lf 140751985311832) (lf 3260687) (lf 3260687))) (node (node (lf 56628540203047) (lf 139649520484396) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 1022424878290599968) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 140753058463764) (lf 909387) (lf 909387)) (node (lf 3293509) (lf 1153049062854688862) (lf 3293509) (lf 3293509)))) (node (node (node (lf 335897) (lf 3391869) (lf 335897) (lf 335897)) (node (lf 8707709976289488437388) (lf 9298122885732774887482) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 1022439174492110918) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 891809493980594208) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456911) (lf 981896878013235276) (lf 11879456911) (lf 11879456911)) (node (lf 991289) (lf 15301738596) (lf 991289) (lf 991289)) (node (lf 14564384921) (lf 720654007852498958) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 7305766428382346068006) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14765490316) (lf 102265185501242) (lf 14765490316) (lf 14765490316)) (node (lf 1441185969646010400) (lf 1022439170734014478) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 130307766132933) (lf 882793492458504212) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277083) (lf 8191246182614638837816) (lf 3277083) (lf 3277083))) (node (node (lf 2751782949) (lf 837765195719196718) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 1022425978070679588) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 6789140491931134230550) (lf 2056395) (lf 2056395)) (lf 3260753))) (node (node (node (lf 1812045835) (lf 102265185058823) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 117661435084876) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 720652908340871180) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 8560172043696106668064) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243006692703223812) (lf 13825531982) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916399648939) (lf 9371981942711529554020) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 792723703900438542) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099197104318) (lf 972878686393663544) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999903581552427150) (lf 1117018062517633124) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11953940559313576148996) (lf 124809468690452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 101166881374228) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 1153042463503122492) (lf 3457325) (lf 3457325))) (node (node (lf 8560118009301034123428) (lf 136351119769646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301381) (lf 124806919225400) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 999895884366594070) (lf 15906676909) (lf 15906676909)) (lf 3342685))))) (node (node (node (node (node (lf 548871) (lf 3342687) (lf 548871) (lf 548871)) (node (lf 3959808043) (lf 9372080992216517935150) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 124807724531780) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 7674674279463350894614) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 126454441500774) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 136353133035596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 936825693675880460) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 1153035864554209312) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517546404981246148614) (lf 14630821978) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126003273486450858) (lf 1135033558256975974) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1810651) (lf 7674593210272011567118) (lf 1810651) (lf 1810651)) (node (lf 141304291885304) (lf 855787295105073212) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88521290481808) (lf 783720900679024684) (lf 88521290481808) (lf 88521290481808)) (node (lf 15369543875) (lf 124806382141462) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 120958090969108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391797) (lf 8560181067388035842110) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 14362001462) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300615) (lf 140752723574840) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 101166881374234) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758734477) (lf 11677319173) (lf 13758734477) (lf 13758734477)) (node (lf 12550824099) (lf 139651802185806) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 792723703766220812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315055288) (lf 7305739405685070168100) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214797333) (lf 16912449543) (lf 2214797333) (lf 2214797333)) (node (lf 16980091053) (lf 846753702403866636) (lf 16980091053) (lf 16980091053)) (node (lf 140202699612375) (lf 1153025967741452302) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 990899681972944964) (lf 3260681) (lf 3260681))) (node (node (lf 95119098552483) (lf 9298086849239174463532) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035945575395639430) (lf 124807857881114) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093924) (lf 140750239547412) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375425) (lf 8560226107782356140102) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 130304812916909) (lf 1144040757645852726) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125265038) (lf 140750105632828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111830139851395718072385586) (lf 7305649331493499338784) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842271574581174406) (lf 138547391594550) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93696104730989123407855638) (lf 9372081014206750490710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1153024868095590412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852565098911132447113276) (lf 846773498109460518) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1270064574753816586) (lf 11544018988) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200551866527) (lf 1022407284896333838) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 140747554865172) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 7010609525898806263864) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120685952352403462) (lf 9372080991117006307372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107537483) (lf 1022439171941974048) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 972859988789903382) (lf 1958125) (lf 1958125)) (lf 3293511))) (node (node (node (lf 1253511) (lf 3539325) (lf 1253511) (lf 1253511)) (node (lf 105015240155307) (lf 126456320278586) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912791199888) (lf 1044959922079203408) (lf 114912791199888) (lf 114912791199888)) (node (lf 958565) (lf 140749300826144) (lf 958565) (lf 958565))) (node (node (lf 11879587985) (lf 1026932874152804428) (lf 11879587985) (lf 11879587985)) (node (lf 136351858360472) (lf 136354877866086) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232909905947) (lf 6124994650483552600078) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358953183) (lf 1153030367398641702) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 105014166282383) (lf 1117005967889727566) (lf 105014166282383) (lf 105014166282383)) (node (lf 5570601027) (lf 124805307432980) (lf 5570601027) (lf 5570601027)) (node (lf 8707908163813707907236) (lf 1044923081459761172) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326241) (lf 1153049060304551992) (lf 3326241) (lf 3326241))) (node (node (lf 7046897705) (lf 9298086850338686091310) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 124806382272550) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 792724803948953622) (lf 8389533805) (lf 8389533805)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1026922976333217846) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 127558583976040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 7674692293861860409366) (lf 7584210991) (lf 7584210991))) (node (node (lf 909820592747806859) (lf 918828891043889196) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318524526761) (lf 9150611993433217990732) (lf 97318524526761) (lf 97318524526761)) (node (lf 120960776290500) (lf 6051207673089068548108) (lf 120960776290500) (lf 120960776290500)) (node (lf 13872496543863466164312) (lf 6789149506826970382372) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118208171548823) (lf 15301910628) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 1135043453861691504) (lf 4094124077) (lf 4094124077)) (node (lf 1810637) (lf 846773496498847758) (lf 1810637) (lf 1810637)) (node (lf 3162371) (lf 972880885416919100) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 102266124582956) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 1022425977131155478) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 846777889042399252) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359031) (lf 1153042463637340222) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106501) (lf 3539307) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 14630469686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609573945487) (lf 882808887701962812) (lf 122609573945487) (lf 122609573945487)) (node (lf 1657386792662171728) (lf 127555160834074) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9961593089371192508422) (lf 1026916381478387758) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4094107669) (lf 9371981930616901648462) (lf 4094107669) (lf 4094107669)) (node (lf 122610110881991) (lf 8191102043237306908684) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040507) (lf 7010609514903689986084) (lf 1040507) (lf 1040507))) (node (node (lf 5972959257) (lf 1035953267547095140) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 1022425976460066828) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612319) (lf 1153030365788028942) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195149) (lf 1044943977013116998) (lf 3195149) (lf 3195149))) (node (node (lf 774711505958748292) (lf 119858310889516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416071) (lf 17181728794) (lf 5436416071) (lf 5436416071)) (node (lf 136355080077480) (lf 140750776483860) (lf 136355080077480) (lf 136355080077480)) (node (lf 3522881) (lf 1153049061244076102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 204807) (lf 3424633) (lf 204807) (lf 204807)) (node (lf 130303739076749) (lf 112162668904506) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 140754334236734) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 6789149504627947126816) (lf 2023603) (lf 2023603))) (node (node (lf 2214731791) (lf 12483338298) (lf 2214731791) (lf 2214731791)) (node (lf 3825655849) (lf 136354072559706) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 7674737324360576057356) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910172) (lf 140749300875302) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14832377997) (lf 1135002774213197870) (lf 14832377997) (lf 14832377997)) (node (lf 139650796044446) (lf 846754801915494414) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859779) (lf 17180082196) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 7305766438277950718008) (lf 3227927) (lf 3227927))) (node (node (lf 127005338427555) (lf 11677384750) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 1022408385884373028) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 6789122477532624715798) (lf 1941675) (lf 1941675)) (lf 3359055))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 131403519221927) (lf 139650460008506) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 140754334498910) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 7674674284960909033504) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1117004866834595916) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 16912449648) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350219) (lf 1153003977508569102) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304358756543) (lf 1153042462026727462) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606218043535) (lf 15302115428) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624729795) (lf 124806918242324) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 882795691481792532) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 8560172059089269456956) (lf 3162407) (lf 3162407))) (node (node (lf 15637749927) (lf 9298122879135705120814) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 1022421580158320678) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 7674593214670058078230) (lf 7315693645) (lf 7315693645)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 11745452195) (lf 1117004865827602486) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 846777891659677752) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 7674737329858134196246) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017446539126980612) (lf 94566926385196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 797232803100295312) (lf 8412679181188222074958) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14765719748) (lf 96766418698252) (lf 14765719748) (lf 14765719748)) (node (lf 136905775456473) (lf 855780697230000164) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963853893275631750) (lf 15435874311) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860077) (lf 124803965157388) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938767) (lf 1044931880103510030) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326211) (lf 140750106263612) (lf 3326211) (lf 3326211))) (node (node (lf 12013887651) (lf 8043699245025388494892) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 124805575901210) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 140749836845076) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3441009) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 15301640246) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439694991) (lf 1022431477239513148) (lf 122609439694991) (lf 122609439694991)) (node (lf 958563) (lf 140750239547418) (lf 958563) (lf 958563))) (node (node (lf 113811198713999) (lf 1144009971319816199) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950966112292) (lf 125358687682646) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 119311441649815) (lf 936845488912203788) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 7674728330355460833316) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 1117018060839911524) (lf 14563877015) (lf 14563877015)) (node (lf 8523341871) (lf 1022439170599796748) (lf 8523341871) (lf 8523341871)) (node (lf 140202699514015) (lf 1153043559927758862) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162383) (lf 999913478297469008) (lf 3162383) (lf 3162383))) (node (node (lf 1026915284316102788) (lf 11543642156) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5973286981) (lf 1022418281220735008) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 140751447654420) (lf 893003) (lf 893003)) (node (lf 3195205) (lf 1153043564893814872) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204817) (lf 3187075) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 8412643141396086767674) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 1044959921273897028) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 846773497706807328) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 102263507779642) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136297) (lf 9298194960918998990938) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900403601495359512) (lf 1153042460281896972) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548160517701820) (lf 7010609516003201613862) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14765260940) (lf 1294390) (lf 14765260940) (lf 14765260940)) (node (lf 4228325409) (lf 1022431474152505358) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280644) (lf 828750296124751892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162395) (lf 7674728341350577111096) (lf 3162395) (lf 3162395))) (node (node (lf 1035923583082487942) (lf 1135002771930923054) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698537163) (lf 1022420480512458788) (lf 14698537163) (lf 14698537163)) (node (lf 1958059) (lf 8560009908611962896406) (lf 1958059) (lf 1958059)) (lf 3490127))) (node (node (node (lf 756688309946728580) (lf 95668115193863) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 105015105904807) (lf 9372062984415078187066) (lf 105015105904807) (lf 105015105904807)) (node (lf 1761491) (lf 7674485122781442850828) (lf 1761491) (lf 1761491)) (node (lf 8523800631) (lf 1153025968949411872) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 13825064965) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 139654889193596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867820241098) (lf 792721504877150222) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445881521099734106334) (lf 882806693846089784) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999887088878010510) (lf 16912728188) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 55530505150531) (lf 124807857881108) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 936839987327189012) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244331) (lf 8560226102284798001212) (lf 3244331) (lf 3244331))) (node (node (lf 12416589993) (lf 125356003328046) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939107644646129676) (lf 1130525563401519142) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 855780696290476054) (lf 7315497005) (lf 7315497005)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 12550758539) (lf 13825065014) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1022425979412856888) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 1153043560464629782) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758472331) (lf 95661135872007) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 126457662455886) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 7231844329804901122060) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956054201) (lf 999895885306118180) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1677910037) (lf 1106032) (lf 1677910037) (lf 1677910037)) (node (lf 8389107757) (lf 1022407284762116108) (lf 8389107757) (lf 8389107757)) (node (lf 1576312102422495310) (lf 8191183109130111352846) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3383707) (lf 999903582692819006) (lf 3383707) (lf 3383707))) (node (node (lf 6778298403) (lf 9298077842039919706156) (lf 6778298403) (lf 6778298403)) (node (lf 127007486173379) (lf 103360737280026) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835916005) (lf 1044938474622779412) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522875) (lf 1153035866970128452) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 16912449590) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 999902478013808700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 792723705108398112) (lf 974931) (lf 974931))) (node (node (lf 113811198828687) (lf 1105974) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638441930775) (lf 138552827412566) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 7674674273965792755724) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347548) (lf 8191291207615796346916) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 972878685320454294) (lf 1117019160485757030) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 69823216672815) (lf 124804099375118) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144036915530023070) (lf 828744798566531092) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326223) (lf 1044956071641022556) (lf 3326223) (lf 3326223))) (node (node (lf 88858040197222780681601030) (lf 9371972904725949218860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 1022425977802244128) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 720658405899059222) (lf 909355) (lf 909355)) (lf 3342661))) (node (node (node (lf 598041) (lf 3416479) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 1044959921408114758) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121131109) (lf 936845490254381088) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940559) (lf 13690830853) (lf 14026940559) (lf 14026940559)) (node (lf 12416516248) (lf 136354743648356) (lf 12416516248) (lf 12416516248)) (node (lf 16711884953) (lf 96766552866830) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902398014) (lf 7674701309857208188966) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120958896832652) (lf 1135009371282964538) (lf 120958896832652) (lf 120958896832652)) (node (lf 175926021685280) (lf 1044959917650018318) (lf 175926021685280) (lf 175926021685280)) (node (lf 130307766132901) (lf 891800691847462932) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178785) (lf 8191291218610912624696) (lf 3178785) (lf 3178785))) (node (node (lf 3825541159) (lf 9297996778346138517550) (lf 3825541159) (lf 3825541159)) (node (lf 8043708269824413548682) (lf 1022431475628900388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1663147) (lf 6936714444521079078934) (lf 1663147) (lf 1663147)) (lf 3342673))) (node (node (node (lf 1812062219) (lf 1294341) (lf 1812062219) (lf 1812062219)) (node (lf 131403384938639) (lf 119860458373196) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 738667307118788620) (lf 14698602707) (lf 14698602707)) (node (lf 17114800375) (lf 7674737335355692335136) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 1035941173053407310) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1135032458745348196) (lf 105015911276715) (lf 105015911276715)) (node (lf 191321265094732) (lf 6789140487533087719438) (lf 191321265094732) (lf 191321265094732)) (node (lf 9408965512754617893054) (lf 990893084903178296) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1318945) (lf 1117019162029260902) (lf 1318945) (lf 1318945)) (node (lf 11953940561512599404548) (lf 127558583386132) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143297191) (lf 103365904662548) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522861) (lf 1153043563014766652) (lf 3522861) (lf 3522861))) (node (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 103365904982076) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 1044931880640380950) (lf 16980484301) (lf 16980484301)) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p32514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136c26151099076204239bc03d10ae1cdc05751078c2215c2392c8490e4a018a3b3c7df03021e943b35105901e21444304c4f86ae313a881c73710ae44063af8180a1ff04d403b50fd84d6074a87dc7e50e97215c3a550d38272434a420c85f1082191a393c72700c5437e0c090df0e9d43e63f3874390b21d0a87bc3b709b143d686b8722a1e703c408250f1a1e22a9c28b8ac0a1e3146428d8a94a1df2b4c55aca990a3a2ad2397c1370225052e0a5872ea1b3436453c833713bd436619890d8a1db19cc33d8a4ca1d70b1c874c86f0f2721443c950e78cce210e42888430c8d1e1e42f87868fd321243f450e58ebe438e42b8736a1c31fa486fc8490ec5437619883351425436e40d879ca1b30cbc50350d790b21cba86ac13b21a7039c03b50d181d201da867c03f0e9a0412866c4df0d4d2a5e28c851b152d1c9e39380fd10621d1a865c7e910921f6a864c0df00ed431e7e3835aa18b04f403b4fcf8d6a3f3a861c47f06e20e8a860c0e908d13f361908fcca17f0aa415383cea0d71adc312906aa17b1adc342861d0df142ee35c85050d9d3f4635a8fd0a173039c0c347e190a21f827e0c4791f811f46306844f0b8a1f4421047d790121f5a85bc0eb00ed1e7e3d8879ea16b1e5440dc83b103540be2e2902f0f3940b6359833b205921a643487970dbb1abc36e864105e142ce7f4885aa1631acc196902ca15f03ac23550ad86663c8a830c6bb068a18942f083dd07b6418418447cf90d61f3a2bac5450ae942ae33986110db542a606e80c2a0c30a9c83050a78bb2195427b50a5872215c2851c58f0c5942860fb82e8a13f0c741af509d879a102a84dc3d108f2140c27b50658d7612141838487054e0aa48325099864a1aec288870b0da51d5e42b8756a047408c03144858d76177c10e821f090920ae0fa85ac8fa320ac42f87d0a12f15f42d5471f8e3e1de284ac60b0db520b641685c4a1271a1c37b50638d76196415382a920c613e242ec6bb09e6196418447198e322172848c44f0c5d413635883c70be64132847c2190bc1423635d8219068a189437f864f0611422e05f8444a1130e242055087899e12423f7c86b0fdd1b8635786e0a10b144436950838c2e1b827f0c6bb1fc142061af907f90ba217c3d4507d8cee1b7a83dc321052941e623d847d00590a6635d83470dfd0a5614c8073052941de0558444899720cc31741c983920a32262c4cb0c9a131283ac6190d5e19dc19f86dca0e70f641ea802ca0e340ec837c6af0ce6184436e506d8a9a187c1d086890b1541ae1a286f8a0d307bc0f48564a0cf15342a881d290531c7c41485c4a09f1714131882b10be1e023fbc5c510b621ac414471b8e361fda7f3c6bb209d1ebe2f984fd0c73146c35786390d7e216c38f87ef10d21eba31cc51b0796185c35786350c721b6c7f384e88fe3217c3f8506587ba418e1ed802c879f0f4c1e7802c9fcf3f9c3f843238646180412a5061855200b282fd03910dd41762a785510059416e33a851d0db51f3641d87cca0b3112c22250578c5a415642e885f1069414e7e28832a0a311dc264500d8c064032827c3250dad413643687190fe221a438f885b09fa1afc31c84e8a097182c824c6af0db9411e2a585f90ac9411635d8308a08706540ec5041817e08641a18288a07f0864144503d8a9617f4806503ba04a21a281cc851103140de100826285c70b8c2e24575872215d281ac44b0c5d40ce071829aa06317143fa902f907620b2816c2a505e10bde10382a505ed1b6e35786daa05704f41745029840e098a813c7ef204b21ac42d478390761e0a811c8310e4d15e61b583a484df01242bc826f03a5408601d808907f602a280fc03903d206340d9501d8e86052e42c8760829311fc2794009829600240a4501b8c9e196426144ab895612c432d50199caa079c73250178afa400a2bfc54d0afe178280ac18d0361403e025836f079a0e8a742c54b0a9e0e2a73ed00f1cfa0ed47424e799cf20ebc1d68e7a9cf339fc1da8e78a027404c74183ad1cf9404e1d983b91cf14046219836f0745403e1de83b91cf50eae1d583a9074e10ac1b5840a875710cc1d5500d8d76084c2f0500b827a4012804c037049e101405450038092400a803c1e51c7d401602481ed00ed0d3e1a58625069d400e0ea802b074d400621584689fff012c03b4ffd848a0a727fdc54d0d6e1a1432d476990b21da27f8c0491fe13fde0f48ff69ff304e40c34ff7809206340ea4ff581c6039472f4ff381c2039c6584ff183aa005403b47c190ae1f027f7c5b30d8e3fb642d871f0f2e20fc17885c10c8d16ce2d985b90c8e0bc442188510f353fae31384489fd321ac3cb4fe78e3221b22adc5430cce17c42ad4fe58d6a0c9c7e74fe382f209c40bb45638a96158a7f0c3050b9e1b5a7efc74f10921cea3d7c6af0c2e0f2c36d863f09d11c7638e87ae9fbb1b142dc82f08a4b1ae423f852507ae13c27edc6b908fe14941eb84f89fb3152c1c4856a9faf19942fa831f0d813f56436879990be1e627e9c2a305e13f4628886ce9f9f144436b455b8346156a7e6c21306090b8e42f882a85c30b8c03a82e09f97198416e86929f93186419b835b0dba3f1e3d38fc590d621a27e1c5f5063a1b12243c4f70cb20c1a242c4f7090a121c01643ab86de0eaa7e0c50509e13efe03880750539) (ReplayFast.packedGroup 6 0x1c4439c50898bf642228bbc62522eb19fc37b51738a0613d28b8c625212545be31286fca2db17cc35f44c58bf613128b0c65d227717cc27e90a5204e1afa89ac0df018d441e3ea87f4a1fb188c84950f3895e1382869c5ff0a261b3a852c46f09fa41f61e384e8a0c307e42d45037879613a2262c3890ac5120e26284c30906044a7fec1f90b593fbe33f8fdd8c461bda3e9c7d30fc2129a7e9c0dd018d3f261008824888317542204fc386d60e9a435c6672269217e10c90608fa30f0c3e848598d5a3fba42bc6ad1fb916d6022916c8b6716d42d948518d5e3f22427c67921490eae02583aa890f1aec24348498a8a4582423c6b922750c2635d8308908b1acc7e9483f807e43ca41dc545220d20e602490fc906307dc869482f8d5a3f0a416c13505bd209e30790368393085c0e442f786720bda411c6af20f920560718ffc85eb1acc17a45578a86155a2b8c5450ae1069601981a486ff00d41bf437b806a0dea1bcc03506f10df601a837c812f00bc04b4093805e024a04ac02f012902660178098820f00fc0834105807e0412084c03f0211040e01f8102815b00f405640af807a02ba058c03d0161070602081c0838701040e141bf808206fa0e3c041038d0e0601a8380838b01040e240fd806203f21cac04307290e5e02183968727010c1c9439b80860e6a1ccc04307311b7e35786de8ae715142b9480d90be2032394c86b0e51202643588148f1f21ac3c7471590621c523ddc8310f751dae418876a8e6720c439947dd9062208a39ec8310e791f1641887dc8f7320c43e2471390921c4a3d8c8490f711dc642487708e9f21243a7474590921d123c6c7b10f191dfe3d8877e8fc720243f14825907620b2407c83b10710da64288368900f2144427478990a21e22402c851101d1e963d288068ffb1e943fe47bf8f4a1efa3ffc7a5104d1fb63d287ec8fbf1e943ef47c98f4a1f223fcc80510491dce40287728edb20143b6471190b21c423dbc8590ff11ece42c87b68eb321643ac470f90ae1c3a3bbc8570ffd1dbe42b876e8c8f211c323472b908a191a394c83f0c8d171641785c486d31ecc1b4420d8eee0832031c72b00c51c8e39480628e431c8c03147178e42018a007c717001d1c5638a800e8e271c4c00747118e22003a841c6af21050bc635982f085e71acc17946bf8d5a1afa363c6ad0d8d1b1635686c48dc71abc37144e98d6213a2275c6b109d515662a18558a2bb012c8ae5159808a4562397c0470e5d42a602290a8a187012c8614fcd8d763f32849c6b72125410e024904284df07ac13750858d6a4212834c54b20d115e602585788647084c19150418c4e410282dc61720b5052635c8148a023012c808501583d2405280bc1ef202d402607290089feb03847fa41d1809207420e9c04903a5075602481d483b301240ec43a780960e9a1d2c04b07490e8e02583a28753012c1d446fb8d6e1bea37cc6b70df11bf635b86fc8def1adc37b46ff8d6e1bfa0ebc04903ad06c601c81b089eb1ae427a44f38d7213ca27cc6b909f113c635c84f089ef1ae427b4fc18d723f02369c6b50da506662a8819886e7153c1b940c5808a0312064c0450191162e2a6858a822b011c08a4117808e045a08dc047023504660238118818f011406340c1808a0302061c045018502a601b80a88227011c08945658a9615922b4c54b0ad116262a685888b0f15342c345858a9a16122c1c54d0b0506be01c81ae836f00e40db41b3807206ca0dac03903690e2e01d838a86031aec18043038d760c0a182c6bb06090c1e35d83069faf1ab47eb45678a96159a2b5c54b0ad51b5e35a86d68dab1ad436a46d18d6a1b42367c6b50d9d457e022915ea2ab1ab48aa4ad98d5a2b6284dc6b9213544de01c9136a14f1ae485350678092419a742c03b1d091c3e387800ea2db0304045808d0bc145ae7a28f3d0d1a3c128b4c3a70a9e0dc432d51678cb603ec8b151658902120c01651638bb61764047905ca23f3b1c77982c11be93a9e014802107bd3a3e166911f03463a9c2b78e8ea2c318442b9515f81be10a48ac515d884e0dbc1d2515b8c961a8a8acc08d0185455e0228049050d455635886b314c5454e2a585650d4a07cc8a051518be2068c1154ad98d621abc56c514f8a86151457d4ac58ce619d4562514d954a147455f514b8d06136c353514988ee124a8a3caa50a362b428a2c3d90176023a8a1c64f22831a8c352913f827a0b7a89ec3cd088944ee23c865aa273358466e841b1abd44de034801d036521a62a286150cf606f42b947978d5a21a238fc71f0f2d44d62a1880b0f0a156415b858d05961a92899c6630bda1b0635686c0a26319fc835478b8f161df641d877ca25f3acc6d082b11e993f1e7e3835ca25b1d5c0a2512b840e42c2361c6ad0d853f4e1038fd2a04b08d42f048698d82409443447d590761f52894c5190db5449e433871d06b541c635690710d81447e0d1911ea233068c88c512585460ada891c2ab0cb5448685a9116a23f17c42a1866706320a841668559223b0adc408c81110761e2a88dc203061e42c288cc6670a8617c410083190ab208ac3bdc80f10a21dea88bc2a1059a0b1288ac6590925444e3c1879c97f307745fc50f5a1ea018a184c26904e20c22888cfe90f4d443e23c85070929206640c88510fa544362878412a217)) (q (ReplayFast.packedGroup 6 0x4d5e39e875ca2f7429427e917aa6ab46bc36d478d83461e32427c545109d13b632c84ed090a41129a9c6bf204e40da9a8c6230a6e0a629a7d1b720aa4caa9a6c6bf23121a3a394c2a10cfa1ca29a5c3a124224d04266858b0e5e07bc9a4c02703a1149e29386fea68f04d408c53459012216a9a1c863101e18aa831c4f907ba418a9a0c3a10d12130a894c67522514cfe2cb868ea67b1e7c43a9048a6770cd482453398b1e18249955337a60a1a3a99ac68f231e15c2999d0490b7e0bc2998c691265f201c41b512585ba4492996c6890b054cae2f5862c8f1b495c150878ca65307d40db532785421ca2992c47b07154c8e305833124c94c861c8905b0a3a21c43ea8420a63f0b54196911b263b44441ad531b84060bc298cc58d0c594c5e0c681d0a383196497491c1060d4c564068834a627165c2ac9311a60a1a42987c50f07124c3624b930b892a4c2623b84e0a60f165c2ab5305901a2132981c13b260303a40c352ff8b1e155a97ec665062a1b0297dd0530db54be62b78fbaa5ef058c39752f588c611ac06f8448a48303dc07c86978d2e196a086c02700420434920522f874e0e8c807922ea5e704d434c92f1822e4bbe07c80f70cb54bb61e68627240d4bae3e4873ea3f3171c2ea840e882b16a48fc85ae881b10542e6840c8ecf035c3b3845aa5d30a9c10e8306a5cf0eb41b280fd256e0de2972c56f03814b8e0d592e18bfa159296fc0d725bb1d8c0c052db8006025296cc13503da0b923bac56f03820e643e48774a5af00bc06a87168aef15dc21d83a4a5ab15ec25a83a6a5a7034c017803f01e21c9a968c5cf0bbe1042967c69d05d122de3e48754888f0d941bc44418882111a450c61d0dfd227e45b88a10676227a39ac3790f7e1cd2966c5ad259701d427052c980e21382963c40308d54b16952846aa44301d491052c3a56e03f2960c29b03ee07e435552bf88f2141c279513d8c4644f295ec64d09214aee31283490df94ae62e385d50821481e3019206a56f1efc3a452b5825649e21aec7a706b94ace03984688e6f01fc39b525b8bce496a958c3b30e494abe0758468a55b179c332831b0d814aae40787aca55317342ef8254a54f180436b52a587f210142f052a383c600cc01f812320454a860fd86a10b5d4a7e09580f10946041a94ec4e10d02196a94dc48b0cb54a6608f80f101fa4a3c0575297885a031294ac3ff25270394235524f81b2493a948c0e508d14a3e3a2873aa51b10b4234528b81e203f2944c19103654a1e2b085aea50b12dc08b528380e616a2940c6a105c949fe91180fca4fb10b493dc0df08cd49e607980fca4ef1cf44015275885612f41d15273907e49c63a6926f8e8603f2934c07b24d149b686b8738a4d302bc9348738a4d703d40a381050e9e1d6a934d0d70129499e04280d901851b767e28fe90db94996359863d104a1e7443886dc8c7b18f43219263a09249867ea82f0a4bf0f5c29684f8a4bb07c40d9525ba0ae1afa92cd073245d495e15082cd056d4956090924701ea1cec3a78104a4a700ec03b525186320c344c9524f810a02a242cc67d054a2162926c64105e1492e07a8102a493033c72f524780fe02ba67bc0d701a233da6b7c031006a00cc6b752458eda1c8a2cec7230ff21672921caf50b222b8a173c13505cd49068b284c6a47f081c132523d900e21ba91dc241036148e62878490a46f17d4362523584260c12919c133023148c606d80c6a45f187c2f0522d8f120ae2915c1e5204548a61a2821920d6193c822522786060c1432785d70df1489604992238e661d1a910c0710535487e56e81a3136d487614f8306a43717cc3625219859a0a8416352178432411290ac5d72089484e1a586f8a3ff19ac8ff52118c3e1a241d08582a41f068c3338558a41b0c54422520b8cda210a904c20f0511481e10785e0a40b068c15b499d8be626721bdc55306f5480e16a8692a403152c8c251ff8d7e40ec36f51bf8c3e46fa8fec5f3150947ee33f86faa3f31a042c54b118cee19c458851f5854219948fa517b8be645ea4cec5f5133947de33d81bd10d242d685a82c4a3eb151433d88429f93186c7e451f3843e0c128f8c58d0b0947be392873aa3db177c12c51eb854a0bca8f4c1370231479e15b878d8f1a191a8f2c1ed03ad478e09c82e6a3c30e0c24751df80e211aa8c0c3212301477612685e0a3b704cc08951d98bfa15aa8ebc60123ab0c9c36b51d3861e080c17a51d18c4e17828e7c8070f35473609d84e0a3970f4428484f6a3930b7415c51c78bda198c35f51c58a261b5a8e1c21d2383087c83c51a98d0246a28dfc3a1087d45ce1e89172a37b167c26251bb8d0a187437b51b98c06029c20851b78bea0c7436051b59faa1b7a8d9c58d0d4546c62c6838d0b0546a62cf85830b12171c3109069235207428d7d03b0d8146b60c881aea35718142f051a9831a15928d3c36b074546961c48494a3471b048d0d0b305e5467e30e86850b16160c0f785aea33b11dc247519b8f861ecc1bd519988ee196a8cbc1ef03a146563f884e8a3270de43df8062a32317e4367518f9012212a8c6c2190519462e2fc8562a3131c644265187826a044a8c2c1fb0b51460e32f85910d2146061098306a2ff3efc3f9c1f705bd1f86144828b042e0752253c4a70fc21fca8bec7b306f145ee81386c6a2f3) (ReplayFast.packedGroup 6 0x437c08254398a0e50be23c84f6a83f04ec06d818685a7507c714942f1bea03d41699439019603a406d80e11e1a343c659807f28760254934872d082e10743ab8f13028e138c29d543b87de0fb4788848d1e1150e6a0f82d3286f04ec0c3541fa85e37d4169941f1e2605aca1b8f07057e3bcc1618ec703da473435086990d3e4502a1bce29285e37d407a8d7f2733047c9389398a83f0b4c714942f1bea03d4a1b814f1afe32cc08f807d01fa1d043a58757273220fc0a381450a2e0cb47838167283e343aa1bc2d3030a38a4a178df501ea04ec78884e502ba00dc6bf811f01fa1d043a587572732051c03f8d0f02ce3c1c15f82c31de6401476354359e1a10b4687542f9c520b4c09d8d7f285e32cc070814f1e22061c079816502c2058c7898d0f1e0e139403f81470eb61d743a2873d01fa015c09493f11de63b1ca19c1ed05bd50be169809102ba12342878f09285e06140b281611e26343ca19846b1e1950ce06683ed083a49a2a17c13b023150ae03d80cd015d507e0669298a58f09f47835143a5de0452169ce57283e05642468d7f1e124b1c8a18f0d076a395c16993bb01de03c408b8df485a704dc09e8df51de600fc078872701fa1d043a582d32731450e72b8159258e35fc2468f090912143ca0f942f285637d401f80f101fa1d043a59399228650c68ef84e0a28703f43a180311802300ca1886a10d3e3c541dc872703b61a648a1865aa8633bcc78b82d30d361c841dc8f14a85f395c0ac92c71afe507ca16c0ef27754b1e06580d301ae32cc9638f0ca85704dc08b54298d363c5aa13c0f12775507686b87b32839509623c84f2a847188c37e5421894a4f02a0fc1271afd4e4e067873b2726491aa0ec3f106f2002c04a52b180864ac2a0dc013003601daa0cc1910555505e008801900ed50561d7841908b5504e1f88094a82301c4984540f80e2503603982dea81703a4232540986da0e2aa03c42b095e0e8aa02c6830d020e9aa01c04306ca464aa00cfbf041e48829ffc1fb0b554ff61b58fc307464fee30f8584a7f3049c93c53f7810e02242f053f58ac20e2a9f9c41d015d4fc613080aca6d307a49b453ef883602ba393c0310e4d4fb6018812b07761c9a9f5c3650ade0e529f4c2470529025e03d83ed012d4f9e23b84cca7cb00dc0708076a7c710a421885e0a7c31ecc3e153df8c461bfa9d2c441079a10fc95c862727494f76186832f10894f6e1a481d0a7b3197436053d78662080c36e50fd8a6243f29eac677066a0b348639048887710d421d85e0a7a709a413a85e0a7a303cc973423189460412114c2290b7208c2870c18121c2134a9e7c041076615bc391877303854f3609080f521be040a9e5c0fd21f2134a9e4c43722b14f1e21c83a2a78b008c06053c388ee136c24953c1823e4efe078927280031ee4811800107254ef6045826901894eee0c0901d01f94ee621c91a686f7119c2d483e106f54ede01a83b720454ed603f80aca76730041ac8bfca4ab033c92a53ad8bb64eb29d8c04500ca0a3414d4c1986620cd45064b7396e62f4c60c82b316dd4ebe0678b56a75b096c9ce82589fcb18047f2409987da035404c53ab823e4e6607881029527163c5495395a72a315c1da8c6697f34e645fc8be2a7531d1c07e53a781b24e9604280c0a74700e401b825aa743034c9cfc07d01254e762a5855124b94e6e286838a97af05a41464b7397ae2dcc1568b6897af0abc1588bd6a73307940f08bcea72f00d40198bdaa72b0ef41dc8c52a727105c681539181a6035c598538f81ba4e36138829aa71702140624be7981e07845f34aab883215bc555538381a601f49c1538980e601c41745387820a43ec2695385819a408a9c1c0930297052c0c04ab58a96154455a5381a6fe2b6c2cb8ae4a6ff16442c98adca6fb3fa43c24b9d973a2e5c1588b64a6f7048408244c98c9619542a6854f0992131c21583a4a6f315342a881d4a6ef152c2a881f503654dd62179266a6e7434c742536d8a9615348308c12a5e715342a784af074d448633d833310d206f489052d987fa0e2a48ecbe316fe0ac4611491780c61efc1c049118a96153448889170b1e247284bc0e5258d34ce09e807703ee07cc12b4d0381ca119255ac1f30365231636c90f1156917be5db8bb105622d9a1bbc5ef06ee0f141fb458183f60b7a26bc51914b5014601f8cef16c62d8402180411a5e342c462857d0b02014435186a5096e4bca028cb6116c6010468580431a5e23142c092ef00a24a1469940519a06154c0208d0b25b2348c5b08b63008634bc462858125de15f469c856d00a60144346859b0fba1fac26b9097022d340e0208d0b25b2348c80f936d1a054dc60ca82aaa6df407c9b490038bfa158a462c0411a16010c6978b6316c223140ea8027032a12ec8018116a6db0ac46715285826e4a12462c0431a5e01d44628d33096e0e9c0148116918b010468581ed1a4607bc69c84cf0d1a1aac16688c4a12f013c029813709b234ca26bc0431a5e013c0298499096e135c69944c183de425a25dc4bb0982196a801c07520054dae0f681d4a6d306340d7536783d607e42c44301854e087418051978b16465c2c153658ad607d42b153638c06096a983c65f260d4d860708410a6bf1424832535d808e01140be50638cb2418a9adc67720914d6624984070921))) (q (q (ReplayFast.packedGroup 6 0x25c78a83b30086041c72b82271afe0b9407780d70e4d12ee763856f038911c678b84478d2a4bba1e2c7170e9603bc08182cd227e3bca083c3c51bea00fc04b8f15020e3c341de813b044e518c6bf43c5827600a46008c0301f203dc1e2813f1e150f1604b8f15020e3c341de813b044e35fc17280ef0036004c021945e86d301f406a90f52885089e6bf811d023e04ac0948df51e1e3bcc6008c0325de1a6425c84e0821b0fb439a9442812f35fc00d810d012e049c0958e570afa3c3a04bc10d27ca025c74a8d7f00620b94077801b0026089c1b48f0f078a01dc27080cb01b2039424c8d0f1e1a49c441f8df5096e38a4785807f075e47bc9f743c5827a0dee1588ef286d3089c08693e51afe0b94077801301fa1d043a3876f0f760f141bd83e106d23c241db93b7088e0e041bc8f0b0aa600347ff84c10b563b1c2b681c10386097c2388e57019e035c6878f0d085a4e2a238c1330272447a1bdcd7f27ca04341e280ef01fa1d1c3b584cf05ca11c478693ed01ae395c0868021029e02a404b837b092d11c60868d7f27ca0f14235437b80520e2c2a9855d06f50f1617280ef019603949f68f0c86f73a54172822304aa0694a2681891d8d0da607780fd0e921fb49f282e500360ffc78693ed0776034406580d71a1e134c9298e57093204cc6fa84a109463c4c9dc8f0a844f089ca148f0e844f03bc6bf80fd0e921fb4345810d0052089c78484d909aa0ec41dd84991e163c341d383ff0b3e0e2a113cd7f01de03f43a487ed0d1643da086cd7f1802300c086811f025604a49208df4821b32cc6bf80ef0036004c01480fd044e032c06980d5019a395c7868d0f020e01dc787813306d23c2c216837b02190da694f8df4821b008400d8013005210b41d180c302d20432113ccb301de35fc07e87470e661d043a593e5012e3a5401882e50042006c009802700522ffc6008c030e4e157c2bb84cf27da0edc1d88f0d1e1641e424884fb09764bbc6fa8e2928ae01f476380930312089c38a83c507e61f2c1b48471020912ee6008c030c9e15ec1d383a50976105c2168df51a1e01ec94c45779afe32cc2af93e501de0b9439380fd0e821d2c78785771e1250ec2468f0d020e057a2bbc0ef0052300460183ad076a3c2c78692d5020e4bbc72b8df50aee4dec350849928a9157e07780fd0e8e1ccc04a807d1c510dee2bd83a484bb1a2c170425384a6173c12e40979afe025c6fa942d27ca157c72b813306f6518e17280ef28c3006c009945f8e4e032c03b542d9802300c095812924833c3c779924125de12e4a2a53e5804e50b22afcd7f012e37d4093817f06f60b9407780210036004c0138c011806157c9f28f0d00ee042ca16872701a6033c6598d0f20120304061915f02b2189c2f08403047602a2a16c04300823c2ca2b8ec6a7cb35fc94bc0d72503049ca16455f9afe049c07780cb27750dee04b8df501ee03e40148c0118060dec785945f1e120edc7878137027f12dc94e83a6812f35fca2f8f09012e0edc78780ef076a3c340838e5700b6047c9dd4107827603a4a0d4097820e3c2ca2f8f091afe047c01f803105ca006c013813f0abe01c406587170e4a1d2c39892810aee395c9f280e901b632cc7868d0f012e088c0d7455f823e00fc01882e500263ffc94b87510abe408a94bc13b1cae04f42bbc0ef01fe4dec0818499202e447a2afc13b1cae035c0678f0d251a343a09fc1071e16517c6bf811f007e03fc17280ef0042004c01394610abe06bc2bb94631ffe04fc3939297029e125a94bccb304b20354066820f1e1a4a5c6875463823e00fc17280ef28bb032c3934577804e06bc08f803f05ca03bc39380130052300460180cb1ffe04e472b80d301ae033c6598f0d1a1e08ec216857704634a9423341079afe009c1bd81071e1e517408f80ef004e0d940d9855306fa08c43da529f81de1d04118c74b0461041e1bd81071afe009ca2f8f09258e4a7c0d952c781fe006c0098027019601dc09e813b1de6447c72b82bf03a2033c963529f8aa60d9408f803f00620b9403187bf06f90dee1d6945f1e11041e6bf811f007e00c4172929f1e1e517c7848365020e1294789837b00c61efca30855306f9518601381b286f7006c00980cb00ee04ec72b80d301ae033c6598f0d1a1e10bc68183e127a238a2083c365007e0b94077801b0026041ca30874d0ea215b43d987b920460e4c065841700ee04ec72b80d706f63c32a30c107116f22dc1cb545f804e514a94fc027253e517678494538ac206ca94fd29f0aa606caa27cfdf02054a7e1b29453253d15f609d93e485cb006c0098027004241e46bf82e51de6079c78a81e31d2a077c76381db0366158424981d505ca3bcc0f18e9503ce3c542b08f090aa6077c76380610ada15f42cf8f0b06ca0df471487b50f7e1f043a4839727f212648e68e56a89b009c10781d085cb35fc0ed82e505be04e472b944d1e1d0b960ed813d289e0b92a2dc2d31e1d516609e9280a7c30e5c9f0837ca8af15f40ea5455827a1382a29c74d0f660df2a28c1af200606caa27c69f1e2d4b1e9638d0ea89b04ac07780592775512e078811f093249caa24c169030d511e078811f288b1d1407e527781a2107427280af24ee1482a21c0d507da0252a20c07d0129509e0939426a87f1a1c29893dea87b0ebc1c950df8242) (ReplayFast.packedGroup 6 0x26762f3899c909319cc424483f823e20fa41dc673107520e60f5883885ef1acc17b481583ee20529c9c0d927254c5e0f49316a77b03749de4051807a01429c5c0d92715228634288a0a38b17fc8e250158072405299ec627017e0a32816c33b267a40b2a27c20306760bc2a1ec30d2879513618d9127255942fe85f8306a88746bc9ad51258cc24492a1ec32f263a4f7236ac3270da950ee3cf88670d8550d60c2818300ed50b67f482f0a85316c42dc9262a18b07dc86245878c42161aa03c38b004a02a29fdc1f104820a729f7c1f1035d4f2e0fc85aea73321043c882c4a7270214933862701814c7e0138116834b07842aa818903494bfe3138442a53f079c3d8c1310e491dae098876a800f00d43d88725000e0de2945c5d70bbe112293dd19f0b4d49c634d85aea4df1d1493c51ef83f242da89fc0e908d543de217927a87e717cc1e384fd07e5434609990d0a01318941a486f89e1f0c3c98f4f0b87860fca784d1b71d8f4154317428ba48e03d4a2742838516175c14142658c1e0992659c9630a6a2a52601c5f90dad1f7643a86e08a8321b43cc91ea88ff13d427b847f0a811dd685e85a88d2f41741b5865b054e00b22bdc5e525fd11c62f392fc86f719749aa42e583463a52118c52f0df5089e0789398827f047c9454115897a045204bcc011806025c03a82311bea04fc24c82271e1e11c42704227844e0ec434b8f0a844f04fc11382311bea35fc04b807500e60b94077837b1e16010c24f8f130e4e44fc87b437b86f6025c1138d7f05ca03bc07e87270e9201043f68ec709b207b40f78ef30d1a3c521bdc097027e12641188df500ea0dec78680d701a2395c687816102310dee0148097027e12641d1877519660e9c2b6861f044e35fc17280ef0042009c6008c03084e15ec78a837b03e6402477980fd0bc21a343a3823b0fba06d42a9859a86f715ec04b8d7f1d2a3c240f6837a9e13025c014813f093207f49c993c68af700a41188df5027e12641d38c01180615ec977477581aa0334a1a42d3a1ae510209fc13f1e1e0b4c7858697044e35fc07793ca827f0b4c78582311bea025c03a80291802300c09f4697846237d407b809700ea00a46008c030d2e3c541df83b91e1e3c2425b84e1280a4a6a34bcd7f24e2025a169c2311bea03dc07c809700ea300460182d307620ecc7878f150d2e138425c92ee85a735fc04b82d31d8e07b477981e90ee943e677982b11afd1dd61588e9485a7025c16981f51d2a35fc3ba837a85a747bc687809700e6008416980c3082e3c542b7926f07311dd68f78d0f0042025c03982d30182097c061841705ca07cc0fd8e951e2a06243ba42d3846237d408881611cae089c6bf8e2905a63c3c26990f927f147be1188df523de4fbc0678e5702ca3c4c20f929ea7df08c46fa8e2900fe010c1138d7f00620b94392873b248e4fc420f8f0702e23c4a8f7d29f082e38a402182271afe00c404b82e527de395c067872500c61cc439d87bf23dd4fbe04b93e580ea01cc0c3529f9afe025c93783990ade3c54938c1f503f60dec74a526f844e35fc077926f0f8508c694f9271093208c4a2d53c787464fec1d34231846238a29c9d40505c14dfe1f792d580f64b52118d27109423c4c2518f0b0052025c24c83a308563c341dd93c71a1e105c118803f01fe0b9407792470e761d3c392810300663a540f981e9223d4dd62d38fd98bf63f6296ac0cd01294b1e20b8468a4e349c494fc11f1afd49c69388d7ea53308ec2f05297883250f2939c4e50a3d49c60779272837f06240df5241806a0ed481151ef80fe01cc3e58f0d08ca0f8404a8cb307fe3c241b283ad06f1052e0a580948f9701fc9f74577805e035c09084d482170fbc9344107a6fe2b9204bc577021604cc3e580971e2a041c78783bf044e35fc17280ef0036004c393803d1a1e036c03b410b9afe395c08592971e19042e0aa8d7f0aee1f2c04b8f15020e3c3c1df822705ca03bc010801b002603943938043007a3c2c687842d00ee042c061513f81ae033c0698f0d1a1e43d465950f79cae05940c350f582de4dd23e5c2271afe03bc07e80cb0aee025c78a81071e1e0efc113801b00261d243f68077026a3bcc3b5c68d09b11d4e21683a28aef025c78a81071e1e0efc1138d7f05ca03bc0148df5007e1c9c2bb84990942128c78982311e151cd621c816924cd15de07e87490fda0efc269455f8f92018a1e2cf07057e3bca118c3a308564f1c78680d11a1d041e04b8f15078a3c341de81071cae035c1188f0b044e35fc01882e5005215dc1d184170e6a37d409b8e292836157c687803d23de491a39ac0d705ca03bc01f87268aef035c25b84d51be9157e06c815489ab00fc260d02309771d940c043c584623c2c08380970042006c0098029280e0f1406f842d00ee0e8c1d280c3018a04dc25a86210b0a09f40bc43c5820e089c04b8f151a1e38a472b80cf007a35fc01882e502aa0564201848d27263c241dc8724827f03e407b813e8463089c04b8f151afe0b940778043076608c46fa813728c108c60108d7f020e395c2608f0d044e025c78a82e501de006c00980271802300c1e280cb01a64b1c06780771966040c687813d0ea63bcc3b982b11d2a40240d7823b27c64e2c12f823104fe12ea1e2cd7f012e3c541d98043044e00c417283c48983)) (q (ReplayFast.packedGroup 6 0x534443053378b2e4cdc9835573864a0c12ab8c6b3040655be1e194b8aadb07bc0eb556b8b2615c2ab4c66b212944a63059128aacf15342d38c70aacb1794907877b8ef64542931c33d0c32081c931508b817e189c84585df0511558e055828caac33fa440554e9879653a2aafc6f90df65576311853aaab7175c12c53339f8a3fa499955598b2e2b6aa1dc3152875522e0d7948aaaaf036c061555595122a942278aeeaaa7064432d55518d0e196aaa7d3d70ef113d61eb852d09e90526294814890a30b743358850aa9b1c3437d554b865a2902293c6250a4d548e83f95228a4f1a1c293553f866e54faaa4d0450c9e1bfa827c5450c2a06f482755478e161b4aaa2c30d063629b2aa1c30d1e99191e3578646a8db50a4a3655418bd618baa93c6b30f32549aa9fc6192091490e9218aea90a30c6442848438f3654fa323c63d0c8e210c3cf953f90de4cca31ec5c10c7954c6a988a6f2a7b0cdc4ec553b8172023aa1dd43b108954e618d8319137554de4bc896d0a36258aa9ac51b14a954ce2fa831d235d54c6198832f140154be0f5829289d715141e584eaa11f1adc312908eaa5b14ac7ee552b8a6a1beaa56c52f068e52b2a94c6ef2089549e3218840aa4b1a1c29a8298996732cc4b1853112d532ce29b8cb2aa470c747f6552182ea1bbc0bb551f8692547629b93de90ab21541b0551b865a4492993d3272405542e16e950aa64f212c3389326aa3318742c150cf8e22047c86755038d0e1894a8155178bf215aaa8ac5350dfd544e29b88a0aa230b74a1e55038a6a540aa87c60f0c5d543601d80390ad5542e18c8558aa1305fc0aa5507868e3f32a82c6252a070d2437f52038ce2480a905c5452415540638a8746a9ff21848db4fed86660d6a3edc7450fb516ce18886ad065a0a9433e85b31fda1b02a7ecfe90c8553ee2ec865a8c87170432182f0a92b0f5c27a547b839e51eaa49c219208a0a9c15494950baa0f741ed9493009200b2a7cc3bd098153de1de8724a9eb0d0c18254f3825a1302a78c0a7052953be32786a8a9db17ec2b250b3a16646daa75c3c3104953a630d8824a9cf0b3415c54e58092012c2c554e38bbe095a2b3c567115d52d630494b48ae718242c9866d0ae546268c492ac8acf17f42b343f588b2034c31785bd07e9052e03e80d30295407680e8180a9c3164c3368690a9bf17ec2b354dd8c1a18b2a68c54529a1448e014802b2245536e1ba80910819473e88d91cf28c547ae19691eaa9b30f7c2f044eb8c2620a21c2c02b070a521217ac4eb0b860bd2a6bc60d29ad4476071949a8ab317ac0d1859726261564320911ca9af113c315531d861e4c7498d5035a06a1042a6ad24f02ad53361978f06a8e30c34a3848278c1e1e0c4078827299a4caaa69c6090b264cbaa68c6791085533e3c1880f04c618b4a66c1b923e1532e103931d05e1532630e86850b094b7e39292dea98f4c7485854c58b9a177c12d54c3807200dc12954c183721612a5fc445078220921f1c3e30c5d2a462f485e51521253e4af832f129d52f603a8071052552ee07180a8a97317dc41254b783ee0a4a1b6c36d07bd42463069090a31f0b540de918ea96b164c31654b385ba0b3452554b19c4e3c042728efea95f0d14587c21906092c1e18c82dd1de52bfe5878aff0b222c1a584c597161152b682285d70bbe1bfca55c64d09f152a61fd84090bc1485e1a29216a627179498953158bca165c98393150c59215638e8854a94f0dd420554a58c1e18b2a51c59f29431a042c2549f8b1a066c2b242e586320b92a4ec5d509f14ce62f2858f26724c549074809901220caa4dc1f9053952662c98afca92f03ac14e485d90ba177c27a54958cb213daa49c28521520a32834d06903a9524680d872f0999523e9b285ad0ac5463e33686090b2615cc8c78690a91b17ac116532fa6564cbca31548b8b5a1592a44c3571aa9521e06e829ca90b15ac9b281aea117189c8455483866a4d6aa40c219068641128cad12908de14648ca886ca6c7197c9b191cf23d551fe10382a5037a51f616282630f061e52a3dc62126321612a3cc0b5088151de33b8fc51fd241242df90b0a8bf183ca2f537d8c06104a892c30d03464c6c9be9124a8eb182c18c93d4a8e70c641009150a8e30b341968f46a8df0c441039133216642c2a36c3110d82216c7f483310cee42c42df91aea85b216c2df942ca8d7199c9b1c59728c54976301936324ba0962998d3310c5951a618f820128cf3f5c8a894658efe219a8d7d1af2091483697e90b324194c6e15183132635518e16886710d214b1607292c4a53b153494e52598a9a4962a30c5e72885438609790e0a8070eb4a0153cf83c24f3a9d8c069276100060218000a777049c9dd5169809645a23e8c5e90fa140b633b902ca53f0efc94f4f098bce3c22a2fc5e70c594f5e18793d6a1bf03d486f527780fe49da1bdc66b06f5042e068810aa83b034ca0e545b82420602a2cc4d714bd4b4e09092d2a643185c990463d8b7618f2a27c2a5289d4d6e305935a8ed70efc3b550d1808e43423e5c0d10f954fce06893f2a7d70ee49f55269819a49a2972c1e125c9460e3369182a7f7038c9fd545383ea514a943c1f5250d515e0fd9458a60f179498351d58bf247529d6c5c92759213e309884ea5ef03dc97b523b83e248ea924c0d12491) (q (ReplayFast.packedGroup 6 0x540c23b89fd28de469456f485992ea2bb43838a6b06221994361885910b62af47f495f8aa9b25d4332954c90b311bc42c554d89fa17cc3838a6b06221af4363885b1fd257ec322846f157a14d434395032a9a27f4195959cabf717cc3838a6b062213f4363885b1fd2216455e95f9aa0627f48958a3c90b31c1c53595f310b228f2930d3dd216652922d5c54d0a9616aa576d5f915d91e5e3cb95fb0c764982afdd0490c6a1e5aafccaf5147a1c1c535860b0cee0cec824886d0e3211c29adc33b26b557de2f386c0abeb162c1b7c36f074557ce3838a6b065a28f2af4c1f50361449e153821d20891c1e4ba870704320d0c89383048e0f27f4af987072bea28f2383c2e1147a25d41a387072bd20b3414a8ef4abeb2bd430c93d4abe71c1c18c89b8a24f28f4af4870713720c2c166832515e6449c7eb55f18b9e3f3a83fc66520fd57be1668a3cabdb0e1c24a55e9abda57a44fe8219065628f419a8af5064a4114327870d20d515d63098574abdb57a44fe930712e957a61998a3c8e0f0c84af48a3d05c20b347f28af30e0e0c6c7a655eb9fca1c32af4d50712e950b6199944ca35f0cc4a1491af285a1b02af3c32b22de27f419c8a3ca5574aac1af55ad8e1a46eaa4ed49d0dfd4cd618895aca13f19bc1c88613266941fe8db907f213d57960c78220abc7102c0a9840eabc33cac2aa8ea2a66b164499a553faa7e216aaefca592a86288299fc66b267d55a61ce843ea67f0c44899885b1f8a577a91ec66b2ad248f499f55df86621b7a411c33510455776198924ca07740ec370524d8dc21b7c2df924cabb714bca8255d9840e53a2aebc51b210557563cf88752105529e27d94a692ff163c4bf55d38c161b82ae8c58f109d4d4e2f69352873f0e7c8cb546d8cee51b2a91d523236d4d2e30f934aab9f44b43a0534d8cda179c2c9934ca68b179c2b993450d7d573630b851b0db527a6306860f13d1572e431945f901e517a581c5930b1e2c0aae4c623087d571e1d3843e89e30f5c29584f0ab8b1a0c35455c389b614eaae0c0e7053956fe911813e8d230b7433086909f8319fc3808fdc8a5b0f5c2968fc0ab7b14dc7f755bb8cea425292fc47924bd44ee28b913aab7319ac36d55b7832e0aaaadac13b00ed54fe7e2953ea67719dc99d51f9891a47e2ad9c47709b6131aad8c3ed045156be33f86feab5701ec056559f81ba0a6aa9dc11902261a0c977551b8076011406e90c4aa030c84983549f8cc21e244039257293e5652a7ac0e305394d8e10c953aa64b07ac146478d86321e32243c4870a161212989c7150eba0512983c21929e942fe30182130642029c1c490bf0825474610c91d0a60b11bc28b903689d713ac42d43f3876e0eec1f950b3901e1e72843c51722f526fe9928496935b1ea41ad478f81e21c9a382c3112b5511ce859911a833f067c16a83110cba0cb423985e7224e1b02239d54315e10d9e23785b28593411c9b48584833f11cc382819f210e1444aa1868b1e1e567c4df419f85aa0a9435986710a86197ca8d93070b2e00d4348884d10820d9c152865f0ce2165c348884b0f1e0b243598543109a21042a9832d033e26b2239d5431fca2bda0cfc47328d6212c3c7884d0f0e1e64338865f2626067c152832d061a4d8c17882b9058e020ca8051a18a22300a843d5431e1e271a382c2eb0d164c1435e870505c20b541888f4d0652088c34586bd0e0a0b8416a83111e9a11dc32e82a5065a56b484384fb02a605448d08d97198639cc9fc9223274156b632e9203109a56ae3cc8719216216e436053058cc24c12ab3c54b2acd13ae35884ea870b17ec1c246e38cea1b8aa95c6872a552a462f38a90a41f17c490744878a160c94acd84868d2f012c34b558780e611aa982d3052a862bda982d5870a2211dc16a86712609561eaa193119fca26f2983c2d50ce2546c2cb9311260d546eaa1951b13894c1688d95870f35460e2f88591241e4c148c1557f8d161c2a8d8c30b238940be15291b122552b0e103902f225526b6aa18ac32afe26b236ac6010da954663429518a3cf150c8f355a9889610421a7c6f7069e1bea10bc2170695253619c894cab4f17e4a8655a5817e3faaad1c6b70d0e196c266901b026e56869778112859319c4020803f05a20b22acfc70b2321479e0d191e6ab3b081c17850918bd242428d0c31123421b0aac2c6892b09566e2e686d6ab17142c0a45105a20a1afaaa1d5432b161b6434595478a22551aaccc36b0715550eac586d90d160b8416a87072a852f5e0b58bd6ab2f182c3155587900e561a9c3c125270d514e0c69452a9d717cca75557f8cbe0a9416881a326360c4cabf879aab2b1984a31533f8cbe4cfa421c8071085564e2838148ab230b54163558fa09241bc30b8aacaa03540409f558d8a0a5092ac5c30b06760b54a3b95898f4e0d6aac3d0870d2555c6ab8879cab0b0e8426646e38c2e1474371546d854a0ceca3642438d1218842c242338466090c2f05583813e0f4c20851afa85246ba996c621265954b62c98970a95714ac1eb94ab2a59560607b811aa8c3182ca3054c18c3a1a14a60557f8f120adaabec5e70d7d55ee23492b8aaf30e741b955778c16185c550522da45a2182abac203205946c60de879b0f260b1286dc3c30c5646c421040b380e602cc3f042f78b260bdc86d8868a9a3) (ReplayFast.packedGroup 6 0x23fc6268c0b16162fec5fa828d04c2279247fcb790bb2174405584430a9a1544605883917f623fc610939d166b0ac45ef48ff8a9a23fc01d8830910f152c2a7838b07c249a462a888716451e3e08f878e910f315459c803b163601fc4438057015e1cec3a293811632011c4188b2502522c5a443cc5518c22cd4074803b2736097cb048b210ade09845958c1b163601fc055864b0caa195c328854d163249ac59b816b110e459a935c4e5094a49aa9cdcc55015600ec58d807f01621cec3a293811632011c8b180ef01fa2c5a830c13b092130f62a5854f07160f84934906118794e0609f8b16a0c331542a5854d0b5246140fa8b25163e0ac458b4c3d9662101c2ec854b0aa246e40a695e9186e2de41598bde978b152c2a690608f630ec43d84b7b8a96153c5e08c5507162c741f092688fb32dec26487d9178a2f862a5854f0a1e0e2a5bdc7d90992112c2a5854f16f62e861c5850f26212dee2ec814f029a30f45bd8e852372152c2a881b505662f823ecc5d9089613242a5855109f61f645ca9311029a2e845b28e85237206d41598b96a62317642a585c90a9e10441c54c5d8dde14fa62cc4b30a751f662a5854f0fb20f841c547d9875e034422d87d921c61f2a62bc0d10a9a15e420b845b0e6f1cdc3ec4c558a96153cb014c5398ca106c62e45578cc617b42ab4c51883a107c62d4b75a4da024a264c4c916e9307606990de97e32fc42854c0795962a0c27e8ae897e3152c2a6938097b715342a783a6974b07ac13690668993132460e82b117b64e746034b2d8e8604fa264cc07165a2e942648bbd8e864fe25c6c14f092916ae2ec85c9048a054c205924e8993585c5f89311171a047c62c803100821d342648721177a16ac6294bbd81ae301c596cbbd14eb07dc09c82de8b5729d42d58b2c801b4b942b7800d072d16ae32a9097092913265c6854d0a9e4e6c26485ab18ae0ecc62883a7093220fa2d5c1fb0d4216aa264c64b0cae19442a684c918a929d65f89311171a047c62c80410062192c32b86510a9a51fc09e813918aa2ef40698721273613261d884c914e94e6e2a5854d2736314aa3fc7f3180d4ffe06695aaa7370eec9ca8c550d424ffa988c82d180d490e0b08186905b07dc416520181ae060262cc1e118b2315a8adc04103c21c8262cc54b0a9a316434e85a6a0ab0c841a64c238d9e05443684c1b826657f255ac54b0a9a169a53cc245052929d68b48c5094e7033c5a549c5808a01241464995938a290455a8995065a29e418d854b14e6265453c86630bda15345338a750b1e18245f7c62d20aa57da4cac5511fca152c0da8bef132a2ad62ed8657138a0cac822499594822ad42a58a7322b626525f7d54b138b27145204bd38c96152c2a690610d492c2e2a6855103d6075257ec66308e5271655a82cd184e1c24988854b1fca2ad42a881b5059a456c2a58fe5156a15440da8bd3138a2ff45f78ab5183615342a88bfd1072152c57e864b0a9e308cb038b0b2c0a1aa25f7d49929352e2e60d8bef05822e2a8adc2cd03462f4a575c67b0c2a0ce4a3f4ab595d62ad432a854b0a9e4dcc9cd82e10d3e12425fdcbfb18b531c620b857895d7456cb0b92010c96195c328854d0e1231c492184db22d22baa8add2010e1231c48ad9242a5b319542484c618a96153c96c4bfb98ce15bc5fa4aeb98e22fec630856f15d5586691c838aac2f15342a8936a960331442aa8bdc956b2ad4b0b8b00a92f07dca4b56178e121444b0056158d3e0b82580d2010a9631c462c8be50aaa2b8a4e2c9c51601584e2ed8657060d48062a69200ac231dfc1175561a41e558498d52438a961534921560f97be2c7c1f68bdaac1b1954249560b90c23f5ab04c1eb20cd581e5f4856f183d581626d83a6ac070ffc1c556018caa1252affc54d0a9e12dc1d35105979e15545f84557a20a155a557c6090c1a2aba36bc5c9029a053c36b55fd82c6061aafdc64b0caa195c328816322cd52662a5854d25052c2e2a694990b2e163c58554998a961534a4c8b04abf34ecc5da55f38a96154411f81f1036127160d189c48f170a8c3338203034645443c582b6aacb0804ab246398bce18e2af7c5f527b1579e26d86a2ab730c4436255799a62107c7d4534d8cba4d327d6cfb31f5a106c69b5563a93e21baa7dc623079a1122a56c3c32641527630b95b8a923187434294e4a5574aaca875473a50a12dc01483a2a73307b40e851798cee0cd488b516d808e012c26651078c9e5242817d179015d3f561a38a6895eb52b43278659293916d69e985b495e70fbc20e926895cf0f341c1957895bf0f5c23c84f8959f06e4ab14abd86624c6a38fd3dd0e3e51ca551c2cd273129ae30c8796947b13f48b649fd870e0dca4bac3cb260a441c21245758cf215d2285cadf0e1a142a42cc6b929f613e2285c50b12e91c1e8e681568a172164567870714d60c342858af50a5e579c95d91bb147a27f457382cd137319ec817450b90b22b3c3838a6b0db20cc45768af30a16562c36a84f5157a26e4551931b1faa1b8aaecc54d0d120e8430f95850cb6162c9779370aa9b0f6405d8448a9fb13ec36a485990b22bcc56fc70714d63f944dc95f32bde4c7242cc66510b228f2543c6b30d82218c42d94fd2bb11fde2a185ed0fee44ca42cc85909f625d4576954d150e1c1c5358367157a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc822899513462ddc5ee82b10566307c40a8c329347011401b808520ba03bc12a8ba50aa2152c91d804d13462dac5d285510a9648ec5e782b105662fa440a8bec93470c5c1b2854d0ade4fac53387c313462f6419e833b13a5268e18b80350a9615340c485550e22050c56a44c9810a011401b905d0caa195c26447df8fbe0412488c36507251f7e3a887b90725095606b86550cae29cc5a18c0b008a021401b905d04aa132607f80fa88bb0c5c1ba960084ab0c5c1ba8655170e125402280370bb61724201924f02a64ecc12a813503e6432218bc317167e13243ef8c5508ba3a141f089110e7e2e6a488c45d16451f7e22e8b93181e1f7c22e89a31222079c5fe49a3877a2da2488c911167e2d9418b812708ba2e523efcb9d0fbe0ebc02189a3027a172422e8b9316ca13242468e850bb2104418b8b3f024e00ec052900516ba2e565a88b9a8fbf2e545c98b6517e22cfc4d1831718be57fc3ef4b9d972a2e4c5f88c66972b268c34f845d18252e4e4d1854b0a9a169c34d936c96d311746054b6588ba0c5c06b8c0a967f2db422ec4c913460c5c246845d02fe055a3efd42717251cfe06993f90daf488ca20445d899231544d1848d1d0a0f8418b803b0caa195c22e80d70ece318c5bc8ba9008a02149fc905d0e9203ec3fe813709fe139463284b302de046222ec4c918aa3a141f083170dae2de45b2845d167e2da439f90e30fbe1d7c0c0805f08b6315c20d8b7696d313242a687cb248e31c45bb445d8aa2152c91d84c913461b5c5b48c5516f2117418b803b0caa195c0228085174a546c82e8b6b16de03ec02081dd025a57fc5bb8b8f875e4b7a36bc4c9062e00ec36b8045010a4a0482e46d78992315418b86d7170a15442a5923b0992268c071803b218a2e725c2c0f327751b5e18b8127008e012c5c2942709923a141f08317171e2d041d786d6970b0c5c3b3942717212dee1d7902296bb152c2a88be724762fe25adcfdf27550b4e169872096a7585c5984b5181e61c9a5a2c3bb08b6432c2694b4381a62c8a598c04300822fca529c1db20ce2fe2462d10327691d9e06b93ae8daf106c3b3445d806200cc5b4431789921b5c18b845d25b2036c09d8187008a00ec06d8e850bb2176c2e485510a9e2e145bd8411005a451423447378d9a1c3222ecbe109910c5e39b86d7062e13245f0845c910f0afc113445d918a429c01d88871662315422e48c58caa4182443c887168a061c01d864b0ba2176432a86570ca2294c0a695fb22ce458c088816516ba1bfc22488c51329294e5a18b5516b63a1401d85d10bb219542ed865716a20c1c0ae8c55013e2d5c221905d01f6058c0b28b5316ba0bbc272841914a52d162a5854f17411cde18b8737178a2d2a39bc4c90a96153c1c586d7007617642e480db0e6e268c246813b08222e140c347378e6e13242a586550a9a31842d3869b09211b5e18b84c9168a2efc36b8b9497670cc45334b9597922f041de8b6718a62c7406a8bb5172a04a40958bb72a362f0a5cacc3d17622e945d980411792079401987210e8649e45ca4c53987a2ed45b38bb1056617bc40a8bba98a3195432b80fa987b4e745da4737862e1cdc5e54bbf978a2ed25d0c38b0bb217240749360970b15442a78045010a2efa39bc4c90076192c2ed86570b9215342a8854f1346123409d937326da1cdc0748c551742136c3528fc308d2061c4438d3302ba4514194802d208a2e14afd4ba18e6e03a409d91cd030e2d8432586550a9a05a40b084cd085a15e239bd36d091a3a1401d85d90b92104439b8ba0977f2dec0164ba181c217442ec86550cae15442a791cd16c20114042802d16f6030c07d95ff096610fa5bdc6550cae2dea5c2c6550cae061c5bdc16101f51cde2e4848d1d0a176420880e1027617442a684db0e6e3f0c2219449087d268e26486550a96153cb0c48878a9a01140248b5516be2d242b789188e6f17242468e850bb2104432586a516c204ec070803b200a17442ed951b24ce4e2c0b38284862f132418b87370992268c32a854b0a9e58642a684170af23144629803b0a96153c246838b0caa195c20b85d909ee221c07d85c9082204ec2a8854f2b060534016855100d2152c0d982df16e5295e19d8994934b0b0411349a381d24b1a47fc4171189221e0b28c588fb303d49c347378a9a105c2bc8bbf08362f0436bcc5518c2055a18bc4c90a96153c3ec8317177e0e2c1f086d718aa49a458e46d78a96153c1c5854d1f8615e405585d10bb2195422292f3097a2e149ac83e1163a4b54398944716cd0c5e264854b0a9e0c5c62a838b07c21b5c9348b2e8daf315463080ab00761176025864b0caa195c32884912bfe459a18bc0ab099217442ec86550a9615342a7838b062e15e447f8444862f132418b85d90a96153c1c5855117c246e49888b772bd205345ee82b318650c5e44380ab0ba217642ed86570a961534598844318be2dec74283e1014e053436b8ba718660c1c39b845d155a299c18b89a48e6f2aa44d1831714ad11761de80d10b1e1cdc22e4b7b8a96153c5d04b318ba2176432a854b0a9a153c2bc8445071623fe9799238910f02ac2e885d90caa152c2a6854f18b615e47e1844507164bcc25e83e117222de49ac813f16621d1c39992d48fb313243ec8b7b187a221c2ec838d0ba202ac22185db0a9a) (ReplayFast.packedGroup 6 0x1c6c4398b338dbe0cd445e4b2f8a162cbc293890f2b4e2494490891b0cba13ec305925a965f00e401d8b2b8b1a15a44874b198b2e246a58bc50f124301b401d930c91b311e401d8b2e8a4b141c036803b092e1494270488980d600dc01d850d0bfe103443dc8d90825149e293892a90f3150c87345278a4e2c5c43c951f110121e6036803b1631149e58b892110f6193429385152a0a2202293cb2b124a197401d806d162e21ec23b84e1092e13ec29380391202241c43c91611fb2238243dcb1700da00ec24984e12a06220243cc901120e23e4487846f26a5149e5958925162e00ec2938507092d149e03684cf09c2540c2938889068a21e499a887a965f141424a4b2b91022c5c036803b2a0613842888496962f19fc58a88812012547ca828701124a241c28a803b27862cac4678b2f0cca24040358469006e00ec8bd8b16965f0c2c9834b2b80d611a401b803b16562c5e58b88e0965717cc27e95b910b61fbc85289009653179c3624b259c820acc73448c385ba0b344614b218cb2125258ec03b1637193424a4b198c9a1a1c2708492962f143c2064b158076443a580c1e515f30ee49694ad58c06095a46cc3cd08d1235605f928b2679231e46a95a711b1230646095a7118d2a5e03d80cd16ea56aa3bcc54310521de48a84a5791f2147628e890092b3256448349a3874a13324acc51b11f11dee90783130ef524c6107829c925f0c9c1078601274523fe02480450bbe175414648f585de051245bc0df2519205640a8dfc90b30aa4a404815808237c401e8ced0f9309b40f5959e8f8f00bc01e93848f7b055c0ac825101511dce7ee91bb07511da61588d9e8ecf1d9c7cd841b1f291d9e20f841d1f2516ae5a580d11815070e0e1800f0a9615442d58b67176a48ec5d8845d02a60acc5dd45ab8caa070c18b83751719070e0e281c301aa003c2d58bc1181604ec3f9864b0cae1da4328854d22d212640e180d50b561d9c60580cd16ae2e945fa8b9118420b0406a800f178204ec0668b5700ae032c325818702ce0424626951d17521d344ca80f500fa1d6419881448ed31d9c0e180cd01aa16ac5ab800f178204ec60585d10bb210fc0b490b88ecf16ac0e180d5181603345ab800f1782032c5d28bf5008a04ec5c883170a9615342a783a50ece431403b8c2103e207e41608bdf18ce2fec2aa8a428ecf316c5c8864b0ba219542ed8657002203140618bd72a0a3194266899510b2129447f88f48b57032c18b83750bb21724886846a899310bc234425589421f620e2c31706ea58320e1c31706ea195424a800f163a2c8c58b815116520acc9ce8b1e801f070c069800f1632016c9c880cf162a09545d28b21178a2ce42648b2f0ade071418b8365008a032c58b85ab09462ccc862939d164a0ac458f45ab916e20fa0e2c3170a96153401c892f0aaa2c7a007c0d303862c6c12a80cf162a2e945909391178a2ce42648b2f0ade032c18b864b0ba2176c32b854b0a9a5424af98b1f0aaa003c5398b2b208a299c4bd816f0dfe295c521400f8386034c12a80cf162a2e945908b1f03120c5c9c88bc51672155458b80f309922cbc2b78365009a016c01a854b0a9a01e4007871512f61f243ae816f27d60e5c0a38517166d070e12a80d701960c5c1ba81c30ece16ac0428c370ed229cc0e2476983861d9c0228037010a314482e41c586aa31320e1c2551616033c0e281c30f8e2d5418b8255178a2d7c2a8854b24762d1c2aa805b00b22d242b7877304ba166c4108769292e088c0d2477396b22d7c325854b0a9a1aa45a6868d15f1070e06781c50f8e2d5418b8255178a2d7c2a8854b24762d1c2aa8037019615340e18b4116162d242b78931218a2d341608a4283870c5c06781c50f8e2d541b28255178a2d7c2a8854b24762d1c2aa803700b6032c0238137218a01dc5a681eb169215bc0e187bd06f9070e0c4805b00b21dcc3fc81c305a2166a3efc05700b61f7a3e3c31704aa2f1406781c516be15442a5923b168e15540658bdb102a10ac84b804b062e0dd432a87c72bfe123a3e3c03702fe192c32a854b1682131c8628b4d16162d24160817712b113262168814838b011401b808520ba09545d285510a9648ec065864b0cae15340e290a9018a09c418484c9102a314487a87c72a0a2f3c5ee8bd9132a15bc5d948158a9a153c1d247c7862e13242aa80850196071406282552152011401b905d174a192c32a86570a96153487a811110b254145ed89950f8e2df45b5881516ed1f1e04290a90c96032c0629505132a195c32a8859062e15545d2854b0a9a0acc3e38c4117da30cc40aca970ade2b523e3c3170aaa011401b808520ba03bc02b805b0196091405483e125860e0418b44c984aa2f1426441c584aa2f140e284c996fe15442a5923b17c60acc48e8815188907162a882550a9648ec04284c9082e10bc21680cb038a2e9418b864b0ba2176c32b854d17322e5c5c18ba727d60624539856f0f8e1bfc8228ba314ce1dcc4ca833d25c907162a882550a9648ec0428045006e417420b842f085a195c3258ba500b2032c18b83750ba2176c2a68c5114e61bfc82289a3132a030412f8b3f220a155458093eb17b215bc3e38a670ee60cec0e24b3f8a9625ba539c16d04e203024d1c0bf0aa209542a5923b082e10bc21686570c96195442c85d10bb6)) (q (ReplayFast.packedGroup 6 0x4c28e88b50be6199401b8039199e36ac75c83f105661b1c431880f0a4e18ac2aa88ae852f1dfc42585f7040201ac28e806f10920a5c30d83c30ef20f842338013007230346c28e9b18120ad415982e32ade20d4431862f0d82250a3bfc8490026225c3bf889c9097113c48d4849923601ac3bc83e108ce147401c806f089e1dfc424829b1d352126424851d00d601bc14d8d8490931474035806f0562212414d8efa90932124009851d00da01ac037829b05d2149c79d89390d3a155479c48498a3a01ac01d806f05363c923bfc44f0bd201ac3bc83e108ce00e401d86650efe1b0435f882907e23adc1598da8905300dc01c8c87056632b2409c037007634ac1f88c768eff113c2f4861b1d8d1de61918779002624923bcc31b12364ab4433871d0ef20d6c16688bc8ef31de433f832b2a3a22023bcc06f00da0ba428e806b0536004c461870d1e091dd60e894c88e3f4c6c0d18fe910d5004e28e806b00de0a6c00980390e3e1d9e78b8d8d05663a8a38fc0130646569c35e851d00da01ac01b803900de1c042d7829b05d2094c38f889b1096225c16e85971e051c7ead383230e02004c01c851d00d601bc14d871f05ca24da38fc01300de0c8c380851d00d60a6c03682e9160d18d616e8f66802714444908325002512ae333920480270c8c33f87012b4e1474037914100260d2c3ba401386461c0433f806f00da0b7c3539141002a004c15595a72b7a16a4191867f0e021ad428e8015002e153430e91bb232e12ac1d145c58b8a3d2c1598d9486470c8c4954583837a15d21f3c7671a5634b420c8d2887cb155474943238a3a01ac037829b0efe18d41f382eb11b20c8c19b851d00d601bc14d877f2b4e18641f286d9007200ec1a68e971e32160c419871f112a204c460471f8bca1554a52458387ce236430c8fc527ae160a1f3c51d00d601bc14d877f0c6a224418c851d00d601bc14d803907ce3a540d1832307ca51d446043e78efe0f941f38325118d0f9e19185eb11b2080428e806b00de0a6c3bf86190d5e00dc01c803b2232068c3bc95e1194e3a641e086cd0d960f9c20988e086471474035806f05361dfcad388d90c321abc01b8039007624cc38f88d70646225c18c82010be244640d195e1194e3a6474a87790d9a1b2c1f383c1082623aa38fc77f2b4e24cc28e806b00de0a6c46c871f0c6a225a409c30f2ae9202e1578d728eff202c28e806b007201bc14d877f1d45202e3bf83e51286236428e806b007200ec037829b066e363440582b3056222741ad85270f5a24e440785e52bc22102405c77f07ca250c46c86190d5e14740358037007601bc11182010bd6068c14b89391e5632f4608880b109220d447883e705c5202e01c803b2a1a15a42f19318900b0fbc792477f8db21c223b4c2a324c518d619394c28b8b0ab43b44591807200eca6f45838a3a2234445452586220fa619e88ce87cb14741f4852510b63f141f288a320ea22ea1f2c50f07c914961f483e509f6246c2f3860b238e1494438880f0a1e00e401d88e7263215a2292c03b07d2246c1f284fb238e55f432e8525278618d484a85830b21149601c88ed1fb224da1f4c91b0c161b6401d83e915da4f0c4808525162a241a2c1c9010cea246c84a8a5724be22021f4c51d11520f9427d891b0cd61974a9f957c87cb24841f2803b12364f0c24a84790b220fa4826890687cb238401d83e50a2a45cc2c893c312410f9601d8037081a112c48d85e712424f0c2c195970b1a0f922c1c91b10663f141f4d5bb12010f9601d806b123614740378037081a11a41e684130c060a5c2e380391fb22c741f2890f0b1e24542c190011d3d0f9648d86bd0db201ac487858f0aaa24542c1900100761c247d1422f863e17cc2a181a3045e156c1f2882f10c61df4497882487cb0f941f896110b8908be18f85f31016204c40288290efe218411783e9105d223683a888c925f0f9c11748d98a3a22a2467c20714d522260de917890e70a8443c484b913a569c44a4849807200ec2fd856a9083182c31647859f8a1e1241dc6cd0e111b6e305932a8a4f00e401d91d88a3b1b6c45e851d2b4e243a28ec6db107621044a1890f0a4e19dc28e803b007215a42cf893b066a18443329532907720ec424890e9077149c01c803b165620ea424c03b007215ac2fe8890908300e401d89330ad617f444b478f807e1e3a41dc60b2656414ca4146db8db622f401d851d2786149c480883b09f6471c492888911b223842c88907078e11bc274871b10e6208a41dc03b0a3a4f0c2938677092a11e42c8883b10da2cca41dc03b092a11b429386770a861abc41d89250cc60a84420483b8f32149c01b815d125e0c2c192883b11211b6e29388bd0cee147401d93c310b63f1448d860b0db6443c2c8c591120120eea2788ce8b2314644834525878e13f48ca451d962e23842c88907165e142c29288f91632149c46c89250cd620eca4e851d2b26220241dc65f007621bc43688070e321a3c8e384cf09f6125a2c8cb2f0a16149c2718b3f099e16444ac923d123516460368b2f0a162cfc27084cf0cbe149c335855300de164434788531096206c7e2883b122a16bc908483b8a4e42ac837883b10921454195838d0372235444045918b1a16449088914967f149c01d849709f60f1c335849308da11dc480851909d2) (ReplayFast.packedGroup 6 0x36625eec8c710d92f6e1ed83dd0059032606480c7004601cc0e84bd98a5e4afa5e7c2a3061a0bc25e4c6bd0e1915062a0935a978b19fcaed449b8cde40e4403920b0ae2126c3474bc385520c0a5dfc1d103da07bc35243e38c16080c198830f27ae2e54932883307c52eee1db837c927f539449f4bb389b6142a5d8c0cd273d2e8e19a8fc710451f462a283910fa1231e18a88c6974303d40a34b9d8a96196a5cdc16b21712e5e07a84a102091916340859f0d490bce32282f2972b080c305954f29192a1e1978a869727081c188860f0bce533c3ce88632b3a18ecafb4a8786222a1a5c8d3f701512e3610a809d228921161af911110892e1e28980a525a12e0e05394c523712dfe2fd86bb0bc2403410f83850059215e017803304511b0e1888331209221b43cc87190d8618ec42b4b7b865e532a5bbc2a9162d2dd633f900896d7213c82f905a8dc70cfc3714b69a04e4c125b2c02b031e52a41c547d381ea0512173c13502c60b9a210c6790722184c28b83cb08de1f4c2104011802243225afc01128692d6600895b4890f00442434b57802242fa5a6c01129252d2e00890d096930044862469780221a5a5a3c01126bd2d0e00891ee9683004469944ed802213b259fc01123852cce0089062965f004492c4b2b8022459a58ec01121a920c60088830890b0044242485f8022217a58cc01120c92c5e0089072879f00441e74b15802241e2583c01120b92bd6008900495db00448054ae780223ffa016c011005901de0088076900b2b9c4028f3507da3c9a402c3f110092b9e65c8cb707d632d2371c1bd0dc529ce35b95508dc715d482f86e28d57075c8f281ef0d5529ae00891c094af40ecafb49e98c4a18740e949b9802242da4bac12302050fd62f483f491af010c46b406b877601aa117c6ad045d1ec602187b092b3145c4ba47f78d5a1fda4a1c659220d197e32f909e928319c4ac8491b8bca246a3bfc5330efd1b1e22786c692771aec8e8478b86261e2a49cc5d52be924de32e934492670ce44dc4911875a244218ec31d2bdd077606e8a72837f07740df492f819e4ed2495c34715e912062408ae6924b182c4f44815807e2052490c661264d156633085589237182485149158d124d2a487c6ad29d5241e32f933692031994a1d48f98d6253a2478c6612a1523b62f5822a91d70cd4a3b48e7806a500a470c0492761236600881f921a9005688193f280070fb40038731012a000c005801491af035c5bd48cf9cea0d5c7a648c78e321e6415192fd0b720bc2050c5fd07123f640d5849500220e2423e9079079e028420948c58cea46ba461c5db208923061928c02917b11dc26d84909177012c023868309b6414245ac5c70b9a110a459c0f1023e4b9a349c12f025a1a4a458c43d086e1782457c0cf203922a625991e8914704bc0c0489d826a044c08c84bf25dd226e208889781be11a244ac4a521bd0b4e01782d29123033c5c2488d819e2312057c73d0f7202bc005839291170d941d6837c910300bc06a872290d700bc06687169097034c06b8cd4909311dc341910a905301cc2d648198cde18341c885930ae220642104813817e189c1a1918c8eff004431386890742162cad2954d039e41cc8b2811109991dee06994408ef30ed41de8f968eeb183440787d5089e436a168c8070f2619c41689595058a1634a6046c78786183421046bf8d06579a30dc2030ef5164615082d109550de61db83788acf180c10a80a104ad149e4bc89570676256a173d53b05cd1476019922a88cf049408243e7889e2952191c58d0b1e1a8c3408a6684b7004403b90c503f21a92037c01101d647bc86286a480d704ac25084d321f620fa01dc011008e43fa01cc4b7250a00a41d34037857e4eaa00ac03507da0ed48c940138b8e175c12d40118026147400a806f0646004401c858d006e250c47885911272163c3ba8940806f004447080371122147445480390b1a1644a34890e8073004401c88d9007623ac01b889722323f64499403b91b200440098039056a23c401b889d22323f6449c40378a3a01ac037829b0ef200dc01c803b0c06095c2ef8469081d0ad6ae592ac802f005c69c42978b8e1be200bcf9104c23bc2008c77911f20a5c28e88b30c1a004c45a8665089e0044784888a8023147414b88b3089e183400988b50be60f0c035877907c2119c1918015007201bc0088515002e0f9c43187d5101e1084315838d0b1a0ad4a8c81d3116215bc748406d9d8636dc1588f62802f0c8c01c803b00de3adc6d482b11eae159c00b806d217a149c2d4406d80da01bc96740178646147401d8779002a01bc7ce87750a3a005400b803b00de074c1d288b11dc615bc7c9456780761bbc7cf40118a3a0a5c459844f00d61de41f0846700da00e401d806f00223adc6d482b105be3d5a008c3230022147414b88b3089e183400988b50be601ac3bc83e108ce005403783e710c6203c315858d0ee90f9e2f986650d821afc1f88828856b147401c803b0b1a15542b340118a3a0a5c459844f0c1a004c45a85f30cca01ac3bc83e108ce00440628037002a005c01c803b00de074c1d288b107ce0ad4363841f19a636cc75f8ee907e2186a363c51d052e22cc227860d002622d42f9866500d61de41f084670022031401c8d0119c2204c683861b85661b1c2b79342856b))) (q (q (ReplayFast.packedGroup 6 0x436e02c90db18e9465e5fa8fa31c7a3e441778f80a32b2cf454b8b6299cb00f4672518da81217828bdc0d5019a34c28bccf6306ae3e328b3d28f125d45961dd825483c335547268e6503c243528b1c0d71cca3e8e85f850a9ca701ec9f94e4f8252049c08f8dce9977393c7294cb59826196a640ccb1190232ec65a8fa31921456e1da837ca2a33c5c7829145855e3632792cd851e723c9477d8fa31bf5450e66d80991f49444669c892f1c7935a667d8ca500f635a2887c3591afd366e1ac8d9a98a70114629510d82a643c2885d41701513fce6c28d8b190235f47f98d829bcf00c41de878f22b6379a883c78f1bf544160248076a2073ce41dc8f24a1ff31dc72f8e5b1cfa39546aa9019193a04a40014fa383ce3e8a7f9c12d03ce0ee40014c7d9ac239f46ab8d3b18fa359c6ae81231fe543ee808951895fb251c4bb895b12de2bf44ab49bf937e1242878ce671e2e0d6478250ef8e121c3433f951ca1cf439c7da83b31f51439e1de83af1f5d345e6898d17219633a286dc0cd01aa344a864c1e70f1d3fce0f380029fbf04ec0c38cbb197a3f7c7cb8ff303ce31d26d9cd1924d232f26d8c7410e8e438c399942b089e4b5263acc8118ea32ec65b8c9101a2432a67cc45908aa29ea650c42d201531de63b80d301ae32da63bcc9d01aa397a639cc77194203540688c72994332840668cf898ef034c06b80cf18ed36ae8648d7c9acb3bec6b1c3571e3913fe27284fe9a5b2c5424a80fb1a5100361d9800c98a334b46284cdd99ba35826a4cdab1a9a36c49358db299bb33746b18d6524ee352286ace5f21a339946e690cb877a1e3a790cf0306ae3c826fbcdf306ae37da864c3571b01362609681211a7d361e06b94269a97352c6c38d8519be49dc6c450c5a49233dc68950bf8b26556285dc04501b201da85bcd7d291236024a4c32d06662522448cd3d1b9a224467450a79c46352c7168dc119ee509a833ce651b16345c4488e2e8c6736347008cbd1b3201ec68c46318662552a1a7c34f20ce14ea2d8c6330b6218c25f7c5e70cba2fba851cf051cce0d5c791509f9e62363470094211e85425668c8dd99cce36344488e309ad332946b48d991bb141e61b595990b3e0e92839c07d244921ee43d846a8b97172c2ee8410a0cf188cade9212a0cb0d2c37c955d069d3f1e6c98cbf1a3a3f1c7034cc39b2e382c6618fc71a45063e31094e481170114045818f1629302e60589e0a0c716b4a488076a0c31a6c386505f8c0a2e4282ec5352399407623b8116a02b1adc08b86e925dd33ae01e8ceaa01b143c0ab500ba34e0e8c802c37109293ffea8280c49fbf1a7c3864fc780f636626decdbd1d863882489c9130b1e24627d8c4471de132366468c9f1f470ee43c74fa181be11aa0d8c0e508d611a4262809f0c463a140c78b1500d206c27cdd29502ad3e5e22e870d0e1219fc35484df117a1adc8a14f959dc605627a5c447022d3bc635484df09b6045a771c5110e193b3609980db24853b166b3878f1bad3b0ea2584e09d7f12dc75cc13709c13a7e047802c87d70fac9e84369876a0da2086c3b506ca043274cc5c90bb2103a74bc41b0f964bac4884cf5808200f467a4e919d223b140f08f029d23077c0f38ecc9c9f07840f38e4e9ca7394c0ef8e709d0b4a940544e69a56e222a70cc1e729ed385613681eb03a137f65e191f30059250e15489429267287c1668a9f14aa278c4998a1e9be33fe40c3813b0d4d367ea1795c29b3356fc0494d7b9e3a3b241308a969a9f04a43934ccd9c2e381c6a28e15192a371470c812907e24f4237bc67f2b7a1bdc29a861d0751308e6a78c2319ae0fac6664c2387da0fbc7d041398e0219fc61181390a221b3c2e386f7281a061a6a7cf9f19aa0fc47d846f78dee05ac37c4d479a32106c7984d2b9f5a107420c8d2e98471c0433f86a718461234380867f0d4e04ec36791910b8e17342ff95990dee1be4a17914b02d6061c29d80e901b622d2611c7010cfe34ac37c85c7184534ce63c841b19a134b6671841b1b5d34ae380867f0d4e04ec28886cf0b8e1bdc0b58b9b030e03a479d87010a22464436786010cfe1a9c09d85c70dee05ac0c380730da606dc065814d173632f43808f051a5a363479581291a5534b60f18ea29a570ed40014c519b2e338c6a78d471af6048c6284d29870600b2683c5a70af2523a680c3870ad1129e23784a7260933b6189820328cd0046022801099a708ec667c18f035d32ae1dd87d8994f196424745618bb21744221426f846a091c21d400d8ede1f040064233831a09bc0248561202a08cc1e79408918b0a8c186866511892116197830d108931c631094a2986f008c61b4c63832a0752630c95b128e55844b74c59a2d22fa41d340b3816611aa62bc50521761734a174c558cee19cc33a8a2898a7037403b4c5185820a2a626cc4d190e035c63e4c4d81aa034c6b04c45a6ba05f40bc8c4181b601da61ec197044230de01082aa986701240f78076983f18bc829904a982306440da4c0d85461c7e189871e93cb183c306860913c9302e4fd844f13c5204622789a0895712ac408855a844b08942aa89b298131a0cad94bf594d20f9e1f38a4e938b173c2e389c497e700d4019802f19550b1633b82c497db43c48774be9805200ac155459d8aaa0ee42ce4be38cca0c54a364be18562) (ReplayFast.packedGroup 6 0x2c063c780031bf11db60d881a4897730440da84598aa2196a1f2d24f21890ed60ed936f1d210e061da83bd1e510b3e0f181e71d4106c602b870109be1a5434f869b16ba0b3c22c83811b1235f435b8d851b1634f46c18b6d212e03940f3803f092a11ac23483e1014e027c31181b11d0a35ac3b680cf055a337c6bf8045167e0ca21c0c4bb0d6e37cc77b8efb1e062ff409f83b9212e03943a3849508d61eec1f080a7070206c41f244bb8976054c84b8c4c89771adc24a845d097603942358469014e027c3118e8502b20ca459f9351110912ee6fd8f25218a2fa485d8e9b044e07a41608ec888b30b3c5ae80570d36355435b8e5f1b9a39947fa8bb51cb611ac84b813f07720f8405384950e8e06c43dd8e3f0aaa0e02167cb5d00ae1a5434f84db0d36323422c82cf1b16360c06b8d3d007e079c09683eba48212ea167c2cf02a62c02167c12d092a2c0423d82cf04964da474893c718fa38bc79f8f2f07d63ca263ec0d7077a379c3c7874327f2370222ccd5508b2054c6424459892a11ec22590191c9e0b3c63e818d278e434422c8dcd1cb6397407892e696bb015c38086950d3e1a6c35b8375252a0c5c94d8b5d1df6323672a8c899afa035ca138df298f737cc7498f031c4e00fc0f283bd16a12d7694a8c7b16ba397c626824b06520be46b14b5d83224a5463e8c89221e2c065ae80d7077a079c5804c898322092c9b481b506523a4426282f9249e42dc83380d7077a1e3c44890a698fb31f41258d55190b0abc72b4c7da6d206d4262924f031131ee94a82cf17d23a6a626c3591e192fa61588d8496bb0d6478a4b018f1e0d646fa42cf859e035c5808b251ae6509c6f24b25877a079c6b5878f1bb52c0652182b11b15290e06b83bd14860ac469e4a43825a4a8c25d4557a5c2159419485c70b9a173c45a82f91b3e5522167ce3f056235520c4ccf703c1015e34a869b00ae0b3c0e981890aae1a6c34a81d30d3e0694521900d215d290e7038d931ec23d5c7548b01197d155e34d86950e02074c34f855702b2425c391455782a6155a391cd931e920acc75441d38d6e4fec0e991ef0912055a0e9d3fb034b12340ab4189859e015c38084df0d2a136c34d86b71d06143c244848d215e15a46b78b5d034a06240f591c126f2314c32d872303d606544f480490d6e54845218235048e0a442f0934903a62c5c1b7951894870ca41548b248313143c0c487239486078c1ac8d9d1c1e331457c8f6c834b04b43914189825a062411181a5056236d20d2c1e3056235146268da91aee00fc1dc924503492d760a98b5d1ae20abc7584b5d86b20ac46ce4b25852a0ca4302908d211e217c58b853a831304b414a83290c0a423490b83450cae423c8088b251c3632546f78e131c2e034c0c482bd279d2c961ab8f8b025a3b7c6648f830582062406993ce94870ab47bb491781c60a3ca578dd100ed1db601985550772245a391cde31ae232b475b8ec1007e03c406983b903ce1c9a32ccbe90715155e8f291ae859f015c34a869f0d361adc2ab850f0912123485791ef059d155e02b855702ad15de73e878f1ba9155e26f869b0d6e038c9fd91c12992155a2b7c6b70cb6423cadb85e08aaf137c07191c10d361a7c34a84db09aa12542b4865922d2155c7378dcf1aae39ac73690af1c9e03c42bb45578aae34ec1588dc88aaf048c2ab856f1aa2392472380f1215e15de1f092e68adf0ac46b38d531abe1554160856f1485155e6ae82b11c89135694a82cf9ac239bc1588e4880af1c0426f86950d3e136c34d868b0d6e3a0c244848d23de015c26a855703b6474462982cf238604fc2bb81e519fe36c465445779a4236c4660455781ae35bc2ab8b25076a15dc69f8c931c9e000a2bbc3b501ae048400185768aaf035c6b7812d0aae0ed4001857718f60ac46474577807e1e3c3918063191231fc3fc87bf0aaa166c1be888b0ada0d8c1d38c848aaf15a428784fb0aee115c1de8a890aae2a022bbcc7d01ae1e3c2bb8c8289ab1adc244848d23de054c07191c109aa076c5ae90332836482a26ac0e32382035c6b784d5164a0ed43b68d3f1bd2370c727804116a11db601f81210f1e1c8c6ca8d6d1aea1db46c74b259b223d648658e0489ab35bc59283b509aa32341ac8dde993f010c0208dec9937010401e8ce6991b0ac46a044d5825a035c26a4b259ede2c9263ecd4305623782592c0d71b361e3c88240578ad2143c59280571c9639c40f28e4080af112c73e8c7d00ae327c64d4c7d889639f47628c7d1c9e32343c78ca2964b054c5928d511ab20ab46ab476d8eda48127b7c3bd06b23dba905c0770cb652bc6e8c01d0555328e0018dd09937326c72280d50005327e06a84591946327c2aa8a80a40b0c640d251f3a3e6163c18d8ae8a3e70c6c5704e4b83c6079c72551efa73a07c4aa9945099cb00fc67251c1809207ac03b4e838e0247040ac91e502ad390e2258e7d077a0ebc9fe8e82964b2c9415782b11c85479622e86b7048a0a5492783290c4a09a490b94a9164147468e88d9503ca35b28e8c1e303ce35ca6a0c2ad1a8147068e08156a38738240f28ddc859f078c0f382cf044e37928e0c701235e0562882c2af0562377a65dc1db220a32ea8d7c245052a53d4194862503d608641a2828c99e337e41f68dfa81274e7c049807b19e1325ea159247192d)) (q (ReplayFast.packedGroup 6 0x34266924f238a125423b8c95008a021458a82170bfe0f8406c86eb0dde578c2ef83cd018a0a149b481cf0ad60eac96684d50a3a3c946448a4316491476626855c89ab3e8c26a44cd80ae3e5410b808b2a42015c38685111fca1bac00686b70d96313424a845d08ee11e4a088b91192a14ec1f083cd2bc6178421584e100ea334c2b59271233e15da10bc05701161c342888fe50dd61bbc0068217010a036492791c50bfe125423b8c950992011424a8b1508ee0f84af185df079a03141429369039e15ac1d592cd0a3a35548b18e7b1baa22cc73f421780ae022c375800d0d6e54847ca870d0a223f94365849508ba4fdc23b847928222e4464a853b079a13842f08067162a064c4aa408b80ae0b8410b8045099a027c053850f07c2003402b86b70e1a47142ff8b1b092a11746478477162a188c1e68c950bc2578c0458193194213847ec858b00ea047493885779f4615767948f2f1b164f447174217aa42133400680570e1a47142ff83250a1e125423b845d1636027c05286b709c2019c58a82170a1e125423b80a7192a11742ae80a708ee325423d850f16361adc270857700ea406496685af0c3a3f649b48cd3245e162a2bbc0a708ee32542878b1b013e029435b86d909c2019c58a8577042f11a431193df042e4a922bbcce52bc6431466e900f1cf215da1f5c0d7007e04841f545779c9e15da64acfbf09c1133602b84cd2bd6493a647c0d9010a3ffc9334c61894a03d43ef49a5a6d2400c80f49559caa373472689a51aa9147628e8d54920f00fc64d45778e4e1e3c0798dbe8a3b40648688576899b015c386800d0d6e1474448861d099922462d685a703ea545a2aec6d90ab913362888fe508ba133228ec0570e1a00348c595211fca1472266c4cd0adf11dc24a451d92de142c4788946899b4b245c886cb02b11026311844508820f541d34277807e327a0c4c41f1eb501669e3844107bd003602c80a7013e0dd418b86b703121baca54848b0dce196c0cb805707121bbc006838308120fec1ff84cf04ee011417f802d01de0dd426685370a6a469c93d919f1f4613549dd8d8a89ab035c79c44cda4ce50fc448427780b2062402b952107120dd413b84990a1632cc4b7860d262909de26788908313015c170818883c3228431287e08313003402c809f07fe029405383890916123402b86d9099e1c348e28325031213747df81e1114205e47e193a502f2499c2ae41e186ea0c5c35b86ed0dd252a432d819704425414448418986ea0c5c35b84e10d0e29cc04384cd18220cac3768ae7295230f4133950504ee3182006c6b706ea0c5c24581890dce196c02c86eb2952065c20483fb013e0ffc05280a70712015c38691c5064a088417086b706ea0c5c24586e70cb6304437586ef099e003403a84dd280216bc28e85372a42469c13c919f09aa458c0f0451d86ea2242006c4e10a3a14d429884af24ce49ec00690c5120d003612f91c10ade03bc00689551a75003627084991c9e3b0c07e8dd71ba6372c006874085ff4f4c14a418980b20294053838906ea0c5c24580570d6e062426e868714e6021c2668c1106561bb457394a905fe30f4a81826704ee0b84630c1fd0b1a31820c4c0590712122c246805709c201d409e85af014e0e2403a81b707060622483d0d51aa92246285896b0cde142c483896e831304740338075013e0ffc05280a70e1a3efc8e28325112222840bc8fc3274a499c647862503ae062426a4c8f91421f840eb90c503c1224680c8375062e1adc37686e92952196c0cb822104ee00b413d84d519ea03bc6aa8e4319ee1c9a2aed0c5191d016602b95eb00b1021ea1f8687114215e42664059a49e4a5402c848b00ae021c2ae80cb01c64b2424c90a721be22422aec375062e1adca03855d19022e42043c05700b2021c07180cb249e4a5424686d9191e1bbc0718071271237dc7618daa991f352c5c290a6810f122c24680870e1932361ba83170496094411e85652319321635b86e905f2196a4aacd5b2272355c15f895499031b9430e86230dd64b3468384cc8edb1b9494d40879fca021a1f2d1ad208d021e1ba83170d6e02a40ac9021280e008404383250d96411c2f086e52832196a02cc05700b20f9228ec1db20c632ea02cd29503b60dd418b86b70e1a14747f28059250e16bc2d68e3f0aba18740f18b912712395202cc0591cca07849b4900687cb0f942468057252a1c3435e851d1aaa39846e68e5f027e1e3c22b87490ffa140228ec70d1fca038c88e851c87cb015c1f280cb08d61c347f2924f223a43121f2c0cb08d6015c065870d0a3a3f941f2451d8e1a4fec7f29047280d001e003851d0ed931360938d8895f3048c6ab476d806a1c9439883f12826002c8c941b18702440a02bc1b1201a015a28ec73125b5015e3b681b100ae1a7c34d8c7d15f235f477b8df31e06393c09f83b9007e1d1c3c7851d076a3a4a57cc05703621db457c4be988960e047f9878f1602324257cc69b0d3e2d7463e87010d2a1adc0ab815517d2313464084891e4a118c235841700e6019406f8b2b06ae2be417c83290446400c04992890e5a438c64b8cfd0562337a57ccf211bee3c6457c8d8098fb032c2358c76989b43fc6aa8e5b1c463734732846b1c9e03cc01f83b928b92fa6225838118ee43fc6408ff3025a2c025aec3b5059d) (q (ReplayFast.packedGroup 6 0x1bfc5398c3d02ce1784460906d08d21b92460c2950db24574372cb79052a352c2d58ec3025232446748dc11b6249e2043c70d0d1e11dc34380f727ce144404381a998064714acc8494810f1a3c23b868722da00345af81db0e1a3f94a81829501ee4f9c24c8511030a04ec35b86d9029a1b2c192845d092a29cc04386ed02ce30f42f081a900ae4844077846916f20a5446086e521b6352c01e8d168353076c14a86d90af2457489e9599208e06a48349419120e03bc4d28b799bf63b0c6c249a5852a1b94460cd8b278237fa372c3bd21b6352c6a785aa8d1f473400642ad9d423c541568f028b8b17146b9878f1bc903de07b88a901ee003434785110e1a136c919468f81ee0034347869b02723e5a347c00d027603dc0c386b71d7e4b24a0884b90d1e4bdc22e929b09291a3e37f85d12b4503de023800d027605fc0c2816502c6228407b869b1612418427088d920c6169c2889503287e4acc7ec88c103a62c0a2d5cf011c4e343493b8efe81ef00340b281630d6e03dc34a95af0ba23ec21b9cd131af632da0e9c44717e9065e548817f061605344bf89ef0c5e20d438c8ca31942211421040f7801a05940b1870d1fca1a3c288845d01ee1bfc34391cc81ef05940b188a1008e04ec35b85d70dca1894ab992ef022e11dc5398b5f2832410c0fe400dac2a003201cc02d162a0dca006c00d007222a40068039096603dc75c813711221b9c0cb86ef134a4c7c38081d329921adc0b785370b56152c7a54b3597ea302c585c30d299916ae0da8fcd026e22444d283a90506514495980470b56143c4618b64923b0ee41d98f929187302c5fa832f13de00d478c40f7801a04dc01c84b301ee224634d84e084972794548862f106a1c648aa830b048e08d42f08ca30782453c6508421040e0b8a07bc00d00721b9c37584b3032e1bbc1258701115235bc2b484b3026e1adc0b7853728e6045c23e80f725de12542e485db1186143c2318b7302a60ca412b8b0b051a27bc5bc8b3518411ba60ab815901460ca22d5c49502ae056458a809d0651111e4228c0a8497003401c84b31d71065e09b86b706ea0c5c27092ef0d363bc201cc91d001a092c0cb8039026e1a6c9bb81f50b5e405423b8c82807300341258197123a2694a64803909b6224201cc00d026e045c8f4800d08fa03bc013891d0496065c4d294c90dd21bb435b816d0072326c448844728a247bc2ec8be700e6112423493950b562db46a78bfc832f04dc1ba8197062e136c80a4b659aca397a584c69b1055092e450891d001a04dc35b824b1122136cad785d11e9506c60d88d851e5a32b471648918e1a2244644424b801a04dc1ba848b062e092c08c84b72b45092e246891d04960e240ab8159161205ea125c375062e122c246891d0d6e055c0ac824b036a12ec3728b649613092c927491d97be2474771472396121c8c6ce82b11d612f7e5ef8b1b08ba003409b86b7092a4bbc80e4c5b82ae09140ac4bdf923a00340cb813709c212e41ba83170d6e4bbc246943f02ae323c0bd811297834eec6d54b098e460abc1568d7090172c242e2880b1d552c2618d8afa94e3299c52e8a712ba22962581cd851df60ac474d4afb96062c2457d419786ea0c5c245848d026e1adc37686e9202a196c97784b70e5e05b41a3959302ae0564386808b186e0aac94a86cb032e11042f094a907bd247600681370d6e136c34a891d2b5e28162e892f093df0f9c605884517820cbc02180411db9102e287841308160294234442193ce27bc502842113e92f061f38c0b19f22a4464f9260923b1a6c65484db001a04dc37690150caa17649cb95ff092a143c97a9395087e24745ef8bc117522de46338c5b03ca003c656c04316a124762f78cad12392d460938b50995b33e42a6855102320d241a381d91662327a654c69509b6003409b86b706ea0c5c9784ca38cca57da650ca6714ba29642108a629407280c50286670af5327e1f38c0b287a04b470c92dc97c3302c5f083e69937010c020803d1a092f86a1e830d065e2f847574a83a73a07c411f91ad0cb511c62388593153e113c5414c93847e0a52644cfe50a2206dc24a807526112246448918a99071ba435b854b0cb606443868fe50bf2521263fc031006a00bc6414459a8a24a2422c4c0f83da318a5e8cfa7075a3e72592c04319d52be67278af91a75262e408898a9647010c01f8e16960f14ec9e4942e948716bc93d807521e51db6045838a8cb30dd418b94092355031e090812d192637747028e09044a380a046c0dd18a60a3c06080c7004a02341d395c887e30dd418b86b7281219643b685e0800f0fc4003497f806200cc0178c7e8d1f3efc4bf447187ce19843478853109a203c38c94b508e22ba24bfc2950c4a1bfc34384e080af53249b88ffa801b015c288800d02ad25f618b825316463004607822517a1015e02b870c92f70b74285495587ce142c459c9571e1e251a28ec51d12fa164c4bd4779875e1de22bbc5771ea2384c1608ede8aef15dc70382bd1bdd15de15f82c31da513564b084d512d915769d38537271514762cb897e89ab13f44bb44cd9a9a089c6e244c99b46089c70943ab92c2256c4a589770bd2483210bc45712c1073e07d8b068117153c891400d80ae1c34288800d011604f4985408b8116133406c84c900ae022c3868fe50a22) (ReplayFast.packedGroup 6 0x1bbc37585370a6a04ec4488059032e04e4080824b075207240fe9369107907f60b49369050605fc45f81fd0606449c1828dfd14d630442ef89fc83fb088426281d28393003407b801302d21bbc37386eb0a6e14d409d889100b2065c09c81010496061435b81fd00923fc415694af0512072410d8b150116159c01642ad83b215440ca929b0ad21b9415691f3078b0f146fa41fd83fa2d7c45f883daa72447a372c2ad23e609366fa82271afd092e00680f700261bbc37585370a6a04ec4488059032e04e4080818502d2470414a829d051a52bc0f885cf0aca08841669471045e0c6c18c8992845f380c7a382c31da1088651b8a0d131a33b451f41ab931628dc51f822f142904060b4818502760c2c0a68329224e040410c81ab051104060c28469052a076408081a9033606d4262890683530a545814101852a06a42628cf90202066c0d34101852a07f40808b5e83530a540c28469036a07f45af90db020322fc1668ef5059a0ccc6f98d7d18f604044524197801a41740094059801a04ec0098535112214dc37586e70dde05a40c280f702fe1adc7f2950708d20ea41108059032e053c053845d049606a40e9824c849f093c94c424d907a36146fd88871df5092e23493fb17c21c8a02cc14d00b108860b49209041e06ae8e08bd6832f4eb42348fe50d6e06a40cb825302ba3fdc287848d11860fc20cbc4691fca470414d81f10dca1db45f989ef0441016629a853707520614234852f2a0e05a40bf86b702a2065c02c41a9a0064b840d581ad2536506c1554059a1b601647968d851e7237ec77d83b32191016686d920908ba0c2c7f28223035208e41268ff70bc23a4463a80930e5a438c1258059200613140d5929b09773a9c155424b9a223c6c3e58e2a835308ec8dc81d2832f054422e830b075211a47f2813b02fe133c8e0823f046a0a3497089e5032e10341ba929b053e06a2110c5770397273c4228a0c835306a402cc059010f021c4ef832d13ad021e422833314250166651886310ce203c38e8361059a273c4228a671236283a009c00d030a03dc35b80870d36136c34a81392a0a092c009862327be4d440b380590a9a5244a648b5f039612ec19489a508d6143c0ae92c5013e08824d2d4910c46111458b83290acf54e404b44bb801a061426d869526a24f7c0b380590d365324a488b5f0396541498b81b90c4604e425d814d014e4aa42358444897752442a6800d27be059c19593510c4654140c2817f0d6e094c18581510476111423585670c0634b42f0829f03fe12ec1af87ad0f521e0c3cc82f113be183c13144bba102328a11dc5cd29c5016635b8c59081253ec2354013810e1a5426d869b0d6e004c30e951905320e8c1b8808a80270034043818508d2092c34a84db0d3603dc36c83a900b2004c11d814f191e26947168d1300fe12ea4d2cd4b0b560abc7888f131c5249dc68744bb9a963cd47168f2d1bf63bec79b812924d508ee0c284692a0a05fc11d8167068e0574287848d03a60fc686d8f2484771bfc2eb83050dfe171ca82818508d21adc0ae850f091212342b184bb166a1c8a009c059010e136c006824b0d2a541409c869b01ee05fca8383f106561bb4009850f091a400c41e4013a84a0574053845d013a1adc009824f047617841b683df08f61252009c13909b64b8400943f18dfe171c2eb83f104b101660068087030a11a412586952a0a04e434d80f702760c2c0a8814d00b20ca41a39127053231140ec92b903fa066c483c1a70aee23066fd82271b09069e60581a711370b341998ef4834f262c10088ed0efa218c6518a21089e286202cc00d02a21174a12814d010e136c1d4818508d2092c09c86950d3603dc09d86b72a0e226c3768167034e400c26292e10bfa4a6c1c382391fee178461b8058834f04ec0c283a902a20534a83889b06560c2ca82846902fe2304126913716be069c41e840d2b0634b414f83750351230641e92d115a9226e23495050dfe31140be85c70bae4ae40628257004a01e40f481ad0716230c2bb8ccd044e35240918d928497021c34a9505001a04e426d869b030a03dc09d86b723820a5414d94c92a0e07c4970824b00264f7c0b38c59081253ec8574013aa0e54140c2817f08d2004c19586e5107b074c4f28a910c5e20f438e88350e3220dc81c835f255a0c34538476d89161db2372c50f1705004e37f801307e3323c0be424b810e1a54a82800d052a1a6c0c2829b03e24b8409d91c1299204e426d80f70d6e0544123823508ba0fc4125862327be17840b383cd215e1022125c00d02a21174a1281852a0a0a6c0f8814d052a091c1859507027647040bf86b7099e0ea423486e506561bb4125840d06ea4a6c14f81a88dcb54144f2814d02a205f437f81970baa226a1f8c0870d3600340c2813b2382532434a84db08960fc49ef816708110fc6225800d02a2021c34a9505029a0a54a83817f07e210340e943f1810e1a54a82869b001a061409d91c129920a54a83813902a2117411a8247029a0c2c14d81f125c2136c0bf86b706ea4a6c1f8829f2af656bc19581a986be1eb43d4910910361e6438c81a9255a280a0d4d59d255a29c2043c0f70e1a144434784770d0e4f9c0d4800d030a03dc347868727ce04ec0438c330e1a3f94a81829508ee144435b86d9029a1b2c1928c8108ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c437a80ed165630dc16f808b048e08d45e994d8878b032c0398223001a1adc37c85c70bae174432d869502de037412b941905be03bc0fe8bc107891a5e2d180768d2b4bc40ba468f80ee096c5a0825703ea1a920d5c1ab0912123474c865a835711740d5421d85fa087c10e8d2c8cbf0f3484445c588f213c22bbcfff02ed0f4e1e9808e8acf30cc13e80ec88e311c42854561879e34a401c4557860237f20e7c6570caa073a266c66f0ce219b451444c992c2113c4b1442184d60a6a208c03f164906360c689e887e3091c81243e596ba3a4c0f28f02878b32746aa8e2320e649e21c0d013176e353c5b343739f862c6a1b8c1f918a50dbe979856085b70f349be42d98d6e0d1c3b642ad83d6318a144ca9d089e2a02126c97112de25ac4b1865f0a15092e2e691ec8473171caad4013962a004a110c5970b262a320fecc4d15f1072e11c91dc83574a6c20641a7a44213820cbc23d29523232080c6b7299254641b7857e81ef180c20840979e3e0d5c731405983f2521a02bc60b155d0036b0a800d09b63b8c0804013abda00b2006c0590026003409d86b71122065c3478139030e42e403980f729920404244929d032a069ca9c809700ad069ea5781d081ef003409d80130d1e061c07080db01d2032c0328073217204e434a81971122016407b817f0d6e04042878489091a2cac8d68569034e102437783f1235a069c31181ab295e410c74881cb03fa0e0463a8cf107da1e3c6c141cb878a09320d5d5390fc2075c88f81ca834f0ea41f881ab0ef252bc8218e91034e17120fec31b0632267a049c13b0125069e8f981a683570f9c18681a7a1f23a520cbc00d0276224402c80130d6e0404244848d029e400c9d695eb0d2a061c85c865b00e64a241294101801a04ec02c80130127061c070815c80b3004c07b800d027605440c3845d00e603a406d80590c46024c23b84db0a6256143868445227a20a47f283d514e612541f2838a81270164311800d0276004c0c380db01d20194039815108ba42e40a680f70d6e224496486950272024c0cb832907e24a6c08082a9054e0bf41e683831d3d065e049800d0276004c0c380db01d2032c0a680f704463f1c16689568127003409d8013030e4b2409c869500b2188c06d80e902a211740a680f70d6e024c1948197079a4b442068443011e122c94d82a90d2d065e09d818725921a5409c83291122188c06d806500e6117435b86d902022c8424a8b3f208a1bbc09d818701b603a406590b91fbe0e042d58d4b05b20b6c5804101a5360aa415382fd235a2c5c04786591a0200b2049c00d002601640a8814d01ee0c843118417044604ec0c392c90272224406d80e9019642e40bf8fdf01261cc4396874521c6065c37792090202072a0cbc6d90b56352ca1582d91a2d04061668d7d027e37ca02cc00d0276004c0c380e900e642e407b80590d3641842d78fe5064a4c3c5bc869b12a90166006813b0026061c074807302a2117485c8059032e040423b8a73235a2c0a080c19700b2003409d8013030e036c074807302a242e40a680f725921a5409c810108ba1adc0d381ab235a4a6c1f841ab8d6e15a42ab929a834f06dc581419780b2003409d8013030e036c074807302a2117485c814d01ee05fc35b86d9032e11dc26d86870e1a0c945398495235a411c3b68b872572069ca8c84af0a160b742d541a78e1a11dc22e8a73235a411c24a83750d0e15e463193e7050e1bbc4f281a71dea0b340d589d51302274489289c8835721145089315141d069e4a481a713aa260447889d0834f21144a8419780b2003409d8013030e036c03990b9029a0544964813902020ca4a8c81970c4a0d143f041978276061c96481390652036c074806508ba42e4185817f0db2065c19586ef190a16ac245840d059a262c83f8a3e832f449c0cb853b1b3e121482283db07ba0aa401641978db256bc2d592b9034e0ac46a54059801a04ec009818701b603a4065807302a2117485c814d061603dc0bf86b7099e088c7f283210e1a136c34a81012a32016419586ef0dda50940cb8b231f8e06ac0d4820f050e318c7fb929b17e633345ae812303fa24745e841fd8e4a1e3c3988c871a9a2ec467041ab898a46e4206823b25124a6a0d4c1ab035107261e791b883574aac42285e7194106a6210866513c627c44f6908713c1065e006815102fe03dc009830b029a04ec85c818700e603a406d83211fca1c3426d81012a32016437786ed06561a5422e86b70db20d2c107828718c64a6c20683e7032e0b342d54197947e231c3d4835e80b33f941118059032e1bac90481d70aee06a44a78f1c8353179c6518863101e543c4e7419783c2075c1b940599fca1c3402c86eb0a76482423c91cb03a501660f095af2572074a009c0f7001a04ec35b8185002605a437786e70dd614dc29a889100b21534a4894c92a3247342348b5f238207a480891a7074604e40e6856906e2022ca838101060a07fc2e7840b20be0fc4605860f113606aa080c15120150166006813b002614d444885370dd61bbc0c280f700b2065c09c8469020207240d485771fee1c8a0d4c5350a6e04e429784cf035252bc0fe41a984420c0c89383050b9e06a48d68c1100d252141c38dfc8443133c0fec4cd099207f418d82ef194107f66ce82271c1d072600680f70026) (ReplayFast.packedGroup 6 0xb34a1e415b89be19fc001800d02b650dc85c807322821a848a8415b812644fc0a7867f091a000c00695bd030a05940b4816b0dee4024913815b1c3a3e7c7d48cd51b6e3cec1d6917b0f1e076c14d415b82fe074a049c00301260562061c00d244e030c801924f1d7205d2061cfa3232e3ed2049d1cd0006056400180c3012504e6472892909fa242a061c4df0cfe000c00695bd2012030c0b5834702b604e40d8c0e3206601a412d413988c6003479d83e7061a3c5a061c67f001a56f400192272012056426f81850186040612d80690535030e2318b351e75028e1388fd2811f48a4194400381861444061800301460034080808f0a0e085c31192cb25921adc64a938d048e557c3258138811f0404061800302a2028c246848928621adc0a991e9011e290c96686851506476464a408f98e6064496592c9001a32540d3808f0446400c12f90fb1ad23e8c7da914324da44420c8c06709c1040600180c301461234a18800d0a6e05440c8810102e6003485e84cf192a069ca83900320123e8c7da8a910cd211c20c8c52f156a4b340c890bd06924fa2080d2cb192a069c12382350c4a0d24146810102ea075409b931e832314dc246848925961adc52192cd0ad642f430e8ffb03220d1c25d81b08007030c288800d0146030c9659431091a1224964850702a2054c13b841123d214ec9e48623087207f4966800283fb42f43428ffb0b160be413e934926e1000e81581fd18ee304c35b83df2a32439c379865b036215a41f2851d078a336c0018fa488234b2c006817307bf399c7188c7720562e146d5427781860544051943102a6123424483df23d2003463b92cb2056104496690bd1ff60be413b441183fa31dc7338f251e0a2d745f443df81463ae40618151014650c40a98c77001a05d41a382778652088c31940c38146030c8e681cba596055c62d94f4827310dc2da40c38146030c8e68b1b0d0a1bc435b92cd02ae323492781388187072c05192c9001a50dc061852b042e4252061c0a303964b24006943702ae117435b853b018642520e5c00d2012072c0ab855d0271072e05191cc8363072c8d6410babc23d12061d24f274e094410788b0811f1adc14e829b048e08d4312808f23d2073c2f040a38cfe003426f80a3018606c4a55955f02162e6c14a906b06521fcc28886a5223a055a085c67f014600340d894ab2abe030c35b810b249e507c0ab84890a220ca417c8cb4821719fc051800d036252acaaf80c30d6e09dc08584890a2203b432d410b8cfe0034a55955f082e042c09cc00d2129042e33f86b702720534a1b832901d20be494d810b1972345440292688217042c65b880524d2344a085cd19021632f2144c0dd04b509de32b865506de11ac949949900ca1a949a38b2a842f499c29d850702ae036c58341b1801a028c29d8c57018619fc2838d9f08ba175442386f901db0be419440c38146137c33f800d0d6e0c8406194ab0c46557c0768247048a42e48578157091a06c41b78bd3008a03745a440ed8cfe028c00680c32956557c26f828907be12340a980ed008a10bc21c8c7723d2104405b827d00ee09dc0ed82170b02399c7188447078b38746db90e70f1d085e63b8f3b04ee31fc0fe82172046255c3a382cd1c1604fc6cb40ed87be054c05180c3051219fc00694ab2abe188c11184df23d21044107828701da11ac065863281db03b42b383c48823028c190867f001a030ca55906487bf028c06182890cfe0034a55955f0c460c9c19084df0d6e1174374815704a208f4458834b22ae0a1c03b81ef078b2bd435242898cfe0034a55955f0642137c0a6943700e603a406d834b0c4619fc107828722820b7c80b92ff0476407c3228ff68187028c26f853b08f2141c24a8d9f07ba0f6c06190b918b5030e33f800d064e0c8414486e901864252144c14d286e08eca0793f50d4906c611a823f0bc24764219834b0fe60a3c13584150d49028e33f800d2012028c0d8816b02e60a5484a41b181460034ade867f2012137c35b86f90b8e17441e283df008a05a49c5816f018a01dc12d81570046076c244848d0cb65214231800d217a0ea4185904304ee06c42c686a116ca0a2460541b188c631dc0d88e6687bf0034051867f0df2174426f86b70d2a19fc37c85c71fa217542eb90bd2b7a118c804830b029a05440b2808f052a0ca4893904505522efc14f8b2106ea104460583df0b1a12ac009828985125594408898b2242266a255d0ad117d0f7e352915305960f7a208c295118237ec78e82c31d910f7e14a8cf9051212ac31943c58cfe003437c85d70b8e42f480495bd030a01cc7e884df06524504893904505524a0ca428117091a05d49c58156814714bc33f800d2b7a1adca8380a3078a05ac0b981710dea10440a9809d04a208f422e85e107be11ec04544118446118c26f867f001a1adc0ab8489091a022c1d184111866162c15581f918e618ca155c077283616a400e82ab17391046208846318e6088c33f86a51ad245043f981db036338c40d884478ef22d446c643c58cfe003480495bd09be1be42e385d7078a01149c5868e878b0034ade867f0df217442eb85c72a0e402426f86b70d2a137c0bf814d0d1e118c03488d30536111c79d40a3864e541c00695bd08c614bc26f867f0d6e01cc032818501461ba424483c502e6)) (q (ReplayFast.packedGroup 6 0x6da112cbdb285d06b60d692e08397297c27e8a6c83634bec317419795262a3a04ecf3f088632e2046cc9d1c7e396c72b82251cc9004e1868a588007000c75c80128007004c09b800d00061adc33f8a0522e9004e0d8850f032e004c006800323760234238809d0362004c0cb81cf001a000c25591bb075213ec2678c9508fa092412286d0836306c40cb84710395065e238800d013a09340a981b1032d09362388013013a003400191bb259209347ee827706e60ffc58d437386e64e9213bc471013a004c1269431000600347ee864d09e246ec204924f1e821b5426a424d88e2004c245800d000646ec13b84cf098a0932245c47125921194009800d09923cea23ec101091511c6238800d00063fbc948809c88e300340018fef013a19fc64791bb0752004c7f7810112c5073e20184628363004c04e819181c250da080cd2b2af23eb2009c09d001a000c95d8013032253c4080419183620b82080c00d020243c40808013001a000c95d809d0d6e05dc0bc8045271602141a381cf0c460f340c890d3065106c604e81010006003495d8fef271605da0d3c0d11a3104068e68003001a027409d92bb0cfe1dcc0d8909e8027003400192bb013a0404238801302a6069c0cbd45521e1004e2388101001a000c95d809d23761adc22e92c908fa4e2c042924f1fba188c0ac87bd0c9e193458d823d087603ec009819688fb000c0bb8471a39a04060068003013a19fc7f78c8f020205da223c0d30129096e57d8665069d027604e850f08e10276223825b001a000c8dd809d011b508c857840904e20a54910808c813b0034001825b088e02748dd847128621234966847d192912ae051916f1fa511f68018410888f0274a188447001a11f2245c96912ce4d344b2448981aa3cea20ac78f1a9e382a205c40b0df5096e04e800d00064aec0d3809d001a096c223841488fb31dc7338d8d170a38c212dc4710a22000c006809d239a4aec96481a708d631dc65e8d8d1c62399c09380f304b511c60ab8447813a4732205c6fd0c9e48521a7c5e71d8e57da16cc3fd02bd0aae093812d1b2d096e03e93830302088c3af825b065107f6889923e835301cc95980c2813b003400191bb0cfe3fbc8ba809d0baa171c287840b2af60e24a0792830d49027635b8003001a45d42e8867f013a122432d85d509f206a40fe815523f60be48bb867f069d07f604e8003001a45d42e881a90bae171c8dd867f0d6e0544244865b091a137ca1b90b900e609648a091ad0ad616a20d4c09d0d6e000c00691750ba219fc244865b09f63fbc26f91fb068e4bc461b8511020205dc2bb80dd08c607f479d410189be19fc001800d23f60d1c7f7917702fe0614080846303a63cea04ec4df0006003404e849508fa045c7f791bb075206a40ab943701ce427a0d4c003001a47ec8ba85c70d9e509419591771fde46ec267834702ae05740bf830b03a606a204ec67f000600348ba85d10d6e4a6ca12917723f602740ae82f9069d027633f8003001a45d435b848b0b8e137c8fd91bb068e0b648a985a5013a0aaa221cf111d3a08947934433999e178220ac2e121e110467d184c91f69103e3b087b70a010f7e2b1851c802716b493d882b00d207bc0cc8012878b033c0698c7886df27fc4f884fd13c109de2d681f526e9096e175912c842f064c0e841918c0608f42f040ed823e04a47054087879a4bfa001c00301da0294053850f2136021c29d8623001a434c35b943703224a540ac8b1b042e557a0c8c00d0006434c043850f01da029c84d853b0cbe2bf4001808701da029c0c88c95014a50dc00692290aba42520c8c0870006426c006867f2abe03b405280a70a1e14ec31190d30d6e37c40c88159042f0ca422e82fb25890646043800301da003484d80a70a1e14ec869865f032215748988afc8323000c84d80870a7619fc07680a5001a37c426f83cd0c46110c025825b212903b6001850f0e0e000c84d80870a76003486986b70cfe557c28783cd02ae0574a1b8461237203b40d5415b8cae195459540f78c0603dc246840e810f000c00690d30a1e021c0b58347011f06440ac40878006021c006850f21a64734270815902ae04dc0538175011e1572061d1f92af5021e001850f001a030c33f900909be434c0ac815d02fe05ac0d892271e463c5c18d80868187137c33f8537018611a428790d308ba056c0b583470323055c053832882b7143c80486b70df24ae40a6855d0d29030e28780a5013b06140ab4093a8320ca4301821104ad006ea96850a8007024c00d81912592141c2468003001a421435b9455018650dc29d81550c46056c64a93fb046e027412491d923d2290c0e785e121f63e8c4058f8082b7030c00d92c9286e5154001800d21e1030e049801b000600348429431091a13ec29b815b02aa030c1a481fd034e3cea061c00d217a4b3406141fd86560d1c1a481fc82b7473400dc0930a0e085c29d86230cfe0034001815b02aa137c35b801b008a10dc04280d9249e096c8f481cf049e1d9a00dc0930a0e085c29d800302b6055484b84df0cfe122400686b706de196c84a80e304b606c4034801b122e442a10bc0930006056c0aa909709be19fc27d800d210a56f480481b1001a402479d821706560d1c0fe4217801a402479d8c0b244e2c2c1f341fd98160f9c4808a3f03ab) (ReplayFast.packedGroup 6 0x268a061c0931ffa1c3408084b70af205dc0a88c23032e36f202bc0170186136c26e809321421c3418584cf02f605fc02b816102ce11c425d850b05ba19ac42a8fca80af024c26d870d09ba015c25c868902fa3ff40368dbd047e4b847d1405789ba024c23b916d00ae06640be406d81f60a5202bc09302f611dc8b68b1d03e2236426e80e7238205fc26d90a10e1a12dc0b1858900ae06a4190827703a601b20d4c70d02020c2c14a832904320a342e385651f46142c5f7851c82f7136c386809302f606a40ab8245010a52ea0d4c0930356137462981f101ba47041b884db214212342b481a8835712e40d541a9812606a40d5c1791fc618ca0d4c4b70b123e8c31a850a82f7137423b817b035645b40ccc63304ee03ee1a183288187143cac984dd08ee136c00b8093061606a4073814d2382030c20692d1261e0e0c9e5824d008a314c0b0816703e2172c32780fb043a06640e445cb8b0a268a126c4db0126137498793cb0e1a093425c868908633e8c6de424d802e143c26d8093279610341c185cb0e1a137423b830b22da161412683a50652040413b89328353136c38684dd176610c406e837118a6470426286e90d12090c2c2938b03511ba602b90bf1f7638f45f78fbd09ca2b42218c177096e0404218427584ea3f4a1a8c29506420d42324c13b2171147651f8aad15523a3c4d3423b897214fc11d95a088632a9c50f82ff8c164f52139c27304d6162a133d5311f463e4212dc5e720ae2ca200bc093255e42bc1e680170bfe096ca1f90d309b61c2a12dc6b504b6099c13985e0802f10c404992af05fe50fc3848017215e03ac26d84dd238241b428e443181264abc17f8017215e0f34299817d085a10c405f864905291b967108e8d0dca38f2324d3e70c920fc217fc093255e105c85783e10dd20bfc03a8fbf24424e3c12292ed167a49a45b146e9801a1c2217fc093255e42bc075842120da005c17f84db0a3b3ff4262851c8b5f179c7638b2885ff024c95790fd01d61084836832b215e112c18582ff02fe054426d8477234a16bc6de8afb0bce0d7c3d687a9101e1c6431793d92266182c58242ff81264abc29980eb215e143c0bb827127d229e47cd887a802f024c85792af079a12cc25b80170d6a17fc193829505fe3faa12dc3270529005e04992af096e12cc85783cd04b6005c14a8feb09e30ca44a18308802f096c9818093215e4abc376943f0e1204dc02389b9097212dc9b380eb23822d0c1118247014e08d437893e3002e136c00d42ab8a1e42ba12dc093215e4abc1e684b30dda50fc3848137008e26e40f884b9096e4d9c07591c11686112c18595a5052a088c05382ab02c2112400b860709b63f6412d42ab812642bc95783cd096e12ccad28295064208d4053824704461bb4a1f8709026e011c4dc81f103b603ac8e08b431692105c1f086f127c6326c00b84f10dd225fc15583b3098254c40698cca8de32d245e68c4f18551bb625b84b3012642bc95783cd0df60a5437886b721fa1bb41f846f18df60a5419086f106a11bee1388fea8def0ca413b83508de35694319d07b0699024e04981510de2024c0a986328deb14d48dd46339cce18cc7188d8d18fa2e12319c3e10c651bce1b283ad072d1bc626d873701251bae0f281e71d22407c74946e999a249a469746d797e2559a2d7c477227e469436b4577aa6e15da2d3d2b9261e16bc2d381ef0b1515de6dd8ec31c3d12b62178896812715dc37484b31e863d04256809309e638c4272896c8393072419446e989b615dc70084dd1d86363228ec51d1b791b9692a8d388daf169c2d792b303de41b236ac0cf0301005606b80148d2b182c52b468f8a1e2d5a210c1eb0841197e0978b9687c717a41f145d3807a21aa2d2c47b2bd906be0f981ae831b07a40c6455d8a5e24aa27cc5332bb10b4e06982d289772a9c2278a8a802f34e466d8017152d08eea9b8c6e8127136c1708092835712c425c81768127024c0a685770976024c0a68093252615dc94883e1252a08ec21681aa8477024c9498577252a4a4429983e102ee12dc0d5ce67055613e2076c5d30bba1122049c1570aee15742bb8157012644fc07684b71e82169479d83ef197903b626e857702ae024c26d913f1e8236340768ec31c39024e0ab85770aba15dc0ab90d30cbe1a3c20685cb25a211741e9823b26ba05f425c84b7022206ac12680930ac108ee32f92d10aee434c23b91a507c24ae432285cb08ba08ec82a832905f2169425a865a84770d0c1438329203e08ec07b468f87c212bc0b485a48cbf15dc0ab865f0abb059c0b0855c8cbf430420b83e11b65191629a90928c67399c65e8d8d0e7e38c22dac533088212dc0bb45a98d0e54520bdc175096605ea045c4b90115169679d8d471b650f967918e01057e3c121dac3b507c9160629984408aef136c2b3c00d0e15158e03f8ba08abb3c146c68f23110e380227cce311b1a3cc49e88f2a89e333ec9348ca489773cec7188e671b1a12ae079848b81ae4eea076cd8d1c6232f4076927907de11f606a86d6843b087482244719b6e3e347b188871c39110ea02836b1635025e04b8f0084430dd418b81572952493a0cbc221032d0dce825905310810bf6acc85a11f850a462a7854d0bb21744ae3427785220a3c03b424d87064a6c15382a905fa0f4c01641b783e2))) (q (q (ReplayFast.packedGroup 6 0x1074923487397ea0cc41a8410f821e0b7a062c1d903ae008c03980c490d70cd433b90eb26752156198953c90934f0c2bc884890873024386483d82664bc2219d32903ea17ec21948298a5e4aec5e2870c903714dc408d0ef2845202e39e942a8f6f0b3416e8a2a8c2b19ec30a87b68deb0a8416686f48fc30cf40be959c8e5b163439647dd8b563bea3dec59305aa0ccc8c7863b23ed1ede0de833305420b34a3e47858cba548a3bcc67d10e51cb6262872c8eeb145485246138bea3f222bac61307221f5440d8425159e15d2146c5170d62184c14647738406081c4c3476da64618bc04883c12b511cfe859950e8e6f081c19e9264884310840fc94c88e5b2bec57f46e5a1da2b145864493a5e2193424945a3839a168ca50449d865a12722e5c3e9139915ce09a92f08ae318242c985730ae206e41c688d4893b197424e428d87221514237903712b21b943fa80ab03fe206c2e5828c8e47577c55847078f3a024a24ec2a5093a4cd22d3c59f0b4e46a224ec5b30e0a12743c889408dfb0cbc5c946fb8cc2534a37bd5712235126e2ee87f485eb0a9416a8b7a85a30a8416842f385e60bd215dd4e10576126a324c5fb0c911bd633e81bd066642d42ba46f188da1242376ca2f0dd70b34a1646e98c9e1a9a372c3cb20624c12324c389290919162c683728c6b1e1441146339ef638442508f7e8b130cd42c445dd8bd21dd22e5c1b90ae916d62c98bee87bf0e1c1ef45a7a34e400a2cecc190449162633294608aef145c550435d91d60b341ae45058c9e1a9221ec50508790b3e16786eb1e05041e2858fa3020d159e1d38fc320090a2e066828a8ac30f140668cfa8a7f2c5424844ed89da13da28ed599035a2b9a1e9c07108d10c2618d83088437086c1e94411a6d21042278c041007a342226ec5e723f909ce1398e56899303342b19357248d12d615f897489632c548f0802c892b4394923448f933220444db4471949e2a2caa18a14836f09040db44458c9a123a21ed59b285d10de34089388863164c5334411999e0a1a1efc5cf2909022e2fa808a875717849fb95e4874b19748ff4383ab324bd21a9c2a3061a549a1a8c4bb15e10c26186895e85f34d5c2b1428983ca1672108c211005909ce72c83531ca909a691087f284cf0cd4505424d89ca38d211dcda51ea60ac475a422594de067e0cf8a4084432b8c5329543146d08765788a692a8628ea0e9d53514bd072e33583310546210c7e541c98396293a0d5ca6906622bc20d4c0e51d09066618b83b9075a317a0cbc317166e2f1c5be8bab18ca0fb439f417d8f3e1f720bdc0450096110207dcfab25f23bba07bc3430529028eaea8abc81270cbcace408f8b3e400a045c5ed136501b62f88c0c802f005c2e4809300da022c04785671fa1023e7f28fbf0e021fcc5e9408b802e01b42e484db0e163f42036c0170a96153426d870d1f46559a02bc1f1235900e68ac93d2802f024c00b832709b6159c8698511232211dc24a838b27960a54acc932d1f7e0c9435a808b0861009696a926d27fd006e0228288802f024c02b8649004a023ca1f8709003612bc26e8017008a10f421b80a3017a09dc19486bb04d201141849127055200e42468220802f137426d8025003612bc259808f287e1c240498057002e01b497f85df11fe09dc194912716ee4112036d0a10c920a541118245064201b46398d6919860d5c1d540a381ba011414a86f107e1006e012808f00ae005c04984dd287e1c2400d8c5303e20dc4908804509b6028c05e827706520c24893894305520e7401640a3852a0c8497082668037137426d8093088212dc1d08ffd003636f2047c09300ae192401284170932023c25984b1095e14c4384835104e209cc26d8ffd00361b92047c09300ae19240128417002e126426d84dd0e1a43f41a8862704e209ac220844520da012c25b84b50b9a17747fe86f705f21b9494d83de80db0f3407b4057804a024c02b80bf01ba0a6c0f5906d052a0c840fc806d287e43bc26d81ad04cd01b6049802500ae02fc26d870d21fa18ca02bc0250a66005c2c084b702fa009400b8581074212dc02580930b6a039c09d8b5911b2136c386806d1b7a06b47d1402589b61c3400b8093004a12c402b808f008a028c85482750df2008c010853f0187141c112408f8126005c01280570966136c26e84770e1a023c2648e1d1d8636da047c6492396143c29f91af02ad015e25784b10966136c26e80930e1a015c02280dd02e60dc46298169238216240f8808f0186316ca6a40c3891a36f42b48fa2811f143c62d8157011e0a5404f8859224e158202bc535095e12c4259851509b6137404990a10e1a0c2c02b80c302fe039c0b591c108e212ec67c850b05ba31445d182271c15030e26d870d09ba024c850817500da088c1228c7312f6330a02bc70d0a1e015c073814d23824c3c2d38dbd0b123e8a02bc50f02ea316c036402589b61c3426e80170126015c01280c322e2424c8dd91af19260a542ea8ffd01ee4b842084025808a03748548fd306e24704012827704860e9427840c380ae136c386809309b6137485080fb284a030a07dc4dd09b6141c11d857681872ecca9b82dd1ec9015e26d84dd01261c3423b80170616015c34386452a0654ac37a85d519260a5453c83471ffa03dc970893301860374062816d004a) (ReplayFast.packedGroup 6 0x2b847f289b289d3142c27487090bca0cc4ae98871101e1afc2c688408357145429a85290a66067c15c80a3159a2b2419895d310da1c640d58ad10622198cafb41ab8a520ae456683310a2a574c43687990de1028e17585b9154206ac0518aef17ba420a051cfe5014626da2dcc5b91fca1c24198850b2ba621c4436880f118e2a9435f86d70b1a196a36bcbb30712143c8ce45b98662574c438886d101e1e644638abd0dae26845d98511233a0e2484889988573067c29985290a6a14545208ad305722bdc274c50b058f144445e42b9854a0cb455383cb0a160c4423b8bb30cca0b3437f91eb22362f3c0a185b925fa218c430885b0f9a1e243c987ef057212449e1923909f60dd454584e91e160fdc31f84511b320b1a37fc6650f3e219cafb8af088e31acc561419f8a6a067c238866b0a220cc40e146f19fca2af44d746d7957a26ea32dca8915de17a4a6b44718a6a0bac11295430a66287caa184770a5214d428a82eb293a28fc517904d08e2143c8d2933f0441195e60192a71365195606780d7084516d630485b48c9751ac4d945f1942a3f9453e8a850c9619442f8846f28ea223c24389968ca30c948d045f194fa19d454285f1209621bc15086af10f251d44d9464b8c32293a323c60b0bd60c3c101819923a623b41ad862f06be078c1de812d05a518662f88fe5150a29f433a904b10da1e6498d89988387070c26782a3061a198437886468be30cd4198833714120c944a99307139517be1a385e1aae60c94af8436d8d060db22edc6651fae0c7c91645d98bea1b021d3c14127750856a89943f074d084610a8210815f034420d80ae8ba304949df4119872204622e5cb172ad200b22e4c3110b95099e19882668b4707fc2eb85df20ee09922b9d4831415155609384c08867145c3e8400f801e10ca11ec00f04791546007883c8a9f003c2b94493801e124a127c00f049d06a600781a887e3003c1f8454d801e4bc2137c00f04dd08ce007823285cf003c173454b801e2e42276c00f16fd12b6007889c894f003c49d447b801e423a22ec00f25d9116600793f68877003c9f14421801e4f4a1c0c00f08750db6007919886d3003c977434d801e481a18bc00f25350c1e00792a4859f003c42342bb801e217a155c00f0bc10a46007865a8513182c12d428792821f6490142858cba55f443088070d5a18242c982bb126d09de305903b1651095e336825684b33f4c01cc00f01ba00e212bc6092ad5094e0398420847f186439b42398c321f820e5c4ed10b9071623d91e083870c340e540998c1e02620ccc30f17290226044836c832f18842d14057847e015a04ec25301390236129808c82b717c438f41198a2e129a04cc32f2051003e22e8099001e3b8a04cc00f0dad01be0758b48801f11740e2806f001e152c04c869f02a244dc5b94099813207142ed8657001e0c1c0ad814f00de0194022806905360a7459d8b6104be088c54b406f88ba0464b0981c502b601bc418800e82b7003c0a785db0a9617242a88259036a056c34d897c82b7003c0a785db0b92096460086d1110d046622e809982a2003a037d39d16e5003e04c806f273a003c5b9409980de071409e87f280df0714609800f0d3e57e2007c45d001e0aac2a6854f038a003c26d83a70ba21764037850f25e901be0a98c13038a1a6c00784db00de192c3288099095a137c2878463075614dc08c815a813315342a783a70132202c0cc81970ba2176c2a5901f050e26542a881b5064221541a68c04832f224418b80350a960b3c5da84590981026687b842f0a1214e2007c1c5062e0dd432585d10bb217242a685510a9e0da426d83a7032e4e7441d800302a6578c00786ff10721552007c369038a192c03786a50d9a065c9ce883b09b6000c0a9854d0a9e0e9c44d85d10bb61bbc32a88e10446137c13b8a530bde003c22c831706ea4e5434580350e42435c04c8b1f05122ce20cbc54d0a9e0714325806f06d21a9426d83a70d9a0c5c1ba93950bb2152c2e4889102a6578c41d80030386407c5f38b3104720a445b6819704ae2ea45cc8ba715562eb212bc31706ea03cc5a883808473071400185d10bb6195c3779045050a08e440d8c0516ca2fd419789fa847347a411c41c39076071426d8003062e0dd42ec85c92bc6054c2ed8257038520ee1b4864b00de20ec3524459824e04b45b74369a6ee01bc0e2869b17ca2e041588c2683870c5c1ba854b150a487cb07406f838a1a8422c813d0d3e192c2a6854f06d2585c26d8bf9074e2d4c0cc88b100de011c0e188a5179522c65fc8891176a22965c08b51175d0da60e286a108b21a7c2a6854f09b60e9c5a981532c2e2fe41b44555862e0dd42a5854d150a2b9456e960f17f615541f68b3886d30c5c01a8bcb18d62e045d78b3b024e0da244dc80b174a2cc232ac5db0cae0ca4a94870888b30c5c1ba864b0caa19442a581f308b1026618b939f01322ea2448c00f1769221e18d92509017010c01e8b5487570194235424f849e0eaa11cca3b0a9a15440ec82391715092e1df83b71eb108e651d894d12b906ce11c8253049640f40d94561885e44d21fdc0e92001005e00b8002857b155456e422f857a08bc70682c11dad0f16291880b10050afe1e2856119490af611782bf057a37aa1b6c3fb06d909461f68b44847b08f412885e090f7)) (q (ReplayFast.packedGroup 6 0x40c79881091c62042c65e81790296346406981a51e8a07d475182b11b190696081817f0596076c1d990a302da1d9a0a5c0d3005e04b40d2814b1e7506961d783f68297010c2328417248e1cec39287b1029505e60858cbd01a600bc081812d1c62042479881db00e63d040bc8d190e2e3cec2328417248e1cec958868f1e8905e60858cbd1c6201f4081812d1e6205e4700926b06ae3d0c0b98f2282f3040c0bf82cb02f1042e0bf81030596042c70081a5020604b47188f31019e1c5c79d9295080e3caa38bd20121ca1f2a203c103025a076c20344bf82fe0b2c886410b820638c4798812d03b6363401893f9044e1d1c16087bb11ae3b3c79d81ef03d24a54085888b1e5510561d8814b875a3cf42468f2a82133cc40848e31030a399c081812d07c20b2c0ed82e7030a399c0a58181197a1d7c3b290e30f8a101c79592951e761f2ca0a8d1902de3d0a203c043006a0eb426042e7830a399c06781a59a3205e60b690a2821306947a083e11e62040c60a8e01024604247338e3101ea0b9c7a184a524d6052c44a800b197a035c3ef8f3b082e05e2173c1030596399c71882e71a320d960b990a285cf380406790df1c0203d402181db04f61d046c690e3082a0e3c92341099c62042468c8e01034a3d041f08f31020603d403f81f302d63c8c25a874d21ae1d6496a85230e3e32f20f9cd1900fe040c7008123097d04260818e01024606947a083e11e620b2c0b481671e860f9471884a501ea04243a687550eb21e940f98f3b05a632f494a8f2b27a23632169ce3100fa0b9a0f9c78f24e5069679880430206076c0f98cbd005e0b4c73381851c02048c0d28f3b09120ebc81187170ea2438c71887cb01ea346425a81671e45069608182d31cce0614700812303e632f41f08f3107fa3cac1d683651c6203d40d280cd1a32059c79184b522fa1d32169c1f3197a0f84798810303b604b406982d31e760ff44738f2a85a73cc402183af05a638c20f9c3e11e62040c20184071e763cac3ec81f31ccd1f6679883650206061470081230f1e06940d381691e863184718478f9e62351c20c81691e8507ce09680d7034b076c47341039e0a040c73387d91e76035c0fd81a50f1e07cc751803300e601d457a8ecf0082076c37892de8fb306949488f0503e607ec0d2929502163cac3c78f4500e601d457a8ecf082e11ac1f087d91e620d948cd93ea8fb33c140fd81a503e601cc0818e670f1e3a8c019807515ea3b3c02081db085a346406786f109811e3e7a283bd07721d7679d92951e551cce20b8464834b3c140818e67197a034c0f98ea3006601cc03a8af51d9e01040fd8f4503b61ccc79e875d07720694795475d83b63c14039807515ea3b3c02081f31d4600cc0818e67197a034c3ae84c08ecf38043c78d8c8ebb1bc47334733825e0efc2604103883a0614700807300ea2bd47678e310eba05340a88d8d197a3d0408f807d0ece3d0c39984e51a32051c0b3875b1e461d3c0814767830a38040b4816b1a323c8c06683768ebb07cc3b344bfa4d63d0a20ec1851c0203c46c642e79c623d0c2728146830b38c40998ecd030a058c60d93011e76363460a93e505ce3c1468c80e1197a1074398937f1e820abe0a882af1e2d10766c68c15030a058c9f282e71e0a04a493741879e2e05447a041859d9a34646c681331e46061c0b28e311e8603cc03f81850e663c5c17781450eba1cf41578f05097e105c20e87d188d23cea25fc07f01620984a198ece830f3b3468c8f23026630540898187260248cc71880ef0196038479d8cbd0fa23d0c25f83688fa301fc20e8af3248e3d0439c81510eb223d478b47339c6201fc0798185029a054465e8f41019a2bcc2728f3b028e1d7439e8733192e4b5420b83e108c90c2606784950da906ce78b82af05663c141848ea303e64ba40d9473782a23c5a38fc14d1e2d147617e851c88b70fbc22d87db01f90a0693f937e84f704fc6c6417982f205dc9c5827b05020c1a389c42b234d1c1e70084a10ba11bfe06b80cf1e76004468c41b39e2e0acc0d981af1d451bc60938d8c8daf069c43d468f82fe07e46ec41898312347c7af841b1eb906260c48d1b083234720c4c41d0311191e19092e90c8d196e15491808c8f084c19080a70d1e497231fc1bd040251f2309c0d729f1176626d95c48b73189437c405b8ebe134c02d81808a63430c279452385de1f4a081c0f50586040a1fbc03d01a600bc260437785862d6c9f8437594760cb453442f39a160b04677422b86d21cba104c6ad0c25050e2fa85d928ca08aa0a0c3690235023ea1f832b0a62126431184170db2179ca9289d9139e0a94adc831110c6218442d88670f9a1e4c3f78fe90e3a0bcc88d82f102860504104808f20fa18fc60480ff2431023e4c283c71156229c27385231002200c3898733011e4e841af408f8d5a0fdc1bb837513ee023c8fa89f8850b27b4852846f0a2a252c4e78285179219fc9a889d90cca16ca142c9cf2b7a46ec285828513f110fe2248fa1087d07f619781fd012514a6195832f0df218944a544e987c6191a15ccfe91f8a0c4428d95dc83570c441038a870c6e18ec47c8706833f4d441a3864f064a0c0a051c5330572067c29a8515014606ac2748aa108ee2ecc24892390a222a143d78aee89d30cc4ae9886d09d21e6419888c7157a) (q (ReplayFast.packedGroup 6 0x51d499c82e51d4a25e44b882531f7e0b7a091c6bd024a3f340918972824b06144a589730d7a04944a3817712de052c0cd8fd909aa25844ab82cd0542176c0d082190cca46dc433871d10c6203c3e6831f12da1aec441887f024651d48488b0f208a0d844bc8963002e193c1fa8127277650fc26080f101e605041f98dc6830b25cc375895682ef068c0a5c31f0cca255c92b878929fd04964428507213611e42438b1912c225dc18583210be613dc1eb85cd12ae258c4bb8665110a04944a582bb169a25e419586172885049616689770cca548c4a3412392ee1994195831b024625e41a289570dd6252a091d46112ad03fe07f8d2300ce01a416f4121853a00da085c553020739a407e40ff8092011c17988be81630a6c01b40958d42138201bce310162399c0c28e01012a3cf4092841d1b1a03f43a0875721c6040c2518f31093203fc7a18037021614ec27181470ac601e4aab8d18821710e40a541039b1a02c473380951e7a06142e88e0081ff363404a8f3d0162399c0c28706812b02c473380951e82053c0a880371b1a14440d940958162399c09d8037012a4c0479d409581fe3c14085844b0162399c0c28e01029a38c465e807d09120fbc04a87310e8a09ea07fc0b11cce0614700803701fe0534a0f8cbd1b1a107468c811f050103fe27d80b11cce00dc0ae80e11ff102c671880370de205fc60a80b101ae034c0678f3b197a34648af939324ce4a5484b8159047a10b47958d8d249e3cc41f093d081632e146c6405b8eaa1d2c3f6805a806f38c40bb8d19034e3cec0588e67020632f407f90d7006e3cf40d28e010ef60f8493e8f3109463072081c103034e3cea081c1771a32040c24c80371e7a069470084a11e86128c79893b91e5603fc3d9927d0ea60f841b183788207040c3aa87ed006e3cf40588e67034a38040908e3119563cec94a8f2b076e134a081c1a50246380207fc1a51c021d34091874d03d23c8c0d28e0102060b0c76780ff0ec200dc79e80b11cce04840bb8d19182a12842518f431e6210e49c5827904fe07cc9008f3a83e70c1c93e41038162399c0d28e01020638c20f4c0371e7a069470081771a3202c473381731c62197c7a140ff8162399c65e80d30ec20694a2d8e00806f069470081771a3203fc0d38f3b002204f46c68f0503d200dc79188b7107e05cc79884a51e8507a66c680b11cce1d343a193f91c61069e0d28e011b1a03c4058848b1ccd06966c681771a3205b479180b11cce069406b80d31e7632f494a81a706aa3c5c0a98496834f02c473380ff026e1bfa0d2c1a50162399c0938180834b02c47338e31177a1d820bbce310162399c6c68127115e05da0c3c135286505e639d874527f105de05881771ccd04263af86d48207048492540b1830a38040818f4302d63c8c0848ecf058602c439d874f27563632058c1031e8605a4718816b1e4604247678d1904c201fc9da80b10196069c20b87d082130124084414b9a32105c2159247034e3cea084c0ff16bd040e07f81031e7a04ec0848d19008a3102084c1851c0203fc08484a51e62012c5af410981fe2d7c0c28e011c62012c798841f02121d44091c83f1b19042639e87b928561f2c488875d1979040e71881851c02128407a846702961d3207fce31024603fc084810302f23804165807500e601a46c68ec30a1e136c22185670d2e1a920bcc0ff0246042403a8c15096e3afc28784430a99048e08182cb1e7a048c700817902961d820bcc1851cce0b9c45141239e7a052c08181231cce03d401f813103b61d3432f84b512ea3d0c79182c102e63b3c68c81ef03d2033c7a28ea3077e00cc390412381ea04c40a5874d020a12d4250812282971d0c95a8d8c8247052c79140ff8206048c733812d01fe32f406981810ec21d0c0bbd3f91b1903fe07f81030246399c09681090596076c0bb8d031e76035c900876506ca01449208f2b2b32469c2bc914b095e16848b5850a82ef399c20b842b08723cec68c90c5092a480207fc1030246399c09681091e8603fc70084bf1e8213940bb8179082e0c2468c924f02da02fc7e68f23284654c20bcc905121229fc0ed8d0315323cec228844d098105de27a853081ff048c733810903b601d403980ff02ee49f49278f3b01ae437c1f584990a3a3caa091c103030a107470081231a3205a40b38f23096a1d343ac818702f232f20c3cf23030a380420e807d05a6148c0c34123820606147008123083a0b2c0ed807302f232f40d28f4302d63c8c1f284b505161d343a8841721ae1f1c23292d5089a3cea0d2c1851c0206947a082af1b1906960398af309ca3cec39984c882f30534085d1451e2d04260818f311c62042c73381851c0203d40bc874d0eb2042465e81a502d205ac68c8f2300fe05342918f16834b3cc4718810b1cce040c0c28e0101ea05e40848cbd029e3d043a687591e8613940f981671e46053400482ef1e2d04260818f310216399c71881851c02048c0848f4307ee06947a043f780fa49aa084c1031e62042c7338e31030a380407a81790ea21cf408481691a32033492387cb082e502c79d41a59c6201f401781031e62042c73381851c0203d40bc87510e9a1d6409181a5019a34640b38f230a461cda0d2c04303b610548114179830a380409184b5020a3c8c252814b82d63d0a085c07303b6) (ReplayFast.packedGroup 6 0x187ca7284772b0a04dc03b8011088251e405b8914802311dcac2813724221a2430f94e520da07bc03b846100224bd407683d507b205dc1488369005a0a9c27c400f852a00da003c09d001e06542ff8537000e3f04046830b0a1608444db8a6906ea446c892879b293e2b7204ec19f0329023600791c50329003e0078195013a001c0cf8a69061e26da007c08d2a3e1a1400790af04550276003809d01663f54a8940b3813a06540038211033e299c4ee89910402185204ec211065a14dc0ca8fc1000e142c3b982d5298d023629b81951f82001c10886230d6e540ca92850b011a3f6c003943f0656188ca92950304221adc4ee8a611322294410086b1078e17dc23b904f09f2299a046c2d51e1e261c57589c108ee13e2007c537069202fc0f095872115001e29b8195000e43f4a8182950c4654947ed943f1f821adc23b84f90a1611dc34386d9001a144426384c305c225ec12b838d2962070c5654007832a144429b8007001e0654059951306923f0436c82e1052a25ec3ee400f800e0654059951306920a5429b80031f8205b4170897b1e023bec77e8df322ca389a003c537016606547e080070b1a112ca89832b0422142c2d882d1106d001e29b81951f82003c05991bb08d64e2407280e9019601cc8ef951306920a5434280030c461adc2c29519262e085c0e884270afe411c01386c90d960e0c08b83b512f602740468efd1dee32c4063824b000d02ce007862303520d2411590af016508ae05f8537081106a611e86230a6e003c0ca8003035208ac0cf82951f82084435b91df0a16124c170897b1e023bf477b8df3076e09520d4c195000614dc7e08623082e1adc36c85df07b208f40d4842708520b8414a897b1e023bf46868cb11df2127c1e2423d849e14dc0ca8fc105c2000c0cf823d052a084436c850b12f63c0477d8efd0776095c6f982558942095455c89ed05ee296a12bc16d0b55093e0018537047a4af49ef423d8a220652115cfc3087d003e0ca800f0d0e000c28692bc801f08441158623032a17fc35b83cd055607fc29b829927be547c195800f047a0c6478782d506b61eb43d5877d100e23b4a35819b1fb2276a007c53727be0cac0ca951f0c460a6411586b7042217fc1e682ab03fe08f44c18bcf0f36003c403864a847b46c43de860f05aa07fc17a835b14ce1eb43c1880f0b46098c22581b923e216c2115c537032a3f04285421b865a4c72108c2111476065429b951f0cfe1a1433483490a1628e47f2821b0bd62632108c1950a6e3f040cf89cf141a544428541c38b26095c40485b0832b14dc13f808f15de08440478a69011e08440e18bd914762b34a37831122561e7c4338195105e486c56e8a85036a26da0cad46f09f613f454286230d6e0f340ca8adc8387023c4fd41958bf60e247ec824f0825023e29b86230d6e08ac13c8311032a08f4140825b1fde094c56f89cf13ee27c4047866306ce11cc4f681c31309096e132853704b5099614086230a6e08ac13c823d04c90a0629b827fa5760d24877408f93c227c41b7808f1652409c1424265939e142c15283110bce197424e870523461e4442694630b320a1a0cac537032a096e1958810832b08ac13c8311032a096c433871d12f60d6a12dc5e706224f64285423d8622179c359860f040e0cbc11e419584f208ac18885e70d6614dc31195af065606543078207047b08f436086370c7607f404980ab0f3a203c412950f0782416211ec2070c1e1acc431885b0f06203c7f482652a1e190c055844b297d06561158279032a14dc31195af065619fca828fef0bce08f413f81410d52163412d84fb0b8a0dba12dc3111652096c42d85bf0c123fa485889d284ff188c35b800e847b0c44165869d06b61ea438c95b909f65254262836e832b14dc31195af065619fca8283110bce1bf4a51859f047a131416581ed06b64f6c3d481950e320b3c1b795b8801f0f340da800e84f314dc13c827f0cfe54144ff427f84f214dc38692bb13fd09ee1a989ac84f3097c1158a3f03aa27fa129c045009605eca7d83aa801f13140078fd8847b19fc90880030d5108ae1088a6d042214dc11e822b2b5a299a115c211141a08f4115850a847b14dc33f8a0d2a0a1bac4ec422b8b264624aca421b8ae240e441b94b484230d1c40d41f38e7e4f720f4c60d0786113c21141c38a66180c1e684810556210c0888210836b029c287838905b506ce3ce88712499066630585eb04064f5c187819910661db20d3c1e70c59069633083192391068616e9182830b0a5c3674177845612e48f4415b8cd6070a0a0c4db0005048e4b9814102ee048c4ad815b12f219fc38085111fca06148c8894700da25ba0adc15b0282048c4ad88830662182c824887110da21d43be880f0f321c740d08fe5128d0686305833109d24caa0adc15b12f205044b9860b0246256c0d0894704060c3c1f181990bd64f5c9918961012220cc1e085130bfe40d20d0cfe50281056e33481850c8205040bb812312b61c042888fe52322251c0ad896e830b05dc0a0812312b6149c380852882ef0504091895b0a163f94459414192ee048c4ad8973062a4ab4433871d0282255c0a5c2cd06b50506091895b065a255a04fc09f0435049628784b08247048c4bb8325234214447f292e912de06d47f08947034625cc4ab82cd0632))))) (q (q (q (ReplayFast.packedGroup 6 0x30e40798055009e01742a4854704822c9c070805f103e1dbc387807f169e05840df81e917d5017ea2b8c4300be01742a28543041509065cf8b71025630e4a2b8c4301e60154027805f00ba15242a385450a8601f43888821041709742cd41e98a9215140e0825f0182008439741bf81b62bb201cd0f70ac210bc2008038815b182c3068ab2815702b4542950114d22a8405584dd1fca199497e885b1f8a06fc5789577267628ea0dfd50310522aec89d8acc815b540405581bf09ba02b453d860d1946218c407862f19f229ec229860d2a02293c46f88e3037e137450a832d0482231c3d440adaa0202ac0df84dd1fca02b447b8a5511f6328c431885b10ce203c3f78fe90e3a07a467c8457041609041968a1e84830d6c1af812d034e1302105c60b0c120d4454f9503069220a44508a950eea2a620f4c62f0b7e42c450f40ad851e183422785af09f6040462d40abaa023f942318a8915de29b4aaa8aa5212217a4359860d078620dc41a88330f9e07a463480ab05c60c2c17680ad06923e320f4caef15121c24386867f2a0620a4a828abf15a2145423786c7071a0e4457491a915c21de451f40ab9fca2bbc84888330f9e5404536825f04463de4122824b015609c40f48f8d0a2a0cc495d8af6815b54047f280ad1ef206fe7f29544815b097c1118bf506a221ccaaa957709ba0c443cb8f6b041609ac1388edb1a4a2a5c0688cc7015a090439d8eb30ee24f540df424b99aa2a5c698423d852a57040f58bd684571824998421781ae1064000420d8e12003a0a5c32d0295078638a93a883970c948e241c9824608341f081c914da078437385150e02142c53486252a0614dc52d8a5517ea3f9433783c30396263c40c88530d2223c4533858d059229920f0c7010a1629a45068123069222847f28a670df6263a0e4c1e10d7a072428580cb14be048c8b08517032a29520e4c12314d219fc2f986bd0c4a0f841a48bc5032a541452f81c914aa145414693050936299a106c20d0cfe4024091420d841a29b42858fe50a2246444c78a6511e229a2106c6bd0196297c285820d14da295432e913b03c108360ca812283c3296ca818122839717a440785dd0862535a0e3c61f073d070e2f88a8a8363146c53d41a982664c02076c60b01d9068638086d2833f1c045ba40118742004200cc0190c8d049600c81248187006406141998032172a0c7c0190aad01be00c806e8317006429f41898032072a0bdc01909d9028600c80a0827300643bf412180322362080c01916bd03fe00c8b1881f7006424340c7803215f205bc019168d02c600c8b42810f006459940818032494a03bc019165d01a600c8b1c80cf0064242406580322c5a025c019079d00b600c802c8093006403b40458c1606c200cc019008a3f9445f889328ea247a023c5ff033101164948019117e199418d833528c2247a012d0e9111100664968065003211a412985370245007633f86a2803302dc496804b008a040400e808711fa007400c8069014e01141f080b101fe00940d0401d8202006448f8121003a011c47e806711e6180402440478096011445a817b033e145419595d310e2203c02485e9008e53f44944049831223ca023c04b009221042c6858712321634025804901f61444494401d8202020405b891f0d7a179c09c818b11fa05ec313819f0a2a0cac1d28277003a0c2c18880c7031e4c1c0238a668317020435e8139123e18e403388dc83130c9c368410180320622040d09b11ca0064058804b008a019c47e83d725fe22b2033c1210446006448f85e90162011407f804b0202019c1e1844f0a2a31a4848860b0d5e20d441982e31f8a02040c594832ba642ac0e383310ee20832090c01900d3019403481208343012c0228d3319a9067e025804511fe4bfa05bc19f003202dc025804501fe02cc09180b1069222b20c4c0b1115902de0c4832b034202dc01b41a191fe271423d4189831222b419788d2833f23f4091853702f5062619586b700ca01240228069050623fc4e2862512620aaa05bc06500d23f3414940b39f1a106c7c44067808a03fc02580491dce106c775401d921a23bc82690ab0dbe19a449f401980321af400e8708808f19cc30890ab0d86233482688ca803b02cc00e801f8a5e048a00ec1230166006429a88bf29222464485890308de1ab448f92ad0cca0a84a684019808e24a434580650032007c0348189003a55fca4885111fca02dc14e80a90716201444788f111d10076345870b0bfe144c0c4868b00ce0194034949120c600741748fe5053a244c45f82d51e050626abf9491127a1a2c7f280b71132068449a40479252247c0598189125a067c47e8047089e239428985ff1fce475c46981991125067e0258045116a3f3c022804b116a24b43668325064e221446988930b020f8c0cc8618808f24b428a88fd033e1b343658325064e234c4498199008d067e8e28fe5008f2394032801900d20a740548046831f22ec29e4047809201140239091106637ec6898ec9196e3f14066807b2ba60ddc6c241898e02142a00ec01d00d24754a4540eda7ae20cc36d40cb97b2048a063c681031d02de2fc801d00d23f94a4540b3816622fc033804b008a01a416682df031102ce022804b088223f2058c06500d2097c058408d828219fc38086a68023484483681ef0d12) (ReplayFast.packedGroup 6 0x3bc09480fc805301ac0b288a900d602a47a680291c6a36847bd8f17256a1d243f68133005e3de4068876b1a4a0dc47c0402f82ca06a2014cf7b0052331c71a8da101e602a47a68131005e3dd402183b10e4e078c0318f171d663dc408581b6805f38d4079806b01c202a47a6813102661cd402e80510e4e076c573402981523d347bd81311c6a01ac0998165005e3dd425e805d022a00a40778da124ea3de402a83ed1ee2017c0318726805f02a47a68f7b02620ec401780430122408c3a38e3524f23682048ce3500fa02a47a6806b0266079c0318f171f0202440588f78815301ac0b28c49095902460868f70810b049c6d0406b9cea01ac040cda100f72e1471a40798446003a031cf4d03c6018c759406b81ae034c0678f79198e43d4692405d8776017493a8f7880d3493c06c8c49046e092421d846480c73d340ef81e71db6514c7c0405f808601449dc8f7480bb0ec41db8f7506d63dc202ac47d24f100f62fd838926ca13141e6850f0826427407285ad0092137c24b403583e201a2004c03517122dc40788009187200f4233874d006a2e245968b708013017402a8b4f112e002202ec00900aa2d3c02e8c3100be2c9c01a8b8916e203c4042803f0a92151c2a28417085e30fc252839b0f861c4403e8b9e80ab151c2a4803517122dc40788085007e017c593807b0e221d3439c870f00ba30c4004805500c620fc9d593ff071e097c2e981bb17d64c5c5ea81e317fe01bc60b4063806a2e245b880f1010a00fc02f8063164d017602f8b27006a2e245b880f1010a0174617803f0a92151c1b5806b0746126403c8b4f00f6433a03cc08100ba30bc1b5805f164e002403583a30932037c23283e100f1020602f8b27001201ac06990c1177101e65b88035171220fc3a690d728822e7a035c03517122dc40788085001200fc20b842d169e018e066807b0101017e004805d252a30ba01ec499001201746178035171212842518c3f0e2630c2004c085186a00d45c48b9f01ea00245a7807f00c5002601e8bb9006a2e245cf8c3501ae017461780550b76170403c807d164e01ac3ac809121be48049e684990ebe1ddc02f8c312772469c61f841709ca1484816800880bf30d401e8bb900aa48043af87c101ae017c61c8035171200fc2a38545075e2e3c1ca81db082e42ec5ff938b027a09c4136822e81230174617805f012230e203cc035171203d401f85490a8e1c44035c761007a2ee461a8055240100f601a8b89007e01542a48547173e03d401e8b27005e01f4387874124f22dc201ecb7100ba30bc02f8c39029e30ec06380e1006a2e245cf80f5007e01542a48547006203f40f087410e9201e403f87fd169e01ac24c803d187e129427f8c3107c2566405482fd035900f601e941e80d700d49e08b8880bf30d402f8b7080c7034402e8c2f006a2e2401f80550a92151c38880810e9a105c20d8105186212648d3405f80ba30bc01a8b89007e00c4078806b187e018c24c84a300be30c45a791a701a2105c040807f173d02062a48547205d018e01a8b89077620fc3aa87ed00c501ae01a806b1711017e02e8c2f006a2e2424c84a3277230c202ec05f1872150c2a3805d1775017e5b880351712017c60b813d1d861a7c623405f96e2017401a8b890a8e150c1be888b044e4f041dc8c3105821264621901717d501763df8749006a2e2409f8b70807b00d45c4803f0a92151c0b48b9f169e03d4040403596e2038c5cf805d185e00d42a4854701e6039c0b08b4f007a01fc38787b500bd039e0718b9f01e6017461780550a8a48cc24c80e70f861bcc61884b718724b0c12040e781c6017461787b300bd038e5cf805d185e038c61c83b717722dc40f592b727f1038e09b80e3173e2ee45b8811701de00a4091805d185e01540738c3128e6105c1848b4f02da02fc6168bc3042a54c2073c0550a86040a071c05d185e151c2a28543093212dc61883ad27c1017602e8bfe8123123461d408580622dc2040c07f0e1d017602e8081182e02145dc81c11695021602e817f010a4a540af408587fa42ba040c1f701d5018e02a84d280bb018c5dc8c3501ae01542a4854716e200c402e8b4f007a02040778b9f00fe038a040c05d169e00f45b8803100c62ee461a808118720eec06b882d182e015496e805516264a7c3928c4303c6077c5ea823317d501760488b2700c62ee44168c17010a077402e409180c602440aa40e38e1e4402040c063177220b460b8c3500aa15242a3813701ce310c0fc837101022d3c071803d164e00bc03d81bf022e03bc0f08b70837f151c24c84b3096e30fc6188e5325d64a5a073c13701ae01542a4854703ce0ef40738bd503e2012462980e3169e2c9c01e802f25ae01ec0df870f01de045a031c82d182e018c61c8069038307c45ea80e785622dc2031c0e7026620b460b8c3500aa15242a283bb238201245f581db03f207c40208c4317aa082c019881f0ffe1fe4031876f110203440e08b27169e097c0428161018103ae075803a8483151c2a18bba841715142a1868d03ce0efc2cd41eb8a8e150c1be41e983d601a20dfc4b71862010c02a81bf0766157a0dfc5470a8a126425b8c3107660e5a02fc5470a860dfc8ad83e1227e30d202ec3571859015602a8bb9024e2dc202ac055182e04a45b84055973e2dc408f8b890256)) (q (ReplayFast.packedGroup 6 0x2f6416e80af06260a8c35980d301a2035e3308abb15ba19bc23791e681a302bc4788f0f146d031e0378123015e088c003868b07522f6416e82030d660bac330943d018e0d2417084cd01a22b945508abb06ea0e447a740d18bd63c3c0688a38818f27c44f189fb13da278421989f8815f01bc0918fe517b226bca8889852a0626a4057898c80b73f641c2805a80df039433582dd00de0a8c186833126665622037cfe5018e035c03780e4818f1a2c84c80e301ca031c0e980e70632283411088230bf2558a063c0e510a2276416e80e30246031c506945905420cd424c813914ce1844837886b10de4f043c481a4818f0c6407282dd0cd6283419a80c681cf039442889d905ba038c0918a5f2306299c074813909ae039c50640e981ca038c52f8a0d2a6a039e18c86350b21039634590990449038e34590992b1a14542ce82dd0d16551c185909901c629bc33580c681c71a2c84c851102b60892070c0170a22003436940d98cda034206bc68b21310356198931c81a72b242858fe5135e23c456640d18b2608aa067c60b10e221d4407871d2a821b6c1af835b077a035c0f394f2808f0f8c02385f0819b068c2ad94db0451027e05c809e818f431c36f40b38cf20462058c151092102be330830d0ce20b54196846f04f502a60e489d8812b0b2c185835904e50246312903e810b09cc77a83551de502060c3809680f704f404a406f931a550c4c7406b8dde11fc62e406580ca129a030c31b00c101a62a1866705422a8a031c0b31a4d0186381800080bf0e242fd90892522104a02dd3690091012e1948887000101261d1858a807f0cec2a0402b8056071a008c011268100e6908906d03de0e84008861f089209f40e88689090601c49e24035809605ea017c4df009100a6374864f02421a92005c26d1fa500060008e111b42047c078802f1ef6002c01a8e75005218cc02d937a806b00bc7bd80011c2200d431984a31eea00fc69281690e6a00e201fc02f1ef60004708803509463dd4319800b01a20fec7bc403980163124663815d01aa3de401c8f168017002c01ac0011c224f046d0400b805e3dec0008e111b4203c408f803f093218cc2518f7501fa1d1c01a93ed276e002c7bc4035800238446d080f1023e03f43a487ed005e3dec03084d9010239d4113868b03b60b5c8f18f4c805f048c0008e1100be3dfc71a802f1ef23684078811f1b0e39d407e82270e82438c3a580351e9a12d41608f6b1db6059c0f486d71a49017e0178f79000238446d080f100be122c73a405f805e3de471a80011c223684078811f01fa089c3a090e30eae048c0b4816b1a4a3dac03f805f06721f4a02fc0d1276901768b393f8806b29d401b402f9b4238d401a802f02fe05540e78403082e3e8469280cf02f2491a017c02f1ce900d60ac802f81d204ec024802f00de00da017d12f03e200da014c0d7019e3de4692842f0069002e3898f70800300bc73a8da100f600040178e7501ae034c0678f79198e34947d083ff00c50006000805d005e39d409b91e9022e368471a80ef024e0c249dd8d2501ae05b47bc8f171ed601bc467400180163dc40008f79005e39d402f8f7b01ae12641db90e08003017c7bd802f1cea04bc24c800b1ee20edc26987e90ec600047ba802924fa1b5469240298052017c00580638806125a014c02f1cea017c7bd812f0932002c7b883b709a61f9487187e700023dd402e8cc701a650747be82511ef200a4287927c80530174a158d24801700bc73a805f1ef6126402e800b07c200a47bc83ff05b100a609780d71689002e0178e7500be3dec097849900163de41dd84d30fd21d8c0178e75025e4802005c0011eea00bc73a805f1ef604bc93e8d25021200bc73a8d25019e017487192471c6900060178e7500be3dec097849900ba0ec426987e50fce1f0486b891107263dc400580291ef2000473a83e107fe111c663400180523de424c805f1ef60ec402e802f1cea04bc26987e50f8224447b887eb00c6000406980cf1e2e331c0348d2480c7076c03180eb006d00a624c805d00be3dec1d8802f1cea04bc0148f7f09a61f943e083990ada1fac3e2838d2036312406b821708be076c2ca8f8106da16b202fc02f1cea021402f8f79005e39d49008e350ec21d0c9fc8da080bf136c09b802f1cea00a4035805f01a6033c01a8f17198e349400880b100d23e0401e810680d700bc0428e7480bf12dc7ba849900ba00bc73a805f03023df43af848d0f8224447b8405f80ba00bc73a80291efe06043af8777049a147a02ecda1082e00bc73a8e3501e601742458f7880bb368401a93ba80ab28bc52f833b15a500d662480d3019e3c5c6638d251f424e2c1fc8405084100be0918e35005e00a47bf816102c634947b58da101e63dec095807f01fa1d043ab8055198e03346d080f300fe00d439d875b276a0cbc0a240359ef636840959444805f00bc5a5803703ee00d4897402f9c6a00bc25b8f75093200a47bf8f79075e106402f81611a4a3a5c0578f71100649cc02e405f989205da02ec48d1ef900be099811723d238d402e8cc71b4231240b08d25019a017c923873b005e3d34a2a86990aa1017e0148f7f082e107ca398f7480bb03e471a813300523dfc0c8816317863dac0a78f7d09e6139413384e123f62b4a02ac14709ca053c7be402f8e8a) (ReplayFast.packedGroup 6 0x21435d88150082010c06d80bb1dc23b9472883571d963b5406e826f296d02ee04280bb04160206040881484171aec06e826f2a5d036e06d81610182077601091da8177449c05d415586ae3a0205dc04303a24c5c0f68ebb1eba0ac46d640858082010c042842d1dca3dcc05d804300823b9498b8dad05663aea05dc27d161d021640a8ecd102a010404280bd161e09f40ee8eca810b205404293a702a9021697486bb02da02fc05d8bc3060648d4182864f0bae06642a7808483ff227c0ff88b9067a23220ffc89f067e0ce446d408397da14e47b2407d80fa020c11641f98686449c42c80c283c7078c4c641e183c203920f8c50f0add07be0b2803683d70c6c00041e9863657da0f3c0cf1f6507860f0899883c70ccc19a898883c313f44d741d384d2452a0e7d507030902162a88117297a02120e4c6f514cd02c6342867f0a16193c091809d2a0e15741a3904503fe073c32681d3099e0c0c058897b05c2072426881e10dce38cc8518e731eaa4ef4199888d1a45078633f812303bf0d1c0b2840a83a719fc28586850c9e048c2ae8347013a541c90b904512f607fc0e781df03a604ec4d7878513e1077e09089f90f0a26d20e9c1c908de1ac4342867f0a16193c091855d013a541c1a3904503fe073c2a28920839f049c51c8a2f143e26342fa84eb0639072634381c91352072ea83812283930724343867f0f6e289c4f6810b0cca548a0e4c64f242d071e15094e68387272c19b8a1a81f72b342bb8aba808f03ec02380f481d3203ca6e40e382da044a030c98d01e203a407186e301cd001e0038060815b001c05641c1800e301a047c007011d06fe00386e48377001c39141b7800e563a0d6c007105106a6003872c834b001c86c41a1800e55520cfc0072a89004e0038012832b001c1b74193800e19620c8c00709a9061600395388303001ca59417f800e45520bdc007228d05e60038ad882ef001c8a64167800e43720b2c0070e19058e0038ae082bf001c4a2415d800e29120adc007142505660038a3482af001c516414f800e27d20a3c00714b104fe0038aee8277001c5684137800e249a099c007124504c60038a5c825f001c5314129800e2b5a093c007147d04860038ae8823f001c57b4119800e288208ac007149904360038a6c8217001c55f4109800e292a083c007151104160038aa48207001c4ff40ff800e2ab207ec00713cd03ee0038ac681f3001c58640f5800e2aca078c007138d03be0038a9a81db001c19440eb800e26c2074c0071355039e00389a681cb001c4dd40e3800e270a070c0070c09035e0038aa880cf019c8938189208a0f6c1ee80d3855200b2067c0070e11031e1f8829c8097001c025408d800e0652044c0070419011e0038a07149a160c58640078112142c1638007008e3f944d44047800e011c04680ed15820b1c067408d811a039c06b408d800e035c28882c70cfe1c040c2832b2322039404682cb0f162ada023c047000e035c1638aba808f001c06980470112031c28540d38db242641639475144d011e36c8046818f144406340cfa13203aa04ac54301c501be07995cf01f9011e7f280d314dd001e28880d71fca01bc0038047012a26f44c789af136e1abc33a83251fce11bc89486570b9e21bc90e8878812b011c06b800700de0c640678acd14d22bc4358846f064a194433a800915ba025451d40cf81ae0c6402380070932038407486750c16412c43891090efa203c42b954101de234406740ef863219440e580d10386068cad8855a81d30c640378ad314de1ac423783250ca200245718a4101c719f404a40e1800e0cac07085e114dd038619594750bc22832023c0d7000e18c406b80071fca01bc02389b7159a2bc498d851901c5011e06b8511000e1264070804701d903861868fe5137a01b617f898c800f14447f2867f0e0206848698fd12322061418585e30656039c0918007033e01b456e80e1137d01b67f2806f0a8601b44d08985135e26dc4c683cb0c1a11c2073c51103420c94380919121a63f9453480e714ca038419140958cce1e32042c273010a02541ab8f0681ab03444d9406f81de1b64357812301aa3f94ac5909b087a4afca1c81c3061614541e0806f2aee03c419881b30c7a03a410194b881d326dc4d4898d1342123c33a94ad01d226d2078cfe501f603bc069c98f01a629a2077c12317b203ec5378fe5137a03b60578a4081d7022453b40e98baa1a0421b85dd03721e5488b40e7949e29944c791190151039633f870100da2b72071c6752369035e044850a81ab14b409140d3a8ea2832037c06f0a15021e07f918109de021a068d475146d031e07680d5008e163416585d8815f0b3410d408980de048c2f782dd011201bc091866114d23f94003898f14aa17ac478860d01b22994533861d0d0a0b242c6932f1419022616e806f024602bc0449503287a3c3c4e7408982461a2c037851117b20b74057831305461acc330808921a6031c06880d3020e035c30d85eb01b22b6a068cfd9098a0e245848496818f0224091806f015e088c003861d0d0a016c068408982461a2c288806f17b20b740578223000e0c4c15186610d6a031c30e868501a217e416485a10b1a04048e78a270cde1a444268787056e066c0ab85a52a2e11642a5808900924b24155819303150346091868b00de))) (q (q (ReplayFast.packedGroup 6 0xad43758f090286163451b844f033653b450a4073824602c4008950701ca06140938201059a18541998fed02421eb430e882680e3013ca1c4063813a048a02fc25f001d00be186802e80b70c6c1a74053863641c2009c31b0025013e190808680870d14048404186362ca2002c00509e100ee186814a807319ec31f402f866a0d7200fc6ad1fae1ca442d4011824600440468aa1003e048c008808d009a00ec021802f008200e409f404d8a6a54940ef861d1091010ea8189fa8077007c09180112a0627ec09180112a0e048c008808d14d2010409f803b03562a8201cc1ab14d1004600f81230072142c0218af1027e197423b804100223f5c51e821d136e006454240118082216c7e295cd043a28ec5509075002227ec4099481055a4102008c5330021010e285866b1622292201cc01f09b6452400f8039019e452a01cc01f0246136c3418477019e1afc0fd810f18124144299923920f1007e00f8122805f04fc017808a803f010409f8abb007611bc00f8a8509fa010c578851920fa1c6c4328038808704fc020801f150a13f455d846f09c6023407d907d0e36219409f804109fa00ec01c401f957604fc00f8add0cc6010c5348a3b00820d9c09f4043803e2b74020846f027e1ab400c8a3b136e1de4b05404182460104566855d027e0c6c067800103f2009a020c123159a28ec5ec8af114d22f8c09f403d819e000201dc13f0bda137400f8adc805f007c4ce40278642022200fc01f0043143c050401f898a00847ec81f50712007c01385d50a1e125c415869b005e029420692af01be104400740278042009a00fc021003e00ec2ea802680770e2401d805a80433f6426281f5071217ec1e6850f007a00848448413234a187c6678653060d00ee2878b1a804f143c02f40218a1e06d402f401f871207c200dc59f2352528c2d391a726d215a2005c01b001619fc37c86230b7242f401b8295255e0ea4010801f02462a544f6950700c60cbc52d40218036002c0018aba803f0374960401d8ef228e200dd0bd00362b9400580030cfe46cc85e801b02422b9400580030cfe1be431180210baa048c118801d28be1fd200eca9f15964c1427d81c10d4e017c8c286a280370084005867f0df2188c30391fb0a2a16e485e801b027e04140018391003e3e2400e858d109e207481c87d7106e18b42db842504c2009a011c58f02c5007e005867f0df2188c85e83a88037002c33f86f90c4642f41d48023004219fc37c862300360ad4550401b8cfe007c27d801b217a47ec28a80230cf200842dc8391109e20743f1849108da12a46d78227037a1aac773401b80460084005867f0df2188c2dc90bd00062a841c88f891f5e01ec866801b004f55b477340238042002c33f86f90c4642f42c6802707220ea47c480230d4a000c35b867f0c460ea42e3813d00363b9c607818d062e15ac75e82bd1f31006e1308037003634ba00fc021001619fc37c86230c0e42f400f803b004e0e441d48faa80770ea47d583911542179c020401f804219fc37c86230c0e143c26e801f00762a84020c04110d2287a020d039106e18b201dc84f102e1c6401cc31b0d89007e005867f0b1a007c00186a2803f19fc37c86230016009c2c691fb0d46133c059801f1599009e2c68aa100060072010c00b0cfe1be431191fb0a2a16e485e8021000627e44f183910046213c40b881d0fe21f5c36389e10752009c9828fab0a0627c2013c00b0042000c33f85b90df2171c2ea8103217a27e431189e30046213c40b880d0e3247ec28a8391103a1f5c36389e10c0e179c81c88370c56112c01389f709f6017a013d1c70cc6529c2bd40238b1a0072010c67f0b7227ea005d1fb0a6a048a002c021102a061c0108005004e03240108005004e002c40a827d0046025a013c021102a05840b6802704da0202013c005102a05b40b08021018a228401381ff224e4e6403a4027804220540b687c91e3d008600288150042009c0b09230804f010440a8e51004e05b477083571daa3b2c09a81f718a5009e020800500423f4c765402180822054010816d1dc2058472883571daa20b47654021800a2054010802383ba555a010c04100e63b845fb80051ca20d5c1aa8ed51db23b2c0fb825901ba09d42e680c6800b01040218417004600847728e25085a3ba401380bf000a01c4770400590fa01041778ed9007239446bc8005009a4eea01cc005009a013c029804102a205346bc8eed08b632ba013c0410042009c770802300720cb40ff832f042221da01cc9d910fa07fc1998210804f20540b680230695008640a802704fa0082013c027017e4c5c0468027016a205401c81ed007500e601380bf004607fc11d40278046010c0138f85007250fc2934039808620549a3923302aa3d72013c81500724d1c919811b004e01d670a8096807310d421691bf00ea009c70a936b0072025a03ac435085a46fc40a91db230e044c03a81d704da025a011c815004602fc05e8219010a09f4893904505525604016839d1285021601182190c4e02f405f88150082010c772842d010a449c82282a903325602042c02300e70104038c2711d9500e676688148047205405d8085004305b403880c1004600841ec81d90072046a038c07300e2074401380e2810b02ec04282fb0d7601040218ee5070201049f48eca8177) (ReplayFast.packedGroup 6 0x3fa404989e32a062a541b38a1e803f023c54c401d802e01cc00e92ad10ce1c7452f803b145d007695683cb0c1a005c18d85e70d5a218c00e80ed0012209400f80710356080c4c2407193b208044c7401f8bce0f2c30686ad104a005ca818071131e296c332846f003e2832038c203135211bc33285b3131900764318071003a00d2038c80f21210076433871d002e179c00e950300e10076433871d002e007452d803b144d007600188670e3a216c3f783cb002e179c23793050a2e13ec00e807180e2273c0d58a0c803b0084431880f10c218342f386ad0c4a0d24107809f0aea01dc00e8ada80ef1a14a3d818a80e70c6c0398077002e0c8401e4077a1362f6403b8507006a113c27a814907ce12ec4628a9480ef0c6c5ec803d019e01dc039404d89c605cc0b8816b009901de01b8235048e01dc332805a80ef426c35c860705560f5c055892480e701cc02580cb019d01ce00b80cf00be07e401340718dd600ec4ec406f823e01ae093803500ce02a4081832d006a048c04783490342118c0828c4b0c1a1bdc07280ab1e39019e093806583aa0432027c3c3078e03ba022c2e11ec500d60838045006a2a2a022c0110246011433281e910b63fa400b8a4f27ba2782022c6652a0629f40d68017149e29fc1b38a14806b0044037803502461b64067804e806b048c03786d9019e019400780450069019636c80cf00ca048c08386650bce182c03793072a020c2c1bd935500ce19dc33a8fbf0fe6285c8a58a7c80cb01bc091806b0db201c4067807306563f3489380e1001e2164032406b80d6048a03ac337004d01ae0838073065601bc7e6831b224e1b64035807510b2033c061806700ee1634144802903c101de8938fcd27de520410c85651a02171c2e6804126c602e499294f480eb01cc36c81c328ea078a035d1271f9a01aa039c035024501ae0c783df060900d6083806f0db2033c01a806f0db2033c027807300ce42bc07b8e3700d605440a98e771b4e212c5c240738db2033c0f5810680d71b64067806f00ce03dc7c7806b03c1019e36c80cf006d013e283943900ce013c07b803680e306c453f406f942a293c5f1810680b3118c0d08f8c80af1adc312834c8047008c09040498d0a012201ac32103d5001e0088321002e001c01a404586563f3201ac017023e0064083801900e2142c335860b0bd23f34195904910de201c348866b0cb6084c35d858d0b2e164c0b181210bfa4b8c03b817b03420112006c00d019d00ce3058c55183d00a6111803700f201ac19580331f7e1fcc02582190246411442c8028806701ac1958223006e3efc3f9804b002e01e42f5830b05d625ec6148c2502462164a408e33224e0a7c02b8ead006600d419a850b0ce201640af819d0cc2030c5698d9700e61cac490877d025601f4037407381e611bc23a84e727824c4c7b28e0b00fe05bc69140598ce225ec2f58fd70cca218c43088670efa1e24403871d06c21a4c03e806f038d00d611180371f7e1fcc4bd804b00f20c2c03581232902015c756829f1c662164612801700be0bac02c8341022a00d43d185db022e1d3c9d58e0a80b3048c4bd80730212156402c80d080e7088c025807929020a7c4bd80371f7e1fcc7198fd70cca182c78488670e3a0d8425585da806b520414f832b224e21644bd801706160bac1a0850b022a1e840d18fd70b6a176c3ac8a3710c6291c07986210272051401a8a23040a286c306890e80d7088c03c803702463efc3f9804b068621647aa897b0052520202cc22306320004a3a80371f7e1fcc02580790bd6182c195812310b252043278057005225ec08486610cd64cc406c858d02ba15942b486210b9a0e1c2c280412382026c9b140299f7e452c2828029022e01640ba4063819e012a026ce871a62387471c82f9125d010e305942906be0d6c1b9862f025a069c309402d941623145124027802e009c00b80cf03d6040a00bc02d00ea0d1403d8321245208648468625005a3efc091823d2a06216400b81172a41005e1a2922902ca00b4008807b002e016490b917f29dd010615380d2805b048c0208073013a1574231802d1816065479a855d00e601040168195013a302c1a3806302a2021c0f7402d868e010404e9229211a010c0b2816900590106020834502462164893801100f6005c04f8124808301042ae83d1016e45cc28483210a560624035800e8083048c1a3804d010201cc08180730d5a27b44f8898508de273c89380950c9227da016c02d0aba048a016c08100e61aec02084fb03220654312821910b2449c0429217008602e40164041809a01cc008812301160234020885b0fde278c54c8a7b152a1dd4846408d82460414045c04d010201ec18580870022123c22781a114fe29f45b49236810f118c005804d0102004403d801701621aec893808516ca3ccc79a869d035e3ce474d81531b0a0efc0f2854f18ee441a042c00b009a0204008807b002e0a547df8859242e45fc08b94ef00b25482026c123287e0132040c32100f500b601680110282329c1c38125032501ee180801100c60c1418185d7043e0aa409185a900060492031c123039e01cc0318463295e48d414a8c0b1e1901d60e5829480e701cc091855d013a0044a83807b0dda01d43758a1e80f71bac4c6407587960c6c30782010fee080418d860f0cca)) (q (ReplayFast.packedGroup 6 0x19c3f98677000e460432285048003023c067925f00120034a80801300de182c0868001061a4f540ac40018012023c067800d0026540403780bf021a0004299860b0662145437088750e3a21c44078051061a0a8c099810b0cea010a000c009002654040378223017e097c04780cf033e000402e801509ca00fc09340158446097c0678d37152e33641228f42801b023c004804b260e0c2c014806d01e1002e047925f001216f4005800d019e012c983830b005203c49ea898c801b16f42e18013006a0f1c0064013844602fc04780cf00e10036a80808f00122b4c097830d205a0562005c5bd0b6e170c047925f0012002c01a83c70792053c5698337001a03ac009812f061a0a8ca1e88450dba08e40fe812d002a132a009cb8d24be00240a7918102b2193c0208615005604a2006c00928ea0562005c08f0112143c1e0808f001200648dc81a5089616f42db85c30c5e20d43cc8bcf02190016005802700060024067800d000a0684231818100890016067800907c2426c287853917da3ee400d81e7003a004c0ed92cb039a3edc00283bb020a04cc08585010a1611543fd84d10e4900767dc811d03063a2c20792008027033c009401b819e4acc1e9801385d225ec041400d8006002c004800d213646f40bc81050216047c09d816320b611bc4378779024d003600180cf004e065c08086810016188400e80090342118c636800d0026540410c9481003645040c992a12229004e23180090342033c037817702ce079c02c804d0a71003600481a108c63a1c79d917901560d0c025400b8012000c013800b2b261264056811f024e05eca41947510de03943c99501021a067c006803e80171264056811901ea520c15082cd066a51d4437886b01ce1e243c993c12a020b140dd80130372071c638866701ad000e00e80090042000c34290090205000e010801d004a002408180030012005c035850f0692402400584450352060417083a9071249ec7b340218012005c035850f003a00940018165038a2f640bf80270c4a0d240868127021604ec19682cd0cfa11bc01091bd0092058c0dc80688043067c085810502ca0ea409083911ed23d3c076869d0042008c7c34027803a002408140258012540c081401d8012009c00e802504be00240678089005a00dc12f81d2805b001c0864025803a033ca88943d0596452c285401f866e41bc438880f04be00c4044401d805a0074004802f003e00940df815d022a055c08c854516d61abc19b81b7264200cc43886291f922632012c3330072018401980ff01ea00948374039859a0a84199860f28ea00e407c403384be00640188035106e17a422790390066011a00fc147003e056a017c1bf061a07543b48114805b0024013c01700cd007e0ea81c90261007600e801f002e0024032401f803a097c00480cf006e09a495782cd01063d8c84d81a0803b097c00481570232007408a905b10e221b4407879921224f7401a815b0032022200ec009002e01ac001861d02b6143c00e81b9038a012200ec207065e02643c08799179d0036198830d03661f5433b802f2432195486f4009803e0c6c33295f710c6203c004803110b63f140069483003a01cc2f380272a62575c2e48572804f002418d86652bee218c00f885b1f8a0034a41880f0062009c15c8a0c804f002401e803506361994afb88630bce007c42d8fc5001a520c0108a3701d216342cb8073003a203c01880270ae600b451982430d12028c01d8c08807b01cc00f8665001a0c6cafb885b1f8a520c3d78a2e807704440c38ef0806300648488034804f0c6cafb885b1f8a520c0138a67057228c2013c31b2bee216c7e285e72156014c28d8054801b002418d801d0cca57dc430878910ce1c7400f860d0bce218c407862d00b6114c22a9091006a006452081c7059a495c01d803106c2079446d855480130c6c33295f710b63f1400f801d00e600245699483131a0c6cafb8863101e1df4884860d1e124d3c848844b0b1a00d4262850f019a0352004c03d06361994afb885b1f8a007c00487af2bae520c01a832b00ea449c42c9307013e2634092800d0051002600f83cb007a0c6c33295f710c600744de800900520074067400986364c1c0048209004d00f600e8062803f199403d801d063600f40678073003e2b4c2f395f710c6216c3c18fc52906017c03a800f20961a5402983210cea01e403e906d0372273404c857280fb516429289ea80bf01cc00e801f15a60c6cafb885b1f8a520c03d805f003a0c6c01e80cf00e6007c56982672a0200a44c6405f863657dc42d8fc52906412c33a805f0272289203dc073003a007c569831b0cca57dc42d8fc52906287203cc9f307d2299a03ac07510a9017e18d85e728c2014c518401f803e007402f8077063600f4067802900f254044de8589131901e600e831b003e29bc651885b1f8a520c5064077804e276202fc31b007a033c02f83210dd6283200fc01d063600f406785e705d6007c014804b00ee54c49068a0117c6273a03bc25f017e01c401a84fd00bb01dc0a9814d1a6a38ec744805d1b7101de03b8a9719ae05446528c9900ba322a03bcd3502a20afc67d8cf3074e338a038c25f014e465422e401f803a007ca2682cd143d007e198832d14450076039831b002e023c00e801f14aa199465182a310b6) (q (ReplayFast.packedGroup 3 0x240018133026e047c0908673000e0a8c186833126661e9c4198042800f002400281210006047c086801f024e01dca3a950101c9000e000800917b200340014005800200141e080092872013c01a850f0b6e003c00380f5002e051c00580e700ae46e407e844b03e5002e0048001002e051c0578118800f002400083c12872013c01a817b0016051c00c8006801f00240008005078250e4006c3cb0275002e2de85c305460c34198817d05e1001e08c947501cd00060478009023e023c06780090002003c0058007036a00640818163021a067c2f2823e800f000403a808f019e002400780350bd2040c01b9221024e) (ReplayFast.packedGroup 0 0x11024600040048105000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32514 : (runProg 6 (evenMask 217) (s32514,get4 s32514 0) p32514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h26 h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h112 h120 h122
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32514 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),(R (R Z5297 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1964,(R Z6454 u24 24),Z1964,Z1964⟩,⟨(R u117 Z2788 117),(R (R Z7237 u24 24) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z187 1),(R (R (R Z4094 u15 15) u48 48) u112 112),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1175,(R (R Z5687 u48 48) u112 112),Z1175,Z1175⟩,⟨(R u121 Z2123 121),(R (R Z6736 u24 24) u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3027 121),Z7471,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z503,(R (R Z4594 u48 48) u112 112),Z503,Z503⟩,⟨Z1495,(R Z5859 u120 120),Z1495,Z1495⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6953,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3291,(R Z7640 u24 24),Z3291,Z3291⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5058 u91 91),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1738 u42 42),(R (R Z6166 u64 64) u74 74),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2659,(R (R Z7109 u24 24) u74 74),Z2659,Z2659⟩,⟨Z3538,(R Z7768 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5462 u91 91),Z1070,Z1070⟩,⟨Z1998,Z6510,Z1998,Z1998⟩,⟨(R u117 Z2845 117),(R Z7292 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z264,Z4199,Z264,Z264⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2196,Z6787,Z2196,Z2196⟩,⟨Z3098,(R Z7510 u24 24),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4662 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1534 78),Z5978,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6990,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3351,(R Z7658 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5141 u48 48) u112 112),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1808,(R Z6254 u77 77),Z1808,Z1808⟩,⟨Z2696,(R (R Z7136 u64 64) u74 74),Z2696,Z2696⟩,⟨Z3608,(R Z7814 u64 64),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1114,Z1114⟩,⟨Z2025,Z6558,Z2025,Z2025⟩,⟨(R u57 Z2922 57),Z7400,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z328,(R Z4346 u91 91),Z328,Z328⟩,⟨Z1349,(R (R Z5801 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2235,Z6837,Z2235,Z2235⟩,⟨(R Z3180 u64 64),Z7555,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z618,Z4702,Z618,Z618⟩,⟨(R Z1579 u15 15),Z6034,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2452 u112 112),(R Z7043 u74 74),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3412,(R (R Z7684 u24 24) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z940,(R Z5183 u120 120),Z940,Z940⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R (R Z7176 u24 24) u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R Z5562 u120 120),Z1146,Z1146⟩,⟨Z2060,(R Z6650 u64 64),Z2060,Z2060⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z7430 u24 24),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4486 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R Z5841 u48 48) u112 112),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6895 u74 74),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R Z3235 u64 64),Z7602,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z736,(R (R (R Z4995 u15 15) u48 48) u112 112),Z736,Z736⟩,⟨(R (R u32 (R Z1632 u24 24) 32) u64 64),(R Z6098 u64 64),(R (R u32 (R Z1632 u24 24) 32) u64 64),(R (R u32 (R Z1632 u24 24) 32) u64 64)⟩,⟨Z2602,(R Z7076 u74 74),Z2602,Z2602⟩,⟨Z3470,Z7721,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5251 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z7207,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R Z5419 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1969,(R Z6469 u24 24),Z1969,Z1969⟩,⟨(R u53 Z2807 53),Z7246,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4110 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,(R (R Z5691 u48 48) u112 112),Z1179,Z1179⟩,⟨(R u106 Z2163 106),(R Z6746 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3039 121),(R Z7485 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4623 u48 48) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1499 u77 77),Z5866,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u78 Z2383 78),Z6968,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7644 u24 24),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z814 1),Z5072,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1755 106),Z6193,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2663,(R (R Z7115 u24 24) u74 74),Z2663,Z2663⟩,⟨Z3566,(R Z7781 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u24 24),(R Z5476 u91 91),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2007,(R Z6531 u64 64),Z2007,Z2007⟩,⟨Z2871,(R (R Z7333 u24 24) u77 77),Z2871,Z2871⟩⟩,⟨⟨Z277,(R (R Z4226 u48 48) u112 112),Z277,Z277⟩,⟨(R u121 Z1280 121),Z5741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,Z6795,Z2215,Z2215⟩,⟨(R Z3102 u122 122),Z7516,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4668 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5990,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2440,Z7009,Z2440,Z2440⟩,⟨Z3357,(R Z7665 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z894,(R (R Z5158 u48 48) u112 112),Z894,Z894⟩,⟨(R Z1816 u100 100),(R Z6270 u77 77),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7146 u74 74),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z3615,(R Z7822 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R (R Z5505 u91 91) u120 120),Z1118,Z1118⟩,⟨Z2029,(R Z6568 u64 64),Z2029,Z2029⟩,⟨(R u121 Z2935 121),Z7405,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z333,(R Z4367 u91 91),Z333,Z333⟩,⟨Z1365,(R (R Z5817 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2239,Z6850,Z2239,Z2239⟩,⟨Z3198,(R Z7572 u24 24),Z3198,Z3198⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4923 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1599,Z6050,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7053 u74 74) u77 77),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,Z7691,Z3420,Z3420⟩⟩,⟨⟨Z944,(R Z5208 u91 91),Z944,Z944⟩,⟨(R u53 Z1881 53),Z6342,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2738 117),Z7188,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1158,Z1158⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6669 u64 64),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z2999,Z7434,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z378 68),Z4492,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5845 u48 48) u112 112),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2316,(R Z6905 u24 24),Z2316,Z2316⟩,⟨Z3244,Z7620,Z3244,Z3244⟩⟩,⟨⟨Z740,(R Z5010 u15 15),Z740,Z740⟩,⟨Z1680,(R Z6114 u74 74),Z1680,Z1680⟩,⟨(R Z2610 u122 122),(R (R Z7081 u64 64) u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3489,Z7734,Z3489,Z3489⟩⟩,⟨⟨(R u68 Z999 68),Z5267,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1933,Z6406,Z1933,Z1933⟩,⟨(R u53 Z2756 53),Z7216,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R Z5428 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1974,(R (R Z6489 u24 24) u64 64),Z1974,Z1974⟩,⟨(R u53 Z2817 53),(R Z7256 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R (R Z4162 u48 48) u112 112),Z228,Z228⟩,⟨Z1211,Z5696,Z1211,Z1211⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z6752 u24 24),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R Z3074 u64 64),Z7495,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z532,(R (R Z4651 u48 48) u112 112),Z532,Z532⟩,⟨(R u32 Z1504 32),(R Z5870 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6973 u24 24),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3319,(R Z7648 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),(R Z5111 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6210,Z1782,Z1782⟩,⟨Z2668,(R Z7120 u74 74),Z2668,Z2668⟩,⟨Z3574,(R Z7796 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1102 u24 24),(R Z5483 u91 91),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2013,Z6541,Z2013,Z2013⟩,⟨(R (R Z2884 u24 24) u64 64),(R (R (R Z7342 u24 24) u64 64) u77 77),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨(R Z307 u15 15),Z4234,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u26 Z1302 26),Z5750,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2221,(R Z6818 u24 24),Z2221,Z2221⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7525,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4676,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1557 32),Z6006,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2444,(R Z7026 u64 64),Z2444,Z2444⟩,⟨Z3375,(R (R Z7672 u24 24) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z913,Z5170,Z913,Z913⟩,⟨(R u4 Z1827 4),Z6294,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),(R Z7159 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R Z7839 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3861,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1122,(R Z5528 u120 120),Z1122,Z1122⟩,⟨Z2034,Z6602,Z2034,Z2034⟩,⟨(R u121 Z2939 121),Z7420,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4395 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u26 Z1398 26),(R (R Z5821 u48 48) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2252,(R Z6868 u64 64),Z2252,Z2252⟩,⟨(R Z3206 u122 122),Z7578,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4952 u15 15) u91 91),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1603 u96 96),Z6062,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7068 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,Z7699,Z3427,Z3427⟩⟩,⟨⟨(R Z964 u91 91),(R Z5216 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1905 117),(R Z6354 u24 24),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z7194,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,Z5575,Z1163,Z1163⟩,⟨(R u57 Z2097 57),(R Z6710 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3003 57),Z7442,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4506,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1469,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1469,Z1469⟩,⟨Z2342,(R (R Z6920 u24 24) u77 77),Z2342,Z2342⟩,⟨Z3254,(R Z7632 u64 64),Z3254,Z3254⟩⟩,⟨⟨Z750,(R (R (R Z5037 u15 15) u48 48) u112 112),Z750,Z750⟩,⟨(R u65 Z1700 65),(R Z6129 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z7089 u74 74),Z2634,Z2634⟩,⟨Z3501,(R Z7747 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5285 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,Z6418,Z1942,Z1942⟩,⟨(R u53 Z2760 53),Z7224,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z5452 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1982,Z6494,Z1982,Z1982⟩,⟨(R u53 Z2821 53),Z7279,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4176 u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5725 u48 48) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2189,(R (R Z6778 u64 64) u77 77),Z2189,Z2189⟩,⟨Z3088,(R Z7504 u24 24),Z3088,Z3088⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4656 u48 48) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5962,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2413,(R (R Z6981 u24 24) u64 64),Z2413,Z2413⟩,⟨Z3331,(R Z7652 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z859,(R (R Z5131 u48 48) u112 112),Z859,Z859⟩,⟨Z1790,(R Z6242 u77 77),Z1790,Z1790⟩,⟨Z2683,(R Z7128 u74 74),Z2683,Z2683⟩,⟨Z3591,(R Z7802 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1107,Z1107⟩,⟨Z2021,Z6549,Z2021,Z2021⟩,⟨(R u57 Z2917 57),(R (R Z7387 u64 64) u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z321,(R Z4315 u91 91),Z321,Z321⟩,⟨(R u26 Z1311 26),(R (R Z5797 u48 48) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2225,(R Z6825 u24 24),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7546,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4686,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1564,Z6022,Z1564,Z1564⟩,⟨(R Z2448 u112 112),(R Z7036 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3384,(R Z7676 u24 24),Z3384,Z3384⟩⟩,⟨⟨Z917,(R (R Z5175 u48 48) u112 112),Z917,Z917⟩,⟨(R u4 Z1834 4),Z6309,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R (R Z7169 u64 64) u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3635,(R Z7850 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,Z5540,Z1126,Z1126⟩,⟨Z2046,(R Z6626 u64 64),Z2046,Z2046⟩,⟨(R u121 Z2944 121),(R Z7425 u24 24),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4414,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5837,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6882 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3211,Z7594,Z3211,Z3211⟩⟩,⟨⟨(R u78 (R (R Z701 u74 74) u77 77) 78),(R (R Z4960 u15 15) u91 91),(R u78 (R (R Z701 u74 74) u77 77) 78),(R u78 (R (R Z701 u74 74) u77 77) 78)⟩,⟨(R u32 Z1618 32),Z6082,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2582,(R Z7072 u74 74),Z2582,Z2582⟩,⟨Z3443,Z7710,Z3443,Z3443⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5228 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1913 117),Z6366,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),(R Z7201 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3689⟩⟩,⟨⟨⟨Z175,(R (R Z4062 u15 15) u91 91),Z175,Z175⟩,⟨Z1167,Z5586,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6730 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3013 57),Z7461,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4526 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1474,Z5854,Z1474,Z1474⟩,⟨(R Z2347 u77 77),Z6940,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3259,(R Z7636 u24 24),Z3259,Z3259⟩⟩,⟨⟨(R Z754 u77 77),(R (R (R Z5041 u15 15) u48 48) u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R Z1734 u42 42),(R Z6146 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,(R Z7104 u74 74),Z2646,Z2646⟩,⟨Z3527,(R Z7758 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5293 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z6442,Z1954,Z1954⟩,⟨(R u117 Z2784 117),(R Z7230 u24 24),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3754,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),Z5301,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,(R Z6456 u24 24),Z1965,Z1965⟩,⟨(R u117 Z2789 117),Z7238,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R (R Z4095 u15 15) u48 48) u112 112),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1176,(R (R Z5688 u48 48) u112 112),Z1176,Z1176⟩,⟨(R u121 Z2125 121),(R Z6740 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3028 121),Z7472,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4596 u48 48) u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1496 u77 77),Z5860,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u106 Z2379 106),(R Z6958 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7641 u24 24),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z785 78),Z5059,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u106 Z1743 106),(R Z6170 u77 77),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,(R (R Z7110 u24 24) u74 74),Z2660,Z2660⟩,⟨Z3540,Z7776,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5463 u91 91),Z1076,Z1076⟩,⟨Z2001,Z6526,Z2001,Z2001⟩,⟨(R u117 Z2846 117),(R (R Z7295 u24 24) u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4206,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5735 u48 48) u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2198,Z6791,Z2198,Z2198⟩,⟨(R Z3099 u122 122),(R (R Z7511 u24 24) u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4665 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1535,(R Z5982 u24 24),Z1535,Z1535⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6991 u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3352,(R (R Z7659 u24 24) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z882 26),Z5142,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1813 u100 100),(R Z6258 u77 77),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2701,(R Z7139 u74 74),Z2701,Z2701⟩,⟨Z3609,(R Z7816 u64 64),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R Z5494 u91 91),Z1115,Z1115⟩,⟨Z2026,Z6561,Z2026,Z2026⟩,⟨(R u57 Z2927 57),Z7401,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z329,(R Z4358 u91 91),Z329,Z329⟩,⟨Z1358,Z5806,Z1358,Z1358⟩,⟨Z2236,(R Z6838 u64 64),Z2236,Z2236⟩,⟨(R Z3181 u64 64),(R Z7556 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z619,(R Z4714 u120 120),Z619,Z619⟩,⟨Z1593,(R Z6038 u77 77),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7045 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R (R Z7686 u24 24) u64 64),Z3413,Z3413⟩⟩,⟨⟨Z941,Z5185,Z941,Z941⟩,⟨(R u53 Z1874 53),Z6330,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),(R Z7177 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1151 u24 24),Z5564,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6658,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2951 57),(R Z7431 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4487 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5842 u48 48) u112 112),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2295,(R (R Z6900 u64 64) u74 74),Z2295,Z2295⟩,⟨Z3237,Z7606,Z3237,Z3237⟩⟩,⟨⟨Z737,(R (R (R Z5005 u15 15) u48 48) u112 112),Z737,Z737⟩,⟨Z1659,(R Z6100 u64 64),Z1659,Z1659⟩,⟨(R Z2607 u122 122),(R Z7078 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3471,(R Z7722 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5261 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1928,Z6394,Z1928,Z1928⟩,⟨Z2753,Z7209,Z2753,Z2753⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1043 53),(R Z5423 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1971,(R Z6470 u24 24),Z1971,Z1971⟩,⟨(R u53 Z2808 53),(R Z7247 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4122,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,(R (R Z5692 u48 48) u112 112),Z1180,Z1180⟩,⟨(R u106 Z2164 106),(R (R Z6747 u64 64) u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3052,(R Z7487 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z520,(R (R Z4624 u48 48) u112 112),Z520,Z520⟩,⟨Z1500,Z5867,Z1500,Z1500⟩,⟨(R u78 Z2384 78),(R Z6970 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7645 u24 24),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5090 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),Z6198,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,(R (R Z7116 u24 24) u74 74),Z2665,Z2665⟩,⟨Z3568,Z7785,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u24 24),(R Z5478 u91 91),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2008,(R Z6532 u64 64),Z2008,Z2008⟩,⟨(R Z2880 u64 64),(R (R Z7334 u24 24) u77 77),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z281,(R (R Z4227 u48 48) u112 112),Z281,Z281⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5743 u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2216,Z6798,Z2216,Z2216⟩,⟨(R Z3104 u122 122),Z7520,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4670 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1553,Z5994,Z1553,Z1553⟩,⟨Z2441,Z7010,Z2441,Z2441⟩,⟨Z3359,(R (R Z7666 u24 24) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z897,Z5163,Z897,Z897⟩,⟨Z1817,(R Z6282 u77 77),Z1817,Z1817⟩,⟨(R Z2716 u100 100),(R Z7152 u74 74),(R Z2716 u100 100),(R Z2716 u100 100)⟩,⟨Z3616,(R Z7829 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,(R Z5506 u91 91),Z1119,Z1119⟩,⟨Z2030,Z6577,Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z7409,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z334,Z4376,Z334,Z334⟩,⟨Z1394,(R (R Z5818 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2240,(R Z6855 u64 64),Z2240,Z2240⟩,⟨Z3199,(R Z7575 u24 24),Z3199,Z3199⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4930 u15 15) u48 48) u112 112),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6054 u24 24),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7056 u24 24) u74 74) u77 77),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,Z7695,Z3422,Z3422⟩⟩,⟨⟨Z947,(R Z5210 u91 91),Z947,Z947⟩,⟨(R u53 Z1885 53),(R Z6346 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),Z7189,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1160,(R (R Z5569 u48 48) u112 112),Z1160,Z1160⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6670 u64 64),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3000 57),Z7436,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4498 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1447,(R (R Z5846 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2320,Z6910,Z2320,Z2320⟩,⟨Z3245,(R Z7622 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z741,(R (R (R Z5022 u15 15) u48 48) u112 112),Z741,Z741⟩,⟨(R u65 Z1689 65),(R Z6118 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u122 122),(R (R Z7083 u24 24) u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3493,(R Z7740 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z1002 68),Z5277,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,Z6409,Z1935,Z1935⟩,⟨(R u53 Z2757 53),Z7217,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z5429 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1975,(R (R Z6490 u24 24) u64 64),Z1975,Z1975⟩,⟨(R u53 Z2818 53),Z7259,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4164 u48 48) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1229 u96 96),Z5699,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6753,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R Z3075 u64 64),(R Z7501 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4652 u48 48) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u26 Z1505 26),Z5914,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u78 Z2394 78),(R Z6976 u24 24),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3321,(R Z7649 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),Z5113,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6226,Z1787,Z1787⟩,⟨Z2671,(R Z7122 u74 74),Z2671,Z2671⟩,⟨Z3575,Z7797,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3826,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R Z5485 u91 91),Z1103,Z1103⟩,⟨Z2014,Z6542,Z2014,Z2014⟩,⟨(R (R Z2885 u24 24) u64 64),(R (R Z7352 u64 64) u77 77),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨Z315,(R Z4238 u120 120),Z315,Z315⟩,⟨(R u26 Z1305 26),Z5752,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2222,(R Z6819 u24 24),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4678 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1558 32),Z6010,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2445,(R Z7030 u64 64),Z2445,Z2445⟩,⟨Z3376,(R Z7673 u24 24),Z3376,Z3376⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5172 u48 48) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1828 4),Z6298,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R Z7160 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3625,(R Z7841 u64 64),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3862,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1123,Z5534,Z1123,Z1123⟩,⟨Z2036,Z6606,Z2036,Z2036⟩,⟨(R u121 Z2940 121),Z7421,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4396 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1399 32),(R (R Z5822 u48 48) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6871,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3207 u122 122),Z7582,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4954 u15 15) u91 91),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1607 32),Z6066,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2560,(R Z7069 u74 74),Z2560,Z2560⟩,⟨Z3428,Z7702,Z3428,Z3428⟩⟩,⟨⟨Z966,(R Z5217 u91 91),Z966,Z966⟩,⟨(R u117 Z1907 117),Z6358,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z7195,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1164,Z5576,Z1164,Z1164⟩,⟨(R u57 Z2099 57),Z6716,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3010 57),(R Z7443 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4508,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1470,(R (R Z5850 u48 48) u112 112),Z1470,Z1470⟩,⟨(R Z2344 u77 77),(R (R Z6931 u64 64) u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3256,(R Z7633 u24 24),Z3256,Z3256⟩⟩,⟨⟨Z751,(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),Z751,Z751⟩,⟨Z1706,(R Z6130 u74 74),Z1706,Z1706⟩,⟨Z2635,(R Z7093 u74 74),Z2635,Z2635⟩,⟨Z3505,Z7751,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z1010 68),Z5287,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,Z6422,Z1945,Z1945⟩,⟨(R u53 Z2761 53),(R Z7227 u24 24),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R Z5453 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z6498,Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z7281,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4178,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5730,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2191,Z6779,Z2191,Z2191⟩,⟨Z3095,(R Z7506 u24 24),Z3095,Z3095⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4658 u48 48) u112 112) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5966 u77 77),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2415,Z6985,Z2415,Z2415⟩,⟨Z3337,(R Z7653 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z864,Z5133,Z864,Z864⟩,⟨Z1791,(R (R Z6246 u24 24) u77 77),Z1791,Z1791⟩,⟨Z2690,(R Z7129 u74 74),Z2690,Z2690⟩,⟨Z3593,Z7805,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z1108,Z1108⟩,⟨Z2022,Z6553,Z2022,Z2022⟩,⟨(R u57 Z2918 57),(R (R Z7394 u64 64) u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z322,(R Z4322 u91 91),Z322,Z322⟩,⟨Z1343,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1343,Z1343⟩,⟨Z2230,(R Z6827 u24 24),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7549,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4694 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,(R Z6026 u64 64),Z1566,Z1566⟩,⟨(R Z2449 u112 112),(R Z7038 u74 74),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3385,(R (R Z7677 u24 24) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z922,(R (R Z5176 u48 48) u112 112),Z922,Z922⟩,⟨(R u4 Z1836 4),Z6310,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R (R Z7171 u64 64) u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3637,(R Z7851 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,(R (R Z5552 u48 48) u112 112),Z1127,Z1127⟩,⟨(R Z2052 u48 48),Z6630,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7426 u24 24),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z365 68),Z4419,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z5838 u48 48) u112 112),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u106 Z2271 106),(R Z6883 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3232 u64 64),(R Z7596 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨(R (R u32 (R Z1628 u24 24) 32) u64 64),Z6086,(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64)⟩,⟨Z2585,(R Z7073 u74 74),Z2585,Z2585⟩,⟨Z3445,Z7712,Z3445,Z3445⟩⟩,⟨⟨Z970,Z5229,Z970,Z970⟩,⟨(R u117 Z1914 117),Z6370,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),(R Z7203 u24 24),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4066 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,(R (R Z5656 u48 48) u112 112),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6731 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3014 57),Z7462,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R (R Z4527 u48 48) u112 112),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨Z1475,Z5855,Z1475,Z1475⟩,⟨Z2348,(R Z6945 u64 64),Z2348,Z2348⟩,⟨Z3260,(R Z7637 u24 24),Z3260,Z3260⟩⟩,⟨⟨(R Z755 u77 77),(R Z5042 u15 15),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1735,(R Z6154 u74 74),Z1735,Z1735⟩,⟨Z2647,(R (R Z7106 u64 64) u74 74),Z2647,Z2647⟩,⟨Z3530,(R Z7762 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5294 u48 48) u112 112) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,(R Z6446 u64 64),Z1957,Z1957⟩,⟨(R u117 Z2785 117),(R Z7232 u24 24),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1033 53),Z5305,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1966,(R Z6458 u24 24),Z1966,Z1966⟩,⟨(R Z2805 u120 120),Z7240,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4096 u15 15) u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z6741 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3036 121),Z7477,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4621 u48 48) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1497 u77 77),Z5861,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u106 Z2380 106),Z6964,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3312 u96 96) u120 120),(R (R Z7642 u24 24) u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z5066 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1744,Z6174,Z1744,Z1744⟩,⟨Z2661,(R (R Z7112 u24 24) u74 74),Z2661,Z2661⟩,⟨Z3563,Z7779,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z5473 u91 91),Z1093,Z1093⟩,⟨Z2003,(R Z6529 u64 64),Z2003,Z2003⟩,⟨(R u117 Z2847 117),(R Z7329 u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4220,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1248 57),(R (R Z5736 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z6792 u64 64),Z2207,Z2207⟩,⟨(R Z3100 u122 122),Z7512,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4666 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1536 78),Z5986,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2438,(R Z7000 u64 64),Z2438,Z2438⟩,⟨Z3353,(R Z7661 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z887,Z5143,Z887,Z887⟩,⟨(R Z1814 u100 100),(R Z6262 u77 77),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2707,(R Z7142 u74 74),Z2707,Z2707⟩,⟨Z3613,(R Z7817 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3839,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R Z5501 u91 91),Z1116,Z1116⟩,⟨Z2027,Z6562,Z2027,Z2027⟩,⟨(R u57 Z2928 57),Z7403,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z330,(R Z4359 u91 91),Z330,Z330⟩,⟨Z1363,Z5809,Z1363,Z1363⟩,⟨Z2237,Z6842,Z2237,Z2237⟩,⟨(R Z3182 u64 64),(R Z7567 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4731,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1594,Z6042,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7047 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R (R Z7687 u24 24) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z942,(R Z5189 u120 120),Z942,Z942⟩,⟨(R u53 Z1877 53),Z6334,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2736 53),(R Z7182 u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1153 u24 24),(R (R Z5566 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6662,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7432 u24 24),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4488 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R (R Z5843 u48 48) u112 112) u120 120),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2299,Z6902,Z2299,Z2299⟩,⟨Z3242,Z7615,Z3242,Z3242⟩⟩,⟨⟨Z738,(R Z5007 u15 15),Z738,Z738⟩,⟨(R u1 Z1663 1),(R (R Z6106 u74 74) u77 77),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),(R Z7079 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3472,(R Z7731 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z986 4),Z5263,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1929,(R Z6398 u64 64),Z1929,Z1929⟩,⟨(R u53 Z2754 53),Z7213,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1044,Z1044⟩,⟨Z1972,(R Z6471 u24 24),Z1972,Z1972⟩,⟨(R u53 Z2809 53),Z7248,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4130 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,Z5693,Z1181,Z1181⟩,⟨(R u106 Z2173 106),Z6749,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3072,(R Z7488 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z523,Z4640,Z523,Z523⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5868,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u106 Z2391 106),(R Z6971 u24 24),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7646 u24 24),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨Z2666,(R (R (R Z7117 u24 24) u64 64) u74 74),Z2666,Z2666⟩,⟨Z3570,(R Z7786 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u24 24),(R Z5479 u91 91),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2010,Z6533,Z2010,Z2010⟩,⟨(R (R Z2881 u24 24) u64 64),(R (R Z7337 u24 24) u77 77),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4228 u48 48) u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u26 Z1299 26),Z5745,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2219,Z6800,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7521 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4672 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1554 32),Z5998,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2442,Z7013,Z2442,Z2442⟩,⟨Z3372,(R Z7667 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z903,Z5164,Z903,Z903⟩,⟨(R u4 Z1822 4),(R Z6286 u77 77),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2717 u100 100) u120 120),(R Z7155 u74 74),(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩,⟨Z3617,(R Z7831 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3859,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1120,(R Z5508 u91 91),Z1120,Z1120⟩,⟨Z2031,Z6578,Z2031,Z2031⟩,⟨(R u121 Z2937 121),(R Z7411 u24 24),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4392,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2241,(R Z6862 u64 64),Z2241,Z2241⟩,⟨Z3200,(R Z7576 u24 24),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4933 u15 15) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6058,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7062 u74 74) u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R Z7696 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z950,(R Z5214 u91 91),Z950,Z950⟩,⟨(R u117 Z1900 117),(R Z6348 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),(R Z7190 u24 24),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,(R (R Z5570 u48 48) u112 112),Z1161,Z1161⟩,⟨Z2083,(R Z6672 u64 64),Z2083,Z2083⟩,⟨(R u57 Z3001 57),Z7437,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z384,Z4502,Z384,Z384⟩,⟨Z1449,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1449,Z1449⟩,⟨Z2322,Z6914,Z2322,Z2322⟩,⟨Z3246,Z7627,Z3246,Z3246⟩⟩,⟨⟨Z748,(R (R (R Z5029 u15 15) u48 48) u112 112),Z748,Z748⟩,⟨(R u65 Z1692 65),(R (R Z6122 u24 24) u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z7084 u74 74),Z2613,Z2613⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5278 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z6410,Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z7220,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1976,(R (R Z6492 u24 24) u64 64),Z1976,Z1976⟩,⟨(R u53 Z2819 53),Z7266,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4166,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5718 u48 48) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6758,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨Z3084,(R Z7502 u24 24),Z3084,Z3084⟩⟩,⟨⟨Z541,(R (R Z4654 u48 48) u112 112),Z541,Z541⟩,⟨(R u26 Z1507 26),Z5954,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2401,(R Z6978 u24 24),Z2401,Z2401⟩,⟨Z3323,(R Z7650 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z851 65),Z5114,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z6234 u77 77),Z1788,Z1788⟩,⟨Z2673,(R Z7126 u74 74),Z2673,Z2673⟩,⟨Z3577,Z7800,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3827,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R Z5486 u91 91),Z1104,Z1104⟩,⟨Z2016,Z6545,Z2016,Z2016⟩,⟨(R u57 Z2914 57),(R (R Z7361 u64 64) u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z316,Z4246,Z316,Z316⟩,⟨(R u26 Z1308 26),(R (R Z5789 u48 48) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2223,(R Z6821 u24 24),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7536,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4680 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1560 32),Z6014,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2446,(R Z7033 u64 64),Z2446,Z2446⟩,⟨Z3380,(R Z7674 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5173 u48 48) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1831 4),(R Z6302 u24 24),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2723 53),(R Z7161 u74 74),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3632,(R Z7842 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3864,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1124,(R (R Z5535 u48 48) u112 112),Z1124,Z1124⟩,⟨Z2040,Z6610,Z2040,Z2040⟩,⟨(R u121 Z2942 121),(R Z7423 u24 24),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4398,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1401 32),Z5823,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6873 u64 64),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3208,Z7585,Z3208,Z3208⟩⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R (R Z4955 u15 15) u91 91),(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨(R u32 Z1609 32),Z6074,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2576,(R (R Z7070 u24 24) u74 74),Z2576,Z2576⟩,⟨Z3430,(R Z7704 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z967 u91 91),(R Z5219 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1909 117),Z6361,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),Z7196,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R Z5583 u120 120),Z1165,Z1165⟩,⟨(R u57 Z2100 57),(R Z6719 u24 24),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),(R Z7452 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4518,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1471,(R (R Z5851 u48 48) u112 112),Z1471,Z1471⟩,⟨(R Z2345 u77 77),Z6933,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3257,(R Z7634 u24 24),Z3257,Z3257⟩⟩,⟨⟨(R Z752 u77 77),(R (R (R Z5039 u15 15) u48 48) u112 112),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1712,(R Z6138 u74 74),Z1712,Z1712⟩,⟨Z2639,(R Z7096 u74 74),Z2639,Z2639⟩,⟨Z3506,(R Z7753 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u68 Z1012 68),Z5290,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1948,Z6426,Z1948,Z1948⟩,⟨(R u53 Z2762 53),(R Z7228 u24 24),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z5456 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,Z6502,Z1986,Z1986⟩,⟨(R u117 Z2843 117),(R Z7282 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4182,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5732 u48 48) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2193,(R Z6781 u24 24),Z2193,Z2193⟩,⟨Z3096,(R Z7508 u24 24),Z3096,Z3096⟩⟩,⟨⟨Z546,(R (R (R Z4659 u48 48) u112 112) u120 120),Z546,Z546⟩,⟨(R u32 Z1515 32),Z5970,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2418,Z6986,Z2418,Z2418⟩,⟨Z3339,(R Z7654 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u26 Z869 26),(R Z5134 u120 120),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1802,(R Z6250 u77 77),Z1802,Z1802⟩,⟨Z2692,(R Z7131 u74 74),Z2692,Z2692⟩,⟨Z3594,Z7806,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3832,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1110,Z1110⟩,⟨Z2023,Z6554,Z2023,Z2023⟩,⟨(R u57 Z2920 57),(R (R Z7397 u64 64) u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z323,(R (R (R Z4342 u48 48) u91 91) u112 112),Z323,Z323⟩,⟨Z1346,(R (R Z5799 u48 48) u112 112),Z1346,Z1346⟩,⟨Z2233,(R (R Z6828 u24 24) u64 64),Z2233,Z2233⟩,⟨Z3158,(R Z7551 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z592 68),(R Z4696 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R Z6028 u64 64),Z1568,Z1568⟩,⟨(R Z2450 u112 112),(R (R Z7041 u24 24) u74 74),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3386,(R (R Z7681 u24 24) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z935,(R (R Z5177 u48 48) u112 112),Z935,Z935⟩,⟨(R u4 Z1837 4),Z6318,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R (R Z7172 u64 64) u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3639,(R Z7852 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1128,Z5557,Z1128,Z1128⟩,⟨Z2053,Z6642,Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z7427 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4484,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u106 Z2272 106),(R Z6886 u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3233 u64 64),Z7598,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 (R (R Z703 u74 74) u77 77) 78),(R (R Z4975 u15 15) u120 120),(R u78 (R (R Z703 u74 74) u77 77) 78),(R u78 (R (R Z703 u74 74) u77 77) 78)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6090,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2598,(R Z7074 u74 74),Z2598,Z2598⟩,⟨Z3446,Z7715,Z3446,Z3446⟩⟩,⟨⟨(R u4 Z973 4),(R Z5231 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z6374,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),Z7204,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4067 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,(R (R Z5673 u48 48) u112 112),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6733 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3015 57),Z7466,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4528 u48 48) u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1478,Z5856,Z1478,Z1478⟩,⟨Z2356,(R Z6947 u24 24),Z2356,Z2356⟩,⟨Z3261,(R Z7638 u24 24),Z3261,Z3261⟩⟩,⟨⟨(R Z757 u77 77),(R Z5044 u15 15),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R Z1736 u42 42),(R Z6158 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,(R (R Z7107 u24 24) u74 74),Z2649,Z2649⟩,⟨Z3531,(R Z7765 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z1018,(R (R Z5295 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1961,(R Z6450 u24 24),Z1961,Z1961⟩,⟨(R u117 Z2786 117),(R Z7235 u24 24),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),Z5312,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,(R Z6462 u24 24),Z1968,Z1968⟩,⟨Z2806,Z7242,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z207 65),(R Z4104 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,(R (R Z5690 u48 48) u112 112),Z1178,Z1178⟩,⟨(R u121 Z2128 121),(R Z6742 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3037 121),(R Z7478 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z517,(R (R Z4622 u48 48) u112 112),Z517,Z517⟩,⟨(R Z1498 u77 77),(R Z5864 u120 120),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6965,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7643 u24 24),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5069 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u106 Z1746 106),(R Z6186 u24 24),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2662,(R (R Z7114 u24 24) u74 74),Z2662,Z2662⟩,⟨Z3564,Z7780,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1095,Z1095⟩,⟨Z2004,(R Z6530 u64 64),Z2004,Z2004⟩,⟨(R u117 Z2848 117),(R (R Z7332 u24 24) u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4225 u48 48) u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1279 121),(R (R Z5737 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z6794 u24 24),Z2210,Z2210⟩,⟨(R Z3101 u122 122),Z7515,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4667 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u78 Z1546 78),Z5989,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2439,(R Z7008 u64 64),Z2439,Z2439⟩,⟨Z3355,(R Z7663 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z891,Z5146,Z891,Z891⟩,⟨(R Z1815 u100 100),(R Z6266 u77 77),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z7144 u64 64) u74 74),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3614,Z7821,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1117,(R Z5502 u91 91),Z1117,Z1117⟩,⟨Z2028,(R Z6565 u64 64),Z2028,Z2028⟩,⟨(R u57 Z2929 57),Z7404,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z332,(R Z4362 u91 91),Z332,Z332⟩,⟨Z1364,Z5816,Z1364,Z1364⟩,⟨Z2238,(R Z6847 u64 64),Z2238,Z2238⟩,⟨Z3183,(R Z7568 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4914 u15 15) u48 48) u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1595,Z6046,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7052 u64 64) u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,Z7688,Z3417,Z3417⟩⟩,⟨⟨Z943,Z5192,Z943,Z943⟩,⟨(R u53 Z1879 53),Z6338,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R Z7183 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1157,(R (R Z5567 u48 48) u112 112),Z1157,Z1157⟩,⟨(R (R Z2079 u100 100) u120 120),Z6666,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 (R u26 Z2955 26) 57),(R (R Z7433 u24 24) u64 64),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4490,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5844 u48 48) u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2308,Z6904,Z2308,Z2308⟩,⟨Z3243,(R Z7617 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z739,(R Z5009 u15 15),Z739,Z739⟩,⟨(R u1 Z1668 1),(R Z6110 u74 74),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2609,(R Z7080 u74 74),Z2609,Z2609⟩,⟨Z3475,(R Z7732 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u4 Z990 4),Z5266,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,(R Z6402 u24 24),Z1931,Z1931⟩,⟨(R u53 Z2755 53),(R Z7215 u24 24),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),(R Z5425 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,(R Z6486 u24 24),Z1973,Z1973⟩,⟨(R u53 Z2810 53),Z7251,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z225 u77 77),Z4144,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1209,Z5695,Z1209,Z1209⟩,⟨(R (R u106 Z2183 106) u122 122),Z6750,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3073 u64 64),Z7490,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z526,(R (R Z4650 u48 48) u112 112),Z526,Z526⟩,⟨(R u32 Z1502 32),(R Z5869 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6972 u24 24),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3317,(R Z7647 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5108 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z6206,Z1770,Z1770⟩,⟨Z2667,(R Z7118 u74 74),Z2667,Z2667⟩,⟨Z3572,(R Z7793 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3809,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1101,Z1101⟩,⟨Z2012,Z6537,Z2012,Z2012⟩,⟨(R (R Z2883 u24 24) u64 64),(R (R Z7341 u24 24) u77 77),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨(R Z303 u15 15),Z4230,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u26 Z1300 26),Z5746,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2220,Z6815,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7522,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4674,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1555 32),Z6002,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2443,(R Z7021 u64 64),Z2443,Z2443⟩,⟨Z3373,(R Z7671 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5165 u48 48) u112 112),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1825 4),(R (R Z6290 u64 64) u77 77),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2718 u100 100) u120 120),(R (R Z7157 u64 64) u74 74),(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩,⟨Z3619,(R Z7832 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3860,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1121,(R (R Z5525 u48 48) u112 112),Z1121,Z1121⟩,⟨Z2033,(R Z6600 u64 64),Z2033,Z2033⟩,⟨(R u121 Z2938 121),Z7412,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4394 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1396 26),(R (R Z5820 u48 48) u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,⟨(R Z3205 u122 122),(R (R Z7577 u24 24) u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4935 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6061,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7067 u64 64) u74 74) u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,Z7698,Z3425,Z3425⟩⟩,⟨⟨Z956,(R (R (R Z5215 u48 48) u91 91) u112 112),Z956,Z956⟩,⟨(R u117 Z1903 117),Z6350,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z7191,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1162,(R (R Z5571 u48 48) u112 112),Z1162,Z1162⟩,⟨(R u57 Z2095 57),(R Z6708 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z7438,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z387,Z4504,Z387,Z387⟩,⟨Z1450,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1450,Z1450⟩,⟨Z2323,(R Z6916 u64 64),Z2323,Z2323⟩,⟨Z3247,(R Z7629 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z749,(R (R (R Z5036 u15 15) u48 48) u112 112),Z749,Z749⟩,⟨(R u65 Z1698 65),(R Z6126 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z7087 u74 74),Z2623,Z2623⟩,⟨Z3498,Z7746,Z3498,Z3498⟩⟩,⟨⟨(R u68 Z1006 68),Z5283,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,Z6414,Z1939,Z1939⟩,⟨(R u53 Z2759 53),Z7221,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),(R Z5451 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z6493,Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z7272,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z251,(R Z4174 u120 120),Z251,Z251⟩,⟨(R Z1231 u120 120),Z5719,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R Z6767 u24 24) u77 77),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨Z3086,(R Z7503 u24 24),Z3086,Z3086⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4655 u48 48) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1509,(R Z5958 u74 74),Z1509,Z1509⟩,⟨Z2412,(R Z6980 u24 24),Z2412,Z2412⟩,⟨Z3327,(R (R Z7651 u24 24) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z854 65),Z5130,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,(R Z6238 u77 77),Z1789,Z1789⟩,⟨Z2677,(R (R Z7127 u64 64) u74 74),Z2677,Z2677⟩,⟨Z3589,Z7801,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3828,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1105,Z1105⟩,⟨Z2018,Z6546,Z2018,Z2018⟩,⟨(R u57 Z2916 57),(R (R Z7369 u64 64) u77 77),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z317,Z4251,Z317,Z317⟩,⟨(R u26 Z1310 26),(R (R Z5796 u48 48) u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2224,(R Z6823 u24 24),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7540,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4682,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1562 32),Z6018,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2447,(R Z7035 u64 64),Z2447,Z2447⟩,⟨Z3382,(R Z7675 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R Z916 u90 90),(R (R (R Z5174 u48 48) u112 112) u120 120),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1833 4),Z6306,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R (R Z7162 u64 64) u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3633,(R Z7847 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,Z5536,Z1125,Z1125⟩,⟨Z2042,Z6622,Z2042,Z2042⟩,⟨(R u121 Z2943 121),(R Z7424 u24 24),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4406 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1403,Z5830,Z1403,Z1403⟩,⟨(R Z2266 u42 42),(R Z6880 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3209 u122 122),Z7588,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112),(R u78 (R (R Z700 u74 74) u77 77) 78),(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,⟨(R u32 Z1612 32),Z6078,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2581,(R Z7071 u74 74),Z2581,Z2581⟩,⟨Z3441,Z7706,Z3441,Z3441⟩⟩,⟨⟨(R Z968 u91 91),(R Z5220 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1911 117),Z6362,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2745 117),Z7200,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3686⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R Z4055 u15 15),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1166,Z5585,Z1166,Z1166⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6725,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3012 57),(R Z7460 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4525 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1473,(R (R Z5852 u48 48) u112 112),Z1473,Z1473⟩,⟨(R Z2346 u77 77),(R Z6934 u24 24),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3258,(R Z7635 u24 24),Z3258,Z3258⟩⟩,⟨⟨(R Z753 u77 77),(R (R (R Z5040 u15 15) u48 48) u112 112),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1718,(R Z6142 u74 74),Z1718,Z1718⟩,⟨Z2645,(R Z7101 u74 74),Z2645,Z2645⟩,⟨Z3521,Z7757,Z3521,Z3521⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5292 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1949,Z6440,Z1949,Z1949⟩,⟨(R u53 Z2763 53),(R Z7229 u24 24),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z6506,Z1995,Z1995⟩,⟨(R u117 Z2844 117),(R Z7291 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4195 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1235,(R (R Z5733 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2194,Z6785,Z2194,Z2194⟩,⟨Z3097,(R Z7509 u24 24),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u26 Z1518 26),Z5974,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6989,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3341,(R Z7657 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u26 Z873 26),Z5136,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1803,(R Z6253 u77 77),Z1803,Z1803⟩,⟨Z2694,(R Z7135 u74 74),Z2694,Z2694⟩,⟨Z3596,(R Z7807 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1113,Z1113⟩,⟨Z2024,Z6557,Z2024,Z2024⟩,⟨(R u57 Z2921 57),(R Z7399 u24 24),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z327,(R (R (R Z4344 u48 48) u91 91) u112 112),Z327,Z327⟩,⟨Z1347,(R (R Z5800 u48 48) u112 112),Z1347,Z1347⟩,⟨Z2234,Z6833,Z2234,Z2234⟩,⟨(R Z3179 u64 64),Z7554,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z595 u74 74),Z4700,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1571,(R Z6030 u74 74),Z1571,Z1571⟩,⟨(R Z2451 u112 112),(R Z7042 u74 74),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3390,(R Z7683 u24 24),Z3390,Z3390⟩⟩,⟨⟨Z938,Z5182,Z938,Z938⟩,⟨(R u4 Z1838 4),Z6322,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z7173 u77 77),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,(R (R Z5559 u48 48) u112 112),Z1129,Z1129⟩,⟨(R Z2055 u48 48),Z6646,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2948 57),(R Z7428 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4485 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5840 u48 48) u112 112),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u106 Z2284 106),(R (R Z6889 u24 24) u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3234 u64 64),Z7599,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R Z4977 u15 15),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),Z6094,(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨Z2599,(R Z7075 u74 74),Z2599,Z2599⟩,⟨Z3469,Z7720,Z3469,Z3469⟩⟩,⟨⟨(R u4 Z978 4),Z5233,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1919,Z6378,Z1919,Z1919⟩,⟨(R u117 Z2751 117),Z7205,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4093 u15 15) u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1174,(R (R Z5680 u48 48) u112 112),Z1174,Z1174⟩,⟨(R u121 Z2121 121),(R Z6734 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3026 121),Z7468,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z493,Z4536,Z493,Z493⟩,⟨Z1484,(R Z5858 u120 120),Z1484,Z1484⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6948,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3263,(R Z7639 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z758,(R Z5048 u15 15),Z758,Z758⟩,⟨(R Z1737 u42 42),(R Z6162 u74 74),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2658,(R (R Z7108 u24 24) u74 74),Z2658,Z2658⟩,⟨Z3534,(R Z7767 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z1023,(R (R Z5296 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1963,(R Z6453 u24 24),Z1963,Z1963⟩,⟨(R u117 Z2787 117),(R Z7236 u24 24),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32514 ok32514)
