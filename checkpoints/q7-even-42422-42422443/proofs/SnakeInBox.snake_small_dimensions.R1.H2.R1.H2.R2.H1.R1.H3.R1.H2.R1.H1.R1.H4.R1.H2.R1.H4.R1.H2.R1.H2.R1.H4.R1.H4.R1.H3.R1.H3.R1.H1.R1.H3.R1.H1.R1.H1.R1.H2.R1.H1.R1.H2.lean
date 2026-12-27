import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33509 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260711) (lf 14765490236) (lf 155653)) (node (lf 125905692598437) (lf 117656670355540) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705583) (lf 737364) (lf 69823216705583) (lf 69823216705583)) (node (lf 1071983720075411622) (lf 16845946950) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2885787659) (lf 3473755) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 688156) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 9298239989218691383372) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 720654011073822734) (lf 8389501029) (lf 8389501029))) (node (node (lf 5570207763) (lf 1105948) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 123156845821996) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298487312) (lf 1144040757645852762) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056437) (lf 127553281785876) (lf 2056437) (lf 2056437))) (node (node (lf 12550627475) (lf 102260219002885) (lf 12550627475) (lf 12550627475)) (node (lf 12013854871) (lf 1116991671688134708) (lf 12013854871) (lf 12013854871)) (node (lf 6107586587) (lf 124809334964250) (lf 6107586587) (lf 6107586587)) (node (lf 14020088513050675347516) (lf 118757993938976) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597575) (lf 3211577) (lf 118760544075846) (lf 1597575)) (node (lf 11745419427) (lf 1135024762768031830) (lf 11745419427) (lf 11745419427)) (node (lf 14161633475) (lf 15033172058) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803303) (lf 639588118269378572) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143965709) (lf 3359083) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 1144026463994478620) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 1135020364117262414) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 107761669537806) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 138547391594524) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 11677630510) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 1022401787203895308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566565) (lf 10066984982) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797015) (lf 14362001415) (lf 10805797015) (lf 10805797015)) (node (lf 16711622825) (lf 9372026952319524274228) (lf 16711622825) (lf 16711622825)) (node (lf 8523571287) (lf 1130506871569350692) (lf 8523571287) (lf 8523571287)) (node (lf 3195139) (lf 108862657576996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 1144037459580928096) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 138553766936676) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579047833768) (lf 6493974566855176880140) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961593105863934074886) (lf 3375481) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 91277957943850287122169894) (lf 117653784674332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 131948912263252) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 6051252713483388846100) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253527) (lf 11678048302) (lf 1253527) (lf 1253527)) (node (lf 33538930286629) (lf 963865983809404974) (lf 33538930286629) (lf 33538930286629)) (node (lf 118761685926086) (lf 1022420479036063758) (lf 118761685926086) (lf 118761685926086)) (node (lf 8523800663) (lf 104463939911706) (lf 8523800663) (lf 8523800663))) (node (node (lf 53328528777241) (lf 16107044869) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559987) (lf 7896134307331279798330) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876195) (lf 15235153968) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 8560118009296671146032) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384583) (lf 3342673) (lf 1384583) (lf 1384583)) (node (lf 3154468875) (lf 1144052852743716988) (lf 3154468875) (lf 3154468875)) (node (lf 8486466157489704943750) (lf 1008918473160163404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 990895281510252556) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 1117018059967332380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855776895174) (lf 1135024762163773526) (lf 130855776895174) (lf 130855776895174)) (node (lf 1085498367919587504) (lf 7969822183543728963604) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972959257) (lf 98964972666932) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025301) (lf 12080332852) (lf 134702591025301) (lf 134702591025301)) (node (lf 103971162662587912732344344) (lf 124809334915092) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905573990584) (lf 792721500716531744) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 8338730055520019054755) (lf 1026932874287022156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860077) (lf 125358016593996) (lf 68723570860077) (lf 68723570860077)) (node (lf 8707908163813707907236) (lf 15235252284) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277083) (lf 127555160834096) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 127556100358206) (lf 155659)) (node (lf 8412490009117514285188) (lf 125353251864660) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 16107044948) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642343) (lf 120960775381080) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3342687) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 15301640220) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996995) (lf 1026933971449708622) (lf 5167996995) (lf 5167996995)) (node (lf 8389500973) (lf 747675608838094862) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 8926167068) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 136350985551916) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 1144052852273938522) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 7969714098252183502870) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 1080966172666970117) (lf 18143888236557) (lf 18143888236557)) (node (lf 101167016493206) (lf 9371909858729212428340) (lf 101167016493206) (lf 101167016493206)) (node (lf 138553499295948) (lf 1022413883174158368) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703836) (lf 6789194542823244169252) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3359035) (lf 14496235600) (lf 1335443)) (node (lf 8486285992611741450374) (lf 125353251864666) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 16643981402) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835915945) (lf 6051198665889813790732) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1008919572671741980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 9371954909019137376334) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 14765113358) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840616371656237060) (lf 11543085061) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148170915) (lf 125356003328046) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1022418279878557708) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 6936696432321592819738) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819112087) (lf 737287) (lf 12819112087) (lf 12819112087)) (node (lf 1116994424494424216) (lf 12482936890) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1843297) (lf 1022435873675477028) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 127554355527716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 3260743) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 1080989262411497479) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768226848774) (lf 138553901154406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 990879888347234316) (lf 893003) (lf 893003))) (node (node (lf 13892722831) (lf 3473785) (lf 13892722831) (lf 13892722831)) (node (lf 97318524510351) (lf 1135024762163740700) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062970472097464460) (lf 1144037459110920276) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040714415) (lf 7969714097152671875092) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642899) (lf 1008901982968873006) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 1080959575597465646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211594469526) (lf 16845488142) (lf 118211594469526) (lf 118211594469526)) (node (lf 66527500640313) (lf 120956614475802) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297089471455625232) (lf 16912449541) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399583387) (lf 1080966172667183162) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 138003474743352) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 104465416306736) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384581) (lf 3473749) (lf 1384581) (lf 1384581)) (node (lf 11611234443) (lf 963865983540641820) (lf 11611234443) (lf 11611234443)) (node (lf 5973286983) (lf 9298122895628379537484) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 8560172032700990390284) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 98964972404743) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 1117024657037197340) (lf 1450033) (lf 1450033)) (node (lf 130855776862350) (lf 8486529212276024311894) (lf 130855776862350) (lf 130855776862350)) (node (lf 132506990739632) (lf 8560136008302017871892) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12416393367) (lf 1026919680013271092) (lf 12416393367) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 131953475846196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930391) (lf 16845537300) (lf 136904298930391) (lf 136904298930391)) (node (lf 1024123) (lf 7969822190140798730272) (lf 1024123) (lf 1024123))) (node (node (lf 55528894308389) (lf 113258623828046) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810909) (lf 139651667968076) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731273252903) (lf 1044959920871243838) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522845) (lf 12348686392) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 972885277557784644) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 136347495596039) (lf 56628003282983) (lf 56628003282983)) (node (lf 17114325167) (lf 14362034262) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642341) (lf 16846094424) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3424613) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 16912449564) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107521091) (lf 8412679181188222074958) (lf 6107521091) (lf 6107521091)) (node (lf 16175177933) (lf 96766553096206) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 9060433948) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 9298122878036193493036) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 9150621011627589025888) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 91269531746326) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 13825515598) (lf 33537051025421) (lf 33537051025421)) (node (lf 66524279119913) (lf 8486511179185817124916) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553499295948) (lf 124809335013408) (lf 138553499295948) (lf 138553499295948)) (node (lf 9335178535360133824700) (lf 8560081973902582349860) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3506491) (lf 15571058792) (lf 1089541)) (node (lf 3825541159) (lf 136348368306266) (lf 3825541159) (lf 3825541159)) (node (lf 125907840311491) (lf 126458870415456) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 990873291277369356) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774698310208405636) (lf 3457393) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349415) (lf 117653516222492) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124496039062568972) (lf 9372026966613175435342) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735119) (lf 6936651393026784149524) (lf 8523735119) (lf 8523735119))) (node (node (lf 98966046916740) (lf 1008900883457245228) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466515) (lf 139649654702126) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 124809334849548) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 7969786158045244817434) (lf 16712114357) (lf 16712114357))) (node (node (lf 12819062927) (lf 15033171975) (lf 12819062927) (lf 12819062927)) (node (lf 34638710399003) (lf 125356808634426) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287299617) (lf 1022413883576811558) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 8560118003799113007142) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3457357) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 1144039658738401380) (lf 15637815465) (lf 15637815465)) (node (lf 118211393151171) (lf 139654083887216) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 6789140486433576091660) (lf 811083) (lf 811083))) (node (node (lf 13892968591) (lf 3391869) (lf 13892968591) (lf 13892968591)) (node (lf 105015240155279) (lf 131948912263196) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465227) (lf 1117024657037197396) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 6493992585651732906004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910037) (lf 837768490630152197) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 8855473078959908634670) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 1022418280415428628) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643491687329514818043960) (lf 14765211674) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123156108083344) (lf 17046683655) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227824150619963546) (lf 9371909862027747311674) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280612) (lf 16845832248) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 107763951239216) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646737) (lf 3178841) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 1008905279020367900) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 8412724216084984234060) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 990910674673270796) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 95666437472284) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688745) (lf 783720899202629676) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434569) (lf 9372026971011221946454) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 107762072190996) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 1116991672560844852) (lf 14563877013) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 7600977391653600460852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930377) (lf 124809334931478) (lf 136904298930377) (lf 136904298930377)) (node (lf 2072827) (lf 8560136014899087638560) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414891845003001860) (lf 1008919575154917454) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100906021037) (lf 123159127523406) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 1022435875822960708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 104466221613116) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 14765555780) (lf 1597573)) (node (lf 11342766243) (lf 1026938371845161046) (lf 11342766243) (lf 11342766243)) (node (lf 13624713411) (lf 131955757547606) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 15571116136) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7453250302387237781643) (lf 3408231) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 1008918473160097820) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 9371909873022863589454) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 104463134605326) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 125353251864604) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 837765193840148526) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 9372026979807314968678) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 990895282181341206) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537050976269) (lf 688135) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511308765289616048152) (lf 8855473082258443518004) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510272591) (lf 16845635616) (lf 6510272591) (lf 6510272591)) (node (lf 140204511707326) (lf 990895283120865316) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 565253) (lf 3178821) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 1026943869269082208) (lf 7046766629) (lf 7046766629)) (node (lf 1026930679425286276) (lf 139653010145376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063176) (lf 5903651734897633214476) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3424627) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 126450682986524) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 1008923970718318676) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734831) (lf 5903651739295679725588) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256777027746147745798) (lf 1144008872412823596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286643) (lf 927837186790375470) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748167) (lf 1022398488803180558) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 101165404979226) (lf 8523817079) (lf 8523817079))) (node (node (lf 104464343318670) (lf 15301640199) (lf 104464343318670) (lf 104464343318670)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101264032) (lf 15235072038) (lf 15101264032) (lf 15101264032)) (node (lf 3326217) (lf 104464745218086) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3178833) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 1144040758115811430) (lf 3154485291) (lf 3154485291)) (node (lf 7896134315035445444742) (lf 7896134317226884448332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 792710505600253964) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 3506557) (lf 2214731791) (lf 2214731791)) (node (lf 131403384938639) (lf 1080987063388209180) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302181903) (lf 1008923970718351446) (lf 5302181903) (lf 5302181903)) (node (lf 13577312605488510795824) (lf 990883187419037716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 12080701492) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447573) (lf 112162266251316) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769429) (lf 1022425976996937748) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641107641) (lf 990882088712699936) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11208532131) (lf 963882479369502796) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504365) (lf 13690896460) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474179749) (lf 1022435875286089788) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 11811815472) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7379454317793767374980) (lf 3342681) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 1116994970222805020) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 8855473095452583051340) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 81373390077966) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 102258473926661) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 113261241024556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192777) (lf 1035953265466703962) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 9932767252) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 12482723845) (lf 1269787) (lf 1269787)) (node (lf 12819308711) (lf 9371873829932193398836) (lf 12819308711) (lf 12819308711)) (node (lf 1117015867454570648) (lf 16845553686) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1711436586065756268) (lf 108862389141536) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 99517413499043) (lf 1035941172919189582) (lf 99517413499043) (lf 99517413499043)) (node (lf 138551150198964) (lf 136353267253326) (lf 138551150198964) (lf 138551150198964)) (node (lf 131407143297191) (lf 16845930564) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 108864268189756) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 127555966140476) (lf 548869)) (node (lf 125906229469349) (lf 6040485893) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 15033172052) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 124809065988176) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3490139) (lf 5033271307) (lf 5033271307)) (node (lf 90673421238059478307651620) (lf 14362001436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 9372026965513663807564) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 990879888481452046) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 112159112134684) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 125355869110316) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461298454544) (lf 1135039055815114842) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 990876590483390486) (lf 2007267) (lf 2007267))) (node (node (lf 12550627467) (lf 1026922976333217797) (lf 12550627467) (lf 12550627467)) (node (lf 12819161239) (lf 1144013269855010868) (lf 12819161239) (lf 12819161239)) (node (lf 6107521051) (lf 138003474497562) (lf 6107521051) (lf 6107521051)) (node (lf 139104664527037) (lf 14765260832) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204363) (lf 3227961) (lf 14765572166) (lf 1204363)) (node (lf 127005338427555) (lf 1135024762902249558) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 15301640282) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404873) (lf 78074720927756) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 3441003) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 113255335444508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 1144027563506221134) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 108861181181966) (lf 7584211047) (lf 7584211047))) (node (node (lf 83417800140907063963435012) (lf 139646903238684) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11289668610479358230546) (lf 117659421818926) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 12544308436063486623764) (lf 1022405085738827788) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566549) (lf 118757322850326) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805797007) (lf 14362402902) (lf 10805797007) (lf 10805797007)) (node (lf 16711622809) (lf 9372062981116543303732) (lf 16711622809) (lf 16711622809)) (node (lf 8523571279) (lf 1022424878559035428) (lf 8523571279) (lf 8523571279)) (node (lf 3227907) (lf 11006509092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 122887) (lf 3162439) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 1035953267547095140) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 139653278580836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052578913616040) (lf 6789122472035066576908) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731956875) (lf 3408249) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 1026938369496236060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 139646433181780) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 6493974571253223391252) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429659287) (lf 918829990421299246) (lf 14429659287) (lf 14429659287)) (node (lf 33538930286613) (lf 8855401021365870575662) (lf 33538930286613) (lf 33538930286613)) (node (lf 118761685926038) (lf 78071970005006) (lf 118761685926038) (lf 118761685926038)) (node (lf 7986798679) (lf 990899680496353306) (lf 7986798679) (lf 7986798679))) (node (node (lf 53328528777233) (lf 16107217008) (lf 53328528777233) (lf 53328528777233)) (node (lf 105016045559979) (lf 927843783860142138) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892579) (lf 16845766704) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 101166881374256) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646727) (lf 3375445) (lf 1646727) (lf 1646727)) (node (lf 11745468587) (lf 1144052852877934716) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 8412679180088710447180) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 8560136003903971360780) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 1144039658134208540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813011087502) (lf 1144031961552732246) (lf 113813011087502) (lf 113813011087502)) (node (lf 1085498367919587504) (lf 990893083023835156) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5973155865) (lf 98961684070407) (lf 5973155865) (lf 5973155865)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 138003474448404) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121530463204868280) (lf 990888685782564896) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1351717) (lf 1035940073407561804) (lf 1351717) (lf 1351717)) (node (lf 68723570860061) (lf 126457528238156) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003056068993060733092) (lf 16845865020) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375389) (lf 990895284463042616) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 891820483728162884) (lf 286731)) (node (lf 8412526037914533249156) (lf 126452763508820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 16643981396) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243913) (lf 124809335472216) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511147) (lf 15435874332) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107537483) (lf 1144027563506171982) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 91268994875406) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 5637373959) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 138550008840236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107603027) (lf 8486529217773582450784) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 990879889018322966) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 1144016568860000314) (lf 33537319477275) (lf 33537319477275)) (node (lf 104465954029718) (lf 1008905279020679220) (lf 104465954029718) (lf 104465954029718)) (node (lf 15034196172) (lf 1022420480244023328) (lf 15034196172) (lf 15034196172)) (node (lf 1139548161054703804) (lf 7231916400593078714404) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1802320) (lf 1597587)) (node (lf 1384489) (lf 125353386082394) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 16912449626) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803301) (lf 6493920523659648335884) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95117487743115) (lf 3375473) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 1026933971449659420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386436) (lf 8486529207877977800782) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 127552879132686) (lf 8523735143) (lf 8523735143))) (node (node (lf 810731505810817156) (lf 11543814188) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 126455514972206) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1022420478901846028) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 990879889286758426) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819112079) (lf 1106010) (lf 12819112079) (lf 12819112079)) (node (lf 1531963) (lf 117660227125306) (lf 1531963) (lf 1531963)) (node (lf 6510288977) (lf 1044959919126413348) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 6789194543922755797030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3342663) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 1117018060839911524) (lf 12416524453) (lf 12416524453)) (node (lf 118211393167559) (lf 139653412798566) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 8560009903114404757516) (lf 892971) (lf 892971))) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155303) (lf 1144031961552699420) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 1117018059967332436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372026984762097385646) (lf 990879888884105236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642899) (lf 1080959577006932014) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025196665124454420) (lf 1116988373153300526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1022401787740766228) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 10335420442) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10625756950164750401552) (lf 16912523388) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015911211163) (lf 963872580879171642) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 1044959920468590648) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 7969876242132420296752) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646725) (lf 3490133) (lf 1646725) (lf 1646725)) (node (lf 11745452195) (lf 1026916379263352860) (lf 11745452195) (lf 11745452195)) (node (lf 7047028807) (lf 1035940071327088716) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 107761535320076) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 1105925) (lf 9731956877) (lf 9731956877)) (node (lf 26941189365801) (lf 1144046255204073500) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071970524325265550) (lf 9150611998930776129622) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974965) (lf 103364025614356) (lf 974965) (lf 974965))) (node (node (lf 14563877015) (lf 1026919677798285319) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 136351522422836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 1022418280549646358) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 990893083829141536) (lf 1040507) (lf 1040507))) (node (node (lf 55528894341157) (lf 963883578881130574) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570745373) (lf 13825114190) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798918) (lf 15235268670) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 118759604551736) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 1044942872669454404) (lf 1138821)) (node (lf 10846892702916925472774) (lf 139646903238740) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 1802339) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624270987) (lf 3457381) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 17046683676) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107521035) (lf 8855401038958056620110) (lf 6107521035) (lf 6107521035)) (node (lf 16175177901) (lf 101164599672846) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 123154228576284) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026295952) (lf 9371909854331165917228) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586627) (lf 9150666047623862812768) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 990888685111476246) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 13825531982) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405154423310975000) (lf 8486529193584326639668) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510305367) (lf 138003474546720) (lf 6510305367) (lf 6510305367)) (node (lf 2089087) (lf 96768029491236) (lf 2089087) (lf 2089087)))) (node (node (node (lf 106501) (lf 3522875) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 138547391594586) (lf 7046766631) (lf 7046766631)) (node (lf 125907840344261) (lf 131956428636256) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899561) (lf 8559955859918876213260) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918813498284261508) (lf 3482023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349391) (lf 6040485916) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531337228) (lf 9372062995410194464846) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735087) (lf 7969669061156398088212) (lf 8523735087) (lf 8523735087))) (node (node (lf 98966248267908) (lf 1026915281966759980) (lf 98966248267908) (lf 98966248267908)) (node (lf 12550824099) (lf 918829987535618094) (lf 12550824099) (lf 12550824099)) (node (lf 5839151175) (lf 1044959917515800588) (lf 5839151175) (lf 5839151175)) (node (lf 16980549861) (lf 990888685379911706) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819030159) (lf 15033491552) (lf 12819030159) (lf 12819030159)) (node (lf 33539064487963) (lf 126456320278586) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709890961569) (lf 91266109538342) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 101166210285606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204817) (lf 3490125) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 1080990363332509798) (lf 15637881001) (lf 15637881001)) (node (lf 127007486173379) (lf 138555109113976) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 90169349013516) (lf 811051) (lf 811051))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 139646433181724) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465223) (lf 1144046255204073556) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 7231862348601457147924) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 12080021509) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995749) (lf 9298194936729743179822) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769431) (lf 846758100450377748) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496542763149099064) (lf 127553684439066) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1335331) (lf 17046757502) (lf 1335331) (lf 1335331)) (node (lf 9224218816401005428890) (lf 1026922976333479994) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 1022424880169648188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 8560181059691454447664) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384601) (lf 3211609) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 1026919677798285340) (lf 12550758539) (lf 12550758539)) (node (lf 5973352521) (lf 8486529206778466173004) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 118756651761676) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 95666571690012) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688721) (lf 98967589650476) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192783) (lf 9372062999808240975958) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 990900779605344276) (lf 974947) (lf 974947))) (node (node (lf 12416458905) (lf 1116991671687872519) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 927840484922605620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930329) (lf 138003474464790) (lf 136904298930329) (lf 136904298930329)) (node (lf 2089211) (lf 103364830920736) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414894044227608580) (lf 1008919575289135182) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905971885) (lf 125358150811726) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777095) (lf 1044959921273897028) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326241) (lf 8560172059089269456956) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 127556503011396) (lf 1138823)) (node (lf 11745435815) (lf 1035945571099918422) (lf 11745435815) (lf 11745435815)) (node (lf 14161584323) (lf 136353804124246) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404901) (lf 16846225512) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155085) (lf 3424615) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 1026932871938015260) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893198019) (lf 1008919572671840334) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 7305793436785970806798) (lf 16980484301) (lf 16980484301))) (node (node (lf 29139004465171) (lf 126452763508764) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 9297996778346138517550) (lf 3557187619) (lf 3557187619)) (node (lf 117661905731730) (lf 9372081028500401651824) (lf 117661905731730) (lf 117661905731730)) (node (lf 8121131109) (lf 103364159832086) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478020867438799962132) (lf 1106004) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12416622761) (lf 9150620987438333214772) (lf 12416622761) (lf 12416622761)) (node (lf 8523620439) (lf 1022413883442593828) (lf 8523620439) (lf 8523620439)) (node (lf 17114808510) (lf 103365099356196) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1155205) (lf 3195205) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 1026943869403299936) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878448541828) (lf 126459138850916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150666052579048063144) (lf 6936669403027247153164) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961448974183116652550) (lf 3473779) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770743847) (lf 131948912214044) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629957) (lf 1080981565829988436) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194319) (lf 6936669407425293664276) (lf 16175194319) (lf 16175194319))) (node (node (lf 1252047977019793414) (lf 810743599364210734) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 31339638579237) (lf 8265069182209072152622) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 1022399588314824718) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 7010609509406131847194) (lf 8121147495) (lf 8121147495))) (node (node (lf 104464343285902) (lf 15301927012) (lf 104464343285902) (lf 104464343285902)) (node (lf 94905178124558541550600218) (lf 139650460008506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859683) (lf 124806381568048) (lf 1859683) (lf 1859683)) (node (lf 3178765) (lf 8560172046994641551398) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 3959791659) (lf 1144046255673950320) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 8412643151291691417676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 990888684440387596) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 3539325) (lf 3288473615) (lf 3288473615)) (node (lf 131404458745999) (lf 1144037459110920220) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364581849158054887438) (lf 1026938369496268886) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507192074417) (lf 6936768486617095995412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410069) (lf 918833288956182580) (lf 3825410069) (lf 3825410069)) (node (lf 134702859493557) (lf 113261777895476) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426865689) (lf 81370504888340) (lf 66526426865689) (lf 66526426865689)) (node (lf 136904835801273) (lf 990883188224344096) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476967587) (lf 112159112249420) (lf 11476967587) (lf 11476967587)) (node (lf 33539064504349) (lf 117661435084876) (lf 33539064504349) (lf 33539064504349)) (node (lf 134705543946405) (lf 124809335242812) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326231) (lf 118759067680816) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 1144016568389681180) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 9150621000632472748108) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 82472901722126) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 229381) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 11543412780) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461298487368) (lf 1080989262411497562) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 811059) (lf 990910675210141716) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 12483338298) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819308695) (lf 963869282075836468) (lf 12819308695) (lf 12819308695)) (node (lf 1117012018962432152) (lf 1022405086678351898) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675347516) (lf 120957017128992) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565667) (lf 1080977169192976462) (lf 125905692565667) (lf 125905692565667)) (node (lf 138551150198956) (lf 138552290541646) (lf 138551150198956) (lf 138551150198956)) (node (lf 1071984270166999238) (lf 124807857963078) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3326245) (lf 120958896177212) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3375405) (lf 12751339582) (lf 90119)) (node (lf 125906229502117) (lf 8926216276) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564859) (lf 15301640276) (lf 1564859) (lf 1564859)) (node (lf 62129454243941) (lf 1859664) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 3539291) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 737308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 963883575726997582) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 87970459942926) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 113258623778844) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849681) (lf 126455380754476) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901350691461164236816) (lf 1144046255204073562) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007251) (lf 84672461881366) (lf 2007251) (lf 2007251))) (node (node (lf 102264984453258) (lf 1026922978548154426) (lf 102264984453258) (lf 102264984453258)) (node (lf 104465954128038) (lf 963869282344288308) (lf 104465954128038) (lf 104465954128038)) (node (lf 12765696388194831515674) (lf 15234973722) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104664395965) (lf 127554087092256) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335435) (lf 3277113) (lf 127556637229126) (lf 1335435)) (node (lf 15503515811) (lf 1144031962022789206) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 15435874394) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 5682263784414951669772) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 963883575726948380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 8412724217184495861838) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 9530114062) (lf 8523751535) (lf 8523751535))) (node (node (lf 83418980732527781374738436) (lf 139647037456412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 11677679662) (lf 1482931) (lf 1482931)) (node (lf 12544308434414017740820) (lf 1022407284762116108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 14765178902) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819112091) (lf 737285) (lf 12819112091) (lf 12819112091)) (node (lf 136901614280873) (lf 112162668904506) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523538511) (lf 90166597910564) (lf 8523538511) (lf 8523538511)) (node (lf 3260675) (lf 118758262374436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 1035953267681312868) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 131956831289446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 6936696424625011425292) (lf 909421) (lf 909421))) (node (node (lf 96216999387275) (lf 3424633) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943849737030778894) (lf 1080981565829988380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990904631520952460) (lf 1035951066443415636) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718415) (lf 6789122476433113088020) (lf 17114718415) (lf 17114718415))) (node (node (lf 14429659287) (lf 95666437783598) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 9298122879135705120814) (lf 31339638464533) (lf 31339638464533)) (node (lf 972895731106496662) (lf 1022435872199081998) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2039929) (lf 8560172040397571784730) (lf 2039929) (lf 2039929))) (node (node (lf 1297054836503805968) (lf 16643981317) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 105016045559963) (lf 8412643141396086767674) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 1022420481854636088) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 990895283926171696) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187973) (lf 3391829) (lf 1187973) (lf 1187973)) (node (lf 11611234467) (lf 11543085084) (lf 11611234467) (lf 11611234467)) (node (lf 4899528773) (lf 8486466156383682871372) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 103363488743436) (lf 2056431) (lf 2056431))) (node (node (lf 3288604689) (lf 3473791) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1080990361923141660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071970524325265550) (lf 9150593984532266614870) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507124990128) (lf 101165002326036) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10268893333) (lf 98964972716084) (lf 10268893333) (lf 10268893333)) (node (lf 134702859460757) (lf 125356405981236) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048137830297449857048) (lf 1044959918052671508) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136904768684216) (lf 96767761055776) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 55528894275619) (lf 1117004866700378188) (lf 55528894275619) (lf 55528894275619)) (node (lf 33538661785629) (lf 131955086458956) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074083391570215076) (lf 104460249071678) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440925) (lf 103366441533496) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 8560181070686570725444) (lf 548875)) (node (lf 8412526040113757855876) (lf 131950321729620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1564847) (lf 16912449620) (lf 1564847) (lf 1564847)) (node (lf 62129454243881) (lf 1044959922616074328) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624254603) (lf 3375461) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 16107044892) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996939) (lf 963883575995449422) (lf 5167996939) (lf 5167996939)) (node (lf 16175177957) (lf 792711605111881742) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 117656804573212) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328744) (lf 139649520484396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5704933443) (lf 8855464099248444571744) (lf 5704933443) (lf 5704933443)) (node (lf 2056371) (lf 87970996813846) (lf 2056371) (lf 2056371))) (node (node (lf 15944730714125) (lf 13690830853) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465551376534) (lf 1116991671688183860) (lf 104465551376534) (lf 104465551376534)) (node (lf 16913268957) (lf 1022425977802244128) (lf 16913268957) (lf 16913268957)) (node (lf 1139548161054572732) (lf 792723699739787300) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597603) (lf 3440955) (lf 15570108496) (lf 1597603)) (node (lf 2751782949) (lf 126452763508826) (lf 2751782949) (lf 2751782949)) (node (lf 97926090784102505085681668) (lf 17046683738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789388489) (lf 6936642381429482881036) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835723) (lf 3408241) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 1080977167783411740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12248998395249496195084) (lf 9298194954321929224270) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927759) (lf 5903633724897170210836) (lf 7449927759) (lf 7449927759))) (node (node (lf 83572884127876) (lf 927836090164428844) (lf 83572884127876) (lf 83572884127876)) (node (lf 1532083) (lf 131953073193006) (lf 1532083) (lf 1532083)) (node (lf 5973401671) (lf 1022425976460066828) (lf 5973401671) (lf 5973401671)) (node (lf 16980582645) (lf 87971265249306) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111055) (lf 15033171973) (lf 10403111055) (lf 10403111055)) (node (lf 34638710399027) (lf 12482986042) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288929) (lf 15235055652) (lf 6510288929) (lf 6510288929)) (node (lf 3383707) (lf 8560081975002093977638) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3375437) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 1117018059967332359) (lf 15637749925) (lf 15637749925)) (node (lf 127007486189767) (lf 136355548954736) (lf 127007486189767) (lf 127007486189767)) (node (lf 909411) (lf 87970325725196) (lf 909411) (lf 909411))) (node (node (lf 13892706443) (lf 3219847) (lf 13892706443) (lf 13892706443)) (node (lf 97318524477583) (lf 123151745499164) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097415308) (lf 1080990361923141716) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 8560009907512451268628) (lf 1974385) (lf 1974385))) (node (node (lf 1761431) (lf 1116988374025961518) (lf 1761431) (lf 1761431)) (node (lf 93091568025198314593222676) (lf 1144009971320176686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 1022405086275698708) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164280) (lf 990910675612794906) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813465) (lf 16912539772) (lf 15100813465) (lf 15100813465)) (node (lf 9224227824150620029098) (lf 8412679170193105797178) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930162274341) (lf 12348842040) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195157) (lf 990899681972748336) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253521) (lf 3408215) (lf 1253521) (lf 1253521)) (node (lf 12550791339) (lf 12080021532) (lf 12550791339) (lf 12550791339)) (node (lf 5436416069) (lf 1080976068271882316) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 108861046964236) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 1089543) (lf 10805715087) (lf 10805715087)) (node (lf 26941189365777) (lf 1144052852273938460) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412365) (lf 9298194958719975735382) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 990899680093700116) (lf 958563) (lf 958563))) (node (node (lf 10805780629) (lf 1035926879268028468) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 138550545711156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043081) (lf 1022425977131155478) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007707) (lf 101165807632416) (lf 1007707) (lf 1007707))) (node (node (lf 88253503491431971867082756) (lf 963883579015348302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 117661569302606) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798886) (lf 1022425980218163268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 14765457464) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 13153992772) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 117656670388310) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 125358687682646) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 1859804) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476885643) (lf 3506533) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 927853678659469340) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 9150548944137946316878) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 990895281644470286) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 123151744991239) (lf 14161240211) (lf 14161240211)) (node (lf 1080961228892078224) (lf 98967723868206) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586579) (lf 9298240002412830916708) (lf 6107586579) (lf 6107586579)) (node (lf 1126034062429536434) (lf 96767089967126) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 33537319477269) (lf 688133) (lf 33537319477269) (lf 33537319477269)) (node (lf 11511308765289616048152) (lf 8855464075059188760628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305359) (lf 1044959918857977888) (lf 6510305359) (lf 6510305359)) (node (lf 14093884496544902529086) (lf 8560118002699601379364) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 138547525812314) (lf 3288670245) (lf 3288670245)) (node (lf 918844288368394372) (lf 136354475212896) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803273) (lf 81373255860236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891447050372) (lf 3359091) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994343) (lf 123151745450012) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849541) (lf 9372081009808703979598) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 990874391325884436) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 1116987274514333740) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 8486421103894734667822) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 15234859020) (lf 5839052823) (lf 5839052823)) (node (lf 16980549813) (lf 96767358402586) (lf 16980549813) (lf 16980549813))) (node (node (lf 87971266216078) (lf 15301640197) (lf 87971266216078) (lf 87971266216078)) (node (lf 34638576115739) (lf 131953878499386) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101296856) (lf 1022435873809694758) (lf 15101296856) (lf 15101296856)) (node (lf 3260681) (lf 990895283255083046) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3539277) (lf 598033) (lf 598033)) (node (lf 8560118009301034123428) (lf 1135033558861054054) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023044291) (lf 139654620758136) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 6936768482219049484300) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 1026943867054456860) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 1135043453861691476) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 990882087907393556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410071) (lf 12080685108) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995733) (lf 9372026949020989390894) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882121) (lf 1022420479438716948) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641238745) (lf 6789140497428692369440) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2617548835) (lf 927853682350473292) (lf 2617548835) (lf 2617548835)) (node (lf 9224227823600260169882) (lf 9372026955618059157562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644037) (lf 1022425979681292348) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227927) (lf 108863462883376) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646745) (lf 3227993) (lf 1646745) (lf 1646745)) (node (lf 6862972516324592599178) (lf 12482723868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047094345) (lf 8855464088253328293964) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023323630321834) (lf 14765096972) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879587985) (lf 98959536390149) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 102266124582956) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418185) (lf 9372081014206750490710) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 108861583835156) (lf 974931) (lf 974931))) (node (node (lf 14563942553) (lf 1135006071070359604) (lf 14563942553) (lf 14563942553)) (node (lf 12819308723) (lf 7896134304032744914996) (lf 12819308723) (lf 12819308723)) (node (lf 1117015867454570696) (lf 1044959918186889238) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056379) (lf 107762877497376) (lf 2056379) (lf 2056379))) (node (node (lf 95119098552483) (lf 1026933973664432206) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916332548268) (lf 126457662455886) (lf 103916332548268) (lf 103916332548268)) (node (lf 131407277777063) (lf 1044942873944719428) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178789) (lf 107764756545596) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1044943972181082182) (lf 1204359)) (node (lf 127005338443943) (lf 1080981567239487574) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624729795) (lf 138552827412566) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 5903597691702104670220) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42333143932939) (lf 3457383) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577741) (lf 1080976068271767580) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 1026933971449757774) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 882783597659455502) (lf 16980484269) (lf 16980484269))) (node (node (lf 46731190509587) (lf 131950321729564) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187603) (lf 112161863598126) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369477) (lf 2056291) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131093) (lf 107762206408726) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478020867438799962124) (lf 14362001413) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12416622745) (lf 9371981916323250487348) (lf 12416622745) (lf 12416622745)) (node (lf 8523620431) (lf 1022418281489170468) (lf 8523620431) (lf 8523620431)) (node (lf 140204511707326) (lf 104464611000356) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1220741) (lf 3227973) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 1035951068523839584) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878649892996) (lf 131956697071716) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8855486620552901755048) (lf 990876589812301836) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593089371192508422) (lf 3506547) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 25841409253391) (lf 136347495596060) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1117010363385823316) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 990876590349172756) (lf 16175194287) (lf 16175194287))) (node (node (lf 1252047976952643590) (lf 11677319173) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 31339638579221) (lf 9298086850338686091310) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 1022401787338113038) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 990895282449776666) (lf 8121147479) (lf 8121147479))) (node (node (lf 104463940632718) (lf 15435874309) (lf 104463940632718) (lf 104463940632718)) (node (lf 94905178115550791936065562) (lf 8412634134196832010298) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 1022435874480783408) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 11140726822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3244369) (lf 1187975) (lf 1187975)) (node (lf 3154468899) (lf 1144046255204073479) (lf 3154468899) (lf 3154468899)) (node (lf 8486466154191170060422) (lf 9298086866831360507980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 96766418878476) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 3359103) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 1035953265466703900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 1035945568885227606) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856689) (lf 990888684977258516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893717) (lf 927840488210939956) (lf 5972893717) (lf 5972893717)) (node (lf 101716973625493) (lf 12080283700) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 124804502519828) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905574121688) (lf 91270202834976) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12013838499) (lf 1008918475643289676) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860085) (lf 13690945612) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 138003474776124) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 1044956071641022512) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 13690830876) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 9298194953222417596492) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 6493974567954688507918) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 1089564) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526761) (lf 117659287601196) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553310987325458780586000) (lf 1144039658134208602) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 118757188632596) (lf 679987) (lf 679987))) (node (node (lf 10404224881745549475850) (lf 12483354682) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12416508055) (lf 1008905279020630068) (lf 12416508055) (lf 12416508055)) (node (lf 9150593986187843141784) (lf 1022407285701640218) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1711436586065756220) (lf 10738073632) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 125906229436579) (lf 1117005966212005966) (lf 125906229436579) (lf 125906229436579)) (node (lf 138551150149804) (lf 139651802185806) (lf 138551150149804) (lf 138551150149804)) (node (lf 1071984270166999206) (lf 1022435875957178438) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162407) (lf 12617121852) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3440941) (lf 14765506622) (lf 155655)) (node (lf 6641602578041397330052) (lf 123154228576340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 15435874388) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 2056272) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 15033171996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 1008919572671791182) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 90169483231246) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 5637373957) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 131952938975276) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 1144050653250650202) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 6789122477532624715798) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 1026922978682372154) (lf 18143888236565) (lf 18143888236565)) (node (lf 104465954128022) (lf 9150548929844295155764) (lf 104465954128022) (lf 104465954128022)) (node (lf 139103322218701) (lf 1022408385615937568) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104127525053) (lf 91270471270436) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597579) (lf 3309881) (lf 1044953867785797712) (lf 1597579)) (node (lf 15503581351) (lf 123154228576346) (lf 15503581351) (lf 15503581351)) (node (lf 55530505150531) (lf 16107044954) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835915977) (lf 5903624713299868942348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000833945388945089052676) (lf 3539307) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 113255738097692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 9150593980134220103758) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 118756785979406) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840614172431630340) (lf 783720902088310828) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 123156980039726) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486509076) (lf 792710506875322380) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852564565) (lf 127553416003606) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805764239) (lf 1089626) (lf 10805764239) (lf 10805764239)) (node (lf 136901614280857) (lf 113262180548666) (lf 136901614280857) (lf 136901614280857)) (node (lf 1576329145255379022) (lf 124805576261668) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 3416479) (lf 14765293604) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 1080989263820882020) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 136354877866086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 720652911562194956) (lf 893027) (lf 893027))) (node (node (lf 11745239183) (lf 3449251) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155307) (lf 1117010363385823260) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062962225558880396) (lf 1080987063388209236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718383) (lf 6936696429023057936404) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237139) (lf 95666437832750) (lf 1237139) (lf 1237139)) (node (lf 33538661720085) (lf 1008901980485795886) (lf 33538661720085) (lf 33538661720085)) (node (lf 118761685827734) (lf 15234875406) (lf 118761685827734) (lf 118761685827734)) (node (lf 66528440164409) (lf 990900780007997466) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10625756950164750401552) (lf 16644087928) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103916399648923) (lf 9298086856935755857978) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 101161714188344) (lf 1859747) (lf 1859747)) (node (lf 3260687) (lf 103365904662576) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253509) (lf 3424597) (lf 1253509) (lf 1253509)) (node (lf 12550774955) (lf 11677319196) (lf 12550774955) (lf 12550774955)) (node (lf 5436416071) (lf 9150548943038434689100) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 990899679556829196) (lf 1958091) (lf 1958091))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 1117019159478976540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855776895118) (lf 9371954913417183887446) (lf 130855776895118) (lf 130855776895118)) (node (lf 132507124957360) (lf 990895282047123476) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10805780631) (lf 1008905281503756340) (lf 10805780631) (lf 10805780631)) (node (lf 134702322458773) (lf 126455917625396) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 15234924564) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056315) (lf 6936804522011184791584) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 1144026464464650316) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810925) (lf 136353133035596) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 124807321092158) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 107764488110136) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 108864805060676) (lf 286739)) (node (lf 1368103) (lf 136348368306260) (lf 1368103) (lf 1368103)) (node (lf 2089151) (lf 17046683732) (lf 2089151) (lf 2089151)) (node (lf 66527500755017) (lf 15235481688) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403045515) (lf 3391845) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 16643981340) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107553867) (lf 8265105228598277226574) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 990888684574605326) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013723795) (lf 8926216220) (lf 12013723795) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 9371873825534146887724) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5704933395) (lf 8855473106447699329120) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 90170020102166) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025429) (lf 13691297868) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515577) (lf 1144013269855060020) (lf 1515577) (lf 1515577)) (node (lf 16913244364) (lf 124805307826208) (lf 16913244364) (lf 16913244364)) (node (lf 1139548160517701820) (lf 990888686051000356) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 14765719640) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 131950321729626) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 125359358771296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388457) (lf 7231790286609372577804) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1144027563506122780) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386380) (lf 9371981930616901648462) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927727) (lf 6789077440436839301140) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 94563637493765) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466531) (lf 136351119769646) (lf 1466531) (lf 1466531)) (node (lf 5973401623) (lf 124803965648908) (lf 5973401623) (lf 5973401623)) (node (lf 16712114405) (lf 90170288537626) (lf 16712114405) (lf 16712114405))) (node (node (lf 12819062935) (lf 15033475168) (lf 12819062935) (lf 12819062935)) (node (lf 34638710399019) (lf 123157785346106) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510223393) (lf 16845668388) (lf 6510223393) (lf 6510223393)) (node (lf 3178761) (lf 96768163708966) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3440973) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 1144039658604183652) (lf 12416589993) (lf 12416589993)) (node (lf 127008023060679) (lf 138554572243056) (lf 127008023060679) (lf 127008023060679)) (node (lf 909387) (lf 6493992581253686394892) (lf 909387) (lf 909387))) (node (node (lf 113811198697611) (lf 3375485) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403519221927) (lf 125351037190172) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 1117019159478976596) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 87970862596116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 1144009971790233646) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 9371954891426951331886) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 1022407285298987028) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466033208) (lf 118757591285786) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813457) (lf 17046741118) (lf 15100813457) (lf 15100813457)) (node (lf 9224227824150620029082) (lf 9298122885732774887482) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280644) (lf 15235219512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 8560172052492199690288) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384593) (lf 3424599) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 98961684070428) (lf 11745452171) (lf 11745452171)) (node (lf 5973286981) (lf 1144026463994593356) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 9395896332) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 94560953008133) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 95669054717996) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 9371981935014948159574) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 8560172037099036901396) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 1080962875541815348) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 139650057355316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 1022435872735952918) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007675) (lf 990895282852429856) (lf 1007675) (lf 1007675))) (node (node (lf 88255274378863047984037892) (lf 113258623877198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 13825163342) (lf 139100906021045) (lf 139100906021045)) (node (lf 108202919607636519910162470) (lf 124807723745348) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3244321) (lf 127555697705016) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 8560262135479863541828) (lf 1335429)) (node (lf 10847144907794660253702) (lf 1008923973335646294) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13356277955) (lf 126458199326806) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 2056412) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624369291) (lf 3359079) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577765) (lf 112155823800348) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980291) (lf 9298122896727891165262) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 103363622961166) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 125351036682245) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 102266258800686) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 9372026978707803340900) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 101165136543766) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477261) (lf 1089620) (lf 33537319477261) (lf 33537319477261)) (node (lf 1405189058262794264) (lf 9150611980239078457396) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8523620443) (lf 15235022880) (lf 8523620443) (lf 8523620443)) (node (lf 17114808558) (lf 101166076067876) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 139646903238746) (lf 3825541157) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 138553498501216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803241) (lf 82472767504396) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828891648401540) (lf 3391859) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189316623) (lf 125351037141020) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 117653784674388) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 82473304375316) (lf 16175194343) (lf 16175194343))) (node (node (lf 1252013892092182534) (lf 1144008872278605868) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1482805) (lf 9298077843139431333934) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 16845471756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547829) (lf 990893083426488346) (lf 16443547829) (lf 16443547829))) (node (node (lf 104464343318678) (lf 15301910628) (lf 104464343318678) (lf 104464343318678)) (node (lf 94905178124558541550665770) (lf 136351925076026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101296800) (lf 1044959919260631078) (lf 15101296800) (lf 15101296800)) (node (lf 3293449) (lf 103365233573926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3457359) (lf 598057) (lf 598057)) (node (lf 1400875) (lf 1135033558995271782) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 139654889193596) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 7231916387398939181068) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 1035951066443415580) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465167) (lf 1144050653250650196) (lf 5436465167) (lf 5436465167)) (node (lf 13577312605488510992432) (lf 90169885884436) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893719) (lf 12080021511) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882073) (lf 1022424877485293588) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641238713) (lf 6936714450018637217824) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2885984291) (lf 112159112200268) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 113263388508236) (lf 1548349) (lf 1548349)) (node (lf 134705812644005) (lf 124807186874428) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 120958090870832) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646761) (lf 3277145) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 1026922976333217820) (lf 1417261) (lf 1417261)) (node (lf 7047159881) (lf 9150611993433217990732) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079378060) (lf 98964972404764) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 62125695672337) (lf 112161729380396) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 1144037459110920282) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 120956211822612) (lf 974899) (lf 974899))) (node (node (lf 14564139161) (lf 1144013270325116980) (lf 14564139161) (lf 14564139161)) (node (lf 12416606359) (lf 8412643138097551884340) (lf 12416606359) (lf 12416606359)) (node (lf 1008925627905540248) (lf 15234940950) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072701) (lf 990900780410650656) (lf 2072701) (lf 2072701))) (node (node (lf 125905424130211) (lf 1026933973798649934) (lf 125905424130211) (lf 125905424130211)) (node (lf 1135011022429913260) (lf 131955220676686) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108608413863) (lf 15235317828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195173) (lf 990900782289698876) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 13288210502) (lf 1335431)) (node (lf 15503532199) (lf 1117010364392734806) (lf 15503532199) (lf 15503532199)) (node (lf 14161600707) (lf 139652339056726) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659625) (lf 6493893502061884063756) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 24740957921293) (lf 3506535) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 1117004865827602460) (lf 103915460010125) (lf 103915460010125)) (node (lf 927853687049044106) (lf 1080977167783510094) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 8560172033800502018062) (lf 15906480301) (lf 15906480301))) (node (node (lf 46731190542357) (lf 136348368306204) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 113261375242286) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 1022398488668962828) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 108861718052886) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478020865789331144716) (lf 14362386518) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 6107619407) (lf 1022420480512458788) (lf 6107619407) (lf 6107619407)) (node (lf 3162371) (lf 107763145932836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3293509) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 1080987064797626464) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 84671790792716) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 139646433132572) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1144031961552699476) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 84672327663636) (lf 17114718439) (lf 17114718439))) (node (node (lf 118207768879251) (lf 11678031918) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661834773) (lf 9371873826633658515502) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1022405085873045518) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 103364428267546) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (node (lf 94905178124557991190806554) (lf 9298077849736501100602) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 138003474677808) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 127554489745446) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3260753) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 1144050653720461432) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489772093574) (lf 9371873843126332932172) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 101164465455116) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 1080989262411497500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 1080981565830021206) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990184) (lf 96766955749396) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3825475609) (lf 98961684070405) (lf 3825475609) (lf 3825475609)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769369) (lf 120956211978260) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905574121656) (lf 6936768493214165762080) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 11476983971) (lf 1026932874152804428) (lf 11476983971) (lf 11476983971)) (node (lf 33539064438813) (lf 123158993305676) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074085041039229092) (lf 1044959920737026108) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195163) (lf 14765391920) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1812045835) (lf 3440987) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 13825064988) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 9150666036628746534988) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 6789122473134578204686) (lf 7584194605) (lf 7584194605))) (node (node (lf 3422724115) (lf 229383) (lf 3422724115) (lf 3422724115)) (node (lf 97318524526737) (lf 11543461932) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553901283135817486237712) (lf 1117019159478976602) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 14765162516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404368996933625331722) (lf 918836583665713157) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12819259559) (lf 1026919677798547508) (lf 12819259559) (lf 12819259559)) (node (lf 1117015867454455960) (lf 1022420479841370138) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1711436586065690684) (lf 990910676015448096) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 99517413531813) (lf 1144027563976278094) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 14362001492) (lf 1564735) (lf 1564735)) (node (lf 1044962122311188646) (lf 15235334214) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3227943) (lf 118759872987196) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p33509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458c8b289ec916f234c45b86fea2cb381c70084d51a9127b6385804d00a215144f68e110a6238028b1c04d1af145868b08af507ba2bca8b0c3e107ce2d5a8afc3a300f145760e38ca199421f528adcce7024a456643987cd919a1f32673c46f0ac9072e3f781ca99b3013c026870d071132a607d8138991f323c2c985950b2e3262647cc8f1952167c6734c8f8b42168c6474c9b9936169466c515799c6166465151538b361674646509d987230842d08c129447199451186e48f7b42743de5149809a013c1c648b9918e22e437f512f8f8a368645f88749a131fac670c8cb0f8132d643a8ca1917e1fba531ca63225e3382531c5a10b4a3282511d13313ee34743808a230ec20e8c31b87010ec20e7c53189cd00f1298e2e48775061208345dc877507ee2c2c5b683d903d63682511d1491a3a44cc31b87731446298c684866f0cca15cc2b4807919ea03bc273859f1969288e89986371a3a19bc33291530ae615a4511515590b628d646687bc944728d42d085a31446325c03c80ef09cd28d651a8ce100f2169407784e71941454e8a78c36a2a305341c4514b82ea451607a8078a28705ac1c45135809a013c1c449f78cca27dc894c62b0dbd34763328c9d8c6a1b7a4fbc9f71bc632743ba8bb0993b31041f18a8893ef1c0468e875f0c4218d431b8761225219948a2914b0dca27dc2b4914893ef44d43378665193a01e483f804b148a286470084e5088227da64ece070cde19940778d4909ce135c8a18c9ca29f16a48a4514d8f7a23343e9514b8e0234743b085732293163470b5147884a14828a2d1290ee6310a8a1c5a10b4632428a0c8630a4528ee51c8a3b00f144fe02c81ef227b1fdc3d84d1d9a3a199437247b580b21ed443b507586b20fe268ed129226644d468e8c4107ae41d289bd1370f6544ee43a9137917e217283ac75b0c4218d412986030ece26ec61d913711be233c3be877f0e4a44ac83a9139861201e289bc77318861cfc3558c230e16225c2f5843f0b42150460a51359c0e19bc020803b098e37e469b84a913bd44ce33286dea2531c2433287750e0218ac89486e10bbe0a4c1fb513182ee01e2897c5a3192d44b614c83faa25731043448b02a2531c24398862b0ebe0d5c2ef512786021af41715125846a07b2891c833106e2212890c7730d7e1e62437c8c710dd41c63b7817b20e1447e41b8832913b22cc44e48dd91ba20a43cac76b0f2a1bdc1db511da0c2233a88dc6d705d20b7a88cc0770629445e22085eaa22b093c1d45113892a130a888c48100f11f7646587dca21f1fc4886c7b500b1442e3f78823917e208a413c887104d44262fb863ea20f050403c51058d221b7a881c8a50cad234635c87968f4f1e9c4685101865a42fa87fc26d0ce943f606884e6a1f7099c85a50f991be21ea87bc457206540fe3ba903ea1eb09cc0c190d5880a435285ac775065a42d22bcc775065a10141e745758aea01d42bc50f3829a06da878c0c906150c46128830a861b0c44037830ca1df1dd4203879ca1db05341c650eb829a151a874c49d093600ba873c76b0ef242f487150e588ae1382871c76b0e7e1aac3ca45f18b7e17c2865c4952195228612382410bbd220e2e185c704511eb63d688a10cad1eae3d5888290fb234c43e50e18932125c0174421812e108408a802ea1bf0fc434e82a4a1bb0b2c18950db8c0a17b286cc89b11c5435e2e285c7005d43563ba832d07a921464598850a1a7161c34d878ea1a31b5c867c8d111a622b2866d0351155432e34f908aa1931a94863c76b0f2943162e087330d2a177a861c0d1218309b420482e2a17f05341c350bda156237285dc7130a91226e463889a8583097c16050b981e60c4a85bc657110222cc45250b5880a0f32859c6630cb21ccc2ef50b1895e21ec46f884ca15f05dc1d450ad90f642ae46f88ce901b22cc40650a9872e016441287b591521ed2853c3310e2a04441c350a5882e116a851c04f0bea0b3c1144373807e09040ec820a86d30da43838372a14303d40e840b180760a64058509f8f9a427646687ec8217037c0e241098216042438a509b864e0f3284cc325070d425e01e87310265425601e816f00f1424e0ec8208a123014420e849508b1423e0ef8274a11b11e4261508b8eea099c33a50898d82421e24a8674a10b013c12280788257041c095508384760e4a840c10702de04aa83fc05108fa01e27c2cf850da63df283ec299062941ee14f9076a0f341dc059869f054941de01d80b08fef23343fb5075874e18ac5b248439196210a839c7ad119e1e02838c3bd0dfa1612837c0f3016541b60f583e50f5141ae3b886950e661e2a834c8b9118e20b2833c10502611ea62158727014616f42e988910f52201c42790430caa12c2832c06d0aed418e36484eaa0c3237c414505f829a06f282ec451005d410e3459042a0b70814153503d8b7a1ca4342903ca0b305342a15057864e0dc282ac87b0a1610ac3d688630a41414e2e085dca0a31f5445f87c4a09f078c1748282a09b0cb438a504b886200ba824c7250d120f9c3bd50478eea0cb41e6504591c220ae469882aa087028c143504186320eda81fc32d04da0f3281ec1eb0ba540ee2408640a0731f044658858a06f105c23c872f087140d646f88dca067170c36182270c0118ee0368073062918e631c80770c75) (ReplayFast.packedGroup 6 0x1dd484d50938482424a840c03d210104ae01e812aa35f022483d4229809e08a222ec05108b91186028846088b7014422d445980a2116222fc05108bd1e6e3b9879a8f2f1dcc3cb479d8ee61e72104c03f04110f563ba83d48f1b1dc43c640b5807602d2059c03b016507862e381e0884717142114131807a04c2096c03d0259034e02580d28c03170c3005067807a419a05bc03b016d04be01e812e826700f409945df8b82177a2f1c5c10bc517fe2e185fe8bfb170c2fe45fb8b8617ea103c03f040d083601f820c841700fc1054437808210da21ac041086910ee020843a8873010421c443d808210f21e6c77507990f3e3ba83ce87a31dd41e843d38eea0f4a824c769209117862e085e08bcb17042f247918ee21e423c7c7710f1d1e2e3b8878a8f131dc43c4401f807e007a2eec68d0bb9453e349914e9107013c4415037808240da729c27f04f6394a3cfc79f0021024e04986749f7f3efc3698fbca35b11742e2841f0e2946ae38a8117234946a6336827304e21c548d3c5170a3200ba8d2c66d2349456e0ae803922b54696335809921ad468e35585eca343107422d51738b86089c8b9519f8e5e18ac3ae519d8d0a07ac141519b865a10148765189a31246660288546a32f171c336820b054d465618491709f7306ac2dc4e999d320adc7dc43a187460e828a1c3a322861d928c9cf35031239728c8cee5030e3ce28c7c543231b1c143b0518b8d661aac5a951898a8e150c20f845aa30f05d40e84cd98ae2336271ec187032638f28c2c16b02d21d828c1c5730b71460635d8f43892a139a1d0c3a100f13bb631b83a10ebd007e030801f0415399e2158eed1e860634733517f874605041c348e78d763272419c833106e239a697c7691a5d45f681a888ca2f31a04390916b84be100435990ab8ed242aa854c15b215145a6382853b0ec13ca639086810ef71da43bd48298b8645ca02dd17900b6453c4e580410bba00fc19b89b712560f9c0f5882922d52026459880890f73e6c77583451fc920a602d826d066e453c27291688f0300ec02084cc80b745e402d89cb0082177427287250ed226dc49f897b0d020f743c088cf11be20a482083ff080221ea3abc4a713b9016e3ab84e5080a1c4479489cf00b601a444190ed133f267c2d089a6a2f706346bd47578eae45e68378954a2ef1aec274477d8ed21df2820c25f208145d6767818d1c9945ce31089f6a2cb1884839c6b70dbd1d5e02085dd0eae26da7cececf100f39340c68f2c8eaf272c19b806500d213943ab830b20e6201c1fb803f12560f9c0f58f9a900f0194034830b0d0216f43928337065a3ca44e7892b07ce07ac49f89bf0d66096439f8f9d07fe459433486e10c061744446889111be231c44b88070bda0ad41414f9d807e10147ce51718d761b92839c6210d6e1b82794c4070f3121ee3cc89ce8eaf272c34087250ed213947948799139e24fc3ab897b07ba097c18c840120e51d5e34087690076016c00b803f00d20cb413383d5079a0a9c0bc83d722e2188436d822921160e1424287810eae233c38a88df0a0e21ec2c289a6a2e30cb402d801700d2269c2d0899f21da08a435b85fb08ae45be2d18990a1571dec46ed0ab11b9215e45988569e530ffc4e586810e4a1da449f840522dd391671d8e45031a3ca271dc187032638ea8b7d16f12f5456e28f915aa2df0f7412f831920e70edc697d0731051229629c8714894f1a0c39485bd0ede097c18c83b7105220bc46f88b3111a22942e78657094e128c697516d8b664282473c8e721c545ae1fb8f9aa2d30cb4201916587fa0f328a7c03b007e0c0413182a6a26f0a0c44888c7100d41be398906ea26719a43725069a0d21bfa837c03d007e0c941cf836e9c2307ac6cf4e0185920b441ea4d1d8d761b7a511c06500d20c2a3ccc6b90f3127de35b85fc912715a43ae45dd8b821cbc31585dc90eb22cc44944e589ca00ec020866f098e00ec020898f1c0e37e42548d368fe7103418547c18d5617aa3d9c8bf0f6601623b3c861038e20d43f9470d8a06159689b805889cb41bc3808d1d226618dc33286e513ee288c27291630c42180c2e487670e1a1b347038d990aca1d6c3e080790ade05ac0b88d69229e38042339161006a35e40228dd102be381c07386650dca384413b830110ea074c8b28daf046e0d1489ec059227a07b28b2c70d06e60e228b0c7210d0216f41b7836d03c60f5c2e8877b22bf224446388d49c231dd4708514f8e1a1dd4380845d005a21d4180820906de38461fb91611bc521d6386822907111f066e8815f1c0e039c07980ef1a6e352403e8043017a1f0446587eb229e07222b2ce070e02458c6cc80e70e8a1d84708847302c216c4281885d117e21d42b285630a52457c22e802b082e37e428f8d6902de04b28afc52d1c0141be3808d1d226618dc33286e509ca458c31086cd0e8a133c7038d9901ce45a43b08e1102c216c4837845f22ca03bc8af506f9c0e384423984cf0e1614a42b18875117e2174282906f22ca1514077816900f141be250845b214a009c6fc84a920de34da8b4ce0722d215bc03c80ef09ae35228b4ce07099e117c2698e0085970b2c11451678a7a06ea65ac1c9196a158a8b1d14b13da1d828a2c8710fa3232c3e84cd98ae601e24f6c17322891396332866f009601442728cd90eb6)) (q (ReplayFast.packedGroup 6 0x4b4e32290c6a5a341a445852cf8f722302966c103026d4b2e06d80d91ec14b260b7835907514b1e04280bca58b039c06e8e7c9f9711cc2368fcaa5871f5409b4501806a00e401b8ed289f713ec02a85009b6b37f46da85e91c194b06288850919854afe95f8ba30e56335a95fc71d0e3e2e0a95ed1a70a8548063929200a5771c4c2a142c384be0b0a4f6c47913d94ae639f90e323aa4ade44488e2a56b07540f652b3852a0822958c3df14d94abe95783d907b62992957caf507ca29d2956c2d101de0c2a955c3e914c94aa6020803b098d4a9e1f592a58d121dfa950c267254249f2826c77520994a8e0b88132a5431c1c1e9529f866a0f4a94ec0f1016d4a6e36082250c014a663e687d2a52f1b0433a52958e6a0fbc193878b0cc20f4a949c12106914a4611c910ca51f1c643be528d87d64a2e39191c2a4eb0cb4203927521dd49463419250a51301b41895287880609b41ea5285891612c2941d0f90fc54a06396875ca4ff46a41e6527d8d3a0fc43c5527b844e0e3293cd155015149de343877ea37f0e7c8df52758cd20f52939c69d0f1549c63558c44a4bb1cc492e526f80da04b2936c6c108ae17ea575c12115d549ae0f587290ba149a61ee88b0a37f0c948df52678e461df2932c7350f15498e3968760a4c31cec45c525f865e08a292ec39f0ec1496e192839f06d5496613182a8a4af098c17152558e6e1c52929c2630ce9494621585d2a49f08141b8524d864e46a484d524ba1d219d2924c81110460e628e3c737238d491e8d483d2a48b125446652438e6e414a920c087005d48fe44485530e9d48f63598b50a3e71c948f9523b8a9e148291cc2050bbd48de19383ce897712ec33a523587d21c943be52338f72233a887d10f038948c603b80730afd48be07884c6a45b0814915c6990bc948a634b8438a44f19243bc52258a960e3c3a752238a121482910c3270e290cf643388891172148c19e874e8acb159427f521f8f4e1de290ec68124371c843bc521984ce426a90bc08b20ed48560b98078a427106c21a52118d7e1e5a907c83710b9483643a85cea41704840cd52098c06152c3a55207a17a1dea902c6c30bf5480e0ee8206a40304841f4852523ff1dec8fec86b11b147ee20b8458a3f3214443451f78b0e46da8fac5710c4e1d72062c26f018a0b8a8f9c3e90ef547c63919160908310b44208058a3df1a543998788a3db11ec8f5c47d0eb947a638d85cea3cf22f48f2c74b23c7217c46044338d2e10cc82951e184da0b9a8efc38f06d546e634a91b8a3bb1cb487284830ec1476e3d388c2a3b305dc2bf51d784a618f28eac71b0c0e1d328e9c2530c81474640a87b0a39f08cc3d951cd84da0f328e5c6071c771a0c71d51c98b0e16da8e3c20506d54716856877aa3871a243bd51c1885640628dfc73106d946f609c91bb8fa21e928dcc73320a546de34d8788a36b125427046c78d8e1e5a8d1c5cf232f14844358894a2c31a1c3bc512584be0f8c3bd911d0775445e34d878aa207092410650e58e5a1d7a83ec2510c7941e6433887ea0e31c742ac874aa0831ec440a82fa9c7710ac2e74e0184a21902654c6c50f2d138e33384e293db105c22e48df8f3e1e92469c54f0e95233636090e491971da48b048c78b82465a462c48b20e122fe01d9078917b1d0c88b47a98d161ea245dc5bf234522d63ba8e009167065471d48b18ede4102454c04519511f062df87c08597013c16548a7849e27b244bc0372249223e079907c8bdf16fc2f743bb8ede0eea2e7c5bd0b9d048e01a81228bd716fc2f541ef806e07ba0f8c03703e107b601b81ec885f00e4217442d807210b2054c0330151029601980a4814f00cc0534139808a04e209ec045027904ee022813a826f011409b4127806a049a05dc043017502fe02180be817b010c05e40c18086030210ac0470429084e0238212825300d409441f3806e07ca10bc047042d049601a8124888b012422244478092111a221c0490885112602484488bdb16fc2f6486591a62192445c8d3111d1ee646f87b890bf237c44b401191520042400c8a91001204e45488128f8f22a43e348499152217a423c8a910911e8e45f87a2907b22fc41e47ff917e1ffa3eac8bf0fa91f3e45f87ce906f22fc423480b906e202a3f4c8370fd121ae445886a90a7222c42947e791161f9a451c8b32205224645988b09113231c462481b918e206a433c8c710cd221e4638890906b20d44444841906a210243cc83510f1218641a8860909720d44254323910e0c8a40ac8871029200e44388028ff3221c3fc47a1919a1e8241dc8cd10751f7e46687de8f3f232c3cf47fd91961ff237fc8bd0dfd205e45d86fe8f7322d437f4657914e195a3dbc8a30cad0c8e40b832280b31ee402c47b18f6e01623d7c7b100b11e963d7805880231e9400847a38f4600423d0c7a1002146ce21586830e4e12c404d82ab03c6174a86dc6a30b7e436a1dbc76f076d0efe3b783be87731dbc1dc43bd8ede0ef23bcc7690ef11dfe3b4877e8b0b1db42c245d18b7a17422e9c5bd0ba541b6345906ca34301448d051958d2646523ccc7730f3127de2e189f6a3631a448b847818d221e02272c77109c9449e131912691a31dcc46850a38486428a058c0f3016122862e088a0a14b014485250df84ce437a861c6c92185434e3b890d2a137) (ReplayFast.packedGroup 6 0xfcc33682a7007644246cb93b507e60f5c2e18581172229c40c390e311c221f441583b907761bf432a8585171516069da83d70b820c64419858115aa061c41645818b02238c87148338b862b5c0908cc48b031ca418c876b07ae16ec39f88b90b0220b641983b88b03061c2c08acc8eaf27741ff93b50e061a741f983d70cc619ac38787110b86171c2e287710532093c165837b0eae1d748a1840d105a03bc273845b0a9215da51dc793191e326a416c38f0b820e8451d8967122625243948319116220b440d83490242281a3abc24f06f60ffc331866b0e1e1c442e085c30e06180c3ad91d70a860c0418491ad09c20e8c1d089f11476259c95489490d621d5a4eec3ff276a1a741f983d70cd617042e190e50c064edc31e9239007628f451c8967229e1aac4a484a7255227729dbc3f300e62a1c5b181331ace048460153b587e22eba91cc6630b82170c31e86e50b86171c38182cb061201e48c292e2a21339e49954ea786021b82750c1070112435a743c5c10b8601d4039863c9cf301bc07a80f1118d352603781d09a8f30e4526c6630f2d28463528739218d25ce39b923892c711f45264367808a0d9c73d47b58f6a15821c1c6590cc20b8a1c0c69920a50d9e0238e8b00923a8c1c0837d1d260e0c39887370bb63a9c4b1847d08f23aac1b38ea092c71cdc39880471d160124751896b1d42293475583678e9225cc5088e870a3e0d9c73c45db82d614f42eac47b0af50e0e0238e8b06fa3a4c1c080491d46419c73c85d51d4e05ac29e847b0af640dc39787551d420dcc1c18eaa8bab419c73c80471d160df4749838100923a8c2ed851f1d4211e42ea45db808e3a2c4b183451d0e0dcc2eb872f1d561d2450845d5a0ce39e41c080491d4640dc20b896b0baa176c7554a4d848e44224b9c7490b9629324b5c4170871176e1c080471d160df47498749142225cc28f83451d423a1c2ed843887073a1c1a285cb12d50e060238e8b07060e041be8e9287030e3c0238e8b00923a8c6a48d470702429c29f8715083e146a29fc53f0e294ece3f781c8a76317dc3ae53af83b2081a9d6c32d070d4eae199827107994ea62f2824d20a54e9e0b8812aa6d71c6c9b553a581e6131a9d1c04d009606f29d0c0f5230d4e7e125820ca4fb1cb493e47e18f8e1f829cec68f0dd30fbc93246e78dd2196437348bd8b7e22f2877c6b921dd4e6e8568584a7331b1487753978ef2476c3a551e78d4e16fc30491e6a72b1b143ce539390be233a9c8c4570a81072e3d981caa71f083c8cd538d8c221d2a844c5c321114e2e21285cea6d34da42e8538984920c2a9c3c74b270b478c2f553838e9a22244575381822a146a839c61b20e54dfe0e6856b0b714df63a48520a6f71eb44025379a56e431a9bbc1cf0b714dd643a888090a7214c44a5373849a08329aec4810879486e1c7854b0ec11dce3b992fea3bf1a9439c861126ba431a456c67b243622b258cc8e511c621d444485d10e9a078c8ef48ad8cf622b43bf877907c61c8c58c5365a6ca2392456c67b115a0f5c3bf533f864e415c1b5816f025922b633d877f0ef248d41f587170dd62c54577867b0d4a099c84d83ff218e239444888ad0c061b5c1748b29040a1a6415248ad915a081459448ada67e2ca2445c88b11594dc696b88e2a6df18442e8936da6d21d329b5c6110b9d4da644588c2a6cf40d4863536591221b5a9b1c39f21314d8639283dd0ef54d7e0b88576a4731a6491c524d8eea49329aed0cd0da94d6e391877880b718dc02d8078a6b31d5438a413f8052008c09f92bca6af04249a15355857e084a9a9c0d903894d4624a86c926494d3e42587c8a69b088c9a5c6c305bd4d2607d8126a68f196433384c6899b180431e44c5899a197c2625345898212e433a476781ce1d9c27e534382da04b2274c46f068a13a40f687f9107d4d0616c9324842b17a410a533f8d32177a843c439086a1a5c843533d8fa204da99cc0df0066011407d87af0f9a4ce299dc6610ce6132299cc19302494cde1ae812ea66b1d6c241863f0bca1d6c990868d0c7d4cce39b85e4a663212c3ed44e98a3e105421644e389c613a2978c07d25e202ea997c40f0f354cb603b80730aed4a260399288801f04dc0078212a65705cc0e8532980e20742993c6590cce1322992c69f24a53c8e29a8f22a27f05d42be460b806e182c302913ea647181421753218eb6190298fc10502594c7607a831300e6074298dc0f1230d4c66951812d0afe1cc408450d18cf6434298bc46b0f654c561928384a177053485d90eca6271b0c11385fca6231a7439a8790a61f08dc01b804502aa4432986c25309061d6c321530b93d2168c5025309822602241e38184a60f1f5409c530582261c52981c6c10bf94c0607d8124a5ff0c9438a52fd83ba082a97dc00901494be62948576a5ef041c09652f586ee1c52979c5d908714bc63e180a8a5df022405952ed882e27b430e8438a5d701f405e80a70f8728d43e1529982464a6409c52e9866200ba973c7f90fb14b9620b8548a5874b0c3e24795a06a41843ca52e38e220e22970c76f25c2228c41788e50f294b8637986fb25bf431c96ed045076d41768d392bd0a82052482e52db8492082a868d0d10ef14a5e8749296a5b3092c10451118082444296bc8890e994b562cb8b4097031c9c394871b1701))) (q (q (ReplayFast.packedGroup 6 0x170c3a48cd1188e39e63028c4c99a3170461f4ccf8b82170c6688ccb0c0a333a6d8c1570a5e343e09c91450ac113a62748dce9a17181462349018c12184456e44e987e636c4687869d023e13a473c89011b2e342c2e085c50e0647dc6b3843b032637dc69a8b65053e0d146d64e798cc61b7a6d8cd0b09d2047c1f98db09bd7064c69a4db18e0647dc3af8db0973f18145cf4d0b9b2e057c6854de7820e04c26e5c12b00be363a64dc9011935342e1f9811f0b521c0c13b91f7026604c40368023020e02cc6c28d350312342a6d8c5c10b8a10ec5478c3f16d62f9c6ab8c0a9a1f13a470c4d0d94fa2a042158a8896cb2d745b2842b16b1342e06f807f014a2dce3de81c696e34cf43f544e989d20fcc08f86630b82170c381869d23ee37a45b886390c7e09443724b7192ae198c33585c10b86171438187610ad24a8c22e84e11bee36b46ff8e051ace0d142698b7116ee10ac5b944e9a3ba120423e848300ee01d41f989570cc617042e185c70d3a09dc31c86e505320c0409982291bee36b469a8e0f1bfe38146b38db9046e12a40ea84e893bb17042e182530c7e01d41d444a78b82171c2c043b98772342c3088d0e8773181c3048d0c823f129c1dc811f0b82170c6178c310c0e3862253c3b9023e1d141f883f307ae198c33585c10b861a74301863913ba18fc24086e505320c0426384a70f3a0ffc6178b6318622ebc5ef8dcb164d129e2e085c3185e2d8c6188baf18722f7c59386ab0802129a4eec69d04a2047c3a285c30b82277431c49018b8624043048a8a949b054c09c48c7830e36121dcc11f0e8a0fcc2e085c30d3a0ee44638c9d1cf2461c0e8807500e618fc51ece191c1e1d246e743b9823e1d1434e8dbd147a1d142e185c10c720ee470c4a3d8cc617042e186df0dca0c1c4acc4830c7d0ee61dc85c10b8631143038c3c920317042e1882d95ca181c56f43b98b82170c30486111875070606484e6823f0fcc34e83b9149a37ac51e81c11bce0fcc34e8a4d1bd628f41f8811f007600f489a88fc823f047c540869d0cda0fcc0e08957077229346f58703147a37a46d88761023e256412882a70c6e2a3412380730b822a244808fbf0aee29f4056882d21ad35ae1de8d298caa1612416c7111059256648080790ade070e54185931509047e34e83b91bd60fcc5268a3d038236c438187612546359c08f8d9703862d724abc5c10b8e093410541c38b82170c0c981c30c7a09346d683451b9d070e33185c10b8e18dc372820b053236b41a28d28823f0fcc3818a4d0d3a0ee46f58a3d038236c43b092a31ace1c0c526869d07e60ee46f58a3d038237a46d887610242047c2b781c316bd0e66341842b2345070e1f9859316c1047e2e0812116ca256408f87030ec219b403c8577045618dc126825116d20a9c7df8b59015a435c6fb84291b2e14a44ab803503861ec48868149104e1f5c1cc88a91ad53efe27b842b1bdd36c63ad8dbc9373147c6fb460b9bee147c70741c18d3a0fcc5268deb147a0ee433185c10b861c0c13b875f221201dc1158245049e092c6dd8de91b2e36b46fb8e190b9626e461e8c3b151207040e1860b03aa3efc6d84d57824210ac6ab513592f600540098185134e05ec6bd8d4b03263482884ca4d1bd61c0c1f9875d25461c0c2e085c704161d74884847f1b5a37dc70c85cb16ca2a2460281211acd4426381875f0b8237a46d68df71c32172c4dd89b7074137ae1f9869d00ca39e46f58d969d430c243724deb877216bc7024de98b82171421c4de7890636f251ecc9d147923ce51a80a491e323c447980789b971abc2534dbd9c1e38142d88d96949b29341dc4dbb860e094c3704a4d949a31546d3c5971851366e38891349b1f00f47504d898e22170c2e38387071210341144d479b5635941a28dca993b019403381d0993717042e18ae995c22ba43028ae6972305bc0994b8b8b82170c03180610c790ee661a83b91a8d29c669881931ac127ce2e085c5135b11fc21c48c7a21205cc03281d08773231c14c83b9276a1a741f985c10b8626b487291dd13ba2e2c31e49dd8cc61b924d6cb6305320a7c4d7866304ee442437285c31862170461789b1135a30cc30285c10b8638643ad91d708c627746c48d9b1b7636f407381e902c21ecc9d949dd93e6363c6d38de71c0603944ee49f381d2365c6f58dad1c1e277620081e902c2474417c48c7935e1a741f986630b82170c463807100ea47744198a3d193a2a1c6178c31186618144ee8d951a6604cc0c98d6493bb1d6c331866b0e1e15044ee48c787724ed41f987110d3a27cc463914914e1231e4d785c10b8601bc463830920fa30bc6188c33164e18142008de894e327cc1dc89af0cda1c442e185c70d3a29c43ab8b8b04520e125c5d0e507721c4456bc24707091d5e0bb8079049e1d5a538c9af0e060e843b04a3d8e0644248c3876093e70ee41f987110d3a28f48a489af13e528f6331866d0b820a9c1b982de93e717042e182ff06020e8483e90e4905b052c1c4475784960a9a1dcc6630cd61d5c1dc91dd06f620b441989dd89c228ea419c70323d920b6387856d0a851d5e331866b0e1e013402580510a9213ac50b85a513e50ee61f985c10b8e27741dc85818496082a1dcc75713ba0ffc381869d07e6198c2e085c30dca475c3ae8177077204cc6b343b98d3a) (ReplayFast.packedGroup 6 0x1d0c2a791e6a7f302b404cc26901314fde34f907709894c46236841509a64c42980c1512601216e8ee84d310b5424627189ed277a424436084e6883310d49de841909c14fd634685dea7e71164981845ca60b045498253f180fa4fc26a4c0731a914fc606b80a6a7df1a5c2ef53ed882a4eda9f5c4d3276d4fa601c846d22192dce5b980a6a7cf11ec03c4df1810a37c29f2c75902114f8e3f881c69aef0d146bb53e182ea15fa9efc48327b50ab688687d7026d0a8e151866105594f760158ea0a7b705d46db53d98bea08a435e8640a7af008c83b53d5a072140a9e9ca4d27a332840e453cf82ee4bca9e6c18d25b54f2e2408438a79311f422e53c781e24f1625e80b2a78705dc3ad84830af54f0607880b2a77f03c483b5255864a49529dec41708f210d29ddc47f0aed4ee607184a9014d4b6e03f80a690b7217442d8837146a4b6c9dbc467088545760a9915d02714ed609b8397104e1f629d9c0d709524ebe26b92eaa67301f406b80bca65318ac34686e0a21707148858396a63f11ec22c5317810e03ac05953118a6a110a1bac3750e294c1e126907ea5f711b427e52f384a60ea296dc00d014d49e60838d74a473012498b51ed802a007403c51df8026006c03c435f821204b21a7c35f069e1c528eec46709a613f28e8c06d00e215fa8d1c045221d456e20c8436a12f0024053412f825e425c0845159897a10d2420c049082a21021b0c34f04150d46097835106c21c528a1c359210144f6045808d0ce944d607d9306a163176421b506589ae02f2750c48125e5389615f80ba9be709049d74df189aa02f26f7c4150bd211126f5c07d095202a26e2c6931d4136ee07590769b6f00ec078807889ff11b406e84a900fa49e427f4db587e64c426d1c41b08750b5626e84df0ce90b2616482d50ce9175e2eb83728f631ec46cfc82707253676016820a9aff00dc0ab804508ee4a426bec12522b215826bbc237072535d60b8812c9abb01c483241f1845a07540f84d5984a6092c2ef4003908e443400184429aaf071c84f81249aab00e4237910c9aa30d845c848b3916638940c58e2c99cf339c0cb818b1a41353e15282ab01e602ca692c5ad1c1933ae025805d05ce0c4a4eec9dd1b3a37141a38d50999f0e7c2534ccd82a203ec09b4a51948a438c5284c7f8b82170c61f8b7b18792e562e18b95199e10ac63f8c7b8c0a31ea5cac6110c0e31e42158ccc972717042e18b93172e18245ca4b7196e20712673cd7f031234aa668c03f00760aaa56ec66d0e2217042e3870305520a946c78adc997b01fc0524cb783162a1a648c5c10b8e4b6a5cfc1710afd2e6e096836c96cb01d49944add86da082a0b2c165263d2ace07a816d03a12aae5cf8b9a93bb27746aa83411a9d27761a183451b3d004634e870300221e2a4dcc1d52279242e48581950316352a485cd55030e35fa463c16f25ed21ce3d787cd025120ce011812c8b9b03bc168831289d3006c02e80b2884f0a940f4c35d094d047e04380d2823705dc23d857e82031f5c09c401189d200440bb83f3094e047c331866b0cda17042e185c50e061a748fb92a30876046c4ee8c5918ce0ea403080690eae02cc04384e708b6040208dc4a70b82171421d85c30ae215a43ad845d0203359c331866b09c217046d68df71c3237fc70285cb09a62aaa008c83307e613a408f85a907e21c0c34e91f71722231c3a2875d1b2e359c70781590b82171421d84a704ee00440808da31a4a147c67380df10e6064c51a92fb22b504064dc80118202129c5c885c10b8a10ec28092ef1bee170428f801118022ea4540817b1af9040633185c10b8601c475091d680230564237851f19ce2d940808bd91332301443b81e903ca046c213910d0022035403d80b28203147c55b890b14de2a5c55985cd03d204024dcc5c10b8a10ec4dc84a7172217042e2843b0a0237ac55b890b14de2a5c55981e90d0637dc080c48b02b211bc673915b10ee03f4080910d0b0a037c07390b0918f20cc6cb83f309d231644ee869d023e2e442e085c50e0647dc21d84a70cc6170c2e388c71a3a36ec370845b07520a64180814f02d208a46b38c911bd617042e18cb7137236a46f88db50b962b7265bc5c10b862ae455b8607157932467068dab1aea37cc6998db708de147c1169338918f0fcc2748c6713ba047c5c8870323ee359c4638c8999363862463c193118e4bbc69a4c6780de01b41d44c5980ea01dc1d44b7b8c1230ea5bbc67923bd20ce34e8703023e319c1f984e902e6198c33585c10b8a47dc21d8b910f2e383c5bd883309c22ddc6f78d5d1bf6147c2968cb7197e168c64248338b86171422e807710660ea25bdc70f20b12dde2e085c50876198c335870f09c215045bb8dff09a614b46424b7796f6134c2968b7696f7356428f8dec96ef17045ba8c59154a355c6484aab96ee32240908aaa89d3047c381869d09d22dec633c5b30f112dee6e784e9023e0fcc381869d23ee383c7df8c6703422dec6bb4c679f7e17042e2843b0e061d843318df71ace361428f8c670dbe334470c4c678cc617042e189570c7236b43728345053229bc0c68d3496f717042e2843b0e061d8438781350a8614bc6338a3d1bee359c4ab851f1b5a0d145bd4c678b82171421d8ac7197a33ac5c38d5718cd44260d281a1070d3efe0b6813299a3)) (q (ReplayFast.packedGroup 6 0x1034a30543ba8765262a65c5850ca222e2a64c18d0a49531e3a188b8a2371a8c308867923aa51ac464820f1122446aa62c20f071e0e126aac3291aa9530e35f85fca983083c1c7946aa97f153c29154bd84ae228aa5dc76f10fe221445c911f0ca60efaa5cc47f086952de285848f0b0935561328d54a96b00fc01d82a2a9674ccca5685dea96348b44b99255083652b2a57d22d12e652b62408434a9571254264524f8e6e493aa49c42b292552a637d88a2a07f0ff481f54a781461a2c14254a580e601b418554a39dce39840c98f6ea9431a2c451549f849e0c2aa4ec1991edd526e133832707da0f4a90cc3ed2431412e30486d6897f1cdc82544b7896e12fc33a54998a16525a9b7c67926dd38ce0ca81971c65525e2458584a92b44f40594d4f9a9e022415554938cf218449b5888b0dad52463dc888ca91f125487e548d81e602daa45c6590cce130aa44c69b22254dd639386790c22142c215848b0b9e4dd42c25403a8060f4aa43c61124d5521635486d6a0971a5c829904b0bbd520e0fe802ea903100c81f547f8812514aa3ec05910c213f2a3dc5df0bc611e420b8697086951e639e854f0e9d51de7b18edd030e3cca22ac05108aa00baa3ac245045151ce85b8584a70b4e143a6547182ca0dbaa33c20f21d94d2e113934aa7b301c488c53a98a161612859c04d009606ea210d3bd20a611f42104aeb95d62e826acd0d50306060419683f107de1a5439985c10eea45248268145005a146c876822528cd10869d4864120a5051634a873328be0104a3685c10e2a4c14210841b0cea146c0a283851be64f6485941458e661a54a368d59040e0ea4859814527b20e32a37c57b02d605dc1c5546da8be01dc240946c91432284114546d840e177aa35c73b0d4618242f691e30e9951a633f8284a8cf0cb48a485c1209a2b5c28b803f1be600bc1c2838d03ee05a41d454658eda142c45b51d3914240ee2ef903b0bc92b5e2ef85e5090240ec8e98ad6a8c701cc122812d06dd479e38e91e6a8c303440dc504b83fa412aa2fc5e52752081a99fc30121854b6634886bb092a46042708dbb12d6131a87ec6c921f9488619392870306060486b8409233642fc110835b234e488232bc48b0cae228c88f88811189415e04480b48f23161c3c84b9b864e2e6c083905725b20db25cdc327267e0824039824b17355176129945b88fa190aa2cc6930dc9515e1139313070a180c1c7874ca8ab180c36b545384da426aa28c0c909c5513e135822103c1513617486e6a8971a0439085d0a53708940f04d5583f20782179c14d08ae23342a4929b0a3243a2162d36514220bc417988e51aaa203402380430589355650888e510ea4dac471888926ca184439c94490e96058c6aa8825210551263089371a6e2284266ac71b0e423352a23c2530c854d963528679142218449b24bc997922aec0bd8cc0a0871a0c2de81eb04b20f943d688052085411e1339046a88b40cc989944388fa1162417c76b0d66097c20088a3105e22041df86fd0b094dee177825926f60a129c1d3830dad4ade95b8a10a33b0f9c12c82ef2092467440588daa40f481c8635269a6c24474934513582a244d28d1c1532345016e31a805aa52f170c94b52478eea491a93fc77524fd355e0ac8d5690b7038c42d484188ca21021a8c16f06a133ae0308cea95bb196c56e40038092000a8d4c775235146b602891aca83f11cca0f53af81be4eba911c72324454576081915c827f019c09f535382be4d4a99ac253266914c60ab85309be303746f8506581ba41926f7c4711bdd49562e09254a7b3091c9ec4deb81ba37aa975c0d725d508561198214a643094c99052ed89024bb2958c3d925614aae1f392aaa3ab1cec8ea544188fe15eaa1bc0f3286d50a623e9428a8430934a10540587de50129fcc49927f10d861258360a1631204858515988fe456295ac22d25694dae33c936aa66f05bc99b5315873e4c5245ec6ad117941ce3469072a5430fc495052b384924aca965c0dd25954b1607492c491771cfc45d48a982a222a23e0c73f0f810b2e12182ca911f093c4474dbb810e36eaa1fc16d25ed0d9e021836692d711e44b5411f81d6047a916c737245947ee23c91fa89cb197427250a588f24292849c03f2125504e36480d105cd0cae19594129afb05746be525986024962219c62d086550f61f99264a877448c1de5439890615fa898c24f226150de1248295062950d612886429aa305bc6a85433886a4fbc21c543188e603a43d247918d361e426a8cd5106bd14c62988103027150be03b80710625490e1039243041150b603b807106161af418a41ef8466172c0ea81ee8f771cbc2ef40bf89aa03743df87bb106e3384221800d017d50ae13782d9012550a62fb845a8183135c06054278d761b8ca12c65f09cd508e2b48546a8431764105541f8b56135c27e541d8d261b8aa0dc0f327f540e681c84fc89d719a433984eaa833196433482a49027204c3f85417812e025433a541589424ef2a09c329005d504635d84950d2219d2910c7752441503e194832b21d1503686786d8a8171cb48fb42e599c21f4405e8009026d0b76172866905b950262df86a30f59501e30e9312a80b426c39a94038cc21e429fbd3f7098550060fd81e0a45348a426453ff91ae21d42e953fd81e24fee0449076a3cf) (q (ReplayFast.packedGroup 6 0x3084a698739064a142c5438c2f02f6551c58083df018a0ffca7088e1142230cca9890c6818b0c9434a87390e6a0314619906b029a42fca60838f06ae30c42ef927b0c062c9c2009370818b2a1c192954716020f7c3b892550a2e1a540bd89af0e6a42fc876820f03fa0d5c2ef94b30c06186c0628c31164e22ec20094e1113107f63b885c11aa22a1c192954716020f7c92a8695136626bc39a878d06e2162c0fe80c5234e228459386b70802505c79d54d3864a2a1c6178c39081e534aaa3c5c10ee20fccaa354d38d2a05ec285876d0f324e546198bf1296e1a9c247888110fe2214433911f29522c041f994d2a9530f7c12d867f295156e61ff8a10ab6f411450855b58b8618e470c55b39dd6379c79f55b181124f02432c865113156be2008a10ab5b469c2a2544d90ea202471d94a70c065132ad5cc33187243bc5d751418e7a45029b2c3190e724b7e20086b304be4b7a8a0c71d0a12153c3dc91408a3b0bbc36b433b8c2219e439c871d11ca238c28e88751112174419d874c904b21244124b778c221ce438e8a1128924d945bb88e511c6147411d80e910ea222418c936b29ba1d2c23781630726168c412884909f9147630885bd0e721dac38e88e511c621d4444851d117156a606886c92b4f43f433982e2aa631acc3558b272a6230c2a60c325213253041c655a581ca4f4285bd0b7296d568e30d86e0ab431ad424387acaa2f123ca8b411d823a30da328c50b02421c7418c817b07b656242c286550ca241a41de559f81a206eaacecca10275566e33482a8ab331a34829559791aa219c29152d3a5a61de2ac8c4550862108a904c0df0391384e936920927210c8e34982a8823b5644202932f213a56441968775265e1d148a4858d1842142c61c8739029a42fc08d870f1aa204720e9c6ab0be1047638283ab0ed21c744d78a8724fe46a47098f251dfe0f5c1ea8ccd024204743be81830fb223548d388b903a60c8aacac3cf1bce3b9a913c87d0f4e489c9d45593880255c2ac8d32f0e3a2ebc6108c390b462fc42c68a871c2e38541f1877d2002233c1fd90f929be535c2008bdf26a22c9aac7d481275608a2ac6c4070f35046e2a1811b0a91562e12f83bcaaf31cdcabc836eab130c6438e887f110a1eac433881b223e148c1a483bd0e8e194c37f558787c61df2945c3e12515561618c923326c151b6a36953900f14ba619792e88e933ffc80187491fc9560e0518e5cab035234372557fa0a202f2a41d53929050d4e1a98714aafb00fc01e8370aaf71cd497f54bd8e6a1dca8d9c85110ea16f434194bd236545f6508917d29b955e610181fd0451417e206905e8feb034416e431f86420c7c3cf87f503d955de77f902f0a3e4062abac0f1265555ce0689180aae31acc863556fa06a2842ab2c6b32ac955b6352867b240d55ae35290d0a6cf4d9c4675569881a4262a78c1bb01a2462286cd0d90be1478e30391d523c622ea062c6bd04420e74192914929e2495484291a7060a0312ab3c1bb036e023c06955658d622cea87fc6bd21fd558e7ff8ff50a3e3baa910d22128fd558603e80d70151557e23f857eaabb11f42a3555b823e06d2aacc2430615555e28f8fe6aaab3e0c77f81931ce9554e87c9274aaa30d6c1c3552daa5a0f52aa7c495098d553625a8674aa970fc4823554986d635441b85547a49e35448e35545a82e534271cc1991c71550e8e89186aa835174a6c54cfa872120ca6746bf8d7e17ea929c69d0022494aa9fc47f087954f6399953b8d2a1792a9cc041007e1792a41d4832965465e38e842b232e5372a9bc14d037554d662c91d8a97f1424a5f55338296146408b537d9c7610ac9be55318c364c4a930c5bf24c1413e34686e3209e177aa90d5210a41534e102933329a6493aa97c32d080a43540c191490302435a0b4c1692229532646790f92932142c46a886711ae2144a649284aa5b099c1fe54a9a9520ef2a95c17b0b0954a636085fa87a30f541e8832707f9549e2e5842ea8bf1cbca2f552588ea1eca4bbc12112ed548e36484e6aa43180c2129052aa3f09b420483d0aa3b0c9c943551b890e228aa8cc97307f5545e35a88a2aa2b05eca5b5513840a0fea28ec74b0a3a4daaa6fd06121f2142c0bd94deaa23013c0288600aa1f19cc1534801842620043eb504b8d46412a93ad275296d543621f85f0a2ab455427e550b83b20e22a84c1d90451541e35186090e7617b25b9c07f01be06245b9550581fa048a84fd09f038d540e01a80390a495406304873b0e9953fe34b85e0a4eb05e493a54fd833e0d2c40d87e4a9f7106c75054c78b7e531aa7cc1090261513e197944e903b21ac40e46cf88561c9c2de848b0cfa21d442888a31c761b3c255525b8e62496aa7bc325217e43b41ab822715ae18e2a7ac40d24f553ce20690bea9e31cdc21948bd913a22f2a77c0c701ed53b639d85eaa9d705340da54e98d6e5072883c1b9036e031c883485390a64a12a73c52129cb21ac37f54e382f6535c891d1230775234e38e88d2a9c321f441594df8b0a19541dd54798e3a51e291dc50924755376215936aa9b702240c254d9844e0e12a6bc17b29315176989945d206535ae87c90611ad5535642e91dca9a7109408c852491a71cf446954d1a60a0612a67c0730c854a0ea4c9283033d222e44586d4a99b3f8c5c88ee6a8c3) (ReplayFast.packedGroup 6 0x438c67c49858e7258243c987370e2e168c0a285a1130e493447090e314a226124c3d6090b42168c39b87170e0e261c87190e711c21a1c9138179250e2ef4a478bc4930f1cdc5228985948632aa1d8c3b12c191bfe39b8a888763584439b83b10b461bfc2d28a2b1452488466d46ffac121cdc5d887390e2e1c1c3828a892b0e235444485a5182a0ed685f922520b10ec639b8bf32c221cdc61196090e6e1c5c38385a1076209b48e683d507ae05e43be88cf21f25264a4789e118c6277c10d43b18b421cdc1d88985130e086c5e643b18e7258242df8717076a142c3b487790efa19241d683b10dfe1eac9d443b58a161da446a88cf24c243e41da93a9090a43f2b08c7371651583e39b8c4299d31cec8f288ba995732ac10d8ce8ac1b1cdc61d53978e7619ec3049396ac1719eca839393a7261de2b04c7350e6e3102b03c27909615816270960388f61172b00c0f5062957fe0908efeabfb10ac77855fb830a06da10dc14d0d920344206905f037657ecafe8221043657fc95e90eb0a860254225871305c6229c1c355ff82ea01e423d84e2abfb103485d90ed2826114413792e8abf7034436480f52b4d57e622584e2abef0094014818493731c7433d89b311a508b611689b8801f1f543ff800eabeb01f405d55f38532506aaf8c72d0f1157be3ac853b0e2957b67ed8edf0a3e3f42095c16d025557ae0798314abd338ec215885299fb10ac67e55e7816a415c13983d2abcb1aec88255e3a8222ff2af0c301054d577e34886e4abbb122c45155db87ba2dbaadac5c12b6943fe3ba90feab0f1c8cac3557b8ee255eaa93c4712a4d52760c9949c817f119c05f541f81ba507a060c0dd018104fe02f813ea6a7062c9a952518e4e49420e9c73f03a554be348954ea4a71dc492953218cda54ba71dc7271c7533563938cd4a5370cbc94d526b8d0a49aa1b0c483264107760ee8360abb341fc03c95d78096138a58cc71b16310cf638f833cabab01bc32155d38d221b82ae8c3db07be2dbc62b95cfa87a2c32ae6c6590f2d572ea1e8afeab9313242629327092e4f2c882465390fe221445c911f0ca60ef2ae3c735236d571639a91f6ab87142c2848ce2a0e341c490e55c18d2a54e2838c60723b641c2a90c6950e66156438e886711125482adfc4250c0646e2a90d52120e14b3e2de92cf271956f6621861118a14a6607d9298ab7730cc2cb8c26ab57300cad1c597180156465f7859717e110de20b84369d4f1a4c35e8ea6ab13032407b55478d4a1b523a8c6b10ea14e2e37184c30c064e2aaa0c8130389492e35d924a9a1f055c687551b8d0e546aa98c5bd0d06539e3b786b304be228aa70c7350f191fee43c87faa71b1c6c9c64c5b89e613dc62d48b78ee222daa1ec69d2879534e13186bd06020b7aa65c43f0f8153063479170a97752ec2c254bf82f6525aa5ec7d1149952860bd94caa90f115c2a454839dd63b3c0c581971d7e4bbc71a429785120a5c33a543183223932a0bc6d70daa50c43a553b78a9616e29b3c5bd0856539a969d1a721c2564401744318d2e4384218802ea4eb10fc29b44318862130a210c42109c5495612c82ef294d49363d3922707661df290fc2670615472e39b9482828b142c0a248b78d92494a326d0bd24390d2609083db0691191e35b88b6828b0514323864d26ce1de2836c71d297d3d0633d87789e77093c84a4f318b7a48cc90e442388a2108a6acc27d1ce934a6020803b099530c642193b696ef050ca1c49b3a43e230a45bc68d2b450efe69483be90cb0fbc84d86610dd11e663b7825b0ea3121ca5045df8e3a472a0a2c769116e22e447088d525a504761778ede818b03145d78405018a2ebc610811d1826167c5f8939916ed04760628baf023a552c580832d136626bc6108a870e3a1d445b187990e72051461781eb20da2f7c2d18bf10bbe30cc9b7838f217d177eaa592d8828b1e6439c8a87023a26bc4d980c5175e1d445b181212a960cb4610850b0ee21c743a287330d2a46a493f83d5028a466c6ac820f1be60894a9885df0bca30c430184250bda21942924799823a26bc4d980c5175e1d445b1954b160230843a28c392b5643bc9ca867f17e249d444088750f32521c6174799865a1ccc8d48d5924fd1d4639a83ef249907f6a0b8184818b0314610850b0eda2a1c5b1817b02420f6c32895890e761cf4a5b85851862304c5f88485119903160628c21182607f42078b7683fb0314609873d0a9e3084543817b0e8a15d408e81fd16ee308408e8735064a142c38e8799186619e43088f31110221fc43a886711121744291875103c604641c7836e9e6352dc9ca8bf083fb2a1c0bd8c13185e07f45bbc5a1187107f62e08735064a0eac3b88799297a551c6198b0103fa1b1c593830d05de3cc20fed3050a36009c0c240c5818a30840fe83ff16ee30e439c8a8702f6047439a83250a161c742068b270d66431c470887d29c252dca6b858507ae2fc45ef8649248a2c643038c3096ef103c0fecc21018a1724192811d0e3a1d140fe8c391e7630cc5bb8401164e0534aa094c118613cee3478c39150e05ec4d989af064a1dc40a690bf21da0e3c10791e31862170c35b927b044a55ec59391a70802505c7a041fd98422a1c0bd85bd0eda1e649ca8c3317e219e4a5b86a7091e2204451825f0d8e2c9a062c71d023a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c483c873907621c5c1b2861728fe10241eb8f2911ae235443a886711121d442d2850928f22fbc9be948f17b9185e2588b2506cb0ec483c8717243a235c42883650c2e384c53346178e061cdc83c85a30136165c1d8921d119e43e41b28717066e235c43a889111aa22242148b2d163a344c58f455b8c2e0e4a214c6810e721a943088a7726d61b5c36a938d28961d34214823501d2156c27e882507250d9604d83b120f2487446790f911aa222446b88750e72168c39b87310e0e1c0ca3f928706ca05e49d48a45090a261c366861126d64e3428f8f010dfe18e24c3d0ff291e261c5fb50ffa1fa2f5a689d2d90d76344a53bd4dd0a3b457c8f844b18962026c89590790e720ec439b87170a3a153c2d085a50a122fbc2029219243a235443388890a424e342158c2725b22f7228ed12b21fe026c1d89079243a235444488d711222144359864d07fe48642d186810e721cdc38b8a7715062fb457e8e1317b64b6460c86110a3943fe04d912b076243fc90e512b81360ec439a87070e0a44942d185a117f63074202814d217e43b4a43838f041e478c62451258e6a30aa87fc6b30e7223544678889206a431c1ff875089631cd45dc84b101361ce41d88bad0b422eac90e91db076912c6359809b07620ffc258864d8e72193486350799802026c39c83b10e2e1c142d185a117fe05345f58543290e214c2a58c07087e367e30391e50f8133e635d84e08c2f185c11b944a99cb367c3ec4a77880a0ed23a8cc11076b1c5c383870507691c0634887370e061c0424a917128221aec96c84e1051a339230ac54b20b1160e2ac80c489631cd45dc4279967a2d149228b5283af068484c409b8e6233e462a809b04f212c40eb87370e624b645fc44b18b46160a13cc09b0e6209e45fc85a3185109e639883b104f21a040eb87170e061c0435d935121962a3c5978bb7080244940bd8c2881371cc460583b104f229dc3988be704f2075c1d887310c2a1d4443a925103c610ac42886810ed216f45fc8b090d62121c349951b096241e412b809b2bc22cba3a8c875076238ec3018279101a1a043b481d70e621c0c35d8b090d2650741748301165e41e42428750a0f31acc2de90ff23651d46359908b09ce2edc05c84010585185683c83b104f21a04215887524a216f43b487510c2943fe1f694e7176d41e63988875076238ec30192510856214413c868103ae1c5c68e86931612195483c8a8e8ea3214424396070ea1195632a9606a15b03cc977507987d65132709c42b0d024a14a64877b03220664a4c9079194d344e349949b211605e424293a889bb19cc26e82e69a23097ca8b4cf991a2075a672c96b2a5d336e13383ed216932ae31f86e6994f142c215852497a71a4ca0c86e490a71c142a447fb8856214c92841d783ae160a309d3ed241e47722c1c731185107b690e83b083af2f4c39881d703da165c68941ed97a61cc40eb827907621a0438b87070e0a165c2d185a1194e33945bb921d1a22235c39f90e7113a160a0ebc7310e6a314c30985a917a60ec439883370e2e1c1c0f68c0b243a235c467889d206a168460d81d717ce4914623873f21c6160e86d83ff28cd0efe20094e7218e1bdc2c183be8c2b1cc45fc461397a61cc42d18bf884f31cc439a8c5283db1cc462641d791aa219c46b885110ea142c340876908561b3c9288e3b250a149429081d70c2a184c13c815d03da1fec2b14c639c76457c3bd4bd38e624cbc62a46ff8e6e1cc4206945d0dfd2f362a68fda978b1da42de951714ef235c90e4a6ba5b2163a1d8c7310e6e0ec461f49e191aa222446b889d0e761c5c38385ed298a1d321d8c73707623012322c59718450ec632288d511122f1439c83b10e6e308c2d185a117e630544c2c7170e0a384a322c6450e6e32acb044645979a2f1439c96090e6e1c5c322898514ee29ac56786b3080227840a24645ac121cdc38b921929360ffc0bc87790c8a431c470922718452f365e6826d17a610246314cab95124a345814c63ac121c5c38383cd07ae1df2618c40329020d6c37f4bd3979a2f1439c83b10e2e1c1c46a88890806515a5e6cbc50e7258241d887370e621c5c3838bb1044e1034a2b86ff118651743d394d325162c0a5e2c3b12422583a5bbd26d27222ddca434a45a93242b48f846ff8e0e536236ed27b0bb640ca362c6dd0ce90ec637f83b10d8a582439b87350e2e1c0c3808c3b11ba2ec452291f10ef22f8433d912b187a099ca088bf30b46308a522c5bf0d661ce43b488d7119e40d486383ff24322c0c89582591146308c245848f148a2f845f992d918792376359825f08020f8c46e95868d8b1b14b074bbd8e0a4162528c049008e074a522c6af0e7616fc28587690cf61824b0593970ef243444dc80470422156c46b88d50562227444895171146219c44485eb0daa1244a818c31282d28ae228854893c3431c92688e08d8b0ec4b0487370e2e1c1461d873b0d5e1e5c35c86c5187a2fcc30491e7182a27842a0854b272d278633d843f272617aa1d8c73716521b1c1d8960e930f1a4487f43b1ac220ec41ff96090e6e100c54489e11766561c1f188cf206a537c4c349e1a1c623843d38985ab0e2ec21d8d6112c121cdc38b8707076226144f08bd3239a0f5c3be88cf206a438c61d49e1ac121cdc4c2898711c21e9cac38ace930f) (ReplayFast.packedGroup 6 0x4fba62ec5830e9d30c6974871497f718d431b8078979f3e0c0c981891dfe4bdc7a84bc795ea028c53a4bc58e0a07925dfcea509b2407a5d9ce6f1e96063477c4b538e5a46da4f0d0fd21e1237e23d84e08ea71b0c11389e124a5149e31085fa8a1f0fa452a450d807e4c1a0f2c04d00a21522050c7f103910276090875311b21f9c0cf809d0142066c46a886711ae21d439186870856318c92892010a4e08e423b81e50a1a143c0b088de96a310ec4b594ab168b36ec271499b932e266c03c4b41816602dc349913c967b135c9754b3780a24f9a59ac6730cc234a258dcc6726552c461f0825b08022b2635986ea94ef1a241f5877a94d30e140d7838894c71254a9144b38de21dea1decd2f077912b625986490959295e2e185c10c7d1bae85586eb0de24b72375d0c70dd642aa52ac67b0ef5278630085fd083a510a4c3c24d04110cce199827107a9261689e80b0904b04c46f3929e8ea71a1c8f9475187da526c193924f118e471a39ac089005d1cc60db808f03751c0604d803f007a0dba36ecc8f22ad185604d95488a3b0904a3143bf8c22181c622422d808e08b204dc09b081e0efa214c6b922090efe3cd809a876344747944279a1de302204dc2790136303a0f6c47d08b503fe349925881370efc07f83b10d02026c13c87170e0207b42148bfd0a3a1eac46c877b251a0f8c5868cdb1775147613c87070b3e5454a5b8c1f177605e40a684052aa215e20f6c279152503fe13c8be901fe0ec428e8e3a81371b7413c8c1f029a1c1404d861501fe09e438b81ed11aa22243a9838f21321cc42068b308e6307b446a814d04f242642028bbb04be03fc0a6909907fe026c1df87050c2a09e438b88890e961bdc0f688cf20c20edc37fc3e3152507b60f683be8dbb0ec439a809b04f203fc46988c30f4e1b7433c935b18ad1b7690e8d1a885309e461642578b2a2ff207fc3b1077e1a043b4860304f216f42148c0f185a487498980ff11ae233c5988c1f21f249b45fe94b71a222f140bc8bbb04ae4352327c48f216d156e7e885cb1f2510a61d8809b0c0e09e462543bf8e6a09e462b43b581de0b34aac40ff84f2026c3b485090e7a153c1d88737066e1c5c90e8f3111ae235443a886710de222483688d328f2056c07f86032b7a156c35b881f0bf61f4421f81370a6d0d9630886a905de43421adc6070f810b0e4bd893f11ba23f213cc3b506b609e416183e315090b0e13c835b07621a0404d82c3076a1c5c3828615029a152421f8365077e2fbc3588c250a861ce4398870722d6481c59283ff0db90efe382814d290e30921dac2c301360d6c1d882790e72487446a8889077e10341da43bf876216f4340809b20f2142c90e88d7119e43e481a9061077e235444487390e2e1c143278985085218549c6874b0c0e2d42327c3b10b7a1a0483c850b243a235c46790f9206a41841df85a3163d10a604d83b1243a2354444886720f21ce438b8705130a1854290874b0856180c30395e516690b0e16182c5085212c62d18bec877f1acc1df442985860c8660882c58b4216945f742c381360d6c83c83b10e2e0b0c36480d1058a4604190854f0b4243f4271843f06ca10a4635840d044e1372214c42b23e247f4911432185860344162918101360d6c1d8907921fa138c028849d09360344364840d09ba083c110822708ba01ac0178147037a42640bc838f23c633745228c64858b0b0c04d835b20f21ce41d882c5018a165c2cd90710dfe3372162c2c301360d6c83c83b1291e0b145ed8a7718310b16a4785a9099e026c1ad827920f21ce41d883370e2e153c2d082c5184e4adc9c642c58ed61ce41628509075a3ca446b88d510ea22444338889085251e49be8c6c858b142479842c381360d6c13c90790e721dac1d883370e2e12c42a785a10a120b0c1628b490d4a4e3496788c311821e9c81a8f29075a431a162c6b311ba097c20082c515a10b0e04d90790a12153c1ad83b10d0209e439c876b0b7a0cdc38b86bb0c2e1acc20090c711ca238c40694e710de222445c848528f20c8427084e7087e02e429b82c30c9b055499e881f2105185e2d08b248963026c1ad827920f20ec42588401164512c62588b4111ba2b02258c64d243a193c35988cf21f24ea40bd8a6886b71cd489285a1183a44941ad85a30e6a2fea1b2c7391b3d0d6e04d814d10a6014421f87050c2a09e41d583b10e6a1c5ca43835b01a2086c82f8013002a06121adc73923163124303938684f31cd41b28c2b06ca12c439a85a30b421d44412861706b609e459b435b8b42168c39a870728fe10241ad8987291e42fc64b498798ba31a487b8c7c8c2f209425883650ea2168c39a8617195a30c459e4617930e41e441284b106ca142c1d887350c2e295c52a821b16a5261e41284b106ca1d442d08735168a30c4676482589620d943a8809b20f216841d887350c0e20945a28a6328fe523c1f68c6916222b24341885f814657a2412c8250762026c3038717271e33a2412c7050c291d4604d90790b42168c28583b10e6a1c5c3828b1b178e2f3ca478bbf0c2e2ecc30385df073222342a5885f2996150230bc7170e0a49b49c886030a960e621b2c09b0e720ec41b286170b46168490e88d511121d445d98ba7130a2eaa3a8c09b0762487434087170c0e1aac87383ff13c1185e5d683658136)) (q (ReplayFast.packedGroup 6 0xea463e817703b24af263ec73914aa2354444874f0e9a152c30185430a8e1c14a3d4c6d817e311462384052202466c122958f07ae0e3c39c8c6b989230ec5b3ca550c224b5c46a489f880a44040b78177013a466c122832d229205341ea89972a6609cc22a4645818a30d222ac22508aa56b227fd39923110b3e3ea813a823b074c21f8546817f101404e832d22fe44048cd8245017e0cb4202809d26420474aa5814d26c61dd48bf812f059e1634ad584ff150e57fc5b144ff859e13fc318c597150913fe1968405029a4d8c04e9321059e0474aa595ab0b1a1dd48bf812f09fe57fc5b044ff8b2e0b3a138c7d7027504768cd832d080a452404e932118fa1cb48268517235243540c18519005e0894110814d26c61dd48bf812f2202091405f8df3059e13fc2c5811d18d6504413886310b462fcc5f58af918da29fa318cc01150a2bfc6368c2284e32d6c5b1859516c104761388c7d080a440419691492336083c122809d26420b3c0a693631be645fc05f8775025e1cb482691a921aa145c0c18519005e088411284ff0f0e05e41eb8c97061a18c45458b05180e2cac08e8b668c631cb4ad58cd50c8a43142f286310c060d8488888bb2312032444f81bb037e1f9c6898597150e482c5b14d13950a482c5b04cd58e7e1a94302867921b6226c45786d719aa34462cb8ced964a0bbc57f4cd5950e2d8c6368b008c8b19146174c97880a0cb48cd9101048a02748bf82cf017e56ea27fc72d23de57c4347869b061a415c6d18c9703464cac038863d205640c47ef8fa7203239d475484d70da609f427f4c97829a4d8c66a856d0a720e84a288c9719bb3e0c2d7902a99ab1d7431e8cad88fa43aa64bc76b2aca2a1c6108b6316022fc45938bdf185e123c8214c7d84e210140a6936307f92b6e7c1902f0b6240aa138c09d065a10148a49101029a15e485a927f04e21c143ac8544948f0ff485a42cfab1a303c8cd84052202091404e832d22fe02fc8a49321059e1cb48d4814d26c61dd4097954b1be65634523868f0f12162ca088c6b15b6310c5b78b0d18db04840f58ed695b72b4c56d8595155d31ae31590c4948f10140a693632b1a0b3caa58775013a4c84196917f025e466c8a4872d209a145c8d490d503061464017822118a20c345868b6f15262cc408ec12102390b3e167958d18ad0b3eac682ce932f4a1c1998228924354b41e748ed805a089422d42718302060c04e919b080a440412283c904e21154ac748cd8cb25092167c405220205349b18b6f181e0b3c3828c6a859f0cb42028c2d0a160b3c392809d264244041c7919b041e45240a691a9209a435428b851902f2060c0178a93044208940908b3118961abc91a922711aa2264433881b0a464a4c2a586f72a1a151a167c3d707ce411c58640bf829a508c2b490590e0a1d749bb907e813b0274a4083d7029a1014196927b0d8e44041c7919b041e31b405f8a33145a28dc39f82cf140a1c8c3be88d711aa227444481d3087e151ca11854b0e9e28c2167c405013a1b1c05f8a37029a01948808a270b3a27bc068932b037502fe636809d119a05e405f89210d8e248c4848a450b46240ca478904817f31b40a68405065a027493d948100ca00ec01f804100d6466c8808245017e0b3c476831507fa026c5238781119a31b40bc8996948f163c882952f266a4622476c09d2902019c8cd8405220209141f68cad075102fe0a68405065a027493d801900d6430c22d8c6d055e00ec020919b0a52291c16c93470b1e406473a902320563aa447680bf1bd5291e63e814d080a0cb404e927b119a01ac88090c1148e068c1b094f0948f31f40a68405065a027493d801900d6430c22d8c6d04da520436388cd007e0104880838f2336083c86081a30a92325c38285e307fa41bc52389b719aa337452f85a313f9337688d89be948f313452d8a5323c6291a63ec14d080a0cb404e927b003201ac861845b18da2334033803b007e010488086bd2182068ca7885490e0a4cd4ae98c7c932f265c4e58a45131d32b604e9481229e31b40a68405065a49ec136806500d6466c8808245192e4cac2b4905923121c14861875d053654e431e4c9780ce00ec01f8c7d0d3e0a9c16681ba98fb163c5e78e7498db23f404e948107de255419684052292466c88082452a960274a4083ef00ce0ea43968c7d18da24aa63ec06700ca005c34a946c98db265c01e803f02423b5c0f589b698d324841f2897491db00ec01f8fa71ab23f7a04ec405002e466c880824504524484466817900ce0cb404e83a9013655f41f78997134e273c4e58a450b46263c9228990813b1014634904707ae552c133814d26c6005c8cd9101048a08a489088cd02f21dd44d3899711fa273c4aa89cb18da1c1404e89b70d3254e204ec8ed006202744c7869f211245ba636c405029a466c880824511064134635c7590a8531a6202814d26c6466c8808c69132e23f4202814d26c62554090892b07ca0cb41fe8c6d2b2931a601e8041132e23f44aa812112560f9449f8065293e005c1228229007e31ac63489c305de3b7476d8ed10f0e07aca2f89b698db10140a6936307fa163c85a86610ce64aa2634c62118d131ae396932b0ad24ec4a114c69a4da559a466c017233610148808245065a053494383d5045219cc0328013037a23340694c658c06) (ReplayFast.packedGroup 6 0x310c6258ae3073e31548ea88c9118621d43d3944b1e52078c1eb837095c72eec66a95db07f2377a37fc6ff007a4c8237fc5cf20ea335433687111bbe1bfc5718dcb07a6315caed8bba95c733542e784a71b56377c336865b15c51bfe66a8ddf0b9e19b432d835d18ae36ac37f8ae39a660aac1408b0c8dff274c33687111b1e0f4c37f8bba957f34ac6e984a91bad182e3058d669197476c8ea45cf9196273c2e78abf0b76198c57192e3264236241fd824728392b8e46587110e0651c45714aed848e08a2571c9cf1196173c55f932107f12afe38885c10e060dac6218ded18ad173e4658c6d0b9e1c0c388836b20ce27745b745cf98da232c66a83d71b520a6462483ed20ce173c5b74aa1a2f635322e7c66b0b82196c2e28d470b9e2bb455f8aa12796131a55fc5c115c61a043928c63157d173e33585c10cb6310c62b86810e4247cc46b88750b9e10942638be918c6303a624c7110b7636a44658c490e020fe26d4cc6d11961c44381947107f92b762dd89878cc6196c37248cb8b76232c64889571c25232e01f85bb0e2217042e388cb0492082418088831b520e12465c7111196078c6cd8cd50b7619b42e085c71c26261c1268add07a617046218c571776512c44388d50dfe3ca2709c6630cb61b82465c36319aa1c442e087031886232c62b4e11a30a31b26f6c66d0cb60a945b78d2d9a5a2c326ecc5c10b8e00fc1249139041136a62e185c7059631b46cd87110b821c0c6488c4725660db408281b314d24692624cd9b0e220c041838299110631241c24d9f94b2181c52f4d2d87ce38421a6c8d51036235c43a87210d020f9c0f58da90ba60d3428f8c0e9a07312c3038c5499ab16ec3018caf8cc6196c36f4c6d8e22170c2e3838705964b8a624c66d0e22196c1538c6d06020c1c1c48c49028e06cc8d24c6d8cda196c1538301060e220a286c24d0a1a120c2664bf98d461a9c6574a459bf637b42548d2c8b77291462885bb073e31b22ddcc5119aa38646288a4517f231b42e08c430cf2170c8eb875b08fa340c0088c5716de2eec1ee876915260fe46ec8dd50b76233c8f94d03939e4c822ddc5c118861ca42e18c4b139e1c3c2dd90592642307c5dd87430a560c643dc4bf996de129c2e08c4317f22c32522c7110b82170c3818d030c723a1c3b08a4509060e246cf8e129e6336b46e0827d1a69384e0a685769b9f36b46e783451acd37ae60f859f17f9367e2e185c50b8218e438187610ad24f24331866b09c2356660f8d2f97fa34a62cf8c2c9a371c3c38887090e0606a40d291aa9a2b17042e18d1380e201bc31e41ed8b8617140f64d0398a21c0c3af8c6c99ab17042e18c430c0a312a664cb3105de2c32661c5931859325e3698dc0990332fc63ecc8b0b3e330a636c5c10b86310c62586052b69312638885c30b8e08a45344c478b82171c1498c41849208225fcc1eb1b592bae3b0848320f92b5e39d871b0c0e47942f64a458b82170c3818639048e1d844cbc4830c7925de4bb892291772bac669489f8ad24a0244cc6610cd21b8227fd5a51151115606f81590326071208ec0c5199102fe87a80bf013a4c848cd8405220209141969149023a089422a91a70752026c8264455813a0cb420291492202466c0a68177113e060c0c08454823b02fc04e9321233610148808245065a45240a687752b1e265c1e48183228604741f783a918b205dc27f817702e64af444c81bb0a8e00b426f82d5210e1e1c9bf95772b56303a44cc07511750476202879b023921f6245848f17ad047644c887d023a0cb4202919b220209144cb81792b1e0f241eb809d26420e3c1078775185a312c62b946b0efa314446790f9181e2914a5b95e317d1193e2df86ad0c9d226605f889918a522ee0bb9188913321f408e919b080a4404122958f07ae02fc6148c0b18aa1df49cc88cf2aa62fe243ec0bf10fa22643918c0a9133314c43ec71d0e32303208ec32d080a466c8808245132e060cac783d7013a0e3c1079149029a311c39f8c4123c622640a6919b041e1014880838f188e310408e946b23c622ec1968245132e060c0bc958f07ae02fc04e91491192230c44e887d03a610fc2a487050a0e469c0ec877d1a063454a4b8ad70d2e320208ec73f11ae235444e88890e9e152c08e4c419176311c8cd840522020914ac783d7017e0274107832d229205346268c531852295446b85a30b2e22745fc8c3503a604742b5843f0ace514403c48bb91761014880919b048a563c196899702f20f2405f809d26421dd46058c531852168c5228bf928222f9a45dcc470e7e0cb4202919b220209144cb81832b1e0f5c04e838f041e45240a691e3117622663a7874d0c06152c107811d11324af42a185470f4e0764382947b0efa310245dcc47065a10148cd9101048a265c0c1958f017e02741079149029a232444e81d31176047421f860302ee15248d382210dce44546249219037631ae07a949e98930ed41f69114988f3124635832d080a466c8808245132e05e4ac783c907ae02fc04e9321071e05343ba8c47184a1ce43be88d5119e222487c874f0b46152c5fa85432822141ca4b8be298d7466c2029101048a563c1eb80bf071e05346368357188e3124622873918fa31aa636cc4518da0cb4202919b220209144cb81832b1e0f5c05f809d071e45240a68c471892))) (q (q (ReplayFast.packedGroup 6 0x294afa44dd8d8e42dc03c84dd1426137485b80790bc228142d08a008f030344364840d2b4d17862f080d1216e01e48ef91ed1372417a2f0c4dd216e01e498584dd216e01e43638a1289bb42dc03c86c723be47b426e85e10f02241448789ff1482165451b490f92ba289c2ce89ee920b0064206814d125a186c2b4890521da0c941d449058c3615a400c840d029a24b42a5803f00821b1c113845b0a92214c28393350bc624144f38a4f1b3e0e663938398920b00fc020814d0032089c22d88530c36103449693350bc600f401d89b9036e16cc48285a313b628a4733890e920b00f401d804113aa241473389f4937302740c2492d870e0e2c389822708b615223c0d0b700f2137404e91df23da03440c2905e8bc3523c26e814d081a42dc03c8019007e01043c086972a7217843838853285243b23c0d1ed23be42dc03c84dd0f02186c2a5814d081a0064363892d0ad2190c989845b0a9242ec389820f217e0e3c4dc89d9149e296c4ff8a5f14b21a9c56b49d98b4627d44fc91e313f926e65148a37145e28b451887270c0a33a2496c09d029a1034496495d8b2e168c4f8492d830a32740db47818c3602740a6840d00321af434887810afe45cc22d85490e2642fc3ad86de8f031e042d995fa8c3705342a191890e2653d226ed0b700f2137430d86c7125a279c2d089da925b42dc03c84dd0c361b1ca47892d12ba28da30dc6c713b2523c4968a1489bb42dc03c84dd0d8e186c4968a37142a25762d289ee925b24b42d0859f13fd24b64ae8a248c37431c20686c701a226e45128a210e4624b498982270c36180c16e89eb143926e686386c713f629844969313280e186c3018a5f1372296a4fdc0d1218e10342d08a330e4624b498982270c36180c16e8a2f13d70ba4ab5492d81a2006401f804108ba43f48bb865f2a721784397864089bb42dc03c801909ba117486886c7216e01e426e90e7125a28544aec5a313d524b636390b700f21374873801908ba01042d2850913f227d42158727125a27ec31e8605201a14b41cc492d8b4a27d421589f900321174020914f125a403c296895d0af627f431f8607202d257601f804120de25740f58f9ea01f10ac020900ea1cf006422e8a25146e167c4ff90d181a2138a26ec40d00321b0c8198227288a137487e50cf8cf6439a863c7332b81430604d83252af942de36389d3215642dc4c985a5134542de028804f009a1524389840d071942ae02895d6a1074fc426a915480b3105402c884b25f2110a409c813039110de23c8436866b060419a9286a0f303749f45075a546026c1af4b7182a62dc2838cca1038919163228ab4a017136426b900aa08f16cc0e84e799ada10943054ddf8076171c2e28dde90431fdc410839280a7014c02a8e790271410e20a84429003200409b4e798fae211c2214e1388ce4432708c46b2219383e0c4915c9bff062496d4ab984a64442551cab1157211045514ddb9b02061c6b04b999b02062c6ed4b9388e613f489d85609027204c17c4b7d818a2df2555c5c317262aac6a58611173137de0818d0e9adb37dc4f986630cd61c3c2e0896b0a8213846ff8e051c1e134c6b64dfd8b8e17140258087005e1c3c38881a70346045a555c5c315562e4a6fdc3b9186937b60a892989893312450d45258a12149264bce19192e38126b7c05f03a135b62968bec9477454c51d47e18fc214b42978d6c8fc337f429a8d6e8e6b013408687348f87135c26c8dfa814b1f0c052417f8fc205fa2a2c70f009a01442a24ddf809649021cac23107290ee62e085c30771374e078907700464d0a419c83320ed372e03992f69a07012c6814db98ac2160c2b147358b8e171401d87349107090c16688829b571fbc4118d7782b635da6d4c2a707e936563888703188e0db46484d8d85320c326c4c29f1b75361e072954105f1352e3038e789a8f1b5c8678a549a671c0c3af876102e22fea696c66b0cb64e9426391df01612bae2e085c30e062bac3af4d03807a171c2e2808f020e00ba66ac17522d9333e3f581c4999333246284c6d98da3632657c173214131b66c385e91b2931266248e1898c71a0439093ff243931266dc85e91bfd2b8e1ac8b90936738646fb85cb1b5916ee0c0818321ad0e8e12985c10b861c0c8eb9163130d0d362dd8caf0b76198c32d86e50b760e8c31a86030b82310c1a68011161a1a144e789d30b8e1c0c77682090cb61e2c1eb8ae316de26cc5fd83a11c212b8e3818711073e2a841b74939926e24e45fd4add89061bfa550c16518d9232e550885f832606246a546ff84a2295a2e7d32b03a2059c0398d8887472b741d18caf0b750e8e2e08c43069a004458686850b86340c38182510c7e01d424183a323ee2fa46168c0f10be2a4a1d1cc39214236f21a6c5c10b86173c1c78c4318ae312c3408721069a0f5c1d18c5511961dea1d1c34d07ae315c2e08c430d02273c4e986ff0b9e33542dd86630cb60e7c1d18bfb16de1b944d9c2e906120c145868b3103d649ac12c9136869b273c62b89d30b82310c37f85cf0b7626cc667839f07462fec5b7834d061234b21a6c5cf13660e7c5b786ff0eb6333c62b85c118860e3c336865b054a2c341a690489367315c2e08c430e421a042e18c4b0b9e0e3c62a89b323a91bfe62b89cf26421bfc2e7838f19aa1c442e085c30e06) (ReplayFast.packedGroup 6 0x19643348da884ff156477e40198062273a00ac2bd281624cc00a868f0bc609fc2528d1d22ca0062252c933057a502c01885e313ce1a0c00a8a3712461294393806700ca180caf48e3b0146225449c886b287a25dc65340198062137403280130032010403580d313fe116c8058e9d09a63a6a2f1c8d10029129600a803111a2284a00ac933057a502c8638031003201a403580151426275c5068ca9242227a4505845b0c7a13bc302889f203a1104500401592660af4a05803109ba01940348015129e279c52d89230bc624dc18782ef0949178e0188015146e0af452c927d12ee262a00ac2bd218e005400c806900d6484431e889f0a36439439687710f2e1e6c33183748997026c3b942bd9266431c26e806700ca00f4034806b057a253447884cb0c86195c4a185872b8a178c4a2893b061e249c09089db1db9195e26e84cb1296251c4a286110cf200f402093752bd210ac0c68eee8997137401888d1129d0af601882bd14be234415e891f007a010450784cb14b225c409085e32bfa27922f1c69d09ba019401d803f00d2161c59a8a4089970af448f8c4d141e01a403590c70c861374032803f00820c3c49a82ef094a27942c38fdd1f9a172c7c744a5807601044ea42bd925a00c44e782bd2b8a1294215898e894b019415e943d09ba01a4468830f00d6431c32184dd00ca004c00b804100d232a406992110452178c7dd8fcf056e3a7a15ed0c709962344215868309ba019401e803b0026005c020806900d6190c65480d3242208a42f18e3b1dde37d47348e9f20263eec446891d1236129415e94088bc718443038a5289971e5c4c786670cb200ec0208587099512363b6865685871a3c35c86e084ff00c44f3842b14250846863803d007e0bbc1088a3912ce07ac7688913140d0846863803d007e0844525897103d63b444fd8a0e8423431c01d80412816084413f81eb12c223dc4ea895a84ff00f401d8969123228244ef8121014638aa108c03d007600fc0208e4f1f163b4413f80a30422246213fc90313ad084621580a31211027627b8f8c806328cc0188211013a09fc4d78597134d09fe86389b71386137403280690626019c01e804100d6502c4cd898f08563bc47e882ef125629644fc8954813b271c39c809d11ca224426e806500d200c41898211218e28cc359803f138626dc33c86110dae0bbc4958a59296a437c4aa897b07ae23a204eca332ae2100404e897a84f7063479a4275912200fc02095390bc619dca2a40318586272c246803100ce00f401d803f00d209d41eb827b04fe43042448e2912aa0ea41a18e5084eb00c486389b70d0a1a3c3b8848d05d228cc12c82770d66137401d8013002e00fc79888fd12aa43041f7827512f610043ca92e11182121483783250cea271c38086b7071e47544df48fda18e26dc5028030891b00c424683d711fa431c8608489121e09dc26e8067007a00fc0348a23136e0ea40f58f8906863b424b6c03d007e0d041a18ed692cb00f401f8f97068e3b92487c48d07ae27f247ec48d07ae0b0c47e90c112e923f6161848d00620cdc634448d858612344e548e986324b7a246c48d0062431c13b84dd007e288c4aa89b703d63e4a246ca3300620964359806700ca01a4035809b0422431c86083ef136e23f44bd84010f2a2014460906f064a529c4e38701131e1ce438d838f23ee1d3c2c1899a80630b0c01889cb0d1e1234516892a891b28cc018848d218225544e383190e724b7c1ed88fc891b00c416189cb09131a3c18fc72d0f1500c616180311395084616189ca80632984495803107e20f5c4bd895514660c6496f8739138d00c649583f112f61a3c8b28a61218e0f5c51986b30802097c018940b15924b8464e92df0632256c245896480631a3c495916514c2431c1eb803b007e010466882a71132180c018952f121d00c651984010d66097c3ca888d002e01a426e8229159200c439f8a2913c638ec505403194661004359825f25c21e5444680312ae24b7c47286f1063222744ad88e912d225b424684890ba217b4108831e99a328cc12f84010ee21a3c8b28011218e0f5c359803b00820a2c48786bb2a5e19d4564848525c1327639f89be9593005c03484dd045228cc564831925be1cfc514868313c52b264ad868312d129861f9892a94b31374032806907e60c4ca5a4a4f807e0104a7f4a4389ba019401d803f00d21a7c1338a4186260a9a519c4dd127d28c6090906c933f10044cf4a2f84ce4352516ccd104ce25ea293c6b70a4d267e12f8ac88dd70f8437542c3925a027426e82c2813b02744cf4a29808217744148a429237246c090896c922704844894903920604844ad4a1d88562872513c14d071525be34087230856532248ec96f02422472512c6a50dad288634795f0943b41248af903c942b4c4c113875b081a0e12502c1eb00ce019401e803f00d201ac4cd88fd02423b5a4fed0c112a927ee090891e93f3048447e44dd80d2019c032806b09b927d602291bc93e309b4113941293df19ec3bf49eb9eaa0d1c7b3498b9316248c01e8015002605ec0c28ebe93b700f401d803f1c6209f476a49d98d3e0a9a4eac42b0146395a4dcce2d1d8e062475d495d82be3b82275c0d109d6504a499d0c7136d24b6033806500d201ac4cd4905864a1c022f0c6810d1224ca052c07d01ae)) (q (ReplayFast.packedGroup 6 0x1a74a1e927d0f1626941eb8037006a1bbc47c834b11e91bbe1eb8033006e1bbc4bf89510ff61cac4c189d50cfa262401f862b05261b9a377c033006a05ec37786f1033d241e4f1872d006600dc01a892f0d3a50f493e878b12be26041eb8319120e280c0bd86ef29f9278e4ca89e5281627044c689a50cfe00cc01b80390eda1fec2459285136a213c426906b10ce50244e7825b13c52796a058033006a12241eb8995131a23ec4d2868b250627540bd89e38e5625e41f7895293bf1a2c94249db86121b9a4ebc693232a270c68e49d5806600e494291f9139d20760e681cf00f11f9601b803918c51f8e019803925090d2e18c850b0e56540c40e834a8de31f9428588672a051bbe37886ef006600d40bd819f1ad61f8a4e7c50b2a05004e0098d328b77004c2dd49cb8026346a1d1c0130745271e0098dfc9387004c5fd49bf80262cda4dbc013186126be00995d8934f004c925499b80264b4a218c0130861264600992e8931f004c99044bf802612fa4c5c013220d0bce00982f292f7004ca07432b80260caa4bbc01322611d5e009875692eb004c94b4971802641724b6c013248d25a600992bc92cf004c8d34965802646a24b0c0132355256e00991a48743004c1d04955802633624a7c0132295229e00988a6929b004c874494b802643824a4c01321ad251e0099084928b004c83f402f802600ba03cc01300f1250e732827d1f3524fe1e283f8893f025c24f421b8026086a49dc5690b6924e60e69182826f055409b48fd8d5223f237bc0490ded00f6239803c84eb057c13a46dd82062dc21b2c71906c908b601b822c8cab16a436e464b8c96195249bc3e32ba1147604d851c86a327cc1a849358e160af2499c04320f1143e392850e92631c7491d492d892a0702495c727194d249e34195e88ff71a0c3fd43498e560d22491c723244d210638d884088cb11948214403880627c2211c5170845247e2c39488923b035cafa4331866254ca1b5c09b06d50dc604d837086db026c1b6491b82de05c43b249198d224e2a489c09b29ed243e04d8b1892131c9c9b349058ede52a2481c09b173523f633f937a91ef1a44ae441458e460512478cde9210d0d2618c83488ca31db432846cf8eda1b3a46dc71b26dd1cde39b94b290af1ce49b848418e725122418c03910811eee0278cea8f572e546b647798026120c128914a8ee741942d78d09038d1c8620d93ca8baf026c2eb4701852a506a37bc0e71c2504060a880fb0a6a1784080403d8b5600f22f1c5e307d60fa457946e1986a031460146d98f4e20ac18c93610c960eda36bc3ef29011afe0b893188d730fec1fe83c706df026c1b7465780264ba4876464986260c54157827725e1178e9558a6c8bc31f1c42380bd001a110a26ec46d0072039c0af87ae89b700cc06b87a486a305c423f857f0aee1d643ad93e506a24cdc28b9432880f1284209843487cf004c3ae918d04a648521d8c38b24be0e1a187c0d10d9210248f042cb81be37fa161c0350066389a15ec17120e90a0e33f825905de0a0a159c0130ad2227c10d814d2aba186a158ceeb03263992140c0270056061213ac1890215084634f8269015a0a9a105c037252100560c48014813b055c09c40699062447c3d588db0b0a19243bf40658d3a0a8c15481db041501060098079226209443af403f8d1a18ac3dd403d82ba14bc6dc803ba28a22a2018c41d279100661c382cb0711005e39191c52751005601980df2345004e00989050062273c00a89c7002e1bdc39d8019137e0ffc8904017871e005400990c107ae271c01d80170e4202745b389c28033004c86083d7057a25ec26e893f04be00ec00b83b1076d005e15e897b0026010400b922d136d005e009803f0082005c99989b6802f24ac00b801320de00ec1f08a330076004c04d89b7138e1a3438c89c30ef61aa4177827511ad005e01d8013007e010433b93330bc100568378013802a272c009898f002e24ac26e893f12aa00643018a4f058646744db4019813a270c519801312aa005435489cb131e1c9433d801712560f9c1778d46802f13740328069013a0c4c00a8a430421004e140899114660b0c01d867d12aa1da4392877909de19f435a848700ca0a0400c801309ba034c4aa801700d2235c467885711221b6436a8603007a136c6a1843f2b421afc15882291d1100f6277867d007a00fc15c82b3056e56846d98de51ab636941bc83451b8d0a061408018858702744e14281813a270c01d939512aa137449f867b07fe49a4203897a84230fe4a5a409d806223444e740678a22161201dc9cb002b005401d90c0802b255401d8067007e01a419b8015042202747cd834507523f9204ec015066e019c034809c8423005419b803b00ce00f40348eeb013b0ea41404015866e0054032803b09121cb43c5869b09ba01a434e830f218e00fc49f89b7138624ac4c781eb05de027200ac0650076122426e80690e5a1e2c34e830f0e8a00544a48a3f042224c2140c96d12c901ae7e38e5d05023e4a01dc2c300760064863806900d641bc4688642858700ec8378019007613741f98a230586178c86389c7127e26dc1df89c312560bbc7f04605a68e162a2f1d12129860de448244a58f121a741fa403b80760af600c84070f36006201dc01909ba019401d803f00d2103c468879d0626) (q (ReplayFast.packedGroup 6 0x3946271849b08b937fe0728dfe91e723cc6ff4e1382b2384a6b5c1532b3a0712479c0e91ad502ee03e810b01761fb417788f29c9f08dc11f8f9093d7013c1218078868727ac1a183451ead39160ad815d1fd538ee07180d71d4921ce01a887292bb293c4ae4e2d82b605640a88f069473012c51c4e299c5240b4235901e9c5311d4233902486d3092412783689c4f3a446f88fd49c43388406f80e71cb1388672080e31ec1387e4a690629beb37d473e80d71c81387670f8e2101c6037470e4e219c8e035c7404e1f81be039c06c8e209c27057c0a98eae9c23012c07580789bff4b2c9628e8c9bfb0924127836e9beb037c06c8e1e9bcb0e24849861d2af1351e33d87191a8d371e32e866f0991257e4af8af69b670bbc5974db182aa3ada6d4c6c32a2133ae0ac8cea812709bc04982e09b4b13bc5f84d9fa4920be26b5c0db1d01356e028847900f1350e0818db09a6713d427c8bde9a3705640e24d0981b6038470e412982b2427c0944cf78d8e034a675c15d02a23c22667c0bd19c2333a674c15302c23aca672c0491c21336658082ef164d1936081864c99a3105c0174ccb8d22444a653c72f20a532862cd859315a532763e885770a5222a2647c47b0a7a05ac2be4c698fa23332631c5a918bb30c470b4271a7d209c2618c7710b192fee32d866b098d119626a8df1269e1192053c0e30f4a1ecc67087bf267213b40534bf597ea2fec11e822f1f612fee5fa8fab04663f025fac231047e08ec7d64b9b9f6608bc7e140bb838a342405d4b9782d626fa5cac23f2a492e060a88ce519992596196896491670adc0cb88b29373063c0c88e26856f39144dc400b856e002a5b8c75f0712344c0ec85e496cf06240c38e34820313640804b378b5e39ba59acd5d230d2ca623384d302012c668158e7509524062588d5cd0f112b2674884d51fa92aa626b84d31d452a960f08966928708dc11d8f9280d701ac729894284f709ec72e44b384a225121dbc3e104b61a2425983b694c315a42dc44ab8cfa224442884ab2b7e1b5252fc09b0b864bfa52dc3f121a51bae12d86ea86a7026c1a948378d122c42222c415106e20f49918444840f076c1034a59820611cc6fb858312f1294e11f803502b648e2527c15d02c2058c7624a4b85160a6c16a4a43897a4bba0eec5d903ba1c8438a429783b2428c02784810bb2424c14b894b22b522f60ba8576909b1da4ac2464b8c0622f2256c42b111a20144268e3b095a192c369946894833d2c2d78f2c947f196c3c44a3ba8a226ba51cc0ef00f11b767678ebf1c6a1b7475b4a378e620612519c5d926e524169d181bd036e03b403c46d1814619fc12d848b29ae05ec257c881110a2144404911f095e529c3688904945b013c1238078945316bc77c48198632142c0bd8d6b1031149628494e50a49288e39390552931284e3c68a0fa22e162a506c5a10b462a92505c4f709da2ab2504cad9153213bc5544a079e6a3d2c3698f52940b03441c149fb87be27ea501c5af0b5a40a2500d55d0eb927fe28590688cab323c32a49fd8f72206232aca3b0caa33da4fdc25b0d1612324fcc09b064e0fbca0148e987b623a24f8d3152126278a4f4c09b073e1d7a4f3c25f08020eea4f2d57b07e9278e192839f06dd14ae39e889b111249842f5852b0e9527560ca8e4c939f1c7462e49c98e36221c44485d10e9a078c1c7836a938b1db4a3949c1891a1beca1d49bd849a094c1b7426ba1fa1034339894d0442504a113c22704d526d65c08b970e56332a4c6c6ab0d4a48f24c4c26528011b760c486dc9307093c12582a2930300cc070910c8a6301142988469237525fe0e48ca1026d25e60ab8563228a027244ac0e327991b661ee86d886770cec592486b834e151a19dc33b164e165c4bc8b30867717244358b1d164257148fb8b150e0a1c1c44a8b310e72168419d8b230b46432458f83ff2392247c876905926fe42fc0e7847f128d22562e4886b163a571458a90d31642299c44a83f1162e194439d921116552256ac683f490d72ca4590861126ea38ec493889510d624ac0c68a6692f316546548b1e92bf2f941778b1c92a71704397871490032204442911f1209003e192836a801708bc00787c501760024005880092a305c49dd426b8d82180422980d1081a0b9c137826b132200bc0a394f4927b09241b5492f8c3a24a6397875e9033218c40c872b02420d2490d85228ba716f41a3833f2922174a48dc4371b4654fc2a04907a24652da47cc1630f6123d6245939b22c1095e12b921104ae16546548bf484af165c12b8c4a91d746c42c547fb8482542212bc7fb0b2e095a3fdc5970b261fea42ac7311321202e82893388c4b087c31289f68ff7307c3f2c6c12a220bca3f1c2ef29091d463b695dc88673ddc0c58ff6869702d405b802324dd0a1e0198037007200d476a8e29097a3b4a100c34b138a26940198037006a23ec3f289b50ea208044c686870fc6215442887e91016235c0cf91f302f205ec4a98979064e526c9438929127a096414342018fca26d43a88201132a1c8c8ff89ce84031cbc4758033006a19ec34489c1125200fc315843304021b9c4ed8295052601e448d8e2c8fc71a1c3f1475191f60fa41f183eb12a625e43a889288de33ea47d085e91f0d1bbe3158972869726f44e489c50e5a502c4f189071252) (ReplayFast.packedGroup 6 0x1340d0810d22d214f41fb930901120e5c0c28f850eaa390a1fbd27901ee01e41fb8ad3022b555458c811487ef555408a84a116321624319935c822b2aa463b40a58ade1d1493c8529014a074498d80d515963c9477f8ea91fbe39d42509042814b49e40dd83c5014a4c240448ff7030a04541cb40a581ee15bc2b69279014a43942648a2d1b4a3d4a052d555014a3e0c560902b1d5239d49de8b19275d02960dd83c511e61d1429484a1098a24743af83f704ee029248ec705206e15221cbc77121ca57c432d9358814b282caaa80a5123a0bc459f8ecf1e1a0e5c4544b3f9ad6391c78b491d9e2a35ac7b240a59416555459f891d1d0a0294726491d838a361c3f5823b19c2397c48e8e92967f555459f43f787ee06ec6f2c40d064a37944f14edd8ee20fc476e42d985b21b2a789c4e3114a3b8e335866309cd3b767d881849cff4c2485f4e438eea390a68dcd1b038a057c7714e43878e16ec38a43978fb2209c1cb8e43207a39fa000c00114993a3e80c8b4d8b2a16746164b3f9cb63c4c7478edd27e245344544b39967e16742cb8b38967f2d342ca8b3ea08740f44544d118d9a33646888cc8a07b1f4c3eb8a350f8e5584177891ca03b2a4c53f859d150d4066ac88bfc80173d9474280db0015403e04d83f89f3f406c7cf8fd09eaf03947ab48f1a9564c9c32e88f09eaf08ec7234e8381b63a0a761cf571d85403674292eb1c9926e64dc8766a0171dc4982808927f60fc40c24f8d9fb23c1e2698fd49a673e3483b4c779e0e3aa2569d1ef08fe1324a9f4ac1958240aa565c3671dfe40ac7f68fdf006a08ec6994ac19dfe3aa48118fdf1e4a036c5944aaf81b20394747488b9116174216bc2d7211d0e0e2068382954f0a7c83d806f041128365578a0d154e16945604aaf95962b4c2cf8aae952b2a5463b4f6fa19243345124f3d8b8a170c33586632c093b9e4c883849d7b061c6c14e6995262a142d08a829c6739a47198ecb03163af2719ce69032a38ca734cee71ede061c79e4ddd9bba062c6c14da59cd23692804c49d013122fe01281df117d31ee7c18e7503123d4263bcc7b18ed38062418e00977f3a7c7b24aa995522efa7fbc3fb07f20a7c1b74fdd81ba2ca27d9c0dd01d23a427ced2ef0369038607080e31fb10ac61588f729ebf3ecc7204b679f3a2d9c7af8ebe894b12941fc492986a6106c4944f879c6e064c75b4df5846e08c47c34929935a3a844944d099a1237d27e9c197032a38d27e7c15902a63ada7e6c15902be3b927decf511dfe063473a4fbb87be0f8c5854fb39cee064c76d49dd93ba29b27aec1931cb9002e7b28e851e1a002c7ae4fb180224c127d6cf7d1f5739bc0c98ef89c633e0c73a902b1c623bfa7d0c41b0a353e7e3699014900f201c77f44c9898a1a6c8f784c9092e10e27c8d43d0b1936ae6d58fa69d571b4c7554f8f830e065479f4f8d8d3e0a4433a4f8b82a2056c78b45e98bd23f827c2c58d1da93d86262933b0d3e3a6c15384971d423b52684c0e51a11201e7c181871ea11b7636e8f61100d3dc60c6818f1cc93d9e34f82a89ec31b740c38f5f832638fa7abc15302be3c5a793cf271e2a1b4c79045e99f5e17a47ea4f558da640226ffc69f04ca0a9a479cdff11e53d4e7ec8fbd1fd23c8472a8ea49e930d145c04e5581b639526d2cda517bd16262c48ed49e130dd43af4f07a5d639d2780c0f321723bde03080409ddf1cb43c64ee99f0640040c58f509dc303cc0204e779cba39dc3698e6e8afb018c02f857c9db73b7c78086d31df13b5e04d83590ebd3b568158ed39fbe1b4c8184ed19c2a0af2766c29929193b1e2ad8fe09d8b1b342e185c1132e325a761ce6f01763a92667c07d199d3b0607780409d770e844c8875f145a0e2275ccf491dee061c7bd4eb39efa3be40c38f4a9a6734cc85448b391663e0a757c62900f13a8e1e883fa9d3f3b7c0c38f349c833e147b24e2b859a0e2a4f9ce4113e638ac0cb8eda9c833d7c72081991d8523c6262933b092a11fc478841709c139560aa800a93e7064c0ca8e54897727cc25d4e4b93e6392a731c4c5004e12649144ae9864e579a465c8cb15d109ce13980d29c97196c33584c289e72a1c2798a7e9c7b29941778a669c730c941b64e33831e3caa718c19314113486038806d0af5347e23f841b286526e623384751fa522ce71e8ebd031238c215bc8b3056e26e471c8eb8919738cc73181931dd1217e4658d2310be347c0c38d209c93094451c4ca587b60fa45dc4c71815a02bc9fb429d84924bf41b9838483fb4c141e281fc851b0a3414e867498b7316c6528c5b09de31c2709d3f70165342e32c959a98e7342c6398eca9a17528c0cb81951c6131cea4e8e4895d33dc476681991c952a56308860918e5240636689009417384c6854a098d9a282450584f3152924064808ae89d3b11ec22f422d868a08b274dc69f09913a36192836e9d1331a43e54e818cf21c6c9b4938c9b6736cc5844bf98d4a2fe273ec65f2a1d0d0e1a18ec11d8a0d047634e4782be442a717c293061938b601a8039006638ba710ce211c8d342e7168ead02aa3b125bdcd0b16f630fa710c0e51c41391e71080e901c2391a734c4f309ee2f5a685c6111a15399e6548cf69cb3039c022815327d24f8a67bc0eb010e33da029c5350206014a72bc6410c720934a9d4e5389ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdde2c58014841705341054255831a281a105cf2706ee0954105931b1c81082e8e88015008a14a40a9845511e23b6c01a88a90fae1f443f5820b01ca339481685af039111562c6801486ef095425091d1230e39dc79385291c823884718815324f23b6c7af8e4b08a9095600a858b04aa4c6c378853d04aa2c5455484a11c8e3b6c73b86131fc23a4429e8fd51b86038455493390f8a294c1bb8fc28c27184c975818d0342281a378c6f104a9216e45485e10fad1bc67938015162a391c76d856f0ada14a4378805d230d1bc60a88045006a1bc47ec8fe11d22135c7d9847511521f5c3e3910d267208ac6db8e768de3054402284a1006a184c06d9043115239dc3eb8ce5194e40b2309ceab1d49095612a8e40847308e411f8bf506e63e22223ce6b03263bc2222cef5032639b212ace4f0a7a0054723856f0ada14a42c58e291db6056401a84a110b612f425c8f9f04aa3f647c68fe11faa039c2d7844529a9095625080e504aa40b481285af09a6184a12ac4a11c5208f43698e07203e012402c84150f4a1ebc2678aa9108620ec12a8e11088e549c12582450de1216e7148edb02b200d473b8e211ebe216c75e8fd91f1a16bc4dc485ba05a40942d7885a9d7b08f4369901f0092443a727ce411c8e3b6c01a8f2702a6011429488a90fae1f447278ebd04173f647f080e708ea1e941058233047e3e4c7d78fc306ae0a7c6f94ebd9c9e3c9c2948e471db622a43e887eb02a638847af8e93838e39fe2d78fd89c9f3c9c29480151c8e3b6c45487d10fd61f5c01a815301ca393c793804519ca40b42c58ca7897a1304653901b27d208ec11a8fef1f520d5c14f939e99cb08f43698ce5221a407c2388f9f097a4ef2727c1531cee3d7c0854e4b8fd61fb43e88a35212e04e2723ced7254538c67208529140e062479387bd82a6040c838813889ef33a445484f70f79383e454914d279936ae0818a4c9b0f459c2714d6b8bfe1b2a6b1cad3098934ce98087cb0fa222a24c8c991070d346e06c81c68ee7039c3b94aa588ce2a924e5c1ab139533de12190dc92bb05644ae4c318b6630c2674c0df1c1d025e04b818483831aec0e047e38d1e459226dc67f0fc50b5e02184da8123024416b4ccf82a24d2263bc23b1c9d2b563ad93ce959b05646744ab58d7646d2211c49b0845244e2068912931710344c54aa581c6420a327c76d0c9d09f671f827d1e5d28fe6b18ebd1b2523ce7aa900486ef0ddcaf748b384320e221fbd13d1a65050e0dc837b0369005600a817707ee00543ad8ed4822b06ec859810d005d02960a68f24802b22cc0a18015022a00540528529100e3e0c77f8f511daa28fc7e680fd287207140b587eb297a3c9200ac015263600540528aa5195233dc4798807156a3e0a552c015014a2a942b6856f1c22201c7c18ed51dfe3fb451f8fcd049a36ac0e24acb98722fc42d18c20956b346c3f58ce106ce40ac77f8fed1fbe3f3455a8035047613c48874ab59ea24b1c75441438ee2191415e91ef0d9a2ad43cb86592be2050a55ad1ef1596005498d801516a64c5c552c0a504ea201c80e4a3f81ca039c7eb4a0987e636ea12ac08701d6384408f8dbb20f64d0412a48f182e24a8c1f98832802b0054459ce171da119163818a3e8c671dc415e45898efe1c8cacb427589c614f40da4015814a005413a817507ef50e476a4275916633743224015802a09d4064804b11e202942b6856f00f218cc0e8854b11663b543018cdd156a2b3454c8ad50a160e6213ac015099e14a4271853d072d00560528aa504ea00542c4943902ea38c200ac4c508fe15fc0ba816b116619147c1902b1fda3f7c73a8f511e4a13e411d801484eb0294504856d1cc6371c725933b098a2a9413a80a51ec2012c75183fd03660fda13ac0a518ee282425084c504ea11fc9f04c77814a282455280a5094209d42b68e631b8e392c99d84c51ec215bc0e88ea307fa01740d483f68c671cbc319875e954b029456984c5141340ac7de8a08923b165c54947bda29a0b2a390c91d0ebe18cc3908aa484eb34247a88f831dfe3fb473a93cd0f7a09d259fc2a71cfa19a42734b1581da461a4d6c9ad12d6145c2a449e5a4264ef42a4441988fe10621e0c3c113c9029605281ad162a49e46dd829f1dfe3fb47ef8f251f4e08ec7a44b15a4f202940d181ad0a5255547c18fdf1e4a03946b54acb8d9a050a560d4ef125328b416f45c9aaaa40721fbc92906de1c4c972832a814b49e4052879b0f2e0f1432c866707ee4c2404482811fee47bcaf889ad23a2384a1fbc0a50f3606bc93c852901770e5c75484d72055029693c86cd014a474405d808920f60fdc8e893fb04ee3bfc7f68fdf1f4e08ec1a291871dfe1b342948f831f0a50e4a67816b0b923c940f980fb25ce2932552c96b0a9102ee36680a501760fde8f78143a99e3b5205dc0a5017604560ba94391f0902ee05292790176050c29e857f08fe045205dd2792aaa34245058f831cea3aa405d8fde814b0fdc0d28e7f014a0fdc0d084cf24f214a41cb45bb8eea060c1e483c70b762a949ac43979cea3bfc75483971e490fde052880b24f20fdc9848ff71dfe3aa47f68fdf078a430c6889007053e0fb415c8fa7068a2c521fbc0a524f20fda405c8cd2be10fde68484cf2aaa3e0c7548e751f9a333a1cbc80b115102962b7856d014a) (ReplayFast.packedGroup 6 0x54fc6d290151efa3be47f48fa3205a172c7d5834514e50b462419439286a05ac4f285e4859b1b3400a80bb0f0e0a2c16393a10ee20b448599537059a0b24065836085a302ec3c280150f0e4e843b882d105a607f4a7542c7a51250bc2bf428b81761e143b880150d9a0a2c872888f058e1b1c3cb879b1c5e3c2468f8604858f02ec3c286cd002a4e842b7856d05fe0a2c3c290e50f0e1dc4a9b837b1e120de420681b50a7235ac0fe428b8b1602ec00a86cd051650f4186856f0ada1e143ad82ff0ee21e1c9d0953705a60b1c1cb81fd096a41f40da85e50a760d4a145d32f051602ec00a93a10f0a15bc2b682ff2a6d0a2e05d87850eb600542b7856d05fe1e1c9d087710d9a0e5c83e828b08120b1c1fa84b5052648aa145ce2f061a1b2c2f2828b2a990e5e0a684f103690d8624b865685ff012c76042fd96323374aaa8a9885c3114401740bb85c2005436693a10176361c85980ef01a20c4c944942f061a093c128857f051603bc17e83970ebe06b438383d48177005436680bb0b9a094412782e101a20c34a179289036615fc17ec0ef00960e5c3af87751496214a05dc6cd002a0bf417084e30a7a00549d082750a52163493c80ba85fb0a646c6840907f50b9e31d91d1223215fa170c01505c23b342c893a105f90b8600a86cd05c203bc8c382e7019602c42c682fda05639d41e184f285cf03bca17811f01a6163473142e1802a1b342c682fd05c20bfc3cd82e685ff57cc98d81b885cf4c9c262933b0f760b9c23f8243129e0d840dd42fd802a163425086cd05c210241fd829905fa0bfc8c38e751d52387432442e1802a1634366931d1b1a4c9c6e38797057a0b821e4c67b133d0f1e2d78b3725d63a921e1d55502e22f3a1cbc56d0ade403c02043779d52408c81584d5072d0d860b282e18b1a1722163c2c705a619d200dc7710ade1cb4982804100360612161c67b281a27ba00ac015192e005438885c30d9a3a1c5c58d1509060d8403c8a2d08aa00441619279137a0fd41e283848587005436684831a2a3a1c2e18361145a4b8c00a84550022120c3668e871a2a28b42e086630a1a19b40b2879703a20b0c6dd82e11a223702161c85f1e622992105cb39167507ee74c82b505723a2a00ac0150b1607ec10582c302ea50e43aa801503a230c498281a50c661d6c22a8787217e0f1c0c28281012e48bc1bb8ea113710f06233885a86ef1a7c1088ea1245d07ee00a858b0586082c0ba81d103f601bc241814d120907ee00a82c30b1a082c0ba943906ee1b340e88d1301da017498d932f0f0e1dc431981a90782152428c81fb02ea0744241806f14761c4c0d486cd00ba50e43aa875b078612d45b8894a878303b43b884830a724d641e083c9245e12548d043c9a14a176459f41fba7f2259c0fd8dfe87871c4c91794fb06de0fd420483c30d9612ea1bbc0150b16053422a820b058605d4a1c801503a2017498d932f0ee218a43ad892f0c66120c366924511e2199c24b849906ee14e44b384cd203a0764111827b1cfa34421bbc755136d09ee13d8ede858700542c582c30d9a082c241943900e619040b5817700be533c8e8801506ee1a5c2c687710f0a4c1427886970e6206144cd83c921124d34ab344f183fa17cc2fa84f089ef197433784c6898330d40628c6086ef082c00a82c30d9a0ddc24191d12872162c039816b098212e4320858d0ee20fdc36186c12ab50dde0a6820b09060b0c5cf943906ee05dc0a785291e5a3d947678f6d1c9a3c348ba88a90476011437887d7130213d43de437786ee13dc07282c30416120ca1c814d02ee2e7c25086dd0de113de161820b090605345cf85291e2a3cd472e8edf09ee3f62161c14d0585184e5d78c211032300a27cc0850ee50b6e11d8b9a8587005416182db04161d5427c81bb078a02242c6877129a108b675b8f171e3a3c3c788846d045913e600a82c305b6082c3aa80eb20161632278c5490e2629a2161c0150586162a16cc1931cbd0b0e00a820b090615bc3ad82db24f2184c7108a0b0a520b641618f7d1eca3b3c7b68f0d115208ec02287d7221a13e42788bf085b3005410584830ade1d6c16d875505b206ec07b83c508aa1dc43c393052a8a06149a3872123bd0b66105801505b649e435c85bb090615bc3ad86130eaa1b340d8808f0f3611543b893051dba06141e482d9268e2b0468845bb9eba3b7a16cc7550096390c1e481b10f3612d44d694fb0976187416c85ba8d73005416d820b0b1612843ad801524f215bc24186130a5226bc7b28ecf1c9a3c3435c904303623a124d7ce21141614a45fa8f151fb2397472589ae97eb388450585290d7206c444a8ec3135f16bc0e346b98f364072309c4952b1226bc1268721098e1e1c34f86b885b7184c16d8b15a62e06d216dc20b0906005430987550ade12f426084b905b61632309c0150c66184c00a858b002a082c3aa86330eb615bc241858d0f0e2c5425e84b905b71dc40db81b5009603ac04383f705b6047c2118eba962b1284378ca0b0a521bc244ac7eb0fda1f4451a889527e2392c73d48959c6a22a471b46f19c421ef437881c50fd61fb43e88a35112a3adc7258e34912b22a478288951c6d1ef67108f211efa1ef47a549b993c60fd2319c6330b1923c62c689ad0f0e131a378cecf1c9a3cb47078f0c8c27388436e420b8416)) (q (ReplayFast.packedGroup 6 0x54bc4f68ab4966f05e449049838802260a593c0dd20724b1a585d47507192b1e7ff852f1e35194e3b7865287e71444a5f40c7881a0c0406383f294e71294777435b8e823ca446b88d5113a22243038a7306b52b060628cc695331c6452a88d711aa227444487c093cf1004adb89e68f8318243e08a738a5a1d2a426c725109929a63b487230a1248ccac34a4b889a54a225bc0b720ee4d1425b8691011a130a51cc26d243d115e22b86e494071034acf49d5833227524e6cddb1b2126ee4858d8a93731af41809458936f3bac7b981871e7d26be8c98f64935b3364619499b9b4a30ca194c3f907f60ca40fc836e930755c482289e6930310340dc497d8b763d92309c613200125be4968078928306ec04780ef035a38ac06943c7a1660f1a497ce5121f924a610f93028ccf197c33386de8cdf19bc2734919847e2e0211ccc7704723e5411a8fc091e723cc7e442559db6095473b464d9e4a3fb47ef864d1ea1243e5668ceb1d91241e118823b1f5d13b66d28bf709da2f9211cc23d047123c66b6842517f522ce7b58ecb068a3d62451cb7b187a0efc626489593060a8c42dc35d07511b7642d8a030db9216e5018f8090ab1c0c3b147bd8c5e18b403c472183b63102378c8a106e51a064a393f28c8f191c34094268c8f1aec27394270c4239422ebc62115d903fe68582a301fe1a4ca0e85d706e6076432388a08ddf1c4c45946dd8b563df235cc15d02451a5e84690908d0311f427146498a5a11a42b1463d8c22243a319c627089a481230ec43d087601dc6ce43bd8e4a0c641de454d8a9a2b1a2a9cabd0aa62ac2146c28d1b75081e6f982072825184e7c181951dfd020e03895d48103020c04088a28c0b026c97f45f585ca1faa2f2cc690fd5173638d874c8b93166c6614595960610ac57b43a7a55e4ac457942d1874e0b422b7c5e315222c2c1f28b6c87c30f847dd8af507d62ee21f0ca7514ca0f84548456d93861d7229dc265005d143611e910c89ef07e430a44f3a35a28ea278c65f0cce1b92266cdfb2b6912ee6dd80b5011a139a25ac4f7268e551224ecbb502f6309a24bcb2716c630e49b28bae88af1adc1638caa88ab0534206838a886b05dc88a43f384c63a9c35e892886c3120c37142c789061b9a00dc01b0e1e07941634353981230f42158be4858f0b1c00d8645058e15b400d8de90cc619ac32d87030ade162c1f9835306c10fce00d898f00360b1c00883f513d21c442e085c30ada1d6c31e824722a10d4e9d28040860f0bfc37242c78036163470a401b817e006c163856f0ada4e84183835307f50c1e1838309083228e48f691df009a06140da4397844a00ba00dc3f3017e006a145c17b120d006e997856d0ade0b1c1458435083201341cb8a210e5a0c2466a82ff003606d221ac39706a71dc415e8352872f0a2c163856f0ada0f5c1cb83fb060210d2181c303060a01e221ac293083200fc4e6897d128245e44dd4397872e0a2a20cc307061201e2145c015184e165c14543c790aa0e1a163c2c711a20f1c1f9c01518650f1e163801511a2309c2ca83c399522fda1cbc54b072d0b1e05f82c6874b06ec1e281b4818f1af4063925686c31a3c37242d1874a01e2163c3c72b560b443b882bd058e2a1c39683d707860d82163c2c705a228843b882bd0e5a0f5c2c591b1169a2fbc53f8ba710320f0c5ad435384ea0fd2168c3c7058e0f5c1fc83fb0dde0d4c6068ba9180a1a044cf8b21081a0b421a9c2c707f20fec37783d70b1a0d4c61b8a8718422ebc617872302f61a04794896f1596005c46b8bdf0d76121443a891886a70b1c1a983c7858e152c5dd83970ee20af43968c0f15260f5c616881916de0f0e1f98274872f0f5c1fc83fb18ae1bbc6218f2911aa219c6078c570e4630e4549858d185a142c4b785950a422fa45fe842519950d4e1eb859718562eb44d5835317ba1a1c2ce899f17de086c5924353a3622d345f742d1829a4d8a166d5bb18a10b26a1e8275829a09d2163c0152b760a2e00a8c5084eb0e7c4f48de526c502ee2ca8cb0802b1b3400a80bb0b86311c13a8e011ada109436695b5136631fa13ac015017615b42b7828b188e09d2145cd6d084a19ac32d8703274a3bdc69642759c0a35b421285c10b861c0c366856d0ade0bfc83e8ee31366316a05dc28b01761dc400a86cd274209d416482e7058e0a641f9935125460b42164c2c901761cb42b7856d05161dc400a82cd0d92106421182ff0d923c4c27184e70e26014424e89b6859b005405d872d04ea1b34186829b0f110b261668275851602ec3b880150d9a09d417382c726a2162a13ac0150ade15b405d878505fe1dc43c393a105161b341648f1309c638bc389845708a209d421a85e520fa3c248b34275802a4e8405d87710ade0af42b6878505fe0a2c271853d0d9a1e1c1648e2f08a23c0424a84c728661d6c50584a1061a09dc70e84cf0a5209d476e807b06a60e5c09d8f871e190e5e3e987d7146a1f1c05480bd1c450d863098b6286a738748068895078e071a164c58b092a0b2453142fd84be123216cc2d91dc90b4e33c9382851702ec00a86cd27420a2c16982e705320fcc9518d6305a10b4e05d8771057a0a2c00a93a1059a3b34168cad305f90b365a980ba85170a2c05d86cd002a0b9c1f9953525460a4c14c87870f0a4e8416682d1218a) (ReplayFast.packedGroup 6 0x2c4a291cca31916317c3688b0e8693184474042c593821d4c29282c5257e2c7c64c8cbf19e6338c5c495c30ca25454090887f10ce206c291874706910b164e087530a4a0b145dc8b7487b70f6c18c872b0ca5192e2a791411abe4a8c70445258e5a502c4988525197e338c52a8b888a4b24c42928b8317422de45c784890fc654541fa8b9d1102192c7534525926224dc396876f06323204090872b1032341463786bd09121f8c1fa8d01060216fc3a1932919fa1492498c93113fa2d7c3968af293fb1694534493197fe16945f54753938224c44fe8b1f193232fc6798ce317121a9c328817b2a2a123c39d880119de1d4c5894b1f98fa34a45a649fd8e5a24dc4fe8cbf19c620645c449fd926e1cb463e89fd163e167c5c74b1f8e5a24dc40c8c2c93fb328c40c8b7892632c7c4e089fd12622dd66428b75192a2d246464b4387be1b424fed40b0e5a27f45ff8b5f15e7304452ac3db103127f6396877114aa0fd41d3831f0cb653e44fe8b5d15e62d843688b5893fb2d0c0908d5313f929565348a550b3e2d8252ac72d168627f42df85a114a927f6395850906321d043b789fc94e71cb45394b53a066511420f8a5e94ab1d4c61249c194aa0c8460789c10b0e502cae38a4b169b32645a68ca29383303c12f8bfd0d6a24dc5f48c2d02f650ec4e083190d16573c5b74b4d99662de439e865096931ce43284b438b4230024e0cc2d181e05ec4e04b4195fe2cae2d08afc963f16945dc4a6992622fb252acb25163e167c5914a4b9a52307a502c6ed17e92756271847d0ccd005e5c58ca9002d24a67b98e6503123cfa10ec6c92a220872319d48313aa0ac2168c09b05a108763648633043a207248cce752002066477f4017802e14da456cfff1fe23ff42398fb9034a3a5c5938f3e8cdf1aec5a093170cdd21b636095110c522074351c44d0c4e54a2314c6291251043620680d1216606e408681ba843b087431485fc8a6f315c1ddcc1d0b4230aa00bcb8b1952005a113c03122ed010638c8c19182e1a8c52a4017844e2eec5c58017044e307c59f80410776315455a843f258230b4607854f168605ec39e83e3251e248c46a886d1186219c29b947911a6246483643bb87c6315438c8be90d0e1dec46790f907e630b2113c22717f5010602d8040844f005c1f18b8b21561aec36684cf07760344ab9840d044e43f4893858f1ca20fec25d8e9508c639847fd933901ba4f52020c58f0b6e07340e785b52156270c2b88d1d0dce0e8402088cd0e0e069c0d5838687770eec59188dd17fd0eee30b825f080223741dd8c0080b71aec4968691215624e402d95e490df188c52547b18e321d2a168c2d10ec11c8e1748a04802f005c3d844a393de235c44e88cf0d4a19ec39190cf0a121da409092010b1214b40e982b505760b0c25194088f632fec5dd40698b422eb200bc7691716005c03488ad0f6234646788cd3189a16fc3a19587169a29a446a8ba1062e219c444906d28f2234c08c838f1a960dbc71c95131a2d1ec662a87b111aa2224433886f183d22b6456899f98623062456c3e30cf6267c5a487190e722954ab688d707fe227459585eb115a305a595c73916462a645954b49915a306a351c8d7113a17ae35186092a0e17ac107843f09d522b61f187410b4230a454c8c2480d32e2c00b8069183e31443d88c5511aa219c444886f981e234ca3c906d0c0656f41c7811902422dec5b74069909a1b044378b4900d121be1f1867b133e2c8c1f1867b133e22b446a888910de219c3a08b21165e14242a788d328f241b43018619024217ec5c09274821b04341354b438e321cf418c8b532469005e5c58017167d274e3609511013627a492e91f50c5215cc03c881d125a12fe2c785b680d331045a1401780d20f8c00b84bf291e2fa493b88cf181e30b487c94d6897f01a400b8c1f189616fc6288b310d52097c33d83e3181a30b428884bf0775005e1f189d3185e523c5ed8c110d0e122c0bd801717fd30be6178c189883237465d4c2f87c631024e9c9d30d4a49c24e9cc2f081a523c3a083e30b4230945ee927711ae22742c7900113a60fea034c3e3109a01a460f8c1918830f245914069909a1b041f18c2f18a22cc4616825f0a2205ec1dd89ef00d20ffc467958b21f20c5c18c94bf22fe2dbc5f4809b13d24c5449691f5145930be6178c318b42309a617c3e30cf6267c30b49d381a2098ca0984e3041e5432426cda9044d12fe3bf884d091a235c5b78be9113a0ffc4e99363262a051c10785f10bda436c21f86031886138c06684be981b1d043a18c4a87770f8c288817b00d20eea5c5cb8b11a212c25fdcbad0b422eaa258c4b1064237aa258cc2d06430c842d084b0818f0c94206936313d245fc0b2862b0c6a031c4f84bc18b422f025fac6f90de61bec3298584926316845f747998ede0c6439592d08d5b21d462a8bfd189624c483685bf0d5a177c21281210f32310c5b7922d16192f7e85e928e97a31ce4ab84b4d86322d325c5d32f17151ec61f1958714aa1c6466b45578aae1ec25e7d25d057a46fa5a4c5a1198223745a44b8b97162f3c5e88ce302f632642478cf507c633c433d8017197d2f062d18bc0979f2fb45dcc5a318212e2e1628d2e96f7546471c4b718e461c945ae4b53919e43e446a87690a2252825a6c12122812cfe997909c9677))) (q (q (ReplayFast.packedGroup 6 0x24846088b61184e062428788d511121d043928181080a43d461489ab153230941cb86030e961d342a5838f0b7206849d64067858a019c35d806900b630b41a681fd1a3a45c41288081092a114a040c4e721162782033cb6f00b60b0c46a886718aa307c5188c0e80b72cfc162806700b642ac49c89d70bc5019e0338081133e16840348405065a24840bc809e821b1b04a8881148103019c097899f058a01a4086821d01022e12086cc110e4a1a9433d806903120b1408683ff010209b419a90c30d921eec19691cd21fa0ff4149944f129904be59f82c504c201a2033cb3f089a0b14034805b043a2cfc03482c50576113402d8c2d0e8a08041a68769099e1dd412e826704462e846788a5d1a321c9491a85110b7e1d0c46a88cf117243e418b831d063610148bf90d5025e05e403388f5092612443d1885d117613ec77c422380d2099c59f90d502f2088a02dc05b215624e44eb83fd0b1e400215dcb3f058a01a43609511022a0b141da82ba84c31b04a8886a3080a0cb48bf862912de09821dad1651052188434988cd076a1b9a15dc2c50d8211341a68069167e0974865826190da12fa12ec3fd061a33247e341d389461c9491a85a111ae233c4ce8c1b1646305c4d08bdb113a40d43578bd10b7e1a1c47a87510a261454130825d05761e842f681d3108a183c22144a38b422d7a19ec189091e42ac35d876916e230443a084a3080a263c19681fd12422d845928c2518522f7494781810d5e235c46a835b113a308c19e83fd09762bfc051858f1cc10cf62df877504ce269c4c4820f0be214cc296833d1801128e1f48c25185217041ad8c22891f102499f903e88a7315460f8be90e321444202832d166e23d21f4c6bb23022cec8658dba843b09b419a8409033f430c36487bb04d5066e2d08c18813f19ec3a28b5f0a1e23643f38bff07d2142c09092010b12066c0cf816108de037c65a4081967e01a416285a103121014196892116c22c9461289a902f21d1410084cf1802143c46c87e711ae16fc352867b0ed2142409084a3240208742c4819b033e11bc3f685510102037c51a809f0151088e60f844d13de23643f388cf21f2235433d85110b0a124c248844d0e8a08043b48c4b16de274439294c7063a0c6c3cf87eb181e087609085890336067c2a8920883731c643928b86822b0cd420480d1061e08741118115037111361f48b6e822b060c08a84531c3d0f6e87a952926060e5c226821f0302051c4824397aa524c0c2298396858b4cbc25842c3a46a2e845d187191e8107f63308693148d079e1f48b5e83834a9c57f418987d22d82086c741240d027e4f788d710120bbc16282830586027c0f3947c80d3031c6548017802e2eec00b8bab002e01a2018c10d2981005e0638ca9018e005c59f818903fa307c34794c1021a194c68e8251038224dc018943d07b6303a0fec18903fa307a1f9c25b294e201487c9061118907f60c48b3f002e031c018893707e6123c29281fc891f24dc018943d07b71dbc5b7831902420f6c5f485872816192c62a43db863214440bd94d728760f6c12f8c0d109a2cc20fecc51161a07f45f443f38312303a0fec67f04b605ec1f9848b014612ba0c4cb3f002e031c01881fd03121a3ca608d1d021a094432985a1038250f42cf8c1a831307f459f8017018e00c42a781890a4a123a2a7c031031250f42a7859f8e7219445af454f98362d7c3968a548a4b57141fa90d2891f05ec60c8bdb15fa1a94210c48b13f60f7c50241fd967e005c0638bff03131684018410d9a3a09448558188806330b43b8810d0d1e1aeca608d1d2156094421081890ca60c2c068948f21fa45dc77184bb0ce600c422685f7103a504c2db85b9057a18cc5b3878503f91086a60943d0602193c608410d821a309a0e0c30b01a2213411390fc8313347447391651272270c51d8031038104362478189021a30b20c4c09b0d3612542c3891f29561e44504869709c504360868c01091e026c3668c291822153c2848bdd232e308c34a818901a22134210418998021a9c0868c291822153c39e86cd19da0c340c48ced18522f742928b250cfa18242cf41898ca63f6c05b85b31cba3d944be81890e5749e479a46d187be2bfa353d43d091d0436a05848f287a1dc435380d11016502c247943d0ee21a9c92e85b302191ab614093808d4f1b34676830d1fbe370492e86050b6624d45df905712f9148e1778b22891f304460086a7185a14246148523091d1a9e61686a707ea193c18f80d111991a9e3a08a730e5a1dc4008869d24e60f5c353864f116e518406885b3043a39448f584e28c9f1d0432746a782f2260c59286c92a89194e69093768c9f2d844748b248b3f10047b745258d9a2f746128aff109a1b04051830d19da12ec72d452396c21d0c2df876f06321c7c40b87b9113a23043e0448f891e1cf46168b6111d230944268b24891f341c5c68cff0e8223a44268b4a818f4cbc0638bbb018e2f040638bc30b4616945e542c58cfe0bbc12c8284818f4cbc00b8771167e27041628321018e57145fe8c81185a5454440887f10ce307c5f48b530d59031e19082c51382502ca1e848f0a461494063817b18a22c345f487e304b61a2c3278c4a818f031c6824525818e334a291c0c71961123e49b943d0a461a9c6408c2d02f6545424788010b3e) (ReplayFast.packedGroup 6 0x7ec7e48faf057e3a42005c01b231d00265058d09001625f47c382db05f6204440787d5146a29344548009015238d2232cfd51d223f442328f348a6f198489945338d7623343724525834a0c7228ac2b5003d144e0a6831b036a5044064866e892f17dc5764493892e30d2098c133026201b49eb420b84162ce45a385a3169d07de05681f7092514462a184af0e2625b2287c5c30d6e13ca284c265097513b6862843882b7056c27644fb88ee11bc7f944f3817e55121edcacd07b513b60aa8eb089b70a441508674897f36cc62644bb805e259c51542e1a1560b8427144b58a8e01444b444b1819a0b541328970895f1c142a144a3817e07d224dc4d7258d124e262894b18e112464c690e30e7e4362218c051089e087c40e41f780a24ef423c84171ab6429421c84310c3e07da247d4eb003d121619e801e88a7114c5578e8283ef07dc9f742c58e2614641624453902622cc6cf4001808a1fac3f787d100021eca226cef3030e3d1a1c2d0b3029a0e121edcceb121e055c75643bb87b60eec81384712021100e28f856087b711cc1ed43e592ba293c1f243eb9cfa1a7c1088dff19a2131a1c2c73107090fa60a6801e87cb3da40ad815f1d910f6e2368475202d0eee237847720250ed623984fd22760a120f0d43719ee07821d3c089030a00741c2d5f712d205240c2436596b62dbc2d18b6086b73a3c565433d817e0fe2196c6271d5d0c6e0a6831b036d0c760a692bb217d0c6e0a6840d2ab50c5e6738d8a861f076445f42fda14a23c425a42ed84ca259a175cb7d18690b1604483cd03090b0e276899a857711cc3da42b5826604c4951813e850b11cc2b142839d12333a136cee51e72063472f42619e7e3dc4775425d80ba35ba12cc18d1df5089ea5290a0844b06347a7401f803e0b120f3d39900d1007e654801e8383079c60f401f803e07040f3801f0b360702111d2af074e2d5a10ecced184d080635482fc83fb1a3489441f5994a2d5c1f18b6c83cf165c60841e38cf2222a0e9c4830aed07066618c1e833f007c258411585de2c82086c10d0b461684649410d993e169466f401f837201a400f840510c9007e59f8069003e06e204fc68f0d765304040c3110dbd00c60d384e6803f007c040868f0d76530401886df0ca6094404f81150615027e35d868f0dbe0044aa592a1211606c41134081803e067c086840521ea02d404f8080833f0fc4133927d2a964a8452d906b104a0694329863911464bbc465410d8d36161c48f94ab13da2d1200fc7750b861b04086801f0d1e530485586df0ca609443118a39103a01e4a0885b902e252540cf84030615067e1f88632803f04343608775003e078c25d884d0103074c0cf830d0102066c0e085a117b5074e1868c2715fe2f746769582803f1b042e1877507e2099c34e92a114b641ac33a81810306353c00f83730936074a040c76d16de2fa45868c5119920f9404041e38d821a6c2c38f43211236ec99d41d3805e4c0c30081f528b50436360940b24fa1f8c351810d09760c34a888405065a45fc314886d2b1201e20e0c1c105de560a0cfc19f166107065958b0c83730104097cca9058901060208536822b42ac4c7877503a5027e13690c30d921eec1868335061e088404f40818146349c033c0a3091623f2020c041167e0b140348775131e019c04081152156074c03482c5167e263c0dc83e9080a4864097819e8373101490c90730371067e30b8b22825f2d0434483eb0d66096409785a1254a2f6c60b88d70b7e1d42097cb4104b21a241f586bb01360cdc60889a5185226a461281c117ba1c641ad88d711aa028c611880911120a1482782ed05d6180c09741898d7636ec8c084ba822b019c2028115080a486404d8b4107d606240cf85a11645067e1f592a511ae224440485a1183630641b2828324aa136c60a81e318ca2f6a0c4cc11164a309c61489ab0e821acc1778a991a8e3094301818881032cfc03482c50082019c4c78775010242ac0cf81d384da0cd4068830f044223344d3419f967e01a4162804100ce067c04041b9a1561894437881d03a5067e8558067080a48644c78c1f161a31546168b310d12096438c8a7711ae2354444819f0371074e53585b683730fa46258be90b7e1abc3a8419f8312180c4698c0e831343d44c7840501361dd41cb83db073a429a097c73d0e321ec43a685550aad04561368335033d027e4a690fc8103026c2029219080a307c6288b0d18aa19ec1f5873d0efe235c44e80811662100c2f58c4a81030fac33d877f11ae2244404836524aa0a0c26d8c4317d2078c6324067880a0c9c3ba917f262a026c4f4925d13a6091c24184f2808301041dd804118ad016e016845c8083016c59f82c5099e01a4033809f00821aec85585a10372079c3be88cf21f2123c202898f065a07f44908d1d22e205e40c08251010212143398495129a161485a86f507fa0a4c94d81d280832cfc03482c5013e16840dc81e70efa235c46a88cf080a0cb444e8891111240d4490818121ea101460c8c1b134619ec5088739022a0e3c0978c172a0e412c15a8041164504be0c090f5065a10141cb93ad070a17dc0d684e2822b268c3a695010c060e5c60b409f813e1aec855833d0b8618944378405065a43d40fe881d124245c404085b90302126c4a68435044a3b9a04fc405065a)) (q (ReplayFast.packedGroup 6 0x3d7a0c1ce1d1f5a0afc5548f87088a04ec99893ec81ff002400f80bf001657dc1408179029a0ad450585a9265e036c3b885290112128ca6d84b50022044c28c93050ace15ac8a885490e6650a422d83730bf2087c8f680d501e602bc11c849f09b603fc1de818306ca1fbc15083428017007c0a68009056a036c0da83e50a11002600f814d0012352412e8b65265e02fc06d852905c2086410d87e507620ffc0d58fbf2a8643ac2578543087e1144509871307ea12943c391510b16083c11481d9230240ec143931d0c8210e46ff8239077636dc0a7800b1db63c9c07d809793ea3ecc2328fd8801731346228ac1092222ec13f8cd28013007c0a681e103ee036c10c8a03088e555405f87710bc61e141fa8011260a025c3f282770f0e002c29495f7030a162c04784a12302144491891d1002a08a418980088a23053487585430e26131c8a8896b0de2474a223c089017e053417095f729b612d40898519246245445bb822884e30be42368e2d04ee0b642f18a0b03620dfc1b3822d052625f44839040845b37d4138822c85f3111c7ba4219a65e0d6a0fbc1fb274e150a0f0c01f017e053406d8771036e06d40258509063607dc0759317099e1a7400884a1092a0b843f282b50662282c2ab82f9065e09942898eb322a20b5433a81e1041e076410c854710a61a845df82a512860a1c81d854b002a03a44cb8c4d188a38a456b8a490ac9142600f82b516cd1416111826089674efc94e802723ee161c34d891f0e662d42251d1c920ad12161e283f488a722a426b807d01ba55fa1f4c7070e0a4e8c0de8853022e033428482d487cb201c2c39316868b15a4931433d8e5a0c7c00d876085c31cb43b0801b141e3bba162c22305863ff215cc2b928623cb215cc18b032e38fa0fbc3f5044604c44db418390461f541c9813b0689056e37386e508fa1adc22d40db87d2007c19e851503ee0b1406d801f02b60ae40c185b30c1d0ae698e93a10812114ca8f415b8a2a036c0fb81f50572073400f85291fca3c6c775815b11521f6c43c82e11232153c04481a5030a0a0400e899085c316a407a85290b66151c7ff8ffd050a12cc3a442b981b60b840fbc01f067a0ae450582c501b6007c29481f70bc650dc07984a30c26178c4db8f731e363bac7cd8a43008a22a411b8ffd1fea1f5c1e6c0e727d10b1624282c48307060c48c42c5879a0b140e680db01ea007c282856713d60f940d2838a87cb0f9428a854e8a0b0f942da83cc87cb036c16283cd003e16cc2a3805107ca112c40e82512bca163a1f2c01f079a0b142d98525003e0f3428a82c50b66151c02880db0b5214a41f2846308f214440fa84ff9ffe3bac78d8ff51e7e147c6fb43e58b66151c02880f5039a20744f5825113ee46221e6c01f067a036c16282e1a742007c2928616858b0ae400f80db067a007c36685290bc603cc25182bb8bc6184c7758f73136e3c6c45492ef14861f5c2508ff50b3e3ff4424846d01ce141215cc61f003d07de1de855705b257cc7f240db803e0cf406d412b9dca3fac7f48fe71c8a147c7d982ba81b7007c0a682b901b6189c1f2818303ee04ac48c41f79f7e153a0c1c01f039e07347df86290a9e06940d1818303024ff4ad893ab079a0b14170870703ca07dc2a443e58c4e036c15c801f0b6613fc00f80db0572189c2d983e48c53099c90b46278c4e07d4800462783ea0ae400f80db0b6616a42c784a1063a0ffc0d58e971ffa135c45646218a3e2f22307c3e509ff0694229c183275612d21f2c54700a2144216cc2d91ed90ae600f833d003e02fc15c43bd9eda065477242f9836a021c25d42b9803e036c15c8de703ea16a429483bd1ee63f947e38eeb02be03940e4823b006a0be43f885b91ffa06b437b91671ff10ef600f80db0572379c0fa85a90a5206bc50582f99ee63f1c78d84ff1dd50ae60fa862081ff3dcc7e38f1b09fe56ca06dc01f01fe0ae406d801b07f2002c3b081a103520be206dc2b9003e03fc15a80db0b1a0ef48c78761034206a438383ce877b4c6c48c40db83ea036c15cc01f01fe0ad43a2860f00360ff400583e504ee0ef449f81ad0b1a3aa47ef955515b63fb480382b904760a7c22943bd8b1a201a17cc707124103fe242801f094603fc06dc01f0a523f947e3823b0c2e06840d2812b03463c6c7f88eeb1d2e22a45c080db1caa0ae43ec887b1f6e20546f9827705f103fe997801f067a007c05f80ff0c4e05e40fa8fe51f8e3dcc11d815f01ca16246198c39175e30dc61a8b6313ce19ec1de825b1025189e00f833d003e128c310c01f056a26da30fc1fb2546150a07fc01f067a03fa2abd1911ed903fe00f85290c1e187c0d081a50256068c07f856f27fa155c7f840ff8c1e187c0d2801f01fe4c6c18e40ff803e03fc513461f8c1e185e7df858d0a9d183e2c686131bce3ba2300c25f051517c6ada8dcf155517ae7c7818f1e59178e1588fd31c9a0664767459f945206542b145899ee6158e2d78ffc8aaf3f9474b8f1b1cca3bac06b807d11521f643eb88270f8e35dc7128f9b1be63eda2aac1931df915460c58ebe868b3adc1a28f0e8a9f3bfc7a8818f2001119606d8ea4878305544fa42fb88ca3f6216dcedb11523c9a15fcf7d1d9e3de47428f0d15520f02150cfcd039100be150913d09b6107401741fb8e0a1c2c38794f88153) (q (ReplayFast.packedGroup 6 0x4cac076872d063e122488b9273119a0b1204bc01f005e023c04b80958ad2073c04a4097812e007c004808f071e14a499580ed029a02fc0fa83f90b1a3c647fd8e61299a114c74a4097803e0024017808f01e24cac2b48095829a02362a384af0a86014450083e6805f00240478173071e007c01792f318b2319c88a83a9029a02fc997894700c2092c5c886e7012e023404c83d7094a0fd43838717095e1e0c3ab8e7d21da152c334826307fe06940d585fd04aa139c6268095131a03fa04cc009011a2e440178918811b025c00f808f00122c6c0b98c59222a0534633894717220ea412580bf005e16cc82c84af0e2643b40d281ab011a1e1c1fa82a71cfa026413284b4812f007c0478009163605cc62c8c67128e2e4405f802f07f207d448c85b320b21c4c13081a521d900be00f808f001205cc9799115012e1b9c99780bf1daa00ba04bc08f00122c6c0b992f30b66007c62c814d012e161c4f283bb17220ea41258501262e08ac2d491150a52036c76d8f9f1e4e0b6c0a880fb0fb627d443c8fb3080640a206dc01f0012023c0b9911525e61b9c99780bf005d025e00f8009011e2c6c0b9911501e231644a383a900c2092c06d8b91017e4bcc1fc81f5012e153a06dc0bf01e2069404492ef27f6077c0158656812f02fc0a685a90a5216cc2578547074e51ec4b58fff09f613fa04acd0519622f54669860116a9023e004808f003e025406d80970b6d03fe39c93790e9d025e04a87710012023c0bb801f01fe15a42b3858718ce0ea40a680bf00c2025c08987870f0a0fd400887570cd2099413484f312ce0dd40db4113803e002404780ff0ad20254951858718ce053404b85e281ff023c04a8009003e036ea9a801b0eb2284a04bd3171f390256047801f012a15a415a801b0c26007c04780950ad2163204ac01f001202fc0fa83f9011e05346338ad5086a14a49518ffd0576025c7e3408f8b72007c004808f029a151c02884af012a03bc06d8a010741025600f8009011e05342a384af022614a40a181bb21020f6c0c28771012a1d14500875d0a861c3c07f848505360e9425295450b1617cc25086dd1c3a46242678fad076a39cc2aa8f80812b05342a38051095e31646339115017e04ac2069289027e150cafb8095293e1a4c287870f134e46220c2c0090286420400f814d0376044c0f0408f8b72007c0c2808f022614220c2c01f03ee0ad40898009091e07ec3b8872d0eba05342a181bb0e1e146407f83c5090a12940c2869d0b160844aa281dd268d07ee00f814d091e007c15a81130b1a06ec49f8c7283ef16e406d41e1927e178a06dc01f029a150c0fd80bf0226036c5b381b10709036e00f814d0a8612bc05f81fb02264cbc06d80ff07ae06ec20686dd0925077e1088184811f023c0954113803e044c0c1c0890257053405f812a8227044c00f814d06360cc40da85470a86377c0258dbb262e1c2c34f84b0825757dc25a4113803e419c0fd854281ff283c63940db87f2178a032d06b00c9025e3699002805f2da46268c51184e2ed45a48c088017161c34d94aa8013036c00f80bf0012002c01781a5063a42fc2d98707094a1e32017c0090016073c0e6801f029a0ad406d83450b5202fc3b8802f099e025c136812b0226159c2d990ab176647bc322854f15a620741fa84a50f0638b4115870707d2214c8a881ab12c627ac12a80fe8227007c06d8009029a0ad4005802f012e0cc405f90eb095e0c742a18051089602340d5881d07ea402437784ba812f133c1a285a9029a1dc4259869d0022025c2b385b3215647bc2a78fed0f122074148829f05321c1c429822b05aa45444b589630a0204ac8158ed301ff044c07f412b9f1636c2089c47508da406a04bc4b300221a7426781cf0b5202fc0a687710a5243ac257854300a2112c25891f724e61c4c909881d06ce3b3414f866f22a208ac123850102560eec0c18113140e3b6c79380fd012d044e07f8ef9202a3d2c310902881ff0d9c7d9870c805f002400581cf039a007c0a682b501b60d1499780bf005e03fc2b385b323de153c56984c9094a2c643838853217e454421f896307fe1034107843113d61b9c12a8c83092231e207fc01f029a002415a802f04da002c2d480bf01b614a42578547063a150c8fb840d03561c4c28b93bd22a238b4218942908b646e403b846306e608a42da8bb303be02341fa8787054e50bc3668113030603fc71d80dd1c45060e7228db0822708dc11f8fa881ff0d9c886870d0fae135c09d8e7a811b49cc282402f803e053400482b50662002c06d8345265e02fc3b8808d0ace16cc8f786450a9e0fd425282990e0e2f1442990bf22a2258c20688ed08621b9c365802e811b073c997814d0ee212bc2a3831d0a8647dc20687130e1e145c059929d22a2023434e92730862136c14c815b0d95002e00f814d00120ad406d8345017e1dc42948a0b00160a041e3840d03620d9c07f91c90b72159ca5c81130bc6555416c82f907ea1e1c3c290ab1f5a3c4c7718e1d05e609dcaa2837f04e21aec1168e5703c1044e05f95f729b613a4977811300de0bcc114915081ff002c00f814d001202fc14083c703620d9c15a8a0b01b61dc429480ff0bc6555416c83f50f0e161c3c28277002255142dc856729723eb470e82f90306229422d837f04e217cc11681e18526) (ReplayFast.packedGroup 6 0x196c38180310022161c2dc929d0f16004c00f801d1541007e32d87030f16004494e86630f2e16a46b684250e1e170c2e2801f0342390c0d18e790a86005c7718a9708c22a8c522401f802216a400f829b253a19b438889cb034e0f544ad814900d1007e331865b0e061e2c008929d0e1e1c44384854312c203b400f8131022e043436f83f504a222d41854117801217042e186391911043644187111bfa4ab41c64031806209ca009c6630012170432d85c30dca004c31c822c806319b408b8711021a1cd41e985b90b1e07a433586630f2e16a405689490062052415a82ba821b16e433187970b521c3c2a1810d1b1e271c0208ee3057504362dc870f0a86045c33187970b5219ac38887090cb6170c2e28703021a374c1508041057643f427093c9235a1b7ca1742bb8cc61e5c50642a18cda196c2138012822f16e433187970b5219b415081170e6a163c15f8299057604c215fc1a91d450aee0568949056b052402042a181e205b457188330532004a08bc70f0a86198c3cb85a9021a57cc0208130821b1c3c2a186630f2e04342d48d6d0e22170c2e281171bbe3b8c23087e105421f0c6a28d3b1a72010407d851f1af90a866b684250c16321213fca9518e907a61f08de0827f365c6f0818b1b0904c60048d6d0cc6170432d85c30dca18e464d8c971c1a359428f8aba803b093c96440138012198c2e0865b0b861b9431c8c97147a3132004c1e91b3604c438181e90ebe00742418aeb056a004c0048e1480271c441b6836b02e23762004c13103d22bac15a865b001235b4212866b192204fc9d2801313b904fe13f81310e0607a43af801d09062bac15a865b0f16002433187110b8617142d485690ae6580c1838dd908323b841b5856f027d07a600e82a103d21d6c0048d6d084a17044d98a8885430e7c0988c91056a002453682819bc2359c1a38dac82630ad400e871102620a841b586630b82196c2e187030dca0a043af42a1873e04c615a82bb054223c4004866d0cb61c0c3af8957054a04c44ee42bb894e00743ad8c97130e00246b684250b8226cc56f427f8cb60ad4381878b0b2108b613f822c85734cb418a42b5803a006c00e86630f2e3cf415a401b8ad2006a15ac009141908b6336865b054e35b421285c104590a86004829b9ada1704686427f9ada109432d85c70496490a09fcd6d084a2afc6eb8d2b1a822a946ea410d9ada11b42378e02803b49743818761172200246b684250c162a02004c65b003a043400493a10cc61c0c372813f0ebe34548c3413f821a04fa132c01b0aed09760b880f3053220ca004c10d001227a400e810d0eb6120c12e81710aee0074086865b067a006c132858d04fd097600e875b021a198c38885c10cb6170c12e4281849a265a12ec009137a0dbc4cb8d950dc900760868703003a04fc3b1401d8e061d8400e828100e201741d1413f873e002200ec13f021a0074681825d10aa1c3c6de8ee303da09b62a08b3e84bb04fc150801d803a09b409f87030ec20d64017401d827e00743818761053604fc086825d0b190a861cf9080853704fc571827f9732364212ec65b0e06004409883590f1504fe388813f04ba0a6c884425d84fe04346b684250cd6196c263858b04b90a6e387827f027e043433185c30b8a0a04038805d01da3b8c22d85410caa272c3ce427f827e043438885c10b8e03c4140885504fe0022140c10d265509fe4de836f04fe0db209fc10d1ada1c3c140829b027e382c39a85431ac236446b8851f0b5a14bc65c429b853604346b684250cd6196c263858a85370a04086870f0e6a36f42a18b3e85030434381885f139a16346de80111b761d74771828103da1f0c5f842819a7a34fc0c38d3884ff0a7c104410d9c2a198c0868797069a15a479e832084e735b42128272821b1c3c2d4865b0e0616e43ae876104a605cc086802f039e1ba44a2854100d104366b68425021a09ce335865b098e163a138c357054d04366b684250cd609fc2b9810d025a008c138828104fe043493c85690b52198c139940b0f2e0102139c165162909c6381827f021a15a42d486630f2e09c41a580110b1d0436086827f0ad216a4331865b0f2e57c4020410d84fe15a42d486630e061e5c138827f0ad2043433187970b52415c0088040821b09fc2b486630f2e1c0c2d4810d04e347dc020410d84fe16cc13986630f2e0d342b48f3d0cb6163c76682710dca01bc762810c803b00746c7428181e2384a13fc5a90cc61c3c38187970eba1d8412985b901e205cc13889450a820102139c9bb121635ec0c78d4c84e3502c00880b684db339c18b8d23032235ea132c70304c349e4463876084bb3604698818d1ac109661ef83f2848f0a549c4401d803a017c09642399bba364a116c9b31e622c0a112cdfd2bd5087e031806114ad08666cb8d67030e064c6c295f31a69084673982251df907ee1fd8ea3064e4a1c13941f780ee0c2a0f0c6db0d89077e73882591e9907764838b9a837717042e181858c72228c70c414396160e1a09fca711b21044e4db85eb0aa23b3a06dc6e501331b9c04bc6b70c7d023e15c8928805f007c047802f012a0026004808f2656007c078802f012e1cb405f809907ea004400d8a730b161e1c3ae8771029a150c28c825d195e151c1f581dd2a9e086204cc097005e007c004808f017e))))) (q (q (q (ReplayFast.packedGroup 6 0x17940e343d99dbe0f647ed800d1fbe03ec7b280e70b52127c29485351faa128c98b80eb097a161c7e8810d1f8605dc4df822b030a3962251c00d1eca039c0a985a91d22135c25185f5038d128e006849f0a523d9409a85a9032a3f1c1d28068893f00347b280e702a616a49e888a889272ca424991dc87b34edc006c5a91fb2003479a81031fbe16cc7ed852f08e6343c04e87d30fae28d43ef87c7093e3b7caf683d91cba4f1c25e8087277a389a1ecc10301c201fc0c68cbd02fa37b413b83d907560cdc1fa8fc6893f370c099c16d0266126e04d8288883b009c20e8e1289273a44250931689233f54216d3bd1fa11096a1f8ede801b3f7ca1f8edf001a3f447ec85b31fb614bc23981a31d223ecc08088a91faa1f5c9de88490942507a006c425287e0034af685b31fbd00360d18fd90926124423685a91d223ecc27e885d10b220f4670842d001a02f2249c1a309ae3a42248c4a1095256c472e448fa62e3a42242cc9d0fd512061ee8a748377059478a412781e23b7c2408f3501fa3f7caba85a90b663f647ed802f02ba11cc19b81bb024e350c3e58f1519c2069c7488fb3093506eeaf693c5097a009c0dd80b689033f7c0d18e911fb2135c7d98089278e56c42508edf2aea16a42d981a11fb657b478a815d0a5e2e4a237c253128911965fe859717dd10ee0178a6c88071af418186e4804300fc31585dd0e5e0134272919f2972100c776802112aa276c9014429805e2a4a1dec56909020ef431a86370ad220742dc43bd8ad210ea026c4290c6a18dca05804d103a0ef21e2c3c515210136028804d2816508c468818508dd114e2328a90848f03cc123442988a610a4240cbbd112511be48689250b422442214d5e5085111961ee8a6c88c304c453d845b88022a4a229d5e50ad210a6214940b0b520104506445180361d8a223c02f0b5216cc2a38069025e4a54020403180fa010c06f80330062072a21dc04d233109ce283827288730af41b6442793d246fc92e863526bd10861f7802e883341ac9398b0287d30fa40204397aa5201441cb4207840e37cc12487f488231c6439c956c880717744a9919f083652e21fbc1a52935074e192925d13d245fc0e943f3a3ee161caef873311ee522c37386b727961204013863f00de41da175c68f0ee247dc86985872bbe1ccc17588f687d705b471c4017805e005c192915087d300bc4fc801687cf1cec54c43e584d214ea1edc0dd09aa17821eac1b5036e104406943c7909a034449743c58eee0ef62dc8569030a0eee9978e6887732a4c1dac21915090ec635d8e52874f1a343de86de87471004592439582b2072a1c3c0bf1cd10e1633e868b160d0dfe5d384ef17690dd61eb926504450d96308892686bf41ac481929483c355bc4554009801207821a7c00909e50d3600484b6869700245e74343801213da19ec0092af50cc60048604851b0024146431f80120fda18bc0092a89024e0048092852f002414b430780124bd217cc00912690bce00486be857b002415e42eb80122612170c0090c290b6e00494d085b30024a1542d580125042162c00906bd0afe00482d4857700241a742b580120dd2150c00927c90a6e004853e851300249ab428180124d0213fc009264909ce00484ca84db00249a241098012042212ec009214d08b60048674844b002438a421f8cf6551a10cc5a314fd052e0a584b483db198433486de83d305ec21041e58146277a0ddd4af087500660148018830b16a40dc4121981604845b541578a462bf20a4c0091aa104fe004904c8263100453a411782a60722086c15312fd029e1a2833c80c70534ab4405f82aa0e5202cc2890e41013e01c80588063010c053401f8e52174a00ec1570a61004e34486ea80232a7c2158ae080133854008805f0026017482380090021004e0088013003d00262a28009043e0144027804d0b86007200fc009043e0144027804d0e1e17042e181e50afa1f8450f8a171432286c3038d2518d900763f08c488027004438781e500be018c004857b0b710046018801300222acc00e8011003d007600e803100220024331866b0e1e1bfc3cb847d0a82138432a401d80260044004870f0aea2e7c23d81650a91004e009803100220072018c0110012198c2e0865b0b8600c43718797192e0d346268c451c320ee42cb860719f500c600486630b82196c2e186e50c71004e08680110062045c331865b0dbe004a08bc0091ada1094331866b0e1e170c56e86ff1b7a23c423e8c35018a3314260854109c2291465c8441190d00c6008810d0b82171c9598031022e007e331865b0dbe007a08bc71106e2002456e8dbd05020baa018c10d0022198c32d82991b763b8c08b86df0022043414c8dbb1dc600c408bc0090e1e2b740f68dbd04d9043600886630cb61b9400fc009099a38142d78d96803b03d42e74011801235b433185c10cb6170c008801f11e2007456e86df1c32381469a87ab095209fa018c0090432322200fc663002216cc33587110b82171c00f803124f24a8c00e92b301e60dac79d856711be04fc15d40318022198c32d801f003a17042e392b30e220dc40048add0dbe002421a85f0803f004433180090b82196c2e1801f04ba1b940c2401f8012198c388865b003a3b3414c8add0b0e1b7c11283fc803b198c32d86e5002700240dd40118012) (ReplayFast.packedGroup 6 0x49e476f804f1e2a03ec11587450061013e027800d0a7a4cb2000c00100fd00c678a8155276900060308e9106ce01ac0af8031000205e4115806f001a3f6473f8b3f01c214a427c90771fbe3a7c01184bd006635d406f40e180c23a44035815f001a13e47ef8f91005d037e43b8fdb1f9636e2030c0310002013c037800d1b8636ec34f8fd901be018408f84df063e16bc65b8fc681bf12e47ef406181a2013c035838f00ee370c13f82810d86115422f4033897a3f641e68fd080630004250817900d639740bf8f65135e057c1658a350fda042a000c04f00d600cc1b38e9102fe3d9406c815f02f208ac039806f00ee3f6403080310166000401184cf258e1f143d98035025a3b7a018cf651cba26bc01840019fb23d940af8085001a02dc059802708b214a40008f150a7a3f6c36e9065225e36e2000c0d902be040c52680010fae4d4c9878fc7053e3e4a030c46d085900ce039806f001a00cc0e88f648067013c7ec806b045601cc03780610b5e4c5c0bc919302be003472e80e100663f645b981c7122a12a43f781cb172a3f4427a8fe1086e1ef456c407f82fe3d92029c17d026e3c52027cfdf009e00342c5404f9fbe3f54024806b0456013c72e803300a63d940be8f1502aa3f640708467221a01fc3eb8f35020604da03fc06b02fa3c540aa822b03463a4406b82d709b20b92029c04f1cba1284035822b02be3f6406f80331faa01242338f070b5e51f2027c4a11faa0124035822b097a3f647e8846d0072014c7b2815f01ce01fc02787a51f26133c56487fd049a090408f8faf0bd20abc10b40539faa1054035817d1e2a0554783804f1f66068c0298f3480ff3f5420a803908da0124035822b00e601bc03b815f01ce13743d2883b0ffa549c7f08a2d1f5e075402784cf1592047c157807e809f0124236803904561e94421883100e601dc00693ed28fa013c5e6407f8456084a035c07300de01dc7e189470496094c7d78f931fc207540bf8f6500d6065c7ec81bb1faa01fc2508fdf097a3f447638415085e20fc41c8803108608546f782af099e047c564407f9fb2094c0cb824b1f2601bc03b8073128e3ebc115806f25de3cd40e2815302b201fc78a41c581ce00dc02387a519c237c424741bb9f8605fc7b28fd901ce094c035819704963e4c01b806f00ee01cc4a38faf008e08ac0dd87af0fee07149de8fe11f263f440f78277016d07167e1824b04a601ac7ef8fe1038a12f42ad41c59f86094c0cb824b1f2600dc037807700e6251c7d7804702fe3d947ec80e7045606ec3d787f703e20cdc01785af039506ee037806100ee00340a981611e2a3f6c1d08c8e832f09ec7f0406b9f8605fc035818f9cba3d942dd89af032e450c7e3406b9f8605fc7b28e5d01be092c7c9803700de01dc03989471f5e011c1298fe1045606ec7ed806b08e211ac7e88fd5082e0034129824b00e601dc2bf8759286501ae1158fc300de01dc03989471f5e011c1258f93006e05fc7b28e5d01be01ac8878f6502a60dec78a406b82fe3d9472e824b1f2600dc037807700e6251c7d781d504a63f841158fc9031e3a440358f15035a26bc13d81c502b201fa13dc4751fb1071606f8faf008e39fc0e541bb82c211dc2d681ca80d7094c1258f9302fe3d9472e80df1fc2054c0358fdb1afe1f5c297813a80d7054c72e80df04a63f84037807700e6251c7d7824b045600340358edf0b7612140e2406b9f2600dc023800d1b860d447e88471221a1ebc3eb87f7259a07bc79a914300d5063e06f8faf00fa38943e287ff26a905fe0068d4882fb00340d38e9102ce074408281a1001a03c472e827b1fb22cf47ef84a10b1504160829342824f0c8452540a182fe02f203fc1651dbd00367ef800d1e2a16a40938fdb0b6605947b28fd91dbe039c0ac817d00fe2efc0d68e91031e14f47ea846707b6028203fc17d024e3f6c2d98f65001a3c540b28edf02b23f6407385a9038e1fac3f88843109201fc2b3853d1faa134c9f693eb23ba101c7e8417d8a5201fe0068f15024e3f6c2d98fd902ca3b7c0c78e91036606b45df85a91eca039c79a80fd02b2071c3f888490fd61f743cd8a0d265e3f2479a8f651fb2039c26795a9019a032453381bb1cba01fc22d817c83774c5c9e284a125f63f420c7cf65001a3c542d4818d1e6a06bc9978e69008301a40208865005d06360ac818709f1049e0068f150a9616e40c7852d1faa05940068f1503423cd47ec847302ce152c2d48edf006a057407e818d1cba03c40d383671d223ecc26b92c7164e1f1425087cf0f6602dc11581271ab657b4092418d806a003478a81a11e6a3f640b380e1031a073c0d383671d22135c96393b30f8a3f443d9822b1ab5063e0068f150a9616e40d08f35031e003478a854b0b723f6423985a9034e0d9c7488fb309ae021459380bd0f8a1f243e78da110c220d428185a70cfa1a940dd8edf006a05743d982850ac2541438e87390c320e449c1418f801a3c542a585b91fb211cc2d483d901e2069c1b38e911f66135c0d08f35010a2c9c05e84a10f8a4f0405b80232686049e76f8127006a05747e1818f1f8e0a7c4a187b287b3003478a854b0b7206ec0d0827a837706ec006cfd907b200342dc43d989460f62252c9bf1fa9128e951809b1b8604246ba43d9801a3d9407381530b523b7c1ec85bb093f)) (q (ReplayFast.packedGroup 6 0xa5e7f28de3046208ec11f8fb71f8e400c9ee8296874f11ec45e853d1e3614a40ba8de3038626fc73280ed1ffa3a5c26b93390f8a1f5445483a5857a3baa124c37d1f6d05fe124817e8487090c0bf424d88fe086ca108a33049a00b40ed822d1ece42c21d0c46f0d010e166fe831484e70d7c0bd838509160e841ef8aef04e6332441784010df21bb437986fb297509ce1af83a107be2c1c57783ab0446026c1f083d7070a09cc20c43a186be08040f483a10d522d0c59043a186be08040f48b2d0d661ad41e18cc88403122c0bd8a05070a2c1c1008aee84e7097c354848b02f60eac2de848d138a09cc111435f9c7a2a32195ca7f16220cac549434da65e0ee219dc5a9265e407217bc5a515050bd671e80008163039c269800280133b3434d80b10932009c0798299242e002427684c284f30a6490b888f293e1af41a641e394fe110454540818d761a4404091b0822b142ca954089822a4e740448c08822b045460085a1005e02fc5584115981e09e4044c391287a0e440448c0503c6303c36386cd061a000408a8afa83c7568c33c8c0118060d7c60587390e3618440f18a25115e221c2e882f516ba07ac57d42f587de0c9c4e441e398161ce433c899513322bec17a82ef05ee0cec0f18b5d07de0c9ca29863d2b71078e308871b0e721a940f588db0692078c0b184730b421ed21afc35f072300bc540435fa8161b3460083ef0dae0d7c432929515d20c3401481a50b7216842b48d7502ae27cc558437b8b2e2b421a8c71d0e3e1c6c5bf4285a5463efc2dc4075856601d4142432d87fe0e32190c2912675002ea1e802f09420c8400583b48657168c542400b80160c86549943d005d0c764e7874f0e3e29ba035c6e100d6154a005c31d001650f40178631150d002e869877100161a7424a80af063e1b0405680b10b0e502c36691ef0c723b5207fc58301fd0c7618e943d16b10c7619b8303805e29f217dc6cf10d224aa176c39b03fe003a172c841156d0b6e6aa818e80b7087402d408987de41aa025c04b011101fe025807e85af012c20142d180960f92165c04b074d0ace02582d0855f012c19642a18096207214dc04b0f790a16025856c8503012c181427f80963b8213dc04b157109d602589d684d7012c135426980960aca116c04b27b5086e0258778842f012c4e142158096086a109c04b239507d6025896483e3012c4c541ef809625ea0eec04b0655071602589768387012c6db41bb80964f7a0d6c04b0ead065e0258974831f012c4b3418d80960e820bfc04b129d05f602588a6826f012c4a6410d8096252a03cc04b2129014603c804b80a2012c2718aa91325031e20580c68217151c28d40e1861a332400040df951e314c1f18bb681b328dc0db40b98a161e62044c09b0656089203fc69f045a09a4176406d897e016a035c5830a99017654881f509020172030d1472a5d01760fa8a6c80b70c34000403385360e32018d1d100363572006c047239d00067ec80011fb600c47b2806100ba3c52000c001006239fc7b240019fb200c47b280611e2a054c0198e910002039c02d8edf01f604347e18177001a22a43eb87d110921fac0e385bb01d6124c252400d801a01aa02dc72b02e200c47b280611e2a054c006805b1cba33a45b98529095225447e8405b80c23c540198e9100623d9400080eb1c2226fc23f8fd51fa214d498893311b5500ce03f852900623d9402d8f3500da49e476f8159006603640448f1511521f443f58e928113053403fc033001a070c59f407399422a0a036c0311eca3f6c0b08033001a16b468d87ef1b423f642398db900d714a459f403380663c54030c0311eca00347ec85af029a2cfa019c02f013600c47b2805b1e6a02e46e1813500663f0c0c7808900c23f6c93c8edf032a3f1c1d282da80c300c47b28fd900bb0034021403380623d9402d8f35001a00cc93c8fdb1fb2010e0a985b108e62cfc294813b228a36e2019c05b1e6a0e3c0188f6502a600bc19b8fdf001a3b7c2dd8035032a33340448fc70fa61f5c7ec87cd199e00cc0ee823f12863f848d781d9154e0a7c038806d0bb257b42bb8275287100ce02186f7006624cc248405b817200c40bc81b502ca00c476f8f65031a3f62029c1532599013e23e84970bee016a018c17d1e2a00040188fdb02ea013c79a810300a63a4402580ed137e01e47ec8fd508fe14d47e8931110961f6c09e405380623f6c0be8f15001a014c29485351faa11ec45e40538172013c0188fdb00a611fc23d82fa80a705f478a804f1e6a040c0188fdb02ea00040068dc300a601e406a8fd909ae4b1c3e287d5027222a40aa8edf1f864d0c1508b9e80a7013c0be8f151e6a040c006805100ba3f5403087d700a64cac7e140618f8e37c47ec404f884a068c7488fd909ae3ecc0188fdb02fa3c54000815101f62ca47ea805108f64f6c72e92c3267100f684c802e806300f479a943f006100f60be8f15001a3f6429785ab14b100c60be8f15001a00f476f4001801a01bc03981d100023cd40188f6500d6013c76f80351fb6058c115800d0b5a26c403081ad1d2203640e487ef0f6611cc7ec406180623f6c7b285ad00c201ac1c7800d1e2a14bc18e8c1280c3013c76f80311fb6000479a800d035e3c5401ec03d1fb1013e0008dcb1e6900c60398077001a15fc0008f3500d6) (q (ReplayFast.packedGroup 6 0xa3c0cb407b9e32062c785405f800e03ac04381ab1b7600bc0d98057066e08e451f8d931ae60a641ac8dbf00aa372202bcca907a9011e0038d8303663c0c0d58f2b005e026c6dd80871cce015c79b82b506f235540c78047029216bc75c4057866e0e3c02a8f33052a0a64007405582a6039411d8393103e208c3e887ef027617240e44049a62e103408f849501d60a3435d8cf6808f012402340079ea2001c63d404983ce0fa2023c0c707d1001e0d58006808b1c2c2a140079f7a31ec73a8191000e00bc19b835506b20594792816d01da04d432690a10b5242fc01c404380361d8201dc569011900e60178039246e01a201cc02f00d20fa4a02949b03ce07ea01ac23103aa0d044108896801b283c2c64005806a00141e18f72800b00d40028e9701ba3ff2002c03500aa03540068fff000a3c6c00380390346021c79f8ac720024f147fe95630b5637da01cc0351cca038c7fe4035801a3ffc01a85ab1ff900d60068005158e00347ff80051e36001c77580fb0086343c01a822b007600e4021805710ba00347ff80051e36001c77580fb2ac640044bc85830b7205cc7fe80451d2e03b46ad81a3088d01160068fff000e3bac0028f1b0202507ca0a8ff8806b010c0068fff000a3c6c0038eeb01f6054401a80450f4a1f4404e403b8086001478d80071dd603ec01a8fe5078200347ff80051e36001c7758151052e558c01d8560808700347ff84731ff900e60068043007200142a38a82808700347ff80071dd600e402190012ac6001478d93bd094212f4732804700923cfc02b87bf27e2068c74b4057800a3c6c00391351dd5012607d93cd229a0272023c00d07b1010e0028f1b000e34cc7754039801a0014563400d800a3c6c0038eeb02a200342d480391ee60f0c24f804300ae003401c8f73078616a40028f1b000e3bac0a882b102263ff40e487eb0fe233843e88849115214a40239317215a3a5c00084d701820bc428140478b52434c0dc4043801a00e47b983c30b52001478d80071dd6054401a80451ffa010c3d987ef022d010e00680391ee60f0c2d480051e36001c775815108ce11b47fc8ff5082e127c01c800705624564309403981ae00360028f1b000e3bac006847f08f63fe46668ff51ffa001478d87d7108e4c42006cffd000a3c6c0038eeb01f6054401a8045001a05d445e857f0a521d1409c87d90fae209c0218fe50072017c7db8243000203a411d910d08ce3fe46a483a68087001478d80071dd6054401a804502fa1d6c000900301d211d42864039866e001478d80071dd6054401a80451fca21ec0bf800101d208ec88693e908ea3fd41269002801b3ff47b980e7000a3c6c0038eeb01f605442b18b3f0a524f4a003c0071bc604ca003c1470b723dcc7fe80051e36010c7ff4005800a049c0a680850b722cfa002c16b029a00142bd8127018a02147b98de308c611fc23d84831fea3fe47fe9003007201240738105039605641d24005824e001400385711805001e09380c5029a02147b98de3000e0df43ad818d0eb20e7c7db900301aa0f6c833804704663fe4775846b006a0e52003c745024e031400280851ee63f940af8f571f8e001c04d872f20ce3bac1e181291aae21ec07e829d035e3cfa003c127018a05ac0428f7305fe09fc7fe8e971cca01f43b94005810a3dcc2b1814d010a3dcc0588fff02d6031400286e11aba4cb42bb8b9708c6120c7fc8ffd01ce0582002c0b11ffe03140b5814d024a02147b9815d08f6176c3a2800527864bb43aa8fe51fea3ff40af8f5708da1d9c7e384a904fe3992002c0b11ffe02147b983c302ba176c23d80c502d6400c4f4810520ce3bac01a8159038e1fac3f687ef19c228d43e680a100f6105c7fa847103960034002800706ce3edc7fe93b902460df4732887b0482384203dc14d024a4c7cb01839700f6033405e8e96814302147b98eeb02b227a423d814d1bc600ac07c810f02224fcc091895301420dcc43d415d81623ffc7fe8ff908ce01240428f73078603140b5814d1bc605742bd944109063fd48018039020a072c0af81591fca05247754105847e08cc082415d810a3dcc1e180c502d605343a2857102c24f0c3aa8fe502be3d5c0e38fc70fd6392413f8ce102ba39920b0c0851ee627a48338eeb02b2071c3f7900313d2419c775803514a6003408240c5829a02141e681af265e0102058c0850a9616e40428f7302c2152c0a68125018a1b84124956307ca3fe4234852d0c9221c443b884310921124221841301623ff21f2d1fb13da40dc97693b12605092692e906682bb049499c8e968163039c058850309fa183425094ad2005051e6f182bc824b04940a380851ffa16e4269853d1ff104967fe84d71d2e06cc3cd8124828f053459f8127810a1622092c4cf024d04161248fe4810b05340d080851ffe069c0d48105024a3ff42d58b3e824b16a479f8eeb01fa3ffc0ae8e971ffa11cc06e84d7258e2c9c3e284a10f9e051c017812514fe558c183d3bd09c5051e19b923700d21ae2042c08501af16cc80040a18eb20c1a042c14d028e06840d3808526863baa042d31b1e7e03f474b80851cca3dc406b8a87150616642c980a087c711ec2bb43db88f61d6c1be8307083e4fca14bcfe5046e0a5c7cd43d98b722a1a1e6c16502250ab6081804501ce0ab21e1c0e71ff9) (ReplayFast.packedGroup 6 0x2a1c3a2838f020a00141fd8a9114ca1c6405f91c3150648fc46a410587ae2c6c082810882071e4c54883870f2603ac39c838f14ea040c53381111422438c0878a8d1516189415041118e32238c470888910561e9c36c874d076e29b43018a65262625cc54591d51511040e3c980eb020629d438c8739071e55c441b88e311c2299444486d90e9a29b430189731512210495c8a8d29d22a2a081ca7502e61ce43a2838f05d203d488a824f0222299c18583130d6655c408188e511c62a244068889257217341608a8b0c06083c4fb411182e61d1488a832502fa03d453a87190e720e3c206810f11c62384444882b0f4e515c1db8a8b14ca47540818a88821f28448718a8d1516188c989410ba8ba2b92084c3e1000904160b990a128fe000487d90b50a6e0d7a081c97304f648b207dca8f0262299c1ff838f1512040ca2e83bf01f62a2a081c13114ce098c1ff830129a64d2c10791e3151503f61f080fc82031af416540fb8d561ce49c2874d087e232444e85ed041e43b427580fa81fb0fec00240eb870e03ac2308a6681f7078c54140eb869a0854734409787f2025a073c68f0f1626e41fa40e585ba02a453340bdaaee131405e40e3a6da47a206ec0b10ec9035ea408222812709bc04982d905c5033676d8e7703320012063c901105a3132062c6dd150d030634884c6817b2c645ec40b18b720ef405e80b101ea03b432340b18d7605cc10b866721fa02c205ec3bd016a02f417b80b514fd02f64688a93016b0ef42d48185016a1222058c6e70dbe1a4c63540a1877a16a446880a1091202dc05080b1298102de50680b5884201a2058c0a10fc61a3c2b88573077a0ec47248d1c814302842d983c481430ef40c24023804600a40a5403d829a00f204bc453000900261759103285a0022042d48d016e5604373807100de025a01cc039011a026c3c4868f29c20fbcae38db517ca309c5da8b0704b207a413986c718a21aac3588c4517ee43dc0cd4039811a026c3c4865929c20f5c1f795c71b6a47bc04280a101622bd45d88bad177616f43638039162d02c66da95c701361e2432c868f011a021405080b118022bec60782590d8e09ca058cdb52b8e53841eb809b0f121964347808d010a02840588797185902c65a18b0d0d8e0802050c79717d1021604680850b52026c3c4867729c20f5c1f795c71b6a47bc3b886a500d202840588af7174a2f845ee8bd917ce096c2de817b0a160cc44f389c50a322c74135887c816347bc6da94e107de02840588ba917622f1c5d68365176d02c6352808d1b6a02c460081e915f502c68f78db52b8e023405086a50ee202c461183311b464702058c1e902f62c0c9ba8b088143023404285a929c20fbc49d8068811b571c53e808d01360cac6da87890d1e02748f7877115122a040588a93016a2a3c050807e816b1a948be949307fe1c8a058cdb501361e2434786c70139021604d87890cb21e5c04240a1864a026c3c4868f2b8e36d48f78771073e27a492e82bd137a265c4f18209212600941c480b5142a06a4aaa809d861a0d7c0004085810a026c3c4868f1b6a103418680e1000226b4043c59704390216ae38087013a021453e409d810e47bc6da95c719ba4a745b2843d1631023604d87890d1e2a32043c77123de36d403f86e0810b337404d87890d1e571c2d4902b010a233416140858346000a03fd25d057a27c203ac09b00e901f60ab8c1880f708541e3407986ea0f82032d43d00c9019e10a861a80bf1c1416240578e1601fa02ac3511369014e1288217062900e63b68066803b05bc44a40078e7210045ef95708007001c00e81a7000603ac0298cdd0071014e0a6801d8092034400181b7000e36ec00e802f243236d414c8291010e03ac02985a9039a00e402a805700be251c2b382210969017e04d8d5505be063c332822480af001c0758087005e000c0db801d1b7636d490c804901a2014c2d480630071015638981dd006e1522029d31b03a24cac0b683290d8e12d432a4049800606dc0038dbb005e4c5c34f80eb023e01249959098809306dc01785a9039a444c01c8325213243b41cd89471ab611fc2a3404783ba012c1a1818e806f105c20e401d803a069c0b28e32803b001c6dd8003010e03ac0db802f003a074499583ea803b00bc17683250b520a8401c85670a8612d438583428007001c6dd931701d6011c01781ab0366017c206811f00a63c2c00e8e3300923d6c1768f0b064a125434f8003211a01e41c440039ef6040c267843319f2138429a8467062604f4a0c8f630fae0d7411780e9000605547b5401d82064c5c24a8dbb0d3e03ac6c4829105320c7c7ac82bf1ec6522c7bd8037046a3ddc0748535003a119c7bf89f508fe053c0aa8e1107363daa029c007008e00bc98b80eb1b7636d40d9949b081a0c9408f849500be026c34f818700a60a4418f82bf2916015402b822502120af420d810a80af3fdc1bc8ed880ab001c206811f1b764c5c34f805f00a60a4415f82991b12011c0c381ab0366083c02a828728ee113475c8eb5045e119c0a982ac80ab00bc19281b306b20e22029c0470316001c0758087035636ec01781b300ae103402f833704ee38cc03d80530fb21fe40248fb5256a3e641ae82951fc601547e240499b760bb408f809b262e1a7c075837900920c3c00782290212)))) (q (q (ReplayFast.packedGroup 6 0x9c5448a7d287a299403881cf019e29d412d809f151a02741a682fb21fa04640f783850f01027e2dc81cf152650f403887710d1e02c41928a8f01d6168454190bf00c6027c05a408b8116014205bd37f0d7a1b7c3728cad050102d60e781a92576151c19880230142107c0fb815a8143073c150808b8a3a022a042c4451ef100263b890d30b0e0fcc00488f680f71a940f086d480e330b403d8071287a571443283ef252a2ba49ce8409030206942dc809d061a08746ba89f280f7009c3b88071287a57146008a8518462bfc5ee80a3085601ec34780b5010a0cc46d18e6a80f72f7457f8bad07be1ea4051825b0d0a16f42d480690ed6309c35284ad0f5a121c5f7821507461e52038c02f1509009e8f7807120e6009c34a80b90dd2161c83585a90ee201a49bf833100f6145c39b83570ff6005a03dc6950d7a040418286e480e3009c05c80a100f601c401380b90d2a1ba4a1e91ef0b0e0c3405b80d30002257c1778b43162d034e05b80b9287a0c3434a86e923de161c000895f04e62ed205bc0b9287a016a03dc07b2b9602e203dc0b9287a01ec58640a18d2a1ba483585a900d209a40318913020901ee05c943d160e02e434a86e9287a2bd405c943d23de161c57b802700e2142c83580b90d2a1ba4a1e83d70b52122ca5f8881040201a435284ab09de040a038c0b9287a2bec34a80b90dd22ea401391ef1802161c5ec81e90d2a02e4a1e86e900e2303c3528c0880e32bec5d4825903d20ba435086e4804f47bc05c943d00f6027405085870d2a1dc40388027039e030c2dc8d210662146428b8212804f01c439991ef017250f4835832500f6027405080dd20e61a542c385a901a6009c012873711420d5c8a880b680e302e4a1e807b013a1ccc03880e70b72073414d86e727ea080c18540e7a3de02e403d943d013a01c439983250142037483985870ee2039c74e80fa81cf4dfc19885670536484cacc4071a3de028405c86950dd2161c399877100e2073c2dc8d21066253ac28c921329b60c5c8dc86db01ed03763b8809f26ee03247898d2080f702e406e8695287a103407380d121fa01ecad4807100ee275418a40e7881a2a3435e86df0c5e1b9431682a105ae07c41ce81411281037605c943d23de161c06e834d01a2138c9de810b237102e601780e723de161c53e80b923de41ac3998587069a043c53386a90cfa0fc41eb8a9314ea2a14098825f09164b82087c0d109c64ef41c0810b88fa01ea073c0b923de161c83583f5005e0374204834d040e0344183953c81bb1b3418682f48173037407f84290ed641ac1eb91ef0e6641cc050802f14da039c5338131150a02e439c871f14ea2a2c5408319116216fc4ff40b995ce29e455e85bf0e7e02e207fc0bf01fd03760178a8c814318ac05080dc820b0d5c8624103842a2be207fc02f1cd100460088abc81f72aa453f407d80fa0002078d43d0875038e334865904e20aa206bc02f019f4a540d28864816700542ba40b194421cb405080b10ec101ae0d888cc80b3016403580ce80b30164193853707a61b9c93c836d017e4f0a035c059064e1b9c3ba925d0eb610e202cc0b300d60c9c3ba80d707a619a40fe805902920daa06bc0b300d6026c130406b81660c9c035809b019e49e41e98a3903ea3482067c5b9018b1b7437040b3864e02cc20283ce81670c9c1b8806b013602cc90c909b28a60c2c3348059048e01c40fe90730ff607d4a3785b90bc60312059c3cb216902662e481c0811b166c96a408b80ca0e22035c24f127901961cd839d00a1012e3b880eb0e8a41ac032809b287a1e2c88b86590cbe1a3c03585b92a7e022c04e834d09ce138421180cf0a72012a045c1770f2617542708a0c80d7019404d91170b160232032d06b00ca022c347878b0e0e0264002806b0e0a1d140b4811a80d72e441278a6d0e721d141c7857500d60c7477e88c1068e40d47d2820d06e60c045338169065a55c204cc06501d61d1421a85b8811701941748a6d0e3e41ac3a2838f0132022c35986ab0d4a042c533408b8166434c83587390e8a022c55d8a9d0d0610ac0718603018e2b442d185a1155a49b456240b3a1a641ac39c874515be2a6c352867d069a4e0c30180c724da2b0c2d08ace813301941748a6d20d60e3c54380990b2e2b3a04cc71f0e720264352808a81330dec543408b8c220b4a032c06501160264543906b01d61a3c3a286e50dce1adc12989590db9026683580eb0e8a026434785b90dce094c22b409980ca022e00280d7013901960328a6d0e3e41ac3a2838f21be1a7415182a514ea022c1318a6717a61acc200809901fe434c63380b281330b9455d406581d61d141258065215e0f62032d06b0496083434e878f00ca160401281db0ee21d143c98c6718b202cc005826d01320dea075c0f102e61d143c9838f01d603ec1d492f3222a092c8628a8910822a34a6083b481f71e4c0788a8501d6168c53f943d071e0e6c07d94c101ea05f418580d113aa43f207dca810e3a2a34b00809d081a23cc301885681e31ce408181051a9205cc8508745071e2a449958b1b0e3203540788337064a043c1eb90fb003a342c9279459151203ec4208a8c821f1c6447d88ff04ee000454387390e8a0e3c00292c9021e273c3a7874d0aba157c301823d10e63b6c820410f91861e9c9338a80820b) (ReplayFast.packedGroup 6 0x57dc114832521d9002e01980090016009c076932b0079012e3cd804a80930534019d32f0066002432a403380122cfc00f8ca9007200cc0688a630b1500ce018803b00bd009e0198053004e041c6ba804880a7014c0138055003d014e01982c9003d00ce00486e1006200249978053006600ec17380b30aea01842cb859d00b61e0464f4061806200ec0708d05042a02ea02fc0790b2e016a029c0090189012e004835a8067007c04d80091425009e01980270096007c018800b00760adc1b495ea809700ec01880330c76007c3b8805f0679009e0198027009600c4035803b001218ec1328049a4ba007a013c031006600ec004802705ce1b72013c0490066002c0138b66809300c4019806b00121dc417986dc806700040198031001612740188009148230ca019c05300c2012401940618062002c01d821d02f600460088af480a700ec0198dbb006200240298a411359014e0048a4120be2cfa024c03b1b762602019c053001600ec019817b009201849978b0c80c3002401d8597160100ce00f803300162d9c1ac80310076002402d8c210d8e018c04c4053801200ec57a8031176a0bbc58b8bad175e1b1c2cb8bba8093007c0058b67011e0d8c13e4033811e002a013c72d006200ec3b8863b291a03cc029869b222e09e43b280a7004d00c6468800b005e026c030803300621d14347803b00121dc4370859d2b22026435d814d042a0d3c0da8049019202042c54061801600bc03a8069006600c401d80090ee22c3461680bf066205345dd8c0f0a0e146412d83df0b061c7406c83ff0516537c23294e310c606240308be880eb0264034c009023a00c2019c031001200cc08e8099006600246168031181e160c03485e704ad01a60048b6500621d14347803b029a550c8c486bb0312002c017809b0ee2008c1a79343042100ce018803300d21d1400486e10b2e2eb2019c03100661d142cb804a806700c400487452a8600c403e809900122d9403380310012002c01d8033253a01d45788b330b16028c60085831ce101d6005800900761b4494e8739130605e42c5802318024d0c2c181de806700c439c800900162d943a2803b00ea1b4403e95431802167404c8067074600ccab892df11c61bf4a9092d917dd00ce0058009005e01a404d803b0ee2082c8c08ab505aa0c940d58091006501f63a2804a80eb002401887450b2e1b82034c0d7001500c603e803111a23152018d32f003e1224018807500fa01a40448d5880eb006c03a4069803e00c404d803b1dda1fcc0344031803e1224004803124b90226510800911d501f63c9800906b601f40048a210b161aec01d9573125a020203ec0091b4e30d2005c00b150901e601d80e08017002c997891c80e30c3403e406b80764f62013c03b0012009a034c03b0ee227a4315807e80ab1dc4356833080970024370403ba87a007e00f843a804b00b40128046804f357415c401f866e00bc0048a87066e007c654802f0675007e0048337005e2a1c3188337085100461778b1680172a1c004d32f0022161c869807900d600ec0388027003e1ce40348a6d1512002c1f88a65001207ac54685b50a960d22005c77107ea002c1908a8d05aa086200fc0110b0e0254035803b151e048477f4011807600bc0448095004e00ec035805500f201c43b68a6d150229f45448a8f0a1616f4341842b0e72012c0028011003e0ce4a72892a802300145368055013e0d1c7cb861d1fce004439c8092813f3b9462c804b087a0044778409580760a12049cdcd067e0d1ca328f9711861874aab874e811300ec07f803b07ea0c0c01d8089005e29d2044c071007601e41c8848b0a16009c03580550eda00bc0788a89151e0c642de85a10e721ee440b8a8312122234a98814d0a96177c53392bb29ea2a2a03cc03b085101ae0348e690ad202542dc4069805e00ee03880270b5250f4ae2809f00d616e494e81cf039a033c0348079077a227c1a2803b0c060abc23781a709c6022458685a315f1022643e808917d22f645d28be50d4a05ec40081148113028c0448bf903d20dfc73740899812249c61e40798b52027c03585b9019e01a4a1e95c5253a06fc03880270ee20c94011814d06624d0c05085471236141c03b847d089e10fc225887d0112580445180b102f257dc0d181a5025616140a1838305ba024c440888500f2083c350889d0fd217bc0ce8b0501462f8a058c255093a0d4c7a24089829a151c19285b90046028423e8077039e1a3c37380b7061501ae2a5806b013e5714a1e8071004e2fa46218c0f085602c2035c0390b66027cae2943d013601c401385a10b46022405a859501722f6c5eb8a6117ce01ac5d283df02f60c9410a8b1d01ba279c5f240b9804e5714a1e8595013e01c42158c1517e61f9461d86ab03d22ec4035c8650dd201ac94a40898b4616845ec8afb01122ffc5f58ba90fca07a43558c06816b00e42d9854b2b8a50f403880270a1602d457b8be117b62f5c393868514c21f942908be717c621a4303920c816b01c428580390b66152c04f943d004e02c45818c1503ca29844278c3f10ce1c7429040b18a161c9c511852102f205ec434929515ea21440f2409fab8a01c40138a9314fa2a2454087270a1610ac04f854b0732148430185a31cd221a444f8a7f0fca21d454785df1515027e2dc95c51502)) (q (ReplayFast.packedGroup 6 0x19c40228093055603cc4df401d8012007499785a9033e0534028802f064a015c00b94f30ff61f9421885b924f20c6c04740518a8e0be42a4401da65e16a40cf814d005e0c9404d839f24b61d7ca11801729e601b424b400b805e43eca3f80bf2b1a016c03885a101c1002662e8009005e002c008c0c505f20cc2005c02f057a4972004c0110cc242d400580a90011002e0088661216a05b432e801d21422d946a481c3005e0c941a580050012471c046800b034a075a008c16d003a0594008401d82da2d946a481c3214200bc1cf801d003e50fc2bc4011805e018c8508b651a92070c0288325000a426400881a5238e0aa400580830ce20d2a036c1f903b200441c5406396ca352485081c3005e426420280891a16007a02fc0150a8500867af807c802702147428f0d1fba3b3a005ca07032239da003c05f07762a1405f80130016008454787390f2629d454085a314fe085453384612b26001c03181448027002c05a8a9280170eec05f801300164cbc072806d07710396009800d0015004e05f932f152629d402f8a8f00261f941dc407580ea3c7c297902081b70054062409d8152036a008c0e5081a101404e8011000103961d5801e80eb14b479140558d9a01d2029c05300a901360268054806300c402a40718d9a01c2010c02100a9006600c805480b71b3402d40db81b60152060c0c100a9016602c805481c31b3407040dfa1de015206eccf900a9035e22b805481a714dc02a40d18cce0152067c5d700a9032e44c8054819313c402a40838d9a020a063c2c700a902ee366960081731b34a2340b7a20a015205ac8d100a902ce366930c8163177402a40a98d260152051c6cd0d950276366830c812b1b34189409186120152046c6cd0c8502263728054810f1b7c02a407d8dce015203dd58d14ce2cc405f808d033d01d60518054802f010400b403d881a00f202bc16f00ad01ce129809080ab302402a85a9265e0b3202ac055265e314202acc2700aa168c5fb406d8ad229840e78027056501565468793033e01540208215176a2374596406391c20ecc491403d8f3616a4017819f064a43cc01e905f21da00d40658221031e4162029c537064500de19a813721f900d60318035006e073c032800a806f16a42b38095077500d601a90fb00e500d603180350ae2073c0c64035a65e018c2d4803501ea07142b3806c806b01d4997807300c616cc0ba86e7006a00dc1d4897300a601be2d482a10ace067a029c0c7206100de1cd824500e600bc0298267080a43540d180e4806b01d403180730b6605d403d807700de09141cd802f0bfe17f432c8669035a00dc01a80bf074101ee997807500c601cc2d48175075201ec36080e3045a159c0cf834c80f7018c2fd847b054101d603980630b66120c10d875b04a62b540dd809106ae39f40718dc51d36190c34c82a70ce252c2039c073017e007a039c073080a007a039c0630f3616a4036c19f0775018e59a9543073e02fc00540578496216a026c0f501da14ca00dc1f90035010605f819e807f026c15a837905b5006e28c810d00ad003604d925d073e0c9400d8439001a385a010c01f004229d4044803189ca026c00c925d064a0e7c02184388043017c01f8041004201342728a7d151200c40e68274806301845328031150246fc50e8a6c808300fc2dc857304ea007a010c72f004100fe53f83bd150623442d28a928043013427285dd007e18ac8cf847f0ebe008490982ba806b014c043800480272a2c33d86a50e321dac2df8609002622bc46a88e32096087c3bd8a112b5e0ba41d783ff14ce1edc26895a914fd004e304867b0d4a1ce438c888711362224a8394ed14a21ec4a80823108d2058c1c7804100c61044009807b07ae0f7401a80e914da512c47c832511de471c48b40638e322224a80838f1136541c10786090d4a1dac1ff838b029a2a0c29583ad07cd010638c88892a020e3c44d9507041e182433d87390d4a1dac7b78d4707fe0eb41c5852b029a2a0a019c06d167e073c0208a2f0066018ca8e8075013901b6020879b00e501063cd8099008100ee597932f005e01b466d8bb700fa31541e4803a80db1b3403640a7845202a2051ccd902ae164c10e40758a6e0c440f64033806601d4002409f87ee486204bc5ab04210256097819e8127197433882a4810f021c53a4091890605dc028400980120422044c009012d021e004845281030024896407d8012037a03cc009065101d6004856e80d700247fb406980123a8a031c00907a1018600483fa80bf0024548405d8012163202ac009189d014e00483f8809700242c840398012163a00cc01900960c940a0917f081a00e2025d25d00320e7c0258e3905260b1c2bb404b80320d8c2134019a4ba0e7c192836f02e20f8c293804b025a059400c404b873e0c941b78171057a199434983610aed00e6192839f0712026c01c87fb0bae1adc2938763009638e4149941c809711ec9af404980120f8201dc00918a500e6197950a806700241fe403189360a12013c567089621acafc401f801203f2005c009005e0fe402e80048013002c00f80090b1600e2005c01f00160fbc04d91168017009c207800a804f009c00480311a9200ecb008001006626b40438cc880671034005c049006600c400480271a9200ecb00801f009656a43f2800b037a) (q (ReplayFast.packedGroup 5 0x22f492e400f801e0024017809b051201740178325000a002400e800d16ca44fc00180611f7a06940d081a321320e340be80e324ae3b54027807506ed0036008800f00122d940018005005e026c19b8015001a019c02e82891dfe029481782830ab200ea008c02f167e0034370400f800600143858c63167e053402f40098012000c00280db00121b84997809880134cbc002802f01360e7c0218099167d000e001802f000a00240308011034a0c9401880611a922d9400c816d2142070c00740198dc201846a48b6500320076aba806a8033003c5d993a1012d00460088d4916ca4d8c00c800f195e4262007c0a9001d0066aba9098802302a46a48b65029a059c00c90a10386003e069905b013900260018005005e0c9404f840500120e7c98a917f22124284034951d0666033c0654009800600bc04f90f5277e101400280bf0eea2d9489f8033034206040048a5f275a0d6402e8fa10179002600180bf080a037c01981a3005e027c6a48009001e01ec11380a6801f00dc32a4009800602fc20280df006606845b2802f013e00b422e80090716088411380c901ba1952004c065009a1952001c003080a02fc017877501360024007839f027e02c412e8fa0801f000c005c0bf0015002600180bf000a00bc004800b8aea0312004c40507da1dd403f4003800a00bc192809b00c200241cf8019029a1144a799151019e0174afb800303690026017800918ba0042004c005005e0c940628009001601ac02e95548017031c8ec4009818a0014030802f064a0a4c040809106de5554039839d2abe0344060804a800b00bc00491bf001e0014062800b001e00bc192800906da2d940be801d01a642d200ec02f064a00241b6800f073a0dc41258b65038605f40058053003d002e002800f005e0c94004837106da092c1ce91bf00161b8400f82050dba2d940be81c301720332002c02f064a00241b8836d006a0074005801f000a178c1028295016639040ca8eda803b00bc192800906da00d41b8824b237e001408985e300b2012438080a9040a035a007c02f064a00241b685a9265e067c020800f0ace0194017836d006a178c309801f002f02bc01c400fa65e16a40cf814d008200bc192800906e2008c82c80450a8e145c00f8205004a011c4b585b50072043434f80ad098d002600485a9265e067c0078023268616e2007c009001e4cbc2d4819f029a014415e817124f21974332812d007a00a400e8017092e021a00ec009265e16a40cf82bd0cca197493c8567001e0534017803500ca06d40778088801f002499785a9033e05340288041005e0c9400f82ed003a003c170839d0cba) (ReplayFast.packedGroup 4 0x1c0028001265e16a40208061033e0534017832500120cc428c851705a2000c2a385b9039e028403b802708fa113c23c85b5007200349a3801b00150036000932f0b52067c0a68547005e0c9419885190b7202842da8039089e11f401380050082018428b82d10532060c136807d007a028a005c00500024cbc2d4804100c21a7c017809b05fa4d1c4ec803d012a02da001c00500024cbc2d4804100c2067c017800906621464001814d064a14e42b3856b0142022c06c800b1d1a00fc06180ab01aa14a42d485b700723eb404284a1002647747e78f87059e2172005c001265e16a40cf802f00120cc428c814d00820c942b380a10ad6022c0028061053e0a4c0fc818f018603da004c02f000a000499785a9033e01040308003029a0c9438580450a9200241b7806b29e6454414981ff00de008403c84968013000499785a9033e05340228567005e00140208061000600d40328d691b32064c70b80171a6d000e13b814d0a520c9404d833706c60d6402894f322a2000c02281710ace04b4015802901f2125ca198df91af236bc6e88e1b027a08dc2e587d90ff207ca001c2bd051216e2000c009017e101401781d30012002c00180092b1a02fc017800507da352405d800100aa430c32a4009805e00245b2800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33509 : (runProg 6 (evenMask 217) (s33509,get4 s33509 0) p33509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h79 h91 h96 h104 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33509 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z903,(R Z4554 u106 106),Z903,Z903⟩,⟨Z1568,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1568,Z1568⟩,⟨(R Z2665 u123 123),(R (R Z6652 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u1 Z181 1),Z3738,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1093,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1093,Z1093⟩,⟨(R u68 Z1860 68),Z5703,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R Z6940 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1212,(R (R Z5120 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2054,(R Z5831 u109 109),Z2054,Z2054⟩,⟨(R u121 Z2931 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4381 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 Z1381 91),(R Z5379 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2308 47),(R Z6278 u46 46),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R Z3183 u46 46),(R (R Z7482 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,(R (R Z7826 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u91 Z954 91),Z4614,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1703 65),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2697,(R Z6725 u104 104),Z2697,Z2697⟩⟩,⟨⟨Z243,Z3801,Z243,Z243⟩,⟨Z1122,(R Z4848 u78 78),Z1122,Z1122⟩,⟨Z1924,(R Z5730 u109 109),Z1924,Z1924⟩,⟨Z2806,(R (R Z7015 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z459,(R Z4042 u78 78),Z459,Z459⟩,⟨(R u57 Z1254 57),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),Z5966,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2951 57),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4435 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u91 Z1429 91),Z5414,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 Z2413 47),Z6364,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3319,(R (R Z7551 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z4670,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,(R (R Z5641 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2717,Z6781,Z2717,Z2717⟩⟩,⟨⟨(R Z306 u15 15),Z3858,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1151,(R (R Z4868 u78 78) u109 109),Z1151,Z1151⟩,⟨Z1970,(R (R Z5764 u106 106) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2844 117),Z7068,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4204 u32 32) u96 96),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1299,(R Z5277 u109 109),Z1299,Z1299⟩,⟨(R (R Z2236 u111 111) u123 123),Z6062,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3011 57),(R (R Z7369 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z771,(R (R Z4453 u32 32) u96 96),Z771,Z771⟩,⟨Z1474,Z5533,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,Z7641,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1039 53),Z4730,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1817,(R Z5665 u106 106),Z1817,Z1817⟩,⟨(R u117 Z2741 117),(R Z6844 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,(R Z4891 u78 78),Z1178,Z1178⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5794 u109 109),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2907 u128 128),Z7123,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4274 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1330,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1330,Z1330⟩,⟨Z2264,(R Z6154 u46 46),Z2264,Z2264⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7428 u104 104),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z859,Z4492,Z859,Z859⟩,⟨Z1509,(R (R Z5592 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2609,(R (R Z6566 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3446,(R (R Z7687 u64 64) u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R (R Z7796 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z913,(R Z4566 u106 106),Z913,Z913⟩,⟨(R u79 Z1593 79),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2671,(R Z6673 u46 46),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z206 65),Z3757,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1103,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨(R u53 Z1877 53),(R Z5711 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2762 53),(R Z6965 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4010 u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R (R Z5124 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u57 Z2086 57),(R Z5837 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),Z7197,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z654,Z4405,Z654,Z654⟩,⟨(R (R u91 Z1391 91) u123 123),Z5389,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6302,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3205 u128 128),Z7501,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u65 Z31 65)⟩,⟨Z966,(R Z4626 u109 109),Z966,Z966⟩,⟨Z1726,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1726,Z1726⟩,⟨Z2701,Z6734,Z2701,Z2701⟩⟩,⟨⟨Z251,Z3823,Z251,Z251⟩,⟨Z1126,(R Z4852 u78 78),Z1126,Z1126⟩,⟨Z1937,Z5737,Z1937,Z1937⟩,⟨(R u53 Z2810 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z466,(R (R Z4137 u32 32) u96 96),Z466,Z466⟩,⟨(R u121 Z1270 121),(R (R Z5241 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z7297,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1446 u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2454,Z6382,Z2454,Z2454⟩,⟨Z3333,(R (R Z7566 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3647,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),Z4679,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1790,(R (R Z5645 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u53 Z2724 53),(R Z6789 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3862,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1158,(R Z4874 u78 78),Z1158,Z1158⟩,⟨(R Z1974 u104 104),(R Z5773 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2848 117),Z7077,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z532 79),Z4226,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1311,(R Z5288 u109 109),Z1311,Z1311⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z6100 u64 64) u128 128),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3072,(R (R Z7384 u46 46) u104 104),Z3072,Z3072⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4461 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1481,(R Z5547 u106 106),Z1481,Z1481⟩,⟨Z2560,(R Z6520 u46 46),Z2560,Z2560⟩,⟨Z3390,(R (R Z7659 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3712,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R Z4775 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1827 4),Z5678,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),Z6861,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3911,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,(R Z4898 u78 78),Z1182,Z1182⟩,⟨(R (R Z2028 u104 104) u111 111),Z5802,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2911 u104 104) u128 128),Z7135,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4290,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1335,(R (R Z5348 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2274,(R (R Z6168 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7439,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z879,(R Z4514 u106 106),Z879,Z879⟩,⟨Z1519,(R (R Z5597 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2623,Z6594,Z2623,Z2623⟩,⟨Z3458,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7803 u104 104),(R u1 Z18 1)⟩,⟨Z924,(R Z4579 u106 106),Z924,Z924⟩,⟨(R u79 Z1599 79),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2677,(R (R Z6688 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z213 65),Z3778,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1110,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨(R u53 Z1888 53),Z5719,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2782 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4020 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u96 96),Z5163,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2095 57),Z5844,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),(R (R Z7226 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z660,(R (R Z4426 u32 32) u96 96),Z660,Z660⟩,⟨Z1409,Z5398,Z1409,Z1409⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6334 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3209,Z7510,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R (R Z7851 u46 46) u64 64) u128 128),Z35⟩,⟨(R u4 Z978 4),(R Z4638 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1744,(R (R Z5633 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2706,(R Z6744 u46 46),Z2706,Z2706⟩⟩,⟨⟨(R Z275 u78 78),Z3829,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1130,(R (R Z4859 u78 78) u106 106),Z1130,Z1130⟩,⟨(R Z1949 u46 46),Z5749,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2820 53),Z7043,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4162,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5246 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,(R Z6014 u46 46),Z2198,Z2198⟩,⟨(R u121 Z2976 121),Z7338,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4443 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1450,(R (R Z5515 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2472,Z6402,Z2472,Z2472⟩,⟨Z3352,Z7586,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z4692,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1802,(R (R Z5649 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2731 53),Z6795,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3874,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1163,(R (R Z4879 u78 78) u109 109),Z1163,Z1163⟩,⟨(R u47 Z1979 47),(R Z5783 u106 106),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨Z2869,Z7083,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z548 4),Z4257,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,Z5303,Z1317,Z1317⟩,⟨Z2246,Z6126,Z2246,Z2246⟩,⟨Z3076,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4467 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1497,Z5558,Z1497,Z1497⟩,⟨Z2582,(R (R Z6532 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3422,(R (R Z7666 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3725,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R Z4792 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),Z5687,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),(R Z6874 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3982 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1189,(R Z5065 u109 109),Z1189,Z1189⟩,⟨Z2036,Z5813,Z2036,Z2036⟩,⟨(R u57 Z2918 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4302,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1339,Z5352,Z1339,Z1339⟩,⟨Z2285,(R Z6218 u46 46),Z2285,Z2285⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7451,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z888,Z4526,Z888,Z888⟩,⟨Z1535,(R (R Z5601 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2639,Z6610,Z2639,Z2639⟩,⟨Z3472,(R (R Z7740 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u91 Z945 91),Z4600,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u65 Z1692 65),(R (R Z5621 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,(R (R Z6710 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨Z225,Z3786,Z225,Z225⟩,⟨Z1116,(R Z4842 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1907 117),Z5724,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z440,(R Z4026 u78 78),Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5225 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5865,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),(R Z7253 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,(R (R (R Z4431 u32 32) u96 96) u106 106),Z669,Z669⟩,⟨(R Z1420 u32 32),Z5408,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2406 47),(R (R Z6348 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7527 u46 46),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3632,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z4650,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1762 u106 106),(R (R Z5637 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2713,Z6764,Z2713,Z2713⟩⟩,⟨⟨Z281,Z3837,Z281,Z281⟩,⟨Z1137,(R (R Z4863 u78 78) u106 106),Z1137,Z1137⟩,⟨Z1959,(R Z5754 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2834 117),Z7053,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4188,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1289,(R Z5260 u109 109),Z1289,Z1289⟩,⟨Z2217,Z6030,Z2217,Z2217⟩,⟨(R u57 Z3000 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4447 u32 32) u96 96),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1470,(R (R Z5519 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z6446 u64 64) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3359,(R (R Z7604 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3689,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),Z4706,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1813,Z5654,Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R Z6823 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3878,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1174,(R Z4885 u78 78),Z1174,Z1174⟩,⟨(R u47 Z1995 47),(R Z5789 u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2883 u64 64),(R Z7103 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4264 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1326,(R (R Z5340 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2254,Z6142,Z2254,Z2254⟩,⟨Z3094,(R Z7407 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z840 65),Z4478,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1505,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨Z2602,Z6550,Z2602,Z2602⟩,⟨Z3428,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3732,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1082,(R Z4823 u78 78),Z1082,Z1082⟩,⟨(R u68 Z1848 68),Z5698,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z387,(R Z3993 u78 78),Z387,Z387⟩,⟨(R Z1203 u32 32),(R (R Z5116 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2047,(R Z5823 u109 109),Z2047,Z2047⟩,⟨(R u57 Z2926 57),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z599,(R (R Z4369 u32 32) u96 96),Z599,Z599⟩,⟨(R u91 Z1372 91),Z5372,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2291 u106 106),(R (R Z6232 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7473 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z895,Z4534,Z895,Z895⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5605 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2658,(R (R Z6628 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3495,(R (R Z7753 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R (R Z7768 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z905,(R (R Z4557 u106 106) u109 109),Z905,Z905⟩,⟨(R u91 Z1590 91),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2666,(R Z6654 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z182 1),Z3739,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1098,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨(R u68 Z1864 68),Z5704,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),(R Z6942 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4002 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1215,(R (R Z5121 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2055,(R Z5833 u109 109),Z2055,Z2055⟩,⟨(R u121 Z2932 121),(R Z7184 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4397,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 Z1384 91),(R Z5381 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2310 47),(R Z6280 u46 46),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3202,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3583,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z956,Z4616,Z956,Z956⟩,⟨Z1706,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1706,Z1706⟩,⟨Z2698,(R (R Z6730 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨Z248,Z3805,Z248,Z248⟩,⟨Z1123,(R (R Z4849 u78 78) u106 106),Z1123,Z1123⟩,⟨Z1925,(R Z5731 u109 109),Z1925,Z1925⟩,⟨(R u53 Z2807 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z461,(R Z4046 u78 78),Z461,Z461⟩,⟨(R Z1256 u27 27),(R (R Z5238 u32 32) u96 96),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2159 u46 46),Z5970,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2952 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4436 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 Z1430 91),Z5416,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2415 47),Z6370,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3321,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3642,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z4674,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,(R (R Z5642 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2718,Z6782,Z2718,Z2718⟩⟩,⟨⟨(R u79 Z309 79),Z3859,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1153,(R Z4870 u78 78),Z1153,Z1153⟩,⟨(R Z1971 u104 104),(R (R Z5767 u106 106) u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2845 117),Z7070,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z526 79),Z4206,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1300,Z5281,Z1300,Z1300⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6077 u104 104),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3013 57),(R Z7373 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z773,(R (R Z4454 u32 32) u96 96),Z773,Z773⟩,⟨Z1475,(R Z5534 u109 109),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,(R (R Z7642 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3707,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),Z4732,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6846,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3883,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,(R Z4893 u78 78),Z1179,Z1179⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5795 u109 109),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2908 u104 104),(R Z7124 u46 46),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4275 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1331,(R (R Z5345 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2267,(R Z6156 u46 46),Z2267,Z2267⟩,⟨(R Z3102 u123 123),(R Z7430 u46 46),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z864,Z4494,Z864,Z864⟩,⟨Z1510,(R (R Z5593 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2610,(R (R Z6568 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3451,(R Z7693 u46 46),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,(R Z7797 u104 104),(R u1 Z13 1)⟩,⟨Z914,(R Z4570 u106 106),Z914,Z914⟩,⟨(R u79 Z1595 79),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2672,(R Z6674 u46 46),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z207 65),Z3763,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1104,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨(R u53 Z1879 53),(R Z5716 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4011 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),(R (R Z5125 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2089 57),Z5838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),(R Z7198 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z655,Z4418,Z655,Z655⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5390 u109 109),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6310,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3206 u128 128),Z7504,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u65 Z32 65)⟩,⟨Z970,(R Z4628 u109 109),Z970,Z970⟩,⟨Z1729,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1729,Z1729⟩,⟨Z2703,Z6736,Z2703,Z2703⟩⟩,⟨⟨Z257,Z3826,Z257,Z257⟩,⟨Z1127,(R Z4853 u78 78),Z1127,Z1127⟩,⟨(R Z1945 u46 46),Z5738,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4138 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z5242 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z5990,Z2191,Z2191⟩,⟨(R u57 Z2956 57),(R Z7303 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1447,(R (R Z5512 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u47 Z2459 47),Z6394,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3337,Z7567,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z4682,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1796,(R (R Z5646 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u53 Z2725 53),Z6791,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3866,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1160,(R Z4875 u78 78),Z1160,Z1160⟩,⟨Z1975,(R Z5776 u106 106),Z1975,Z1975⟩,⟨Z2857,(R Z7078 u46 46),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z535 91),Z4238,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1313,(R Z5289 u109 109),Z1313,Z1313⟩,⟨Z2242,Z6106,Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R (R (R Z7387 u64 64) u104 104) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4462 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1487,(R Z5551 u109 109),Z1487,Z1487⟩,⟨Z2576,Z6526,Z2576,Z2576⟩,⟨Z3412,Z7662,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3713,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),(R Z4778 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1828 4),(R Z5682 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3922 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1183,(R Z4900 u78 78),Z1183,Z1183⟩,⟨(R Z2029 u111 111),Z5804,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2914 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4291,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1336,(R (R Z5349 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2275,Z6190,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7440 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z882,Z4518,Z882,Z882⟩,⟨Z1520,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1520,Z1520⟩,⟨Z2634,(R (R Z6598 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3469,(R (R Z7726 u64 64) u128 128),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R Z7806 u104 104),(R u65 Z20 65)⟩,⟨(R Z938 u27 27),(R Z4586 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1659,(R (R Z5618 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2678,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z214 65),Z3780,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1113,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨(R u53 Z1891 53),Z5721,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2783 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4022 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1233 u96 96),Z5164,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2100 57),Z5847,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2944 121),(R Z7234 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z663,(R (R Z4428 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1415 u27 27) u32 32),Z5403,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 Z2402 47),(R Z6336 u46 46),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3211,(R (R Z7511 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3596,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z4642 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1750,(R (R Z5634 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2707,Z6746,Z2707,Z2707⟩⟩,⟨⟨(R Z276 u78 78),Z3830,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1132,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1132,Z1132⟩,⟨(R Z1950 u46 46),Z5751,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2821 53),Z7048,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4166,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R Z5250 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2200 47),Z6022,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 Z2977 121),(R Z7339 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4444 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1453,(R (R Z5516 u32 32) u96 96),Z1453,Z1453⟩,⟨Z2493,(R Z6425 u104 104),Z2493,Z2493⟩,⟨Z3353,(R (R Z7587 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3677,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),Z4694,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1803,(R (R Z5650 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u53 Z2732 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z330,Z3875,Z330,Z330⟩,⟨Z1164,(R (R Z4882 u78 78) u109 109),Z1164,Z1164⟩,⟨(R u47 Z1982 47),(R Z5785 u106 106),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2878,Z7087,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4261 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1319,Z5305,Z1319,Z1319⟩,⟨Z2248,Z6129,Z2248,Z2248⟩,⟨(R Z3078 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4468 u32 32) u96 96),Z811,Z811⟩,⟨Z1498,(R Z5560 u109 109),Z1498,Z1498⟩,⟨Z2585,Z6538,Z2585,Z2585⟩,⟨Z3424,Z7671,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3726,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R Z4793 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),Z5693,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3984 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1192,(R (R Z5075 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2038,Z5815,Z2038,Z2038⟩,⟨(R u57 Z2920 57),(R Z7154 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4303,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1340,(R Z5363 u106 106),Z1340,Z1340⟩,⟨Z2287,(R Z6220 u46 46),Z2287,Z2287⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7452 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z890,Z4528,Z890,Z890⟩,⟨Z1544,(R (R Z5602 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2645,Z6622,Z2645,Z2645⟩,⟨Z3475,Z7746,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7817 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u91 Z948 91),Z4604,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1694 65),(R (R Z5622 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2693,(R (R Z6712 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z228,Z3787,Z228,Z228⟩,⟨Z1117,(R Z4843 u78 78),Z1117,Z1117⟩,⟨(R u117 Z1909 117),(R Z5725 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),Z7009,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z446,(R Z4030 u78 78),Z446,Z446⟩,⟨(R u57 Z1244 57),Z5233,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5871,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2948 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u91 Z1422 91),Z5409,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2407 47),Z6354,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z7530 u64 64) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z4652,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1763 u106 106),(R (R Z5638 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2714,Z6769,Z2714,Z2714⟩⟩,⟨⟨(R Z302 u15 15),Z3839,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1140,(R (R Z4864 u78 78) u106 106),Z1140,Z1140⟩,⟨Z1967,(R Z5757 u106 106),Z1967,Z1967⟩,⟨(R u117 Z2835 117),Z7058,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4190,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1290,Z5261,Z1290,Z1290⟩,⟨Z2219,Z6034,Z2219,Z2219⟩,⟨(R u57 Z3001 57),Z7353,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z4448 u32 32) u96 96),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1471,(R (R Z5520 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2507,(R Z6470 u104 104),Z2507,Z2507⟩,⟨Z3372,Z7610,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3690,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1032 53),Z4718,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1814,Z5657,Z1814,Z1814⟩,⟨(R u117 Z2738 117),(R Z6825 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3879,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1175,(R Z4888 u78 78),Z1175,Z1175⟩,⟨Z2000,(R Z5790 u109 109),Z2000,Z2000⟩,⟨Z2892,Z7108,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z560 4),Z4266,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1327,(R (R Z5341 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2258,(R Z6145 u104 104),Z2258,Z2258⟩,⟨Z3098,(R Z7419 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z843 65),(R Z4482 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1506,(R (R Z5589 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2606,(R Z6554 u46 46),Z2606,Z2606⟩,⟨Z3430,(R (R Z7681 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z175,Z3733,Z175,Z175⟩,⟨Z1087,(R Z4825 u78 78),Z1087,Z1087⟩,⟨(R u68 Z1853 68),Z5699,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2051,(R Z5824 u109 109),Z2051,Z2051⟩,⟨(R u57 Z2927 57),(R Z7163 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z609,(R (R Z4370 u32 32) u96 96),Z609,Z609⟩,⟨(R u91 Z1373 91),(R Z5373 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2292 u106 106),Z6234,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3180 u64 64),(R (R Z7475 u46 46) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z897,Z4538,Z897,Z897⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5606 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2660 u123 123),(R Z6630 u104 104),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3496,(R (R Z7755 u46 46) u104 104),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3527,(R (R (R Z7786 u64 64) u104 104) u128 128),(R u1 Z8 1)⟩,⟨Z908,(R (R Z4558 u106 106) u109 109),Z908,Z908⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2667,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),Z3741,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1100,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1100,Z1100⟩,⟨Z1871,(R Z5708 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4006 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1218,(R (R Z5122 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2056,(R Z5834 u109 109),Z2056,Z2056⟩,⟨(R u121 Z2933 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4398,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5382 u109 109),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2320 u46 46),(R (R Z6290 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3203,(R (R Z7488 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R (R Z7832 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u91 Z958 91),Z4618,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1712,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1712,Z1712⟩,⟨Z2699,Z6732,Z2699,Z2699⟩⟩,⟨⟨Z249,Z3806,Z249,Z249⟩,⟨Z1124,(R Z4850 u78 78),Z1124,Z1124⟩,⟨Z1928,Z5732,Z1928,Z1928⟩,⟨(R u53 Z2808 53),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z462,(R Z4048 u78 78),Z462,Z462⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2161 u46 46),Z5974,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2953 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1435,(R (R Z5509 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u47 Z2418 47),(R Z6377 u104 104),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3323,(R (R Z7560 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3644,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z4676,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,(R (R Z5643 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u53 Z2721 53),Z6783,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z310,Z3860,Z310,Z310⟩,⟨Z1155,(R Z4872 u78 78),Z1155,Z1155⟩,⟨(R Z1972 u104 104),(R Z5769 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2846 117),Z7071,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4214 u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1302,Z5283,Z1302,Z1302⟩,⟨(R Z2239 u123 123),Z6082,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3052,Z7375,Z3052,Z3052⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4457 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1476,Z5536,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6494,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,(R Z7648 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3708,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1822 4),Z5675,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R Z4894 u78 78),Z1180,Z1180⟩,⟨(R Z2026 u104 104),Z5799,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7127 u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4282 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1333,(R (R Z5346 u32 32) u96 96),Z1333,Z1333⟩,⟨Z2268,Z6162,Z2268,Z2268⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7433 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z873,Z4502,Z873,Z873⟩,⟨Z1517,(R (R Z5594 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2611,(R Z6577 u104 104),Z2611,Z2611⟩,⟨Z3454,(R (R Z7696 u64 64) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,Z7801,(R u1 Z14 1)⟩,⟨Z916,(R Z4574 u106 106),Z916,Z916⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2673,Z6682,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z208 65),Z3775,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1105,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1105,Z1105⟩,⟨(R u53 Z1881 53),(R Z5717 u109 109),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2780 117),(R Z6976 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4016 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u96 96),(R (R Z5126 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2091 57),Z5839,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2941 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z657,(R (R Z4421 u32 32) u96 96),Z657,Z657⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5394 u109 109),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6322,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3207 u128 128),(R Z7506 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z4630 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1734,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1734,Z1734⟩,⟨Z2704,Z6738,Z2704,Z2704⟩⟩,⟨⟨Z264,Z3827,Z264,Z264⟩,⟨Z1128,(R Z4855 u78 78),Z1128,Z1128⟩,⟨(R Z1946 u46 46),Z5745,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2818 53),Z7038,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4146,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5243 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u47 Z2194 47),Z6002,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2973 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4441 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1448,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1448,Z1448⟩,⟨(R u47 Z2461 47),(R (R Z6398 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3341,Z7576,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3671,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z4683,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1797,(R (R Z5647 u32 32) u96 96),Z1797,Z1797⟩,⟨(R u53 Z2726 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3868,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1161,(R (R Z4876 u78 78) u109 109),Z1161,Z1161⟩,⟨(R Z1976 u104 104),(R Z5779 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2859,Z7080,Z2859,Z2859⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4242,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1314,(R Z5291 u109 109),Z1314,Z1314⟩,⟨Z2243,Z6110,Z2243,Z2243⟩,⟨(R Z3074 u64 64),(R Z7388 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4464 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1495,Z5553,Z1495,Z1495⟩,⟨Z2579,(R (R Z6529 u64 64) u128 128),Z2579,Z2579⟩,⟨Z3413,(R Z7663 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3718,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1831 4),(R Z5683 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3923 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1185,(R Z4903 u78 78),Z1185,Z1185⟩,⟨Z2032,Z5809,Z2032,Z2032⟩,⟨(R u57 Z2916 57),(R Z7148 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4294,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1337,(R (R Z5350 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2276,Z6206,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7443 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z885,Z4520,Z885,Z885⟩,⟨Z1531,(R (R Z5599 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2635,Z6602,Z2635,Z2635⟩,⟨Z3470,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u65 Z21 65)⟩,⟨Z940,(R Z4590 u109 109),Z940,Z940⟩,⟨(R u1 Z1663 1),(R (R Z5619 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z218 65),Z3782,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1114,(R Z4838 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1900 117),Z5722,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R Z6997 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4023 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1234 u96 96),(R (R Z5195 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2102 57),Z5858,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7237 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z664,(R (R (R Z4429 u32 32) u96 96) u106 106),Z664,Z664⟩,⟨(R Z1418 u27 27),Z5404,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2403 47),Z6342,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3233 u64 64),Z7520,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z4644 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1760 u106 106),(R (R Z5635 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2709,(R (R Z6747 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R Z279 u78 78),Z3833,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1134,(R (R Z4861 u78 78) u106 106),Z1134,Z1134⟩,⟨Z1955,Z5752,Z1955,Z1955⟩,⟨(R u53 Z2822 53),(R Z7049 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z493,Z4178,Z493,Z493⟩,⟨(R u121 Z1280 121),Z5253,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2207 47),(R (R Z6026 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2979 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4445 u32 32) u96 96),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1459,(R (R Z5517 u32 32) u96 96),Z1459,Z1459⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6430,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3355,(R Z7593 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3679,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1018,Z4702,Z1018,Z1018⟩,⟨Z1805,(R (R Z5651 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z6819,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1165,(R Z4883 u78 78),Z1165,Z1165⟩,⟨Z1984,(R Z5786 u106 106),Z1984,Z1984⟩,⟨(R Z2880 u64 64),(R Z7091 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4262 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1320,Z5309,Z1320,Z1320⟩,⟨Z2250,Z6130,Z2250,Z2250⟩,⟨Z3092,Z7400,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z814 1),Z4470,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1499,Z5583,Z1499,Z1499⟩,⟨Z2600,Z6542,Z2600,Z2600⟩,⟨Z3425,(R (R Z7672 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3727,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1070,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨(R u4 Z1837 4),Z5694,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2752 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3985 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1195,(R (R Z5102 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2042,Z5816,Z2042,Z2042⟩,⟨(R u57 Z2921 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4306,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1368 91),Z5364,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2289 u106 106),Z6226,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7467 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z891,Z4530,Z891,Z891⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5603 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2646,Z6623,Z2646,Z2646⟩,⟨Z3488,(R (R Z7747 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R Z7821 u104 104),(R u65 Z25 65)⟩,⟨Z950,Z4606,Z950,Z950⟩,⟨(R u65 Z1698 65),(R (R Z5623 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,Z6716,Z2694,Z2694⟩⟩,⟨⟨Z237,Z3789,Z237,Z237⟩,⟨Z1118,(R Z4845 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1913 117),(R Z5726 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),(R Z7010 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z447,(R Z4034 u78 78),Z447,Z447⟩,⟨(R u57 Z1245 57),(R (R Z5235 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2138,(R (R Z5950 u64 64) u128 128),Z2138,Z2138⟩,⟨(R u57 Z2949 57),(R (R Z7271 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4433 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u91 Z1423 91),Z5411,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2409 47),Z6358,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R (R Z3263 u111 111) u123 123),(R (R Z7538 u64 64) u128 128),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z4654,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1764 u106 106),(R (R Z5639 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2715,(R Z6775 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R Z303 u15 15),Z3840,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1141,(R (R Z4865 u78 78) u106 106),Z1141,Z1141⟩,⟨Z1968,(R Z5758 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2836 117),(R Z7064 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4201 u32 32) u96 96),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1291,Z5266,Z1291,Z1291⟩,⟨Z2224,Z6038,Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R Z7358 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4449 u32 32) u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1472,Z5526,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6474,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),Z4719,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1815,Z5661,Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3880,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R Z4889 u78 78),Z1176,Z1176⟩,⟨Z2016,(R Z5791 u109 109),Z2016,Z2016⟩,⟨Z2898,(R Z7114 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z561 4),Z4270,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1328,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1328,Z1328⟩,⟨Z2259,(R Z6146 u104 104),Z2259,Z2259⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4486,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1507,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1507,Z1507⟩,⟨Z2607,(R Z6556 u46 46),Z2607,Z2607⟩,⟨Z3441,(R Z7683 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3735,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R u68 Z1854 68),Z5700,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z6934,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1209,(R (R Z5118 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2052,(R Z5827 u109 109),Z2052,Z2052⟩,⟨(R u57 Z2928 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4372 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u91 Z1375 91),(R Z5375 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2293,Z6238,Z2293,Z2293⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7478 u64 64) u104 104) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z899,Z4542,Z899,Z899⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2661 u123 123),Z6634,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3498,(R (R (R Z7758 u64 64) u104 104) u128 128),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3530,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z911,(R Z4562 u106 106),Z911,Z911⟩,⟨(R u91 Z1592 91),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2668,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1101,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1101,Z1101⟩,⟨(R u53 Z1874 53),(R Z5710 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4009 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,(R (R Z5123 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2083,(R Z5836 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2934 121),Z7191,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z653,Z4400,Z653,Z653⟩,⟨(R (R u91 Z1390 91) u123 123),Z5387,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2388,Z6298,Z2388,Z2388⟩,⟨Z3204,(R (R Z7500 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,(R Z7835 u104 104),(R u65 Z30 65)⟩,⟨(R u91 Z961 91),(R Z4622 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1718,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1718,Z1718⟩,⟨Z2700,Z6733,Z2700,Z2700⟩⟩,⟨⟨Z250,Z3809,Z250,Z250⟩,⟨Z1125,(R (R Z4851 u78 78) u109 109),Z1125,Z1125⟩,⟨Z1931,Z5735,Z1931,Z1931⟩,⟨(R u53 Z2809 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z464,Z4122,Z464,Z464⟩,⟨(R u121 Z1268 121),(R (R Z5240 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2162 u46 46),Z5981,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2954 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1436,(R (R Z5510 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u47 (R Z2426 u15 15) 47),(R Z6378 u104 104),(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,⟨Z3331,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3645,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),Z4678,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,(R (R Z5644 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R Z6787 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3861,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1157,(R Z4873 u78 78),Z1157,Z1157⟩,⟨(R Z1973 u104 104),(R Z5770 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2847 117),Z7072,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4222 u109 109),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1305,(R Z5285 u109 109),Z1305,Z1305⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z6098 u64 64) u128 128),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3062,(R Z7379 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4458 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1479,Z5540,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6509 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3386,(R (R Z7651 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3710,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1825 4),Z5677,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R Z6859 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3886,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,(R Z4895 u78 78),Z1181,Z1181⟩,⟨(R (R Z2027 u104 104) u111 111),Z5801,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7133 u46 46),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4286,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1334,(R (R Z5347 u32 32) u96 96),Z1334,Z1334⟩,⟨Z2273,(R (R Z6166 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3105,Z7434,Z3105,Z3105⟩⟩,⟨⟨Z875,Z4510,Z875,Z875⟩,⟨Z1518,(R (R Z5595 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2613,(R Z6578 u104 104),Z2613,Z2613⟩,⟨Z3456,(R (R Z7711 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R (R Z7802 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z917,(R Z4578 u106 106),Z917,Z917⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2674,(R (R Z6686 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z212 65),Z3776,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1108,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨(R u53 Z1885 53),Z5718,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),(R Z6978 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4018 u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1231,Z5147,Z1231,Z1231⟩,⟨(R u57 Z2093 57),Z5843,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2942 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z658,(R (R Z4422 u32 32) u96 96),Z658,Z658⟩,⟨Z1394,(R Z5396 u109 109),Z1394,Z1394⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6326 u104 104),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3208 u128 128),(R Z7508 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z4634 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1735,(R (R Z5632 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2705,Z6740,Z2705,Z2705⟩⟩,⟨⟨Z270,Z3828,Z270,Z270⟩,⟨Z1129,(R Z4858 u78 78),Z1129,Z1129⟩,⟨(R Z1948 u46 46),Z5746,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2819 53),Z7042,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4149 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5244 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2196 47),(R Z6006 u104 104),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2974 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4442 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1449,(R (R Z5514 u32 32) u96 96),Z1449,Z1449⟩,⟨(R u47 Z2463 47),(R (R Z6400 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3351,(R (R Z7577 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3674,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z4690,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1799,(R (R Z5648 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u53 Z2728 53),Z6794,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z323,Z3873,Z323,Z323⟩,⟨Z1162,(R (R Z4877 u78 78) u109 109),Z1162,Z1162⟩,⟨Z1977,(R Z5780 u106 106),Z1977,Z1977⟩,⟨Z2865,(R (R Z7081 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨Z546,Z4250,Z546,Z546⟩,⟨Z1316,Z5297,Z1316,Z1316⟩,⟨Z2245,Z6114,Z2245,Z2245⟩,⟨(R Z3075 u64 64),(R (R Z7391 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4466 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1496,Z5557,Z1496,Z1496⟩,⟨Z2581,(R (R Z6530 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3415,Z7665,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3719,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R (R Z4789 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1833 4),(R Z5686 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3977 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1186,(R (R Z5060 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2033,Z5810,Z2033,Z2033⟩,⟨(R u57 Z2917 57),Z7150,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4298,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1338,(R (R Z5351 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2278,Z6214,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7449 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z887,(R Z4522 u109 109),Z887,Z887⟩,⟨Z1533,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1533,Z1533⟩,⟨Z2636,(R Z6606 u104 104),Z2636,Z2636⟩,⟨Z3471,(R (R Z7732 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,Z7810,(R u65 Z22 65)⟩,⟨(R Z942 u27 27),Z4596,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1689 65),(R (R Z5620 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z219 65),Z3784,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1115,(R (R Z4839 u78 78) u106 106),Z1115,Z1115⟩,⟨(R u117 Z1903 117),Z5723,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z436,(R Z4025 u78 78),Z436,Z436⟩,⟨Z1235,(R (R Z5222 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5859,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,(R (R Z7247 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z666,(R (R (R Z4430 u32 32) u96 96) u106 106),Z666,Z666⟩,⟨(R (R Z1419 u27 27) u32 32),Z5405,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u47 Z2404 47),(R (R Z6346 u64 64) u128 128),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R Z7521 u64 64) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z4646 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1761,(R (R Z5636 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2710,(R (R Z6763 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R Z280 u78 78),Z3835,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1135,(R (R Z4862 u78 78) u106 106),Z1135,Z1135⟩,⟨Z1957,(R (R Z5753 u106 106) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2833 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4186,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1288,Z5256,Z1288,Z1288⟩,⟨Z2213,(R (R Z6028 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u121 Z2981 121),(R Z7349 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4446 u32 32) u96 96),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1469,(R (R Z5518 u32 32) u96 96),Z1469,Z1469⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6442,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3357,(R (R Z7596 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3684,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨Z1808,(R (R Z5652 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u53 Z2736 53),Z6821,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1167,(R Z4884 u78 78),Z1167,Z1167⟩,⟨(R u47 Z1986 47),(R Z5787 u106 106),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2881 u64 64),(R (R Z7094 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4263 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1325,(R (R Z5327 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2252,Z6138,Z2252,Z2252⟩,⟨Z3093,Z7401,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z817 1),(R Z4474 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1500,(R (R Z5587 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2601,(R Z6546 u104 104),Z2601,Z2601⟩,⟨Z3427,(R (R Z7674 u46 46) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3729,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,(R Z4820 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1838 4),Z5695,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R (R Z6883 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z384 u104 104),(R Z3986 u78 78),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1198,(R (R Z5115 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2044,(R Z5822 u109 109),Z2044,Z2044⟩,⟨(R u57 Z2922 57),(R (R Z7159 u46 46) u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4310,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1370 91),Z5367,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2290 u106 106),(R (R Z6230 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3158,(R Z7470 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z894,Z4532,Z894,Z894⟩,⟨(R Z1548 u96 96),(R (R Z5604 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2649,(R (R Z6626 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3489,(R Z7750 u46 46),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u65 Z26 65)⟩,⟨(R u91 Z952 91),Z4612,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1700 65),(R (R Z5624 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2696,Z6719,Z2696,Z2696⟩⟩,⟨⟨Z242,Z3791,Z242,Z242⟩,⟨Z1119,(R Z4846 u78 78),Z1119,Z1119⟩,⟨(R Z1919 u109 109),(R Z5728 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2789 117),Z7014,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z453,(R Z4038 u78 78),Z453,Z453⟩,⟨(R u57 Z1253 57),(R (R Z5236 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R u57 Z2950 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4434 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u91 Z1424 91),Z5412,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2412 47),Z6362,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3317,(R (R Z7545 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z4658,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,(R (R Z5640 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2716,(R (R Z6778 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨Z304,Z3854,Z304,Z304⟩,⟨Z1146,(R (R Z4867 u78 78) u106 106),Z1146,Z1146⟩,⟨Z1969,(R Z5760 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2843 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z523,(R (R Z4202 u32 32) u96 96),Z523,Z523⟩,⟨Z1294,Z5267,Z1294,Z1294⟩,⟨Z2230,Z6042,Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R (R Z7361 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,(R (R Z4450 u32 32) u96 96),Z758,Z758⟩,⟨Z1473,Z5530,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6480 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R (R Z7632 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3692,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z4726,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1816,Z5662,Z1816,Z1816⟩,⟨(R u117 Z2740 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,(R Z4890 u78 78),Z1177,Z1177⟩,⟨Z2022,(R Z5792 u109 109),Z2022,Z2022⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7117 u64 64) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4273 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1329,(R (R Z5343 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2261,(R Z6153 u46 46),Z2261,Z2261⟩,⟨(R (R Z3100 u123 123) u128 128),Z7424,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4490,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1508,(R (R Z5591 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2608,Z6562,Z2608,Z2608⟩,⟨Z3443,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3737,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1090,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨(R u68 Z1859 68),Z5702,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),Z6935,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1211,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1211,Z1211⟩,⟨Z2053,(R Z5829 u109 109),Z2053,Z2053⟩,⟨(R u57 Z2929 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4373,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u91 Z1378 91),(R Z5376 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2294 u106 106),Z6254,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7479 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z901,Z4550,Z901,Z901⟩,⟨Z1553,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨(R Z2663 u123 123),(R (R Z6650 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3501,(R (R Z7762 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33509 ok33509)
