import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s24683 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837768495663366196) (lf 155653) (lf 155653)) (node (lf 11745452195) (lf 1026922978078392378) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 990883187016384526) (lf 5302231115) (lf 5302231115)) (lf 15906480301)) (node (node (lf 10403045515) (lf 9060728916) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 119855089664084) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226540220488) (lf 120957017702422) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 1040507)) (node (node (lf 98966248267908) (lf 8412634126500250615852) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622761) (lf 124809334915092) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439179) (lf 999900283084193848) (lf 121510733439179) (lf 121510733439179)) (lf 3211577)) (node (node (lf 3422871587) (lf 1035923579323858990) (lf 3422871587) (lf 3422871587)) (node (lf 175926021652528) (lf 124809469722718) (lf 175926021652528) (lf 175926021652528)) (node (lf 134705543946405) (lf 7231979464182001549372) (lf 134705543946405) (lf 134705543946405)) (lf 3482023))) (node (node (node (lf 1597587) (lf 963872583764852794) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 1035940071327039564) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 6936651393026784149524) (lf 44535388872717) (lf 44535388872717)) (lf 131407076245678)) (node (node (lf 918828891447050372) (lf 119855693824090) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482931) (lf 1026938371106963542) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 8191237156723686408214) (lf 14430134419) (lf 14430134419)) (lf 3416479)) (node (node (lf 10268893333) (lf 963864886713696300) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 1130506870898262042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 120959433703492) (lf 6376087639) (lf 6376087639)) (lf 3522881)) (node (node (lf 6641602578041397330052) (lf 927840486801653812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 747685508469276684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071984270166999238) (lf 990910678028714046) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3359103))) (node (node (node (lf 1171591) (lf 112158508154885) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 963883575726997582) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 6936714443421567451156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007251)) (node (node (lf 3288473613) (lf 8926494832) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593222676) (lf 125352782200932) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 1044923084815794202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 6107389979) (lf 810743598760230958) (lf 6107389979) (lf 6107389979)) (node (lf 499757) (lf 138002669240400) (lf 499757) (lf 499757)) (node (lf 14967054545) (lf 990888686051000356) (lf 14967054545) (lf 14967054545)) (lf 3490133)) (node (node (lf 8486285992611741450374) (lf 1026919679409291316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393167559) (lf 990896381021896716) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 990910679236673616) (lf 892971) (lf 892971)) (lf 981879285692973100))) (node (node (node (lf 1384581) (lf 113258758373454) (lf 1384581) (lf 1384581)) (node (lf 96218744414351) (lf 1026933972255146062) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 990906277163565076) (lf 113813078204559) (lf 113813078204559)) (lf 2007269)) (node (node (lf 12013707411) (lf 783720901484331052) (lf 12013707411) (lf 12013707411)) (node (lf 12819308695) (lf 1022435872064864268) (lf 12819308695) (lf 12819308695)) (node (lf 1549287205854838808) (lf 855774099891798052) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3260711)) (node (node (lf 156134677839884) (lf 981880382318870574) (lf 156134677839884) (lf 156134677839884)) (node (lf 8523341871) (lf 124809335242812) (lf 8523341871) (lf 8523341871)) (node (lf 999920078052524192) (lf 7010609521500759752752) (lf 999920078052524192) (lf 999920078052524192)) (lf 3375461)) (node (node (lf 11879653541) (lf 927843785336537146) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 720660612304289806) (lf 5973286981) (lf 5973286981)) (lf 2056395) (lf 927837189676056622)))) (node (node (node (node (lf 548883) (lf 98964972666932) (lf 548883) (lf 548883)) (node (lf 12550758539) (lf 102262903799866) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 990888684574605326) (lf 6107521035) (lf 6107521035)) (lf 8523751535)) (node (node (lf 13624369291) (lf 1035945570965700694) (lf 13624369291) (lf 13624369291)) (node (lf 91882494582086001678942224) (lf 126451354222676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448525) (lf 8191102048734865047574) (lf 14027448525) (lf 14027448525)) (lf 2056379)) (node (node (lf 10256777027746147745798) (lf 918828890439909420) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 1022408384944848918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 972880884343177276) (lf 122610245066907) (lf 122610245066907)) (lf 3326265)) (node (node (lf 8338730055520019054755) (lf 95665968250926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 990869992742436876) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 990899682778054716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539315))) (node (node (node (lf 172037) (lf 1035930175722176519) (lf 172037) (lf 172037)) (node (lf 130304812916909) (lf 8486466156383682871372) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124496039062568972) (lf 738678309751390228) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 13577312605488510992432)) (node (node (lf 81605370723237347941498886) (lf 119855828156506) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1532083) (lf 117656200806486) (lf 1532083) (lf 1532083)) (node (lf 64327403610181) (lf 990910675344359446) (lf 64327403610181) (lf 64327403610181)) (lf 3178761)) (node (node (lf 10805780629) (lf 981879285223211052) (lf 10805780629) (lf 10805780629)) (node (lf 4094124085) (lf 138003474497562) (lf 4094124085) (lf 4094124085)) (node (lf 69825364418639) (lf 120960239009872) (lf 69825364418639) (lf 69825364418639)) (lf 3162439)) (node (node (lf 25841275035683) (lf 1026919677798547508) (lf 25841275035683) (lf 25841275035683)) (node (lf 8412634141899923931268) (lf 855771899526365196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 990900782826569796) (lf 1908841) (lf 1908841)) (lf 3473791))) (node (node (node (lf 139271) (lf 113258623828046) (lf 139271) (lf 139271)) (node (lf 34637770711055) (lf 113258154065998) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784583) (lf 7010609506107596963860) (lf 52232238784583) (lf 52232238784583)) (lf 2056371)) (node (node (lf 10805715087) (lf 8926511216) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 126452293927014) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 990893083426488346) (lf 118211661586583) (lf 118211661586583)) (lf 3391773)) (node (node (lf 102264984453258) (lf 918829987132964910) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 124809469231198) (lf 68723570810925) (lf 68723570810925)) (node (lf 14966988961) (lf 7010609514903689986084) (lf 14966988961) (lf 14966988961)) (lf 3178841)) (node (node (lf 3825541159) (lf 1035926878798266420) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 990910674673270796) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 1044957174105440350) (lf 811051) (lf 811051)) (lf 1035922481221517356))) (node (node (node (lf 1646737) (lf 117656804573268) (lf 1646737) (lf 1646737)) (node (lf 131403384938639) (lf 113258020077646) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 999920073488187412) (lf 131405532684431) (lf 131405532684431)) (lf 8523800663)) (node (node (lf 14161207443) (lf 8412526040109193527340) (lf 14161207443) (lf 14161207443)) (node (lf 104465954128038) (lf 1130488178395004942) (lf 104465954128038) (lf 104465954128038)) (node (lf 14564384921) (lf 828759099197292592) (lf 14564384921) (lf 14564384921)) (lf 3391789)) (node (node (lf 4228079631) (lf 8043744282121173909550) (lf 4228079631) (lf 4228079631)) (node (lf 8523341883) (lf 1022431477776384068) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 990896383437815856) (lf 1892579) (lf 1892579)) (lf 3506533)) (node (node (lf 15637815465) (lf 1035930175722389562) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 792721504877281294) (lf 7047159881) (lf 7047159881)) (lf 1941613) (lf 963865983540641799)))) (node (node (node (node (lf 1597573) (lf 98964972896308) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 7896134317226884448332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 990896381156114446) (lf 13758980235) (lf 13758980235)) (lf 7449927759)) (node (node (lf 3020038157) (lf 117656066375685) (lf 3020038157) (lf 3020038157)) (node (lf 97318457409680) (lf 8456732756) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027432081) (lf 990893083158052886) (lf 14027432081) (lf 14027432081)) (lf 1711436586065690684)) (node (node (lf 963853893275631750) (lf 927836089694666796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559987) (lf 1022431474689376278) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956933029675162) (lf 882809991307231294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473723)) (node (node (lf 88253503491431971867082756) (lf 837768495059386420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 7231790286609372577804) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 8191246184813662093372) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847))) (node (node (node (lf 1220741) (lf 927853682350473292) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 981896877409255500) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 846764700808478740) (lf 130306155323589) (lf 130306155323589)) (lf 958515)) (node (node (lf 927820697673220230) (lf 125352647884805) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824083) (lf 1035947768579670106) (lf 12550824083) (lf 12550824083)) (node (lf 102762974708232082422267924) (lf 792721505682587674) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3293449)) (node (node (lf 14563942553) (lf 1026915281496997932) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 124806382223408) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070935) (lf 999917875270238296) (lf 14967070935) (lf 14967070935)) (lf 3375437)) (node (node (lf 10847144907794660253702) (lf 8486466143189543338036) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1630279) (lf 999887087602483212) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 990910678431367236) (lf 62129454243881) (lf 62129454243881)) (lf 8926511111))) (node (node (node (lf 598033) (lf 963883579015348302) (lf 598033) (lf 598033)) (node (lf 91277957943850287122137102) (lf 963883577471844430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644899552838074382) (lf 8191201126827155750932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1126034062429536434)) (node (node (lf 11879456909) (lf 8926511228) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 1022399588180606988) (lf 134702322458773) (lf 134702322458773)) (node (lf 972895731106496662) (lf 990900780007997466) (lf 972895731106496662) (lf 972895731106496662)) (lf 3408159)) (node (node (lf 981886983751221386) (lf 918829989817319470) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685099188) (lf 1022413883442593828) (lf 12685099188) (lf 12685099188)) (node (lf 14832836769) (lf 6789194543922755797030) (lf 14832836769) (lf 14832836769)) (lf 3359067)) (node (node (lf 7046766629) (lf 918836584202731578) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 7231790287708884205582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941707) (lf 94566321848325))) (node (node (node (lf 7379454317793767374980) (lf 126452763508820) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 1026938369496236116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 990876590483390486) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2007225)) (node (node (lf 1220629) (lf 7527109346167288709164) (lf 1220629) (lf 1220629)) (node (lf 104465551376534) (lf 1130507969604599822) (lf 104465551376534) (lf 104465551376534)) (node (lf 12765696389844703002698) (lf 972874287273410608) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457327)) (node (node (lf 6375530511) (lf 963865986091106350) (lf 6375530511) (lf 6375530511)) (node (lf 4228358201) (lf 1022439174492110918) (lf 4228358201) (lf 4228358201)) (node (lf 57731139018789) (lf 8191291214212866113584) (lf 57731139018789) (lf 57731139018789)) (lf 3424615)) (node (node (lf 3959791659) (lf 8486466146488078221370) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 936836692953399310) (lf 15638012103) (lf 15638012103)) (lf 7584194605) (lf 1035923580733145134)))) (node (node (node (node (lf 1204363) (lf 98965107228724) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 927853681880711244) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 990910674807488526) (lf 14698504387) (lf 14698504387)) (lf 7449731119)) (node (node (lf 112711552835723) (lf 117656670683222) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959857203) (lf 981902374833176662) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 990895282181341206) (lf 6107603027) (lf 6107603027)) (lf 14093884496544365527102)) (node (node (lf 5972893719) (lf 94566456393772) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 1130525562327777302) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 120959031050302) (lf 14832853197) (lf 14832853197)) (lf 3375425)) (node (node (lf 125905692565667) (lf 918833288486420532) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412128323) (lf 990874390789013516) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777095) (lf 8191327249606954909756) (lf 131407277777095) (lf 131407277777095)) (lf 3441021))) (node (node (node (lf 122887) (lf 1026932871938015239) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 1035940072937799756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 120957017686036) (lf 130306960629901) (lf 130306960629901)) (lf 811059)) (node (node (lf 1187857) (lf 126452897808486) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 119855224062042) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 936836693758705690) (lf 52232775721031) (lf 52232775721031)) (lf 3293453)) (node (node (lf 221203) (lf 94566456721452) (lf 221203) (lf 221203)) (node (lf 8389107771) (lf 124807724400708) (lf 8389107771) (lf 8389107771)) (node (lf 122610177982670) (lf 6789149506826970382372) (lf 122610177982670) (lf 122610177982670)) (lf 3178833)) (node (node (lf 11745419427) (lf 8486484157588052852788) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 990893082486964236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241449) (lf 990906280519008326) (lf 15638241449) (lf 15638241449)) (lf 918828887084204039))) (node (node (node (lf 1384583) (lf 113258624057422) (lf 1384583) (lf 1384583)) (node (lf 131403519221927) (lf 981897975981359182) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 8191210134026410508308) (lf 114912858267791) (lf 114912858267791)) (lf 8389566517)) (node (node (lf 1543675923) (lf 783720898799976492) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1022421578413490188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 999920073890840602) (lf 48934106603593) (lf 48934106603593)) (lf 3195173)) (node (node (lf 4093812749) (lf 8486430111093989425198) (lf 4093812749) (lf 4093812749)) (node (lf 4228341807) (lf 138003474595878) (lf 4228341807) (lf 4228341807)) (node (lf 1777873) (lf 990895283255083046) (lf 1777873) (lf 1777873)) (lf 3490139)) (node (node (lf 11342766245) (lf 918836587021303866) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 6493929531958414721038) (lf 5436416071) (lf 5436416071)) (lf 1958091) (lf 94567060717612))) (node (node (node (lf 9597722763) (lf 8926494804) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 117656200593492) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 882793497961725974) (lf 1712209) (lf 1712209)) (lf 1777849)) (node (node (lf 810731505810817156) (lf 837764097147093036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405154423310975000) (lf 1130525561790906382) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584825607806998102042) (lf 855785095008075832) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424565)) (node (node (lf 1288081174635429902) (lf 981880384600621102) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 1441185969646010416) (lf 1044959922079203408) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 130307766132933) (lf 990906279579484216) (lf 130307766132933) (lf 130307766132933)) (lf 3375473)) (node (node (lf 11745468587) (lf 981886980865081402) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 1044923084010487822) (lf 14564335817) (lf 14564335817)) (lf 8389501005) (lf 95665967710213))))) (node (node (node (node (node (lf 286725) (lf 918833288956182580) (lf 286725) (lf 286725)) (node (lf 12550791339) (lf 1035930176393625658) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 6936768483318561112078) (lf 6107537483) (lf 6107537483)) (lf 130307430383788)) (node (node (lf 11476787339) (lf 981902372551442437) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 119855223881812) (lf 7583703085) (lf 7583703085)) (node (lf 12396576851988690042896) (lf 999887088273571862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1007707)) (node (node (lf 1237015) (lf 8486421102795223040044) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1130488178931875862) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439131) (lf 855787294031331388) (lf 121510733439131) (lf 121510733439131)) (lf 3227961)) (node (node (lf 11208532131) (lf 1035923580129165358) (lf 11208532131) (lf 11208532131)) (node (lf 175925887434800) (lf 138003609256030) (lf 175925887434800) (lf 175925887434800)) (node (lf 9003074085041039229124) (lf 8560145037491505184828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506545))) (node (node (node (lf 1597603) (lf 981886982274367546) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 112157702914124) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 990874391325884436) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129856913457)) (node (node (lf 918828891648401540) (lf 119855089664005) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840499) (lf 1026938371241181270) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 990900779739562006) (lf 14698569923) (lf 14698569923)) (lf 3514795)) (node (node (lf 10805780631) (lf 8412697176895033917484) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 1130507970409906202) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 1044942876427747396) (lf 69825364451407) (lf 69825364451407)) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 927840487606960180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 792721504743063564) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071984270166999206) (lf 999920076306759742) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3383707))) (node (node (node (lf 1237127) (lf 112159112527948) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 981897974504915022) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 990882087907393556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007219)) (node (node (lf 5435957261) (lf 8322416647) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 125352782299236) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 990882088310046746) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293463)) (node (node (lf 6107389979) (lf 810743598894448686) (lf 6107389979) (lf 6107389979)) (node (lf 8389107757) (lf 124809066578008) (lf 8389107757) (lf 8389107757)) (node (lf 1827033) (lf 8560081973902582349860) (lf 1827033) (lf 1827033)) (lf 3539285)) (node (node (lf 1384489) (lf 1026919679543509044) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 990899679556829196) (lf 127007486189767) (lf 127007486189767)) (node (lf 909411) (lf 8560262142076933308496) (lf 909411) (lf 909411)) (lf 1026915281966759980))) (node (node (node (lf 1646725) (lf 113258624172110) (lf 1646725) (lf 1646725)) (node (lf 105015105904783) (lf 1026933973194670158) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439694991) (lf 8191291198819703324692) (lf 122609439694991) (lf 122609439694991)) (lf 2007221)) (node (node (lf 14161191059) (lf 783720901618548780) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 124809334849548) (lf 12416508055) (lf 12416508055)) (node (lf 1549287205720621080) (lf 120957286219812) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3309863)) (node (node (lf 1812127759) (lf 95665028497454) (lf 1812127759) (lf 1812127759)) (node (lf 1040447) (lf 138003474776124) (lf 1040447) (lf 1040447)) (node (lf 827491) (lf 7305757426680649449520) (lf 827491) (lf 827491)) (lf 3391845)) (node (node (lf 12416524453) (lf 927843786141843514) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 6493947546356924235790) (lf 7047028805) (lf 7047028805)) (lf 2056363) (lf 95666437783598)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883683739484212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 102263038017594) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 990893082621181966) (lf 13893214411) (lf 13893214411)) (lf 7584211023)) (node (node (lf 7453250302387237781643) (lf 1035945571099918422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 797232803100295312) (lf 126452293746772) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448521) (lf 7010555464011580047382) (lf 14027448521) (lf 14027448521)) (lf 1711436586065756268)) (node (node (lf 118207768879251) (lf 8043708252224643252268) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550600218) (lf 1130506870629826582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245001371) (lf 120958896832572) (lf 122610245001371) (lf 122610245001371)) (lf 3359035)) (node (node (lf 1351717) (lf 95665968349230) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 720657313635139596) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 8191237177614407335996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3252619))) (node (node (node (lf 303109) (lf 102263507779642) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 963882477960216652) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 747685509006147604) (lf 114912724082829) (lf 114912724082829)) (lf 13577312605488510795824)) (node (node (lf 113811198713999) (lf 1035953267547095140) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466531) (lf 117656200904790) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 999920073622405142) (lf 48933972254741) (lf 48933972254741)) (lf 3211529)) (node (node (lf 12416393365) (lf 8486529189186280128556) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 1130525562596212762) (lf 4094124077) (lf 4094124077)) (node (lf 6376054863) (lf 999913477223727184) (lf 6376054863) (lf 6376054863)) (lf 3227975)) (node (node (lf 10846892702916925472774) (lf 98963563380788) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026930679425286276) (lf 936836692819181580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 7969930296323065118788) (lf 62129454243941) (lf 62129454243941)) (lf 3506559))) (node (node (node (lf 335879) (lf 113258758045774) (lf 335879) (lf 335879)) (node (lf 91276186993368266130636814) (lf 8043744299713359953998) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523106831) (lf 7231970434992514236436) (lf 44535523106831) (lf 44535523106831)) (lf 1859795)) (node (node (lf 11879456911) (lf 8456634375) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 8456732784) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 990895282449776666) (lf 122609976533143) (lf 122609976533143)) (lf 3440925)) (node (node (lf 119857170497674) (lf 7896125293534955274286) (lf 119857170497674) (lf 119857170497674)) (node (lf 8389107765) (lf 138003608764510) (lf 8389107765) (lf 8389107765)) (node (lf 1826977) (lf 990895283120865316) (lf 1826977) (lf 1826977)) (lf 3227993)) (node (node (lf 7046766631) (lf 98964368916532) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 999920072951316492) (lf 127008023109831) (lf 127008023109831)) (lf 614443) (lf 1035922479140667399))) (node (node (node (lf 1384601) (lf 119855693643860) (lf 1384601) (lf 1384601)) (node (lf 7010555477762724118670) (lf 113258154295374) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491791) (lf 720660612841160726) (lf 131406606491791) (lf 131406606491791)) (lf 7986798679)) (node (node (lf 12013756563) (lf 810742498443296812) (lf 12013756563) (lf 12013756563)) (node (lf 104465954128022) (lf 124805308334094) (lf 104465954128022) (lf 104465954128022)) (node (lf 1777865) (lf 846773497706807344) (lf 1777865) (lf 1777865)) (lf 3457325)) (node (node (lf 6375563279) (lf 8412679163596036030510) (lf 6375563279) (lf 6375563279)) (node (lf 8523341871) (lf 124809335308356) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 8191210149419573297200) (lf 1859779) (lf 1859779)) (lf 3539301)) (node (node (lf 15637881001) (lf 102262098264122) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 846764700405825550) (lf 13490512069) (lf 13490512069)) (lf 7584194661) (lf 963865986829303854)))) (node (node (node (node (lf 1138823) (lf 98964368424965) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 8043708269816829296716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198019) (lf 990899679691046926) (lf 13893198019) (lf 13893198019)) (lf 7449927727)) (node (node (lf 5167521805) (lf 117656670666838) (lf 5167521805) (lf 5167521805)) (node (lf 97318457376912) (lf 8412697199984778100822) (lf 97318457376912) (lf 97318457376912)) (node (lf 941365585509941392) (lf 8191183113528157863958) (lf 941365585509941392) (lf 941365585509941392)) (lf 14093884496544902529118)) (node (node (lf 1253401) (lf 981879282807242796) (lf 1253401) (lf 1253401)) (node (lf 105016045559979) (lf 1022435872735952918) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956933029609626) (lf 891817190561988670) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506491)) (node (node (lf 88255274378863047984037892) (lf 837768495193604148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 990873291277369356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 7969930291925018607676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375485))) (node (node (node (lf 1351813) (lf 112159112200268) (lf 1351813) (lf 1351813)) (node (lf 130304812884109) (lf 1026932873548824652) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 855771900063236116) (lf 121510062301325) (lf 121510062301325)) (lf 974947)) (node (node (lf 7600842263877932630150) (lf 125353252061284) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 1035947769384976474) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 828750302701617178) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326217)) (node (node (lf 14564139161) (lf 1035922479812231212) (lf 14564139161) (lf 14564139161)) (node (lf 4094124085) (lf 124806919094328) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 122060555944030) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 10847144907794593103878) (lf 963869283820683316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 1044923083876270092) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227497) (lf 8560262135479863541828) (lf 62129454227497) (lf 62129454227497)) (lf 783720902088310828))) (node (node (node (lf 79791760605869320014184452) (lf 981897977390645326) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 963883578277150798) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300615) (lf 7231979442191768993812) (lf 114912858300615) (lf 114912858300615)) (lf 2007157)) (node (node (lf 14026940557) (lf 8456732679) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 1022401787203895308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917878962077846) (lf 990906277566218266) (lf 999917878962077846) (lf 999917878962077846)) (lf 3490079)) (node (node (lf 1812111373) (lf 918829989951537198) (lf 1812111373) (lf 1812111373)) (node (lf 12685099180) (lf 138003474579492) (lf 12685099180) (lf 12685099180)) (node (lf 1810641) (lf 990888686185218086) (lf 1810641) (lf 1810641)) (lf 3391835)) (node (node (lf 3825606697) (lf 7896125300132025040954) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 990873291411587086) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941675) (lf 94566926483500))) (node (node (node (lf 1138699) (lf 7516880901) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715618958) (lf 1035945568885194836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 792721505414152214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443580633)) (node (node (lf 5704425491) (lf 8412553061706957799468) (lf 5704425491) (lf 5704425491)) (node (lf 1515577) (lf 1022431474152505358) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002650) (lf 120958091526192) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211569)) (node (node (lf 6375858199) (lf 963865986225324078) (lf 6375858199) (lf 6375858199)) (node (lf 4228358193) (lf 1022435876628267088) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 990910677089189936) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457383)) (node (node (lf 3154468899) (lf 963872582355566650) (lf 3154468899) (lf 3154468899)) (node (lf 14027399365) (lf 972865489972428814) (lf 14027399365) (lf 14027399365)) (lf 8389501029) (lf 95666438012974)))) (node (node (node (node (lf 1335435) (lf 918836587491065914) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 963882476215369804) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 999920073085534222) (lf 14698504331) (lf 14698504331)) (lf 16040911055)) (node (node (lf 774698310208405636) (lf 117656804900950) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187619) (lf 981902374967394390) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 8191201127926667378710) (lf 6107619411) (lf 6107619411)) (lf 115457101795695841518534718)) (node (node (lf 3825410069) (lf 8043744281021662281772) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276699) (lf 124805308432410) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832845004) (lf 999903581619077182) (lf 14832845004) (lf 14832845004)) (lf 3408193)) (node (node (lf 125906229436579) (lf 927840484922605620) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 8191029985643268849676) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 999920076172542012) (lf 131407277777063) (lf 131407277777063)) (lf 3473789))) (node (node (node (lf 188423) (lf 1035940073407561804) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 112158508449868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 999887088139354132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987)) (node (node (lf 1140973581) (lf 126452159528965) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 119855224160346) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 972865490777735194) (lf 52232775720983) (lf 52232775720983)) (lf 3162383)) (node (node (lf 221195) (lf 7600869301964008489006) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 124807858618438) (lf 4094074925) (lf 4094074925)) (node (lf 14967087321) (lf 6789194542823244169252) (lf 14967087321) (lf 14967087321)) (lf 3244369)) (node (node (lf 127005338427555) (lf 981883682330198068) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 7010609501709550452748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 8191291226307494019142) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 927836090164428844))) (node (node (node (lf 1646727) (lf 113258758275150) (lf 1646727) (lf 1646727)) (node (lf 105015240155279) (lf 981897976786665550) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945487) (lf 990899680093700116) (lf 122609573945487) (lf 122609573945487)) (lf 7852564565)) (node (node (lf 1812127763) (lf 7895990184446622285868) (lf 1812127763) (lf 1812127763)) (node (lf 12819308723) (lf 1022424876948422668) (lf 12819308723) (lf 12819308723)) (node (lf 48934106603545) (lf 792723705108496420) (lf 48934106603545) (lf 48934106603545)) (lf 3227941)) (node (node (lf 156134677889044) (lf 927837189072076846) (lf 156134677889044) (lf 156134677889044)) (node (lf 516155) (lf 1044959919260631078) (lf 516155) (lf 516155)) (node (lf 14564335777) (lf 990896382766727206) (lf 14564335777) (lf 14564335777)) (lf 3539291)) (node (node (lf 11879653543) (lf 7896134307331279798330) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 6936651389728249266190) (lf 5973286983) (lf 5973286983)) (lf 1958059) (lf 810743599364210734))) (node (node (node (lf 10403029131) (lf 8456404997) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 1026940568519524436) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 891800697216483350) (lf 62127843434573) (lf 62127843434573)) (lf 15638143161)) (node (node (lf 83572884127876) (lf 7600977387255553949740) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515701) (lf 1022399588717477908) (lf 1515701) (lf 1515701)) (node (lf 122610379350227) (lf 936849888300892216) (lf 122610379350227) (lf 122610379350227)) (lf 3473717)) (node (node (lf 1288081174635397134) (lf 981880384734838830) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1441185969646010416) (lf 124809335472216) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 130307766132901) (lf 990910677626060856) (lf 130307766132901) (lf 130307766132901)) (lf 3408241)) (node (node (lf 11611234467) (lf 981886981670387770) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 990882087504740366) (lf 15638077641) (lf 15638077641)) (lf 8389500973) (lf 95666438127662))))) (node (node (node (node (node (lf 548869) (lf 927840488210939956) (lf 548869) (lf 548869)) (node (lf 11745452171) (lf 1035930177198932026) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 7010555459613533536270) (lf 6107553867) (lf 6107553867)) (lf 1957999)) (node (node (lf 13624270987) (lf 981902375437156438) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 125351842578516) (lf 7583703081) (lf 7583703081)) (node (lf 12396716465226540220432) (lf 1044923084547358742) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1007675)) (node (node (lf 5838675991) (lf 918828889500385324) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 124805308399638) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 882808891795603516) (lf 121510733373595) (lf 121510733373595)) (lf 3277113)) (node (node (lf 12013838499) (lf 1035923580263383086) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 720654015100207116) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 7674728343549600366652) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539313))) (node (node (node (lf 7158066364012550996100) (lf 1026922978548154426) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 112158508220492) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 720660612706942996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129454063665)) (node (node (lf 1171471) (lf 119855693922394) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 1035945569556414550) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 8191246163922941165590) (lf 14698569875) (lf 14698569875)) (lf 3547567)) (node (node (lf 12416393367) (lf 8486484153190006341676) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 1022431474957811738) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087631) (lf 120959567921222) (lf 6376087631) (lf 6376087631)) (lf 3227973)) (node (node (lf 8412526037914533249156) (lf 927840487741177908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 828750301762093068) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044962122311188646) (lf 8560289153779092930622) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408255))) (node (node (node (lf 1368199) (lf 112159112544332) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 113257214541902) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 990888684977258516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056419)) (node (node (lf 5436219409) (lf 9060712560) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 126452159610982) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631495) (lf 7010555466210603302938) (lf 122609976631495) (lf 122609976631495)) (lf 3326231)) (node (node (lf 120409073868947) (lf 8043618181331607306286) (lf 120409073868947) (lf 120409073868947)) (node (lf 1024061) (lf 15235514528) (lf 1024061) (lf 1024061)) (node (lf 14967054497) (lf 990893084097576996) (lf 14967054497) (lf 14967054497)) (lf 3408215)) (node (node (lf 2751782949) (lf 1035926877858742324) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 990900779068473356) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 999920077514719312) (lf 909387) (lf 909387)) (lf 1026915279751708679))) (node (node (node (lf 1253521) (lf 113258758389838) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 1035941171509903438) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491847) (lf 990910675210141716) (lf 131406606491847) (lf 131406606491847)) (lf 16443547829)) (node (node (lf 10403111059) (lf 6862999537914772619308) (lf 10403111059) (lf 10403111059)) (node (lf 12819259543) (lf 1022439170599796748) (lf 12819259543) (lf 12819259543)) (node (lf 1777879) (lf 846768000148668454) (lf 1777879) (lf 1777879)) (lf 3326247)) (node (node (lf 4228079639) (lf 95665833803822) (lf 4228079639) (lf 4228079639)) (node (lf 4228341807) (lf 1130525564877914172) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 7674692308155511570480) (lf 843875) (lf 843875)) (lf 3424613)) (node (node (lf 15637749925) (lf 927843786276061242) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 6936669404126758780942) (lf 5973352521) (lf 5973352521)) (lf 1663147) (lf 963865983540641797)))) (node (node (node (node (lf 1138821) (lf 1026919680013271092) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 102263038115898) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 7969840194643703595022) (lf 13758980291) (lf 13758980291)) (lf 7584210991)) (node (node (lf 1155085) (lf 117656670568534) (lf 1155085) (lf 1155085)) (node (lf 97318457409704) (lf 8322416724) (lf 97318457409704) (lf 97318457409704)) (node (lf 14027448465) (lf 990888685111476246) (lf 14027448465) (lf 14027448465)) (lf 14020088513050675347516)) (node (node (lf 14429659287) (lf 8412643133699505373228) (lf 14429659287) (lf 14429659287)) (node (lf 94905178115550791936065562) (lf 1130507970141470742) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120410684874907) (lf 999902482107449404) (lf 120410684874907) (lf 120410684874907)) (lf 3391803)) (node (node (lf 55528894308389) (lf 8043618184630142189620) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 6051198665889813790732) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7969885255928744820796) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 565253) (lf 102262903357445) (lf 565253) (lf 565253)) (node (lf 103915460010125) (lf 963882478765523020) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 792721505279934484) (lf 121509793849485) (lf 121509793849485)) (lf 974965)) (node (node (lf 113811198697611) (lf 125353251962980) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466515) (lf 1026940570130219098) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486623812) (lf 8560289131788860375062) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227913)) (node (node (lf 14563877013) (lf 1026915280557473836) (lf 14563877013) (lf 14563877013)) (node (lf 499771) (lf 124805576917028) (lf 499771) (lf 499771)) (node (lf 8523604055) (lf 1044949473497514064) (lf 8523604055) (lf 8523604055)) (lf 3260743)) (node (node (lf 88859811084653856798556166) (lf 98964502904884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878448541828) (lf 972865489838211084) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 990906280384790596) (lf 57731273498665) (lf 57731273498665)) (lf 3539327))) (node (node (node (lf 204817) (lf 963883578881130574) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 8412679181188222074958) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784527) (lf 7674692292762348781588) (lf 52232238784527) (lf 52232238784527)) (lf 1859763)) (node (node (lf 14026940559) (lf 9060728944) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 1022395190134030348) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917878962176198) (lf 8191210137324945391642) (lf 999917878962176198) (lf 999917878962176198)) (lf 3490077)) (node (node (lf 119859250946194) (lf 8412634127599762243630) (lf 119859250946194) (lf 119859250946194)) (node (lf 8389107757) (lf 127558583844968) (lf 8389107757) (lf 8389107757)) (node (lf 14832836817) (lf 999920074561929252) (lf 14832836817) (lf 14832836817)) (lf 3277145)) (node (node (lf 3288670245) (lf 98964503134260) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 720657313769357326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1958125) (lf 94566926385196))) (node (node (node (lf 1646745) (lf 125353251864660) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651750) (lf 113258154393678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 6493947550754970746902) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007273)) (node (node (lf 14161240211) (lf 810742499248603180) (lf 14161240211) (lf 14161240211)) (node (lf 101167016493206) (lf 137999447867406) (lf 101167016493206) (lf 101167016493206)) (node (lf 1777817) (lf 855780696961564720) (lf 1777817) (lf 1777817)) (lf 3522861)) (node (node (lf 6375858203) (lf 8486466139891008454702) (lf 6375858203) (lf 6375858203)) (node (lf 12819325103) (lf 1044959921273897028) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 990899681972748336) (lf 1859747) (lf 1859747)) (lf 3359079)) (node (node (lf 1400875) (lf 102263037788218) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 855771899660582926) (lf 14027399367) (lf 14027399367)) (lf 8389533805) (lf 981880385204600878)))) (node (node (node (node (lf 1204359) (lf 98964972994612) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 927853680941187148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698537163) (lf 990900779202691086) (lf 14698537163) (lf 14698537163)) (lf 8523735119)) (node (node (lf 5167751181) (lf 117656066375687) (lf 5167751181) (lf 5167751181)) (node (lf 97318323159184) (lf 8486484176279750525014) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728595) (lf 7305757412386998288406) (lf 1728595) (lf 1728595)) (lf 14093884496544902529086)) (node (node (lf 1677910037) (lf 1026915279752036396) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 124809334931478) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224362949183415074970) (lf 936853186835775550) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 918833285667848244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 720658413146783756) (lf 1613893) (lf 1613893)) (node (lf 108202919607636519910162470) (lf 990906279847919676) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3391869))) (node (node (node (lf 1613957) (lf 963882479369502796) (lf 1613957) (lf 1613957)) (node (lf 6936768500368374268044) (lf 1035940071998275660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 936836693356052500) (lf 130306155323533) (lf 130306155323533)) (lf 974931)) (node (node (lf 927837190414786694) (lf 125352782102535) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286629) (lf 1035947769519194202) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308436063486509076) (lf 846764701211131930) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195149)) (node (node (lf 7969822190145161576596) (lf 94566322405420) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860085) (lf 124807187529788) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967038159) (lf 127558114082920) (lf 14967038159) (lf 14967038159)) (lf 3490125)) (node (node (lf 11745435815) (lf 963869284625989684) (lf 11745435815) (lf 11745435815)) (node (lf 47834057990211) (lf 6936768482219049484300) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282128667113555558440) (lf 999920076709412932) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 810742499852582956))) (node (node (node (lf 1187975) (lf 981897977524863054) (lf 1187975) (lf 1187975)) (node (lf 105015240155303) (lf 963883578411368526) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300559) (lf 7674701299961603538964) (lf 114912858300559) (lf 114912858300559)) (lf 8389566565)) (node (node (lf 11879587985) (lf 9060728956) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 124805308317708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 8191291202118238208026) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522847)) (node (node (lf 4093861909) (lf 7896134300734210031662) (lf 4093861909) (lf 4093861909)) (node (lf 12685050028) (lf 1044959919126413348) (lf 12685050028) (lf 12685050028)) (node (lf 14832771233) (lf 8560081975002093977638) (lf 14832771233) (lf 14832771233)) (lf 3440987)) (node (node (lf 7046832169) (lf 8486421110491804434490) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 8191020979543525720078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958115) (lf 94566926499884))) (node (node (node (lf 1006739467) (lf 8926396500) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 117655261069396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 846764700942696470) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1908953)) (node (node (lf 5704458261) (lf 8486340038001930223660) (lf 5704458261) (lf 5704458261)) (node (lf 3825639465) (lf 124809334865934) (lf 3825639465) (lf 3825639465)) (node (lf 12765696389844702937114) (lf 999895885037682736) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244337)) (node (node (lf 6375858191) (lf 8486484154289517969454) (lf 6375858191) (lf 6375858191)) (node (lf 4228325425) (lf 124809335406672) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 999920075367235632) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309929)) (node (node (lf 3959808043) (lf 963872583295090746) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 120957017636878) (lf 14564270277) (lf 14564270277)) (lf 7315693645) (lf 95665833492485)))) (node (node (node (node (lf 1597579) (lf 927843786745823290) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 981896874993287244) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1044956069359321102) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040911023)) (node (node (lf 918813498284261508) (lf 1026940570734198874) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187603) (lf 8486529212276024311894) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 990896381692985366) (lf 14698602707) (lf 14698602707)) (lf 3162371)) (node (node (lf 5972893717) (lf 8412679162496524402732) (lf 5972893717) (lf 5972893717)) (node (lf 105015911211163) (lf 137999447965722) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1044939577892864062) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 125905692598437) (lf 7896134304032744914996) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 720660612170072076) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 1044956072446328892) (lf 128108608413863) (lf 128108608413863)) (lf 3506557))) (node (node (node (lf 319495) (lf 112159112429644) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 112158642667596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1044923084413141012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111830139851395718072385586)) (node (node (lf 3288473615) (lf 126452763689062) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 1035953267077333092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 120957017735194) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 483355) (lf 8043591159733843034158) (lf 483355) (lf 483355)) (node (lf 499765) (lf 138001998151750) (lf 499765) (lf 499765)) (node (lf 1827037) (lf 7231916400593078714404) (lf 1827037) (lf 1827037)) (lf 3342673)) (node (node (lf 15503515811) (lf 981883683135504436) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 990895281510252556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 990910678565584966) (lf 909421) (lf 909421)) (lf 94566926155820))) (node (node (node (lf 1187973) (lf 113258019799045) (lf 1187973) (lf 1187973)) (node (lf 131404458762415) (lf 981897976920883278) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967695) (lf 990900779605344276) (lf 131405666967695) (lf 131405666967695)) (lf 7852564533)) (node (node (lf 10134659219) (lf 8043564137036567134252) (lf 10134659219) (lf 10134659219)) (node (lf 12416606359) (lf 1022425976460066828) (lf 12416606359) (lf 12416606359)) (node (lf 12691760790363645214744) (lf 828752502127525924) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162407)) (node (node (lf 156134677889036) (lf 927837189206294574) (lf 156134677889036) (lf 156134677889036)) (node (lf 8523341883) (lf 1022431476434206768) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 990893084902883376) (lf 1777825) (lf 1777825)) (lf 3318163)) (node (node (lf 12416524455) (lf 8043708259921224646714) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 990874390923231246) (lf 7047028807) (lf 7047028807)) (lf 1859787) (lf 837765197128482862))) (node (node (node (lf 11476770955) (lf 8926511188) (lf 11476770955) (lf 11476770955)) (node (lf 3288719401) (lf 1035947767908483156) (lf 3288719401) (lf 3288719401)) (node (lf 62127843418185) (lf 936836693490270230) (lf 62127843418185) (lf 62127843418185)) (lf 134155989614776)) (node (node (lf 810731505810817156) (lf 918828887621337132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515689) (lf 124805308383252) (lf 1515689) (lf 1515689)) (node (lf 122610379350219) (lf 972878685319921720) (lf 122610379350219) (lf 122610379350219)) (lf 3522869)) (node (node (lf 10805772432) (lf 1026916380874407982) (lf 10805772432) (lf 10805772432)) (node (lf 175926021685304) (lf 1022439175700070488) (lf 175926021685304) (lf 175926021685304)) (node (lf 134705812644005) (lf 999920075904106552) (lf 134705812644005) (lf 134705812644005)) (lf 3441009)) (node (node (lf 12550774955) (lf 981886981804605498) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 6936723447322287325198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906676941) (lf 95665967710215))))) (node (node (node (node (node (lf 90119) (lf 927840488345157684) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 1035930177333149754) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 7674638246268285353998) (lf 6107521091) (lf 6107521091)) (lf 7584211047)) (node (node (lf 11476885643) (lf 981902375571374166) (lf 11476885643) (lf 11476885643)) (node (lf 7583703057) (lf 125352782102612) (lf 7583703057) (lf 7583703057)) (node (lf 12396716465226540187664) (lf 8191093041535610290198) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2056411)) (node (node (lf 5838659603) (lf 918828890305691692) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550665770) (lf 137999447932950) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066955) (lf 936852087324147772) (lf 122610245066955) (lf 122610245066955)) (lf 3309881)) (node (node (lf 11476983971) (lf 95665834033198) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 6936615359831718608908) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 7969876248729490063420) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424627))) (node (node (node (lf 106501) (lf 1035930175722176517) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 112158642438220) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 990876590349172756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 13577312605488510992464)) (node (node (lf 5301985295) (lf 119855693938778) (lf 5301985295) (lf 5301985295)) (node (lf 12148170899) (lf 117656066588758) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 8191291199919214952470) (lf 981902380672499858) (lf 981902380672499858)) (lf 3383707)) (node (node (lf 14563877015) (lf 981879285088993324) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 124809334964250) (lf 1548349) (lf 1548349)) (node (lf 8523604059) (lf 999907979665588294) (lf 8523604059) (lf 8523604059)) (lf 3260741)) (node (node (lf 1368103) (lf 981883680853753908) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 846764700271607820) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071983720075411622) (lf 7674737355146901635140) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3441023))) (node (node (node (lf 1630343) (lf 112159246762060) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 113258019848270) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 990893083023835156) (lf 1695823) (lf 1695823)) (lf 2056403)) (node (node (lf 9731956877) (lf 8456634373) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 126452293828710) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 990888685379911706) (lf 122609976631447) (lf 122609976631447)) (lf 3375389)) (node (node (lf 120409073868939) (lf 837765196658720814) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094074925) (lf 16846127264) (lf 4094074925) (lf 4094074925)) (node (lf 1827025) (lf 8560118002699601379364) (lf 1827025) (lf 1827025)) (lf 3424599)) (node (node (lf 3288670247) (lf 1035926878664048692) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 990906276626694156) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 999920078051590232) (lf 909355) (lf 909355)) (lf 1026915282100977708))) (node (node (node (lf 1384593) (lf 117656670355540) (lf 1384593) (lf 1384593)) (node (lf 131404458746023) (lf 1035941172449427534) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609439662223) (lf 8191327227616722354196) (lf 122609439662223) (lf 122609439662223)) (lf 8523800679)) (node (node (lf 12013723795) (lf 7527082324569524437036) (lf 12013723795) (lf 12013723795)) (node (lf 12819161239) (lf 1044959917515800588) (lf 12819161239) (lf 12819161239)) (node (lf 14564384969) (lf 120957420437542) (lf 14564384969) (lf 14564384969)) (lf 3375405)) (node (node (lf 6375563287) (lf 95665968021550) (lf 6375563287) (lf 6375563287)) (node (lf 69823216705583) (lf 1130525565012131902) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 990895283926171696) (lf 1876195) (lf 1876195)) (lf 3457381)) (node (node (lf 12416589993) (lf 981886979388637242) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 990876589946519566) (lf 7047094345) (lf 7047094345)) (lf 9224444023323630321834) (lf 963865986695086126)))) (node (node (node (node (lf 1204357) (lf 1035926879268028468) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 927853679062138956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698520779) (lf 990895281644470286) (lf 14698520779) (lf 14698520779)) (lf 8523735143)) (node (node (lf 5167489035) (lf 117656804786262) (lf 5167489035) (lf 5167489035)) (node (lf 797232803100295312) (lf 8456634452) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432137) (lf 8191147084731138834454) (lf 14027432137) (lf 14027432137)) (lf 1711436586065756220)) (node (node (lf 14429642899) (lf 927836089560449068) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 1022425977131155478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675210) (lf 1044938478381236284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440955)) (node (node (lf 55528894341157) (lf 8486340042399976734772) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 7010429357724455305228) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 990900782289698876) (lf 57731273252903) (lf 57731273252903)) (lf 3187075))) (node (node (node (lf 1155205) (lf 102263507894330) (lf 1155205) (lf 1155205)) (node (lf 130304812884133) (lf 963882478899740748) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 828750302298963988) (lf 121510062301381) (lf 121510062301381)) (lf 958547)) (node (node (lf 783705509597364358) (lf 125351842578439) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824099) (lf 1026940570264436826) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 747685509408800794) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260681)) (node (node (lf 12416458905) (lf 1026915281362780204) (lf 12416458905) (lf 12416458905)) (node (lf 8389107771) (lf 124805711134758) (lf 8389107771) (lf 8389107771)) (node (lf 8523604047) (lf 120960775880792) (lf 8523604047) (lf 8523604047)) (lf 3342663)) (node (node (lf 10847144904496058220550) (lf 8043744285419708792884) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026932878649892996) (lf 120957017620492) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243913) (lf 8560226106682844512324) (lf 62129454243913) (lf 62129454243913)) (lf 126452763508743))) (node (node (node (lf 335889) (lf 963883575726948359) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169870) (lf 8486466157483194499150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 990895282047123476) (lf 52232104501263) (lf 52232104501263)) (lf 1728691)) (node (node (lf 10805715085) (lf 8456732677) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 1022398488668962828) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962176150) (lf 990899680496353306) (lf 999917878962176150) (lf 999917878962176150)) (lf 3522845)) (node (node (lf 119859250946186) (lf 918829989012013102) (lf 119859250946186) (lf 119859250946186)) (node (lf 103916399665325) (lf 1022408385884373028) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810649) (lf 1044956070835716132) (lf 1810649) (lf 1810649)) (lf 3342681)) (node (node (lf 3825541157) (lf 98964503232564) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 6051198666989325418510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941731) (lf 94565516541959))) (node (node (node (lf 1646761) (lf 126450682986501) (lf 1646761) (lf 1646761)) (node (lf 8781442908838841073806) (lf 981902372551442516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 6936669408524805292054) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007257)) (node (node (lf 7748434236364146507923) (lf 810742499382820908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954029718) (lf 1022413881966198798) (lf 104465954029718) (lf 104465954029718)) (node (lf 1794139) (lf 936845490254381104) (lf 1794139) (lf 1794139)) (lf 3359023)) (node (node (lf 4228046863) (lf 963865985285799982) (lf 4228046863) (lf 4228046863)) (node (lf 12819316910) (lf 1022435875957178438) (lf 12819316910) (lf 12819316910)) (node (lf 1876069) (lf 990906279042613296) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 3154485291) (lf 8043744288718243676218) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 882793497424855054) (lf 14564270279) (lf 14564270279)) (lf 7584194637) (lf 1026916381478387758)))) (node (node (node (node (lf 1597575) (lf 98964973010996) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 927853681746493516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893197963) (lf 990906276760911886) (lf 13893197963) (lf 13893197963)) (lf 8523735087)) (node (node (lf 81000834017446539126980612) (lf 117656804884566) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 981902374027870294) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 7969840199041750106134) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902398014)) (node (node (lf 3825410071) (lf 94565516869676) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 1022439171270885398) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 972881983854805054) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3350935)) (node (node (lf 99517413499043) (lf 918833287546896436) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336097181763) (lf 6936651388628737638412) (lf 42336097181763) (lf 42336097181763)) (node (lf 108203214782563297027211302) (lf 990910677894496316) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3416479))) (node (node (node (lf 1105927) (lf 981896877879017548) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 1035940072803582028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 972865490375082004) (lf 121509793800333) (lf 121509793800333)) (lf 974899)) (node (node (lf 927837190347636870) (lf 126452763590758) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286613) (lf 119855089844314) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 855771900465889306) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 1269787) (lf 94566456623148) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 124807321747518) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099727) (lf 1044957170078908510) (lf 122610245099727) (lf 122610245099727)) (lf 3457359)) (node (node (lf 15503532199) (lf 963869284760207412) (lf 15503532199) (lf 15503532199)) (node (lf 56630687948871) (lf 990888684440387596) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 1044956072983199812) (lf 15638257893) (lf 15638257893)) (lf 837764097616855084))) (node (node (node (lf 1253511) (lf 1026933973664432206) (lf 1253511) (lf 1253511)) (node (lf 97318524477583) (lf 8486484171881704013902) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945543) (lf 990896381558767636) (lf 122609573945543) (lf 122609573945543)) (lf 8389566549)) (node (node (lf 14027071633) (lf 7527055302971760164908) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1022413881831981068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 990910675612794906) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 4093861901) (lf 8043708253324154880046) (lf 4093861901) (lf 4093861901)) (node (lf 1564735) (lf 1022431475763118118) (lf 1564735) (lf 1564735)) (node (lf 1810593) (lf 8560118003799113007142) (lf 1810593) (lf 1810593)) (lf 3473755)) (node (node (lf 7046897705) (lf 918836586081779770) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 720658413281001486) (lf 1646665) (lf 1646665)) (lf 2056431) (lf 94566456066055))) (node (node (node (lf 1812045835) (lf 8322187269) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 117656066375764) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 855771900197453846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1908921)) (node (node (lf 5704687637) (lf 837764097012875308) (lf 5704687637) (lf 5704687637)) (node (lf 3825639449) (lf 138003474399246) (lf 3825639449) (lf 3825639449)) (node (lf 12765696388194831515674) (lf 846777895753318456) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309873)) (node (node (lf 1288081174635429910) (lf 981880383795314734) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 4094107697) (lf 1022439175163199568) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076771388835266596) (lf 990899682509619256) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3285391)) (node (node (lf 3959775243) (lf 8486484160886587736122) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 999887087736700942) (lf 15638012101) (lf 15638012101)) (lf 7315693613) (lf 95666438111278)))) (node (node (node (node (lf 1335443) (lf 102263507550266) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1026932871938080844) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 720658413683654676) (lf 1679437) (lf 1679437)) (lf 16040714415)) (node (node (lf 7527046280383705464964) (lf 1035947769988956250) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 1026938370301657174) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 8191210135125922136086) (lf 14430134467) (lf 14430134467)) (lf 3195139)) (node (node (lf 5973155865) (lf 963864885774172204) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 1130494776270176282) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 936856485370658884) (lf 69825364451415) (lf 69825364451415)) (lf 3473729)) (node (node (lf 125906229502117) (lf 8043708256622689763380) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 990876589812301836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 8191291221909447508030) (lf 131407143297191) (lf 131407143297191)) (lf 3539325))) (node (node (node (lf 581639) (lf 112157702848519) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 112158642765900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 6493992585651732906004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007267)) (node (node (lf 5435957263) (lf 8322416645) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 125352647983204) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 999887088542007322) (lf 52232641372183) (lf 52232641372183)) (lf 3162391)) (node (node (lf 745499) (lf 810743597954924590) (lf 745499) (lf 745499)) (node (lf 8389107765) (lf 124808529707088) (lf 8389107765) (lf 8389107765)) (node (lf 14967087265) (lf 7969786163542802956324) (lf 14967087265) (lf 14967087265)) (lf 3424597)) (node (node (lf 15503581351) (lf 981883683269722164) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848774) (lf 7231979437793722482700) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 999920076843630662) (lf 893003) (lf 893003)) (lf 963864887183458348))) (node (node (node (lf 1253509) (lf 113258624155726) (lf 1253509) (lf 1253509)) (node (lf 105015105904807) (lf 8486529207877977800782) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439695047) (lf 8191246162823429537812) (lf 122609439695047) (lf 122609439695047)) (lf 7852433461)) (node (node (lf 10403094675) (lf 8412499018511429255212) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 1022431474018287628) (lf 12819308711) (lf 12819308711)) (node (lf 12691760790363645214744) (lf 846766900637040676) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227943)) (node (node (lf 1279055281267048460) (lf 963865983540953134) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 516143) (lf 1044959919931719728) (lf 516143) (lf 516143)) (node (lf 1712289) (lf 8560118009296671146032) (lf 1712289) (lf 1712289)) (lf 3514795)) (node (node (lf 15637749927) (lf 8486430117691059191866) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 8191029986742780477454) (lf 5436416069) (lf 5436416069)) (lf 1859755) (lf 918829990421299246))) (node (node (node (lf 13624254603) (lf 8456404999) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 119854284357716) (lf 3288719377) (lf 3288719377)) (node (lf 62127843418129) (lf 972865490509299734) (lf 62127843418129) (lf 62127843418129)) (lf 1024123)) (node (node (lf 98966046916740) (lf 8043699245025388494892) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515673) (lf 1022431474555158548) (lf 1515673) (lf 1515673)) (node (lf 122610379350171) (lf 120958628397112) (lf 122610379350171) (lf 122610379350171)) (lf 3178809)) (node (node (lf 2617548835) (lf 1026916381008625710) (lf 2617548835) (lf 2617548835)) (node (lf 175926021685296) (lf 1044959922616074328) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108474179749) (lf 1044956072177893432) (lf 128108474179749) (lf 128108474179749)) (lf 3457393)) (node (node (lf 11611234443) (lf 8486529196882861523002) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 7305658328797149446158) (lf 1663051) (lf 1663051)) (lf 15906676909) (lf 95666572345390))))))
set_option maxRecDepth 524288 in
private def p24683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7420b8ed89e0b134c267838f079d13a627484d298c73b5c00f80e503820bc262fc2fd00e12f566318bd50896317a667ccbd1902058c5fa4c5b802600540a54bc398b6333c0a98bc29e0707d4780c3670c2e360e33f8d829dff19542f9868d8cfe1a32375c7810dd53bf62028de09d472bf456a8de982a62c6a377cea30ddd32be6588c2d02a62e8a347c67f0d1d30ae0fa8de8974332bc5d081531855086610c85e69c7f126c28f84f29b071a3434ace3f0d2936066c08d828e6f1e0439b4efb86c20d743ee4d818ae2360277cc3631dd93bde28f86929deb00d46884ef3974e054c65a4ef18f3e3bbe352837a9ddb19fc740868c8ecf069c13646fb8ece1e0437d4ee98cc600c401982a11dd13bae3d186ee9dd30bec16b4b5b838a2d6a620c031006603dc1aa8c409dcf381c38c4ee58f021d9a771c60f0b211ab63c586ad00a53b2e2438ecb00a51b6602986d903213b8671b82ec9dbf19542f9856305ae0b540c583270aea1a3476ec7650f1a1e6276dc25503812c1e5a58b1d15da132c0b18b068d7f1e3c35f46f58e061bd276cc3d108ed3b5e021804505e123b619e834111d91e1e3c687870c791d2e3c5874a8d771e3c35d46b58f221ad276ac337066a1ed2769c0d700e13b461ca84ac8327014c0c986d98db21aaa767c4e30d5f014c357874c9d973b2c3564ecd8e963b2e3c5873a8db71e2c36d4ec9819a01c2763c10302ed04ce0998070829f1a1c344814d829e00640a64ec583e20cdc1854ec39bc2195c2df868a8e2b0c2c38a84f89d8312741c783cc9d7f0bc417480e5024a044238ac7150e461d6a3a3c78d0e8d1e8639187148ee71e043b9470b8ba21734236855909a51a563d0870b0d021a5431b83069bd70ce46f54ebd9c0e1e4a75dc6291d7309dc1364e0d8d0a0d6c0a18eb70612172c7064eb786b6377275ace610bcd39262b28e489d670d8c74b4eb18cce183c3494eaf837e09ba756c0cb01613aae2ee864b0a293aa613b837e9d4f0edc2c84e638c5e398a752c5ab0c513a8e3d187189d430d0c13c837e9d3f102c21d4dd98d12374c1918dd9055e0ac473b4e9d8d5e014a6e9c6890bca081c1048dd28e071e2c38147078eba1c1a3a8c6090ea13a6e35386929d3318243494e978cfe19a434b4e738d12193c15782b11ce6145a3cac4a300491a8635087949c8711ec31546a78d061e843d286a70d421e4c3a98e430b7e1a423a8c6830c5e398c3a886930d4e18b43c9868a9d2b1e8c3a84e638d0613d427985c51cc53a4e20d85e69c071a240a3841b1c063a4234cc6810d313a463448209028e0c8a747c3cb1b9d3a3630a86989d1719fc2fd834304f21a441bf8e898f2a1e5c38d462f8cfe1e843d286a70d421e4c3a9862e9bcf1a246f3462f89ea13cc2df862f0d150a46072814a851b0a44033828c9d0f17e47414e85882e104c0124e838d021a2c740ce4b1cff1a04333860f0d29165e2b285969cfb15a430d83cb0b4d39ee0ef81d90b091d662b4856d03811a8e35187589cf31e5c3a94e77883639ca73ac089028a39ce20c80249ce3104420680249c0b38143a94e6f8042052a736c089072203b40124e6b84aa0a4a734c2830c51399e2d585929ccb1dc43d34e638c6a1a4a730c56b0ada009272fc6690a521a4a72ec79b0e671e043994e5b8c5239663ca87970ef5395e6ed87789cab18047114e538c12394634086949c9f17f42f34e4d8ace17fc7114e4b9c7e1e82722c6811c891dc63c68770849b07bc13d824c9c930edc2cb4e47847a03441494e4583de0d8413c8e3d8d3638f41264e438d0613c4317868e8d271a0434947318ea21e8c3984e418ea238fe3d187928de31e043784e3d8de21e043d446af8eee1aba71dc2ad0ca203a41754e39870e0f3a71bc03303b2060c0d24e35893a1442070c0e301c21942719c2a3063d38c615082ea9c5f00c433181009c5b00c409580709c5715a42cf85e69c53060c0d14e258cc60b52696c047071a102c1e643dd9a260f7468e4d239c4a348c1ef8d2c9c4f2cec1ec8b3e88bf117c1c683cc9c4b0f9c1f18d1e9c471a240fe85e69c4301140ee807081f3037c07c4e1f83f2180420785e6898b13143284e1d825e05f270dc04707e201c270cc2270529385e06f82cb01f1385604d809d0c0208da709c31502913846067817c813700bc04d46d98f221b62394c78f0e511c3624780708da31c343cb86d09c1f0d9405381789c1b18ec27b4e0b81ba03fa6fdc6870a6637ea704c61f08ed139e27384cc9c0f1e8c3854e058d421e92701c64f0a2d37466e885169c030a8c16c45838ace160a390c7ad06fe1a9635287209bff050c1874dfd8552194229bc687093a14dc6fdc4150a1d37e6343849d0a6e105428b4df78cb217ec1a4868c9beb1a24154831e9be71a046f94deb8d0237aa6f9c6970d3218b42de868c9bcb0c243188de49be31a0409e8deb9bd61a9c3c9868f0c5a18c434b83091bdf1e946f6c7970e1937ae340870b0f420c2431b86969bd30a641834de78552080c18f4de5861617043464de38d021d443a986a70d421e4c3d2868b0b7a1a4a6f0c683093213c26efc38707d619841d54ddd8d06050c1854ddb8f461e826ecc5150c9e0c8a6ebc3411bab02540ae4dd38a2a374625184a50049373e2b4861d037e169a6e6c38d07a9297e303860b14bd372e032806b0529) (q (ReplayFast.packedGroup 6 0x442631cc630382006c0a54fb786be07bc7b94fb585f63e727d9c7ab0f3a1a6434b85bd0c5a1a2a3c7c32f0f1d3e8e3ad86a30f421eac7d14fb180ca03ea6ffc6171bfd3ebe07882f305a93eb60c585749f57186c1e585a09f53063c32e85749f4f172c1874fa586d61a5a7d1c3690d321a5c2e38637061d3e861b58f9e8eff0cd43bf4f9f8c2e1a627cec2a11c493e6e32b868e9f330a8417d82d29f2f07e41384f958cca19427c9c0e505d53e460fc85e6920b17e44824f8f8be617ec4964f8d827e3e2e24c84f29f130e742bb4f87833e0b627c2c3170ca13cb63328f2c9f071a2c72586969f033c4c1914f7f8912102c7a3c61b1e8d3df603c80249ef7196432b89aa9303185c4c04f378cb23cda7bcc5fb069a08426f1c6591bc6398a7bbc19f0b0924162fd89048c5f18bc34b4f75869619643474f73814e18641274f718bca08ea475c1790daa1d6a1a3c8eb06960d1c49a48eb93960d344754eb5828e051418e8eb49edf01a41d44f6d897a36fa7b5c34f04753da61e380249ecf0a8c16a4f65862a05327b1c55f0ab234c27b0c22f0bcd3d7e0cf8f5d8bfe162a7adc5fd07553d6619581f106153d5e30f85e69eab07f418f4f53854619427a8c35b1e753d3e2f986550d1538ce0fe8e329e9b01f404d4ed9881e3b627a5c4211e931e74366815c9e8f0f2c23646738c3619041e585a10ce613327a2c38b074d16fe2fd83430d1913c66f184f10b7e17143458e4b0d253d0e07b815a9e83392c3464f3f81ee0d2c259868d0e821e7279ec38707993cee3468ebd06110f0624e83c109cd3ce607b8c509e6f0d2c3464f35810202ba799c12b01f93cc679584f49e5f020405b4e458bea3912796c19f05a53cae720868c9e5317ec34647a39cf21a843d14f2782121afe35f869e9e4b02047564f23810202c2790c0e502913c7e244840b08d93c6e2fc868a9e3339043474f0f83ea0ce43468ee39d7a0c2a76fc0cd01693b6e24d840309e13b6628c850e9d8b07a42dd4ec3880a13c275fc73f0ea93a9e298849d0a1d39161ce85629c7f032c05a446f8bb211ba71ec38707a1386608281071c2f1a7434f4e1588063782709c03f1e3519fe33f8ede98830acc62047158d0a1c526ffc6811c7937960208f189ba3004c76c4c63855a318a615ced71d7d1e8e33f8ec28f2f1a1c6e84791805e38523c7c67f1bc91e363358ea68e1714d4385478b8c2e39123c4c6851bfd1e062b28f0e8eff1a1461547778aca3b8a3bac0451db51db63408e3e8ecb1a14762424d8c1a09323b1c12b1c2d1d7e03d8e128b2b034470c45738aca1652185c6850615158e2b185728b2315942c84195805606520c8c02b03210e7e016839e874300b41d04097804e025a084c03b021102a601c80a8835b00f40d641af807a06ba0d5c03d035506ce01e81b2836300f40d843bb807e0eea1dec03f07790ee601f83b8877f00fc1df46978d021a5a2c9c5650b251ba63cb86e88d931e5c364475d8f2e1d8a396c7a30ed91c9e3bb87268dc31ddc370472b8eee1cb2392c78b0e491b7e3c586de8e471e2c39546fd8e461bf2376c7230dd91b5639186d48d9f1c8c36747418ebe1d0239ac75f0e691b4e3af86d28d9b1d7c366474f8f021dfa37cc78d0df11cfe3c6873e8e7b1e343b247178e2e1d3a397c7170e791bde38b872e8dc71d743ba46dd8eba1bda359c75d0dc5002e3c8800a8d3b1e3c34e46b18f1e1b7231ec7890c79014e35980528d571ac402946a98d56014a34fc6a900a5002e34f800a9e3b1eb43414e678c0e15947334e8d8a4e0da40a183090c761a0418585cb0c6e171c34187538f4a1e5c3a984f88d371a0474643078d0a0c1a187c685061d0c263428308861b1a14186468b8cfe1a2a348c67f0d211a0e340869a89eb1a0c27a44f98d0613e2278c68309e113ce34184f289ef1a0c27b45758ac615d22bbc5630aed114e02384529e1701047854ead80823ab2760c0471d8139ee2b38e7a9c73011c71c4e5f8c2a397a71ac6871c6938ce3448e3288bf011c22f4e2983b238a207cc03101f1070602281c087a3011c1e843d5808e0f521e7c047079d0f3602383cc87a7011c1e94dcd808e37320d1c0330345144e34385128a231a1c28843258d120c9228bc6870a2d143e343850e8a2b1a1c28a40a1805e028204ec02f013906262b68188872715ac1c940ff806203fa07dc03101f502ce02080b2816f010405b45a78ad2169a705c0311c1504460218110816b010405a40af808202ba058c0410161027e017809e814700bc05140fd806203f2080c031020116162b385848b13159c2c445a58ad216922d1c5690b4516862b485a0834300cc0d041a5806606921d4c03507510e9e01a83a6875b00d41d643ab806a0eaa1d7c035075d0c7e344831e86431a2419043238d120c8a6fbc67f1bed161e2b385868b17159c2c54f0d80823c32755c6871d551d6602287589bbf00d46ef469d8d3a002a78dc3d91d953c6605780831e2f02142f348e19e2e0a0414188e09e2f261c13c89349e2b0f442b5838f0ca12e565ca8c1f02a631aa789c5df0412081c3288f11893e12840124f0f8c1e164a786c0cd08aa3c2a229c453071a0f3a785c08501613c26101836d04e13c1e297852d14a53c162fb818f04213536782804709a5317e17f8c5e89d337246a685711b69043608684e89db3) (ReplayFast.packedGroup 6 0x69288ac4370139444e067809c9f2b0a847ca5111870e0fac1d3510f8ba211da886d02b0221442e1728650a21301e4063809ca20f0374088510585b619423c8c07b0f2143b606f90ec801f003c00a8070a20700340098070a11b423407d510181c203ea87fc0fd211b38bc07042c38586069203fc61b0b4501f603e807f0bcd40461fb90108b1f076484643bb870a163c1dd50fd84520a3203ac0750842025a87dc1271f7143e6063809aa1ef00bc067807088ab115422e85e6a1eb0e2c1d6446188c211a42f350f3841a025a10bc023078e0702107c20f0b82085a878c4c701d20442877c01d016543b609680faa1d7119c1e650e98382006c0574195838a05fc0ca472b88ce3c8a002c72b1d3a00141dc42cd859a42a2873c237047a034404e42cb81fe03ec165812d0cf9431e0408e60a137431c84d50e581960a4c871c25b04ae0ba2870c625167d437e17d909e96db401c5824b698e9e1d5a5adcb6916da0f7c5bc4b4f969e2d6c5aa4fed818e3fb286ec0c5017a2bca86dc2d505d6401e0909006a1b310cc04e50d78ace15ac8684b4f83a2072c5a74b6987ce0f8c5b446d982fe1b6286ac0f717a9434e0959012a1a310dc1d650cf8196096c14950cd966a2bf4865c15915a9432616f8f96a18f004c02a809ca17f192c26685d50bba11b457e8b3f16762d0c85690bf16914316165909ea18701e405950c18e66109a85fc4490972290285ec12302f942ee0948100a173037c07f50b78e9a138a85ac3f32155427e2b3856d213d42ce2b88b38a16300fc01d8b0e88af192c2b4856b09a2133c22b83cea15f159c2b681e5034942b659c84ab168542ae2b3856b07551b8e37186aa885f10bc1f983a8a13b00c484e50a982560402853c5670ad22a1c852ca8f0b562a2a184c7a51bda0c22851d0990cf942862b3856b07ea0eaa84fc1e303492df65998b2d05722bf25b8cb7116fa12f458b509d81be426e03d8e60a133159c2b4909780da01ac2dd5095827a3f2a773cee706fd3dde3328f768d5f1abc26e42718b9a174c13850938bfe160a848c38707551c9e393874ca11f105423944c989921942846c1830341422e1578207063d42263388650a10f2fdc641816f1a3542165dd8175170e2e9c841c0c91e6942062878513094612940a3905b185541fe2f282070f2a143a83ec40f0a32144a739c64f1ce541ee2f2820704121e5a83cc49b09f141de1b18e7e9fcf14bc7f350759e821a4a839c5650f1941c60b78beaa0df048c088506d8c9e13ec2848dd306493b0e3458e411d8541ae3508d12a0d316fc72c8e68a0cf34541ba8cfa9ce7145c20d8e72a0cb12742665063832e3802830c3cb09993bde3348ef6a0bf39846fe505d8bfe08ea82dc1bd004941662988e34a0af16ac82ac6071cd1414e2988ed89c2f0a6c70b46f385121ad43795051854e038416c504f9ca2171c183504d85060842734c5f11cd13ade0f88eb6a0973d141d38387099941261fb83aea08f16dc33e50458bde189a3c1c7350f05410e0f88306a08316a413b86289d3f122474f503f86c61c847284e0185463804169812b01f540f62f6903b868a1a423aec75d0ef540e66ed8e50a06f0ce434850358b56158a819c2fb1c6140c632c83350d193dde2ff8f76a05f195c345410b803e00640858ff0877f03841df502d87a20f346968fdaa05703a40738650a05301e4063809b013a400c05790278816187c2d750258c3a09b2811c0c902f9408680e869ea03f17342ec843e888b169c2dd4439888a174421e442d887210b42f346e5855e081c19143bf825203ea0d6c58f035a0efc37b86e4a03b1ac40d58241015d406e2e985e5088111d6332858a88df11bc23a4ca5807e00ec65246dd8d561b741444fc980d63f227c8c5cd0bb211022d7c6011f21064e01585af0b56064a803c0dd01f53ffe2f68ffe9a2717b479b443585420ba2215c61d037e168a1eec42b086a179a1ebc3d71a2634741ee83e707c634546888387200d40660758650a02f0a84328457d830a0692168c1e5003e0384168857d034940563308584a027037c07d42dd85ba1942689cd130cea345a808c57f0755344e1f08d1107b6344c1c383e51a2a0f5c803d007074d403e03d809ca01b021c0a5500b835e402635886d6a00f10bc68c5005855a0092361c075015106c636186b30361400e03c80c7016118e632682ec8c6718cc31c8e51200337bc1834fff9cb61a2a7fece851fb5002674e80530d821bdc084800907713fee03c809a9ff312742674be9817a33ba242c0bf17d11206240805109093fde0bf81ae9feb2d34597858f16753fce58884bb16ed3fc678884ce9e7f196479f47778cce39fc73287769fdf193c2674fed80f202ba71ec3eb1c7906460bf81909c1f08940d146d18be617ec48e436586ca07d470786d1061537f63448dfc9de73bcc6184feb825a04027f4ce4b0d213ace7d08eb29f8f0aa47e34eb39d6625ba7f3c3630d353f9615883229fc7392c3474fe1819e028a7efc61b1fbb06f42d34fdb8c36179a7ecc07b02953f5e040814a9fab0aa41754fd381ee26ca7e8c66b1c913f3e1a68f298cae3ca27e6c5f51f113f2e14c832906113f2603282929f8f0db410183248853100c2144fc581ee12ca7e1ce950d8d3f0607684a7003a052a7dfc6690d2d3ef61b18fb29f7717e43484fb981ca))) (q (ReplayFast.packedGroup 6 0x4634344832706aa199415188d111aa2b2c49c828306fe1c7c37586f11bfa0bec8ae898b226e0db43038e3b2322463a8aec5f103de093410881a7031645728e1cced0aae35a28e0c5671576146c24c813f0bfa13dc1ff85e68e5f04fc65e405380a61cbc24151bf85d6139487d51bd80d246ee036817ca35304fc66351a1a352468449b45b587ce16d28cdcc471992054c5dc518da31a466a75cc1a71d7146e60699126a31b0c9c8c6835711a22b0c46a8acb23720d3c0fe89cf01ee0aa419290b9237646fc29e855718762bf40b98175183e2f340728081029646446fe866d085646f461e51bf83fa0d5c1548325026e235446891bf1576051c0a291911cc237f4336867108560ba456481b90b5639d461e854b0a1d46fe32d8499160230e40ad854b0d961b1c634873f1d2a149425984f714da0e741ff861f1caa28fa8dec5ab159146ee1af898aa37346341ab83550546198c17d91b7886a40cc71491b5a00e0b5a8d9c5eb0b56415c3ae8fa8a3631cb43bc51af86be250a8d6cdcb01ab03540be5025837e40928d5c283234146a61418279131133c667e837519e11c36386850ea34f022403d8440a34b35ec62384ab1aed0e461c884a6a34703dc4e651a18502238a3cac689064a194480c81470f293ab61368ead04e9467e00e80b0a33b0d7c4c44e7b9cf607028c6d18d23370d5c1af8de71315466621c8441006a39c20eec06b03ba03ec16b519781960a528cac75b0d9e056a8c9d07b1ce60c928c6cacb11aa234433083270ace15bc1ab868906be262c89b8fc70c0e37f409b9019092a464455d918f0bfe0d3c4e7915b01ee39b40ad8e230d8e187c74a918ca3230aa47e3849d028e128c61581b90049463e49c85670cc237f424a86891f8e406409b82a904062b2c46a88d115760d5417d903322b6052c8038e6d003a0b5c25384e50cfa16a42bd8e690bce1dec30f8e79231b29b48c5c52509e535ce6b98c45095635b274bc3630a5a3a5a8c4c3630a4e1a5a8c3c3630a4e1a628c2c07b014145f6150819722f9460e0df916705e20ba40109181824a0442820c61d04da41042d1517f8b5218a28bec2010372062222fc42b1b9e0fc4760845f0a2939de2f986550ae90a9e32782a71cee145a8bdc2a31d22051424e8e611ea518ce3068632a2f3106c0125177837a06228bac4a30832143a8b9c40f1ca945c610182a30376065c0c4470d8c96179a248c4910e19398e293813f1cc545be0fe82368dcb456c372516d867609e40f78f04a2d7063c0f8904c9d77187421581bf0b523aea8b4c1fd1be91c5629381430d321a5c2e385c50c6a1c528b3cdcf085645961f883cc9d4b0a0475246138c2616ac319512f8c2e14bc053912f0d05414e24e9052a2c70aa4191515b8036007c0a551578c2e0a0439086989e63100c79841fb803607ec873513f869207bc13d8df71e0a1bb43cf4f419e823942821d0311d7a1dfa70cc2990662410a2d8c03b1c31064e2d881929ffb15a47fe4f818d123e0275ac6891d6900061ed8000a0ff082483f4f138d123c4a78ac0471e290e861ed83a0a27717b489f46338bda44ea085c05f0215170e2e18632a25b04648ad4ed380863b4a879c0c121e50eee1f183ba9f2b159c7ca4075817e01d2883c4192259426e017909a9ec7151c7b143c18a660f023c6c6110f191c9e0688726a0e70fc48ab457f83ca15fa161c1e3058504860909106832307140c8443585f610d2707c61120e51b0e05d86c283c307847074be9817e2fa2242c0c5090924162f689049f1f17b47c747818cce1e023bac1db0ee91d8e01887628b2b079c2ca5121818e448287cc07921f145860949012a1230fac84850c3818e430a7afc6651ebd3cf61f58f3c88a70fb42294e3987d638e2714c0331c513bc619f82811de2344a8a3c2a7228d457e38986a309ed457616b900705d93f8e7f18e508e6f148c27a46199c0a1a0a228c0a70c320dac29786830f521bc439b82530b961142099c1e702651c9e0f082250529137e0f081a0874304641c284bd07421c9c26f42cd82560b34880515b897a036c084512180f2400c004c61f015d001630f8f34800300fc25e8009000a00048905159807604643564f1780de01a430f829284d308141348f16a0b7011482d51578b3a0f3a8aac5d108e5454e27284d28aff15fc0d2515181a2449a8a7c5db0bca11da219c0d30866403a8a6c5cd0bb608da8a5c389074d452604480870bcd451e1528024a28b1e5c8a1c14500493b4e0918ed29ea71a247a951418802108a89fc2830b7e44f672c862aa2770a04314513987da0f3a52ad13914aa149454d51398a56148452e4273825205f2135c2730bb609aa127c60d049d44de564898b158644d62db842a9a5b34b421d5131824644c408884a50a1d3d6e7ad8440887b10f422085fd212144be8978178a06b17ac81a513381923c8a898c12321e23ee428a512f8da61eaa896c01d0042128c0a48514a257190c1755129819e449e03d809aa24b17b48184d2d8c02026c21c474d9d3a1d3427046e388de38f48888d2d0c3611ca0d6c0b1015e111c12081ac8b6b1b8c2da5123879a01fc1e8501981da406210fc21f0bcd44863608108a23f05fc0d5511d87da11641e650d981a6436288dc66f205508fe22c80b0846b08d42e9823ea2330fdc1d5511787e20f42849c1a12126) (q (ReplayFast.packedGroup 6 0x105423980ad0f2e2ce43c1d0190291136651f85ef0122283426c878315863ddc8b685a90b6e441c5648abb0c0e475c5b486288f0707e451f832d0bde15bc1ce905f15761a1c88383ad16d635b46c4822923be29b4305847b080218ac3c18422a0bf196c8eb87571dca3914398c5a90b56417a26cc1f9147e17bc0488a0d04ee1364561819f22da3d7c2ff9107072a08e455d808d23ae1cc421444d9850e0a1451f8091141a198c46788d3056615bc1ce91ef15761a1c88383ad16d636dc6d882fb054235dc328811f093a0be4555870509b23a726dbc5590cea36b43128db6a3df0e7432d85ef0806475c3ab8ee50e66391431284229bbb0244506832d147e198c4c582810c1a377455d868723de153c17d91f323eb463c56151f3849a47c62d4867ca3df1a1c51f8663220e45b41d68ac3073a36245b58d6d1f92088c17d82a122020b5a126c65b0bde09347224f998cc63e628f6c3771a0e341431290491a1d47ae1ac81f5061547a62558d2e9bab0cb46ea51e7865a04f45d39185196947968ae898a9bbb0cb41ac81f51bb9478e24e8650a3a314c4832471f86b604f41bf871f0e361d3c6f6830b0b8247428aec1f506b2457238ec2bd0df21c741ad837aa3c339e46f684f70b960c2a8e4c60b2391477e30f84150bcd477674a8e071c19476e1d58438a3b30d6c1bf51d78282093a8eac1bf05d90b5617982d501e2056a23ac47505ae0e5407884b2a3a3171c3144fc3849e3f0c0af51cb9ace1bb45de51c988f6189a8e2ce951dcf04fc1274cc986563d641418ee6988f332485c8c46a387054c25951b78cd61e1a11ec5d10bca08f217ac40b05e946a609e8cb6a2bf0a0c1bf515d827a46a26eec4990286100c8af8ddc8b0b11d48ae8584804300740108148a3530c2c70387191c85463e7af8f771f2a46361c5915ca317123c1d5516d9ebe3ddc8aec3f7074d28ce2f785eb1465439e01081509f0f19947c3505f88562b227d6c34f1bcd3bae366815a9c870d7c1bf428b80d601941454e33814e14940bc4c7981a2027a639ccf51962059c6394bef97de05c463c4bf398fe05c45f94dcb97d631d40b88d0c8f0b0564685476b97ea32040b88d328ebb07f4151834f06451bbe1a78e328d6312648c5463b8c16390a17ac48908e5064e83d8e730645038e6228cc702a62eda048c09101c6064c2a9855711aa23442d982f50cc63ed406f90131c0201b40cf81970c76180428c8e711cde052c1d5807b087d18ee33188d511a2146c0a3850320bd0bd64e790b9035f0cf48e54193835e038c04888d511a2064c33182f522c2037c8098e0100da067c0cb82550c0239c431d8e6f02960eac03d84428c77198c46a88d1028e398401284a31bf909565618a3f075e095217acfb50325093e24c86e68327273c85c8192835f038c04881fd06460a8c15889cf01fe064e19e80f7189d038e8c68091069e273c07b86ef0aae038c18a90b91865038e37785530aae153c29e918d01220d3c4e780f70326146455d813f035e32fc70580ff0a42038c2678aaa835f04fc6124193869e2b2c46a88d10a3628fc0c9810101fe0194010801f0032451420a8a6d08f63f1c4c58fc9015e0a040538c06832717bc1a789cf01ee0c9c46788d3041618ec17a82f71f8e262c140860d06fe309461b8c35187630b438f83e508fe05ac11186f10e9e1a7c1278251185218a435881f3032606ba31dc34f139e03dc1938c2f0ce219dc31d871d06f918ee32f873f0df20af4160863b031612cc1ca839d0b122b0a377d18d01220d3c4e780f70dde0c5485c8c568ddf02441a789cf01ee1bbc85d8e0b020203fc03280191f8e02bc66746ef95963f1c4c58281188a30e4374cfc901a91b9e20184f68d9301f404e45b383fa458a1ebd0e700f608f212ac39d1a4109363ae86288123024449c8acb0506379c14691c4812309342ab854f0a7a24e45658283231e2b0c2f5865b119e234c8c6832706aa1b9c1468dcb04aa04dc18a915106fe0f5c68d8d1717521c7c38d8091012a3b943648a3f02b6146407a84ab1576158c29085b30e990956101866305460a0c2f58689064a097412a837f0e3e3b943a79057159215a42d1908d0b5219dc7d682d68dcf2b2c49c8283231a1b9c4c5876b1f8d1b9e565824d06aa198c15183270a9e24e4141918d0c1a0bec33e85a91cd21dec3bc86e91dd64572126cacb049a47448e4424d92722b2c8c78ac3231a0c9c12689cf0546198c373828d05f60db48db46ed81a2028a373c32712720a0c373876b1f8e262c0f786ed20fa14cc5368f730dde0dfa3b5c31523851bb649c828323522aea373c939158628fc1ce8095176e35b4050801d0759093614185eb0cb646cc0c78ac90ed615dc7d48395073a16a451f842b131618348b686e70dda3bac3c2824d0c56069c23c85a31e0b17342ec843a8ed746cc56482830bd61dac39e86ed0efa45b4782898b03da171c8e9c36d1d7547466f3828ca39f0e241d651cd8c1a18a28e0c5b70b45463e8c6918f15964724146820312720a0c2b386890682473409b91ad1a060dfc12e871b1cf21b240ae8d0b012a14f48e08a3f0a063b62624c0f71891473649c8341051a080c6e5868906460a8c84689cf235a472e07b8c30a39324e414191c4a38f066c01251c5868233ac2ab8d669bcf0db46f34e6f803a39ba8c7c5670ade) (ReplayFast.packedGroup 6 0x195c2f6868b0f361ccc772825506a2264c07b8c4f2176342a181c3450cae17b4345879f0d4a13bc4a342558cc6107c417917522da0eb45008e45073a16ac2d486251b6e281c8a08dad0c3a16842d189e50cfa0f0c24683031c41002e38380910cae17b4345879f0d4a0df400580910cae17b4345879f0d4a1e7436684af09b609523eac4790cfa10ec26b8ed089b70aa413b8281068a136c7e38de706da04dc0a2834f1dae42e431185191db2315c8c886a981ee205a311cf431331136e0fe895320fa180409b815b02ba03dc0468f6b128512be04887070cae17b4345879f0d4a1e74366834506fe0a044bd8fc71bce04dc1a78f43137d002e38380910cae17b4345879f0d4a002c1bec2550506468449487d50fb23f1c6f3836d028e05141aa8e6123220a763318dfc8537187c239400b8122195c2f6868b0f3e1a941a2837f012217b432b868b0f363b94383874f068a1e7c352879d0d9a1e6437c873f0e660a14143828106fa002c3118fc6801717b432b897b0ffe1fe43fe87fb128603dc40c897f0ace19842ff8dfd092a128c24e84a51e7e12bc4b9839507360e6426d858b0d52062c0cc82bf004a0a7414d80730015206607b85ed0cae39141ce85ab0c4a3cfc25a89852282125424b84d712ba41844b9462384ee07f409b815d02b6023407b8817137e20640a381451cc246dc18b83150c46270c33085ff047206643ca46239032205c722839d0b5616a431186251392450430e90410b4226940dd8f68a36f08d411d818b0bfe3e244e1437d8cc60a8c1a7875d05ab04dc16a837c8e0f024432b85ed0d161e7c35291b70e0e472e47c834322bd471634591c50f2546de0488707027e0d1415486890932195c2f6868b0f263a543cd86eb049e13dc35885cb07fe46dc6f3820306da0d5481984350cc60bec80381b503720b5c0c581a30ace413448489110bfa3d5a8dbc6570bda1a2c1a2879f0d4a46841bf4707827e024432b85ed0d161e7c352834506fe195c2f6868b0f263a54127849909ee1024105879f0d4a1e743668285050e0d141ac871b02ba03dc35cc0f5012e0be438386b8a3630f843a64faf86b23ebc38d51a78c8619f289dc479227546560b18c1aa2d704f48f55137a26e1a3a8aec5ed0d1a1e7c352915ea26f38343c950498c4a0dfa7e5c49d0a6e153c8304f598b5210aa706ce071d2a0cbc7064eeb808a011c2d34cc98bca08e2370c1ab0dc21b0249cc28106fd235603781c091a7149477e472f868a3e6a38ec6651ea51c6e09f815a8e230a04387c3451c851bee09b815a8d9716ac722468581ee17c6775879c8b5f060c17644ef8502390a26cc5ff0b0d0d661a2837c84ab0d141bf4237805200b425942118bfa161a048c091141a1a145658255065a08dc55d90531556125c09e84d9127217c40f88359048208444e7865f05320c34388870f0dd61c748b5913684232b2c26c89390506024450681f10be20d4c09e832d09de1c44375821103163e62277c66303e20cb47ac830d06ae0a5c17d90da86b324e44c58359199113665658255046e2aec8298aab092e103c3438091141a1a1427789cf0cbe0a6426c898b0d961c3c38e8ac90ad218742d746cb827a1bea277ca0d09b2262c0fc86630c021464883840f0d0e235446882fb054245f427785430a8e19f4220843b2022026488c82d7004a159c07044efa0a62aac28c9107081e1a1c76c907d0e1a129430f861d029229b41ea8ac9234e14ac1db855f1a4d1366196828122b908de0488a0d065a2b2c11b893905061b2c75b4237812228340a08499065a08dc36584ef139e0a6407b84d88d970cb4703871923b113be0488a0d06b60244506832d02820bec3318acb093208dc18591e10e5e17042e3877b0a9e47c43144237959609543008091141a050419682770502262c0fc84ef139e0d4432f829901ee08ec11b808d0316057c15f86f90d9513be5658281131607e413b82550c020244506814109320cb433184ef0e26381c35186cd0e321ac427b84f314da0ffc28e84890c3e11b41ad852102ba0df4555808d05e613941e28239087e404433e44ef95960a1c1428091141a12647e5853d0a9e155c1ad832d0282198c17d867d0b52233c469830b23c217042e3871b0ef6189c277814d197e32ec1be852107ca047c3a64fcb812228341ad872f81222834196814109322b2c12a830b0b9613dc3ad86cf05420bec33184ef029a056c0ae872f164e2ca4078808d0aba157c32882d70cfa10e41c590108e6306641d5471f9c1e46c4314471d8aca46da37dc35b1f95136618685cb232a13da12ac4d9012228344e7865f06520d4407b82550a9e1bec82487311586198438e82f30cfa16a438f471d86520a6438e47318e621c7a824c9cf0652479237dc091141a273c194835104aa146c34385530aae03dc14c8a3f05060a0449c898b03f21bec56185670cc217fc8ef8a6d08f631346eec0e101fd1bee32f8a3f0ade0e7439891ed1c8a1bec15e4255939e03dc5b08b63189e42ec08080ff00da0384330825496d3105429985128e6b0814100802489b302445068a3f065a136449c8353050602548e5855723cd13660488ddd09b214f42a785570aa6146c34391f50a3628fc1ce865b0ade17bc33182fb22fa19f42d490491c8a1da439a8b6914da417e23d914096d31a1c46a88d10c3e)))) (q (q (ReplayFast.packedGroup 6 0xb2c012857b1d2507de048800b042603cc09e820b05660d6c32b85ed065e1a343cf86a50f3a1b343c98e07061607dc1ac837f02b6057414282870d710e5e1b789532066146420790532262346214fc657053d03ce1ad86570bda0cbc346879f0d4a03cc21183970532457c4774423860a0d44197835b0cae17b4346879f0d4a1e6c49c879d0d9a3b941cb8299128607e409e837f02ba09dc04691b6872f0d6c32b85ed065e0a7e09e8f3a81e7107c34383051dd2198c15082fb01e6159c8c78f9506a6128c2528fb51f32436c1659007211a066c1b7857b05da015c012826704be3a4a079c2a105660cbc1ad86570bda1a343c98e070f3e1a943cd879d0d9a1ccc772813d06b20dfc0ad815d1e760c2c1428287005203c407a80f3011e0a7c2e582f905ae1bfc382818b1f1222d434e8e9d072e11f421146238b520e0a2b2c4150a25084e048800b06b6195c2f6832f0d1a1e7c352879d0d9a1e4c703879b1dca38348af813d06b24254109837f02b6057479d830b05e626fc142828701e203d414b81f70cc60be416b87010316067c35a8aaf1f12025a27bc6251b49084e706892882bf13947fc400b82be002c1ab80910bda195c1af8947068a1a343ce86cd0426264c1a880f702b605b4181c3030a7a152c68543039a1a09562ab8d9a8427198c15082fb206610d486d9007042606fc1a982d7140e067c2d58a0084270a8486d900706a60b5c33f819f1401057e00583570122084c29e854709ee14c429982a91dae057c192832103fa15946e9415f85520d5c2f68657026e0e7c61590b9034e0d14345879b0f3a1dcc3a786cd02be460c0ad870301ee182c4db8fd11391057e12a91af060603dc31d815f189e2c04311808d06aa3e448b944f78426152c29e800b06ae0aa427b8fc7064a07f48d0828d19e51a16803903289ef0aa404886570bda1a2c3ce86cd0f263a5410985430a9614f428e81371f160d1409b8e6f02b634bc07880f7095626fc690866305f60e0c80882d68427002c1ab821305523b5c27b8325064207f483d85659dd20d5227bc0910016084c1ab85ed0cae04dc0a38145073e13dc1a2868d0f3a1b347a180910cae17b4346879d0d9a1e6c77282a91dae205c73091911db237f4311866d0cc210ac4e186cb139113de005809106ae084c1cf8137235e0cfc3428d12873f05140a382a91dae3ba433182fb206610d47308dfd200e128c16b818300490e0e33182fb0cf90c0e1408f431285084e04886570bda002c345879b0dd60d5c1548213068a0c947e3832103da07f41818355209a198c17d9033031646d2109c2a90122195c2f6868b0f3a1b343cd874f06ae04dc38382130aca0d146f3815b01ee26fc33182fb069e10d433e8929037e16a482a8ab4842702441ab82a90e0e39bc09b86570bda1a2c3c98e950f361d3c24c824f09ee0ffc2e282131bce0e0c1aa866305f640cc21a867d200e03942d482d7029639a43138e29202201ec48484790bfa10fa1c1c0910cae17b434581370f263a5424c84f706ae0aa43838213068a0ffc358879d0d9a1bbc85c83830aae154c28d86890e06187c8138e4d08da2bf484890ac87070d5c37790b901220aa43838213068a04dc32b85ed0d161e4c74a849909ee17141ff86b10f3e1a943ce86cd0f361d3c344839f0abe1c0c30f8e4d08da42443888473070602041798f9302951c461ab827706ea3e5c0648e1d23491c0e7a189a4873f0d5c76b856108f218ac1ba8c3919fe2d1469784ab0ce20bfc17e8d210ca200d41f984911e89084e09b86570bda1a2c3c98e95093213dc20385c50b961ac4127879f0d4a1e7436687990e7e1e6c3a786eb0e220d148d083030c5218ac109904d07ce030c0e884830e761c0c392839f09663cfc07a82f907051c4609b83570dde45a48d783271e851c1e33c91be873f15c41cf456586be25ea181c35f11c509561af895c801702442f68657001614f42a5854704aa0d14345879b0f261e7c3b98e950d4a0c0c4fe85310a66441c4fa89e506fe3464694836f0c4a459c7078a0684ab002c2a5853d012217b432b8255068a1a343cf86a506fe46841b68d18895f190433e425584aa002c2a3854b0a7a02442f68657095e14c4345879f0d4a15943ae8fc70e22254c4b98943081e180421d8497072a3cfa2b2c34509b70df468c437b82a62eba181c51d1f19095600585470a9614f404882550a3a195c2f6868b0f263a5470a879f0d4a0d141bd853306060dfa1bec3151a150dee8af892886070a0c168891084ab002c28e80910cae17b434587931d2a38543cf86a50a8e152c29e834504aa14cc68c836d12722574168c47b1a510956277897b1f8e379c1b6834f137e42e407b8c56801702442f686570d161e7c352800b23961c1c00589fd0d0e024432b85ed0d161e6c3b9825513b2146420790531db218048ba89f50c821254325834505a2251c70f90270c3a279450383d50aca1e341db85a90b56363c5008f7706a10b4632b85ed0d161e7c35287990e7e1e6c3a782810c1a18cc1bd862b0b520bcc3ea425581221c1c00589fd0cae17b4345879f0d4a0d14181837f01220d1434386570bda1a2c3ce86cd0f363b9412a854f0aae154c1be8351132603dc13b8d07166a30c40b0862501fe023468782d104690df620f866305f6463c33e8a010b52391212ac091068a) (q (ReplayFast.packedGroup 6 0x24e04989d520a627dc4f48ed70a4e1e8c3d28a03104f18248c3409393d238843c98e9501263b9c4fb43ef81023c820aec6090a5a19a434940f587de0f42049c9e91c421e4c6ed83450126277c7f38a06812727a4710879f0d4a1e7436687931bb61e6c772809313e23a5c0054093888e107c4f48829104e14dc6fc83c1026e00841d3815b02ba03dc07a80950126263c47a916d13fe0e7470f8e3b03a216a400585570aa60d8c6918d1f06fe18947654f739fd23a5a72cc08102911bd672c86f49ed718241418341207d3da6297869a9eaf04fc65f4e998cd23a627a1c36122ad3c3e33487869e03122c1e84ef78b520b0a771c7a30f493b5e00589e88db3071436c43f58446163a099c3f5006a010406581329da304a407c4ebd81a20a52104c0a1230a082419140fd8032019407e4eab8c163ffa749c2031ead393e73b8edd1e9d1c561b487149c8b1a1c8ef410b80ae042a560c6691581390e3438a008e3b159c38e4e3b8cb63f322cbc6670b2d388632b8f1a82bf14c40af4e1f8cb63912519c5ed1465385e1559176858717dc7d44185830a0b0a706c03d204138161549080835b072c0d6498392e2260c1db895a9ba701b46e941bb837609b26eac5311f95374e03284929b6f181c313463b8bde18ea1c3c38707512e9e6f68e79174d3696304862699e31a1c2b4861d1c3d2e9e7d384f8973b105429985168e2b3a346f7871496c314b454c47a1860a0d42389c7a10f5a1c4c351849b0a3e1a0c2e284f8966f11ec5234ac787961352560c6150a521a0a557c617155d2ad60fc826e955f18544ad4a6b8a6a3dfa1d1c5fd1ce20e8c01248c983fa41721d1c3a30875199619c88c9027a3b8a2c2c6650b0928062b491e28fab149c09f87d50d2527d62f6868a85b30a8c16c80df1c0127961e283928a2b193c28a49d9803e05224e6c095139303dc5c749c3a17203fc1588320936f185c4d2c76d1c0a3bda4c9c07b222525fe24e8dfc92f704f41b483091ca125ce2ed823a92a706e417449378c9e206420c851691df45d48bc850e91c7379c81383548b2f183c2cb48cb866e07c42fd8f0091930ce434748c78bfe069245ac1db051d206615590048fff473c87a85168ffb033479a47fb86c62cda3b2cebd0ec9161636585848ff300cc01882d88f0f0d843c347d984f23eda340c5231df9170e34085c28f0f185c728463d8c1217b47a045c9a0721e4a2e1c5c30c7a1e1c3d087a7209d170e2e485c28fab38147c5478d8c2e0d841a28fe28e6b17ec1a18f408e1f133c26986470c96128424f80470e1d1c963528e428e37051c0a28e6086cb04f41b2430b86160c92388c3450d1d1c3e39a85e68e0f102c21f47058d9e1c6a381c2d3059a0b62380c15917391bfe14091cc8dfb0fd41d746f58502183431546cb806a00cc2c54585a38e161235cc0c91bc91ad62d48faa8d630cbc7cd44b5974e341c2108d0488fb33c468b44759d5a06e473a445f830608e21cdc40f08810c0e2a18d2e85ab043c25080ee853f1bf43cf42899f8e04dc0ae409180fa0282047c7931d2a093c24c87990e7e1e6c39991c30851002e005808f14160d6c0058091011e282c14489cd0cae0cbc34787931c0e4252144c00b011e282c1ad80910cae002c0478a0b065e0c0c14490531552125c347879d0d9a1e4c70387990e7e1e6c3b986f10a32441c150840f05aa180414f82f7011a0e6609e815c85ef11048c5844285ab24dc0f89053155214643b2813720fa2da42a18a6b070616a47078ac708be26248d08f7285130acc5058657147a0d6c197868f0f3e1a943ce86cd0bf204f41ac8f0f1baa05740ad837f0236024c0e982890dea0be209cc5dd0ca1023e181800b119223340488657068a1a3c3ce879f0d9a1a9416a89cd01ee023c51e816102b61464207808d026e3764755851306aa45cc2a38f90811f17e407b8657068a1a3c3cf86a50f3a1b343cc86f90e7e1e6c77288c7119605840ad808d011e024c04a8137027224dc7e381fd13124674721835904ee074c17b84751582159c33085ff1bfa08e424a818b1e7e0afc1cd83991c2d11d62fc80f70cae39141ce8f3f096a125c1cfc3e90e990b561a2866305aa0e7c4c491a10e1d0e7e1b6839f1f8d0b5615186ef0eba0d3c1ab82d48607024432b800b15720c0c4e6833f0d1e1e74366842381ee1c6a181c00b01222ae432b830314160e5e197913686070a8404882fb0cc6002c1818a3d1572232446686570d120d1434787931d2a0e5c1ab86ef086a40cc80382d71c52060c2b385fd1c7639c48ce82031f8e179c09b861f0d6229aa1cbc657068a1a3c3cf86a50f3a1b343c98e950d120a8417d8663119223341cb842304060db47e38435206604dc0dc900701ca1ac473882d714d638a430f85671c9d108e49b8e8b13110e5e1a282a1069e3eba185c1fd06a90c0e00580911572195c2fc91c4854f0a94153429f8cc617fc7bb819f0cee11d2142c66b1ccd084e30d85a083ef16dc7d540f3a28e1942005c2130d0e024432b85ed00160cbc346879f0d4a0c141ad893901e60a7c0fb829906a226644a1851920a6457c5b089b7060623bc813852b134907de048800b042603cc197835b0cae17b4346879f0d4a24e434383051dd2198c15082fb072e07dc1a98fb51f32436c80382ed008a099c12f81b91c52159c7ca80e10946) (ReplayFast.packedGroup 6 0x431a4ebd1a3151d0fe61fc8ec893932e9c3d249c59d6239942cb49a1935a2a2c48c8a8f23662a1a185c30b0641265e2e69154920b0d546f348c58bfe16dc80a478d8b9a443a39acdc51836112c6df4719891211ba386c49d09a9160624e8710878b34942258d28853f0d2c7ba829f057d07761b087188377275c0dd81dd078340842968aa683bb2b2c829851d06c614bc46088c514d237e41e08145028e39841e28315063a1c340ee83af0bfe0f5c2c0897e83bb37e418a8147082a2a348298a3b118a127428e89e5228a1cd485c89cb01ee1e3455f839d03b91e362ff819903f51cd6331819705b11c362978a691bf20c540a288c51182051c7309053147624d48c2809512fe0db4331828d11c20d1c5da43c5878214dc6fc8415151a414c24e8735078a0e4c1d7870d0dde393485c89cb0c3e03dc6198555210611ba386d0531476127449a9185012a1c3239ac14720a628ec24e83a70f1a24d48c28735012a180c386c71d0e1a2a323c6ca8d14761bbc85c89cb01ee314c6198555222631542108b8e8e6b051c0a28a8d1476231449a9185012a2efc1ce8abf0b0a1c3685c89c91395077619e8c4a8377275c81081bb06c6147424e87110552414c343870d0cc63d4c50081390ad615b42e785d5028a051c01281dd10ea22dc48286570e470d1477c47118086011c26a46d190ea195c368470da0a614bc154849d0a3a1c346ea8e43148a28544d080f706963e243ce86cd02b604dc0b5815f0cc2145c7e387ff1c16298420d80b7073a2f42386c52f20a61c344cb8a351d023dd2386cf7b0bf23c6c741879d1512271453286cd069603dc37d8df88da320f474388b68ce719cc4bf41bba04214b40dd44db8c360f421ddc6611bf906ee4eb8e8b028a29d438881bb01fe26cc07b834b189e0c5462b8173184641bc61c41bb93ae408482f84150a3a1c44287864f0c823a2c0a2905d20aa051c8ba802520fe29d432b84471fa61c3451584891bae0eec18a834f123e0d8c3c687350bf63a0c26d896f0c0a2a948d681ba877728ac0128a750cae38048028d950316060c0cd891f090235643688a9f0b7e1cec3cd87231dca15d42bb85a9072a0eec6968d8f00d2448a6ebd05f082a1474287864f028a417482a814722ea00943338aa505f638140de82ed062a04847da470d93ae408482a905d1d16417c20a851d0e22143c3278fd3028a051c8ba802520fe107c3868dd69fa7051c0a28327069a401448f470da0be1054343851d0cce2a9430d8e17037a1c348e081970c05375e53a8657026e17e4346879d0d9a1e4c6ed8ef90f0e375c552896f22e2247a388c9d720423a2c82a814720ba051473081370d0e140c53a82a90cae0d14388879d0d9a19440ad86631fa53a2e810905f082a417482a851d20fa464c0c98357064e2e7424a8fc70a5a28ac53a896f0bf2195c77c8e8b154a247c30d834f1c9a26cc4f08a9ea0bf14b42978a50a0bb14b444650558a5a223a827c519091210e2826c49d027140860058a8e93c30e7479f49d79412282c81085190a5a14bc4f989e11baa20a41a289d70bf227ac32b8ef8a07303dc2f88f88a043282c8108a0b0a6e40e2820c6011d3d40e629689f2a04314bc4f0500b85561942802ce610d0e198c32884a320c60092800c36b225d3fe66c48c4f0956365a211c33d08453fa6196871484a3100c27a424b84a2171c1254fe58c2e360a389c6690e253f8e24585609fbf0da409e8dea9fa31a847ba4ba79cf21cda187c51f09361c4c5d3830f0f4a171c34146e78f263a543734fcd88160a6a7e5ce7f1cca1e027dbc3ed07a13ece334852d0d053ebe318868c9c9319ac72440f38cc61a1c2ee841b01e504e634381390a2d170e24b86690b853ea633386829f4f149427a4f9781960a4a7cac32b22bd3a860f8833706ba360e6c18ea10c624002750ce510c5a360a744c5ed0d1917d62fa86550d190e362d385a3071a45920d1c1e503451c6630b8ea11d121c6431690389e933d246fb4f939d2a376c27a84f30b8a18d43414e498c223922278c49b0a3e19a42784737880a1cda7c6c0ff21723f92392c2810e493e262fc8f369f0f376c7294f7f869e1d741518f8721a63cb2795c07b004907761a781dc9e431a1c8f14a0d865a0d1450649df8cc600cc01882d68e07198c38141dd8cc60a8c3fc89de83b307640ee4efd82fe402c0c844f98936050c27c49df93be1d72744c5bf1d123a8276ec3f1079d28162f98a049db7103c28c843a9d7f3afc70f49df93be1bba76bc5e508753b0e0058a909d7f3b747104e338a4e14b45374b37966e2892214ce4b0d31093e068900e811f0e742f98429011e1a340ab8159049e3afc7194eb587962b1c7a38fdf021e3a126f0cde11cbb1a8c7d94e3b9e563bf26ffc6691bfd38ce24c839d096536066c08d489b6f148c34d4d23867204f47a086371e7527fe2f5839d13fe388268fce690ef2376c8c34a078c121a62502c4991d851bd637a8f1a9407148476d49ff9cba417a4fbce1f1dba1a324f8c5ab1b6d1d967e7813d0ec91c96392879e93d3105428b49df863a3ad41eb81971ce91ac66ec853f03251a5630b81f506ce0ce434a86b08edb1e1c6f791ea8c33147c30c876c93ab0d7c719498f85e60bb2306c60b0c1a257247ac6a30f56461a414ca05012727a432b809313e23b5c74b8e4b0e21))) (q (q (ReplayFast.packedGroup 6 0x133c29a84370a962cfa026c3b9035a115c0288385009a2c142aa8b14870b2d0c2aa8b7a80a301dc1ca85dd0b9e154c221404d818202ec026805100ee159c2b4855f15d62cc459d842f0eb20e1425e8ff5077a28a454e8729073a1d2426e4457835a0ee405d80c30baa177459f8b1115e62dd429f8b7708da02e40b38f23164906b61dc80bb018601dc2b4856b14ce445c1ea8b1115e62dcc5bc846716ee12ec0b38b250eea2bfc25581ac87732b541dc8add08ae2b7c05f84eb1599115e2ad845689d72b441dc8add09d62b542ae8077072a2b94568864b0ad215ac57084cf0976445c573816715a61dd438b81ac89d72b5405c854915be02fc566872b09d62b4a22bca6707da115a275c0b902ca058c56c8acd09d6119c56f80b5018a096c56b43b995a2151456780d90dae1b641dc817115990ee625f8077070a013402880b91e46111c1dc86f70d8a042236cc16715a51b5e56a86d915c915165688ad50dae12fc25e8ae50a8a2b8236bcad10dae2b7c05f8acd0eea2b4c36d816715c91b6e56a86d98a7e2b8a36bcad50dae2b3405e8ad7169210bc5738acd076217542ee864b0ace15a428e844f09aa11dc5268a4f0b56294236bcad515a21dd4569816716911abe80e86d689d7116421bc5690ad644e2217c3fb09d50c0606589a0835b159c2b48a7314e216ac53a413386c62c3a03bca6300ee2ce421780770aae2bd203bc42f14c6159c2b58aeb223242d45a68b6b165a07440158041006a2cfc1f3813321422d0c0d68b3116de031403b86db22b22c1406e8e6100f21abc1718b2f157a064203bc77516361adc5a285670ad643441d68ad5083e01dc87941ad82662cfc02080350ada15ac18080c315aa01e401280dd05fa04cc020856b0ada00d459f830101862b5403c802501ba2c148508b4316d62cb43ac8b2f02fe032c5a683e703ce38b41f58b3b097a06b2180cb6b0eb204cc597803d169a2cfc1f38b2d03a200ac18086ab0d662cbc5a681d10ace42447fa8ff6860342845a1811916d904ce5a68b3f07ce2bf421b8ad501860c0436c811b023a2ccc0998b428db32dac5968759165e05fc5a681d1005637a43ac8b2f019602047064301967e10dc56a80c315fa2d341f38b6b165a07440158041006a177c2e785690ada18fc5988a450d5e08e43e78ea3142a2c1408a86dd0482056459a90a10cfa0d5415983010db207045974b718eb219341784437a21210dc5a24b6f8c7e135c33e4b6b96d618fc850867c96d7427c86282c715fa2d145b5843722112dae8658b3496732ce48114b498a922b9251ac0d702f913ae2b385691d8912ce24b84b2885f298c2178a3509d6435c5a24b0f8be6195477644eb9636159c2b5863f15aa13ac0ab90a1166a0b2488c867c946b28d45878a62967301b48554b0f819e46ec855442f95b610bc51a89f714c62ce45c08171162928d65318557146a42aa564cb71159212e425d8b0e95932dbc25f8b128b5b048c7dc442f95b62b2401c80a514c617542ee864b0ace15a45a48afd005210bc2398b3f1c7202fc2268b3b1c4e42845a184cd023a12e45268a4f14a617cc32a8f4f0f363b942b185ab0b5a3b2a59cc5670ad601ec21b8f6f222927de02180e513ed10be2178b4495b7152c29e8b449593298c06f90ab00da03ea531ca6316d52b0e3258043008e134255fc0411ef92af61598e0a8eeb01043ba4a678ad215ac7db4a638aae2ce24fbc56d0ad600bc795475983b6095c3ac49a184b63cd2499c0cf1c3923e611690f8835707240d548818c12183c499487f80d605f2139c0c904e521ee582816315d51dd6018856d0ad6020406f80248e3f3a7400590b6885f159c2b5842e8e2f2b6c57084ab159d0b2616490a88e13196c384409ba206026a384c5f313ed1abe56a8b31041a2cb2309c79d0d9a05822c9c00b150516460ef81c089d737a457e44e382460352137c26f06dd0ff62028fa687ef37dc81888f885fb19342b4856d05d61dd431c42f9a1662cb215ec66b0b25063617c867705f20bfc86f82fb05fa0bcc8108abf0cf2002c2f585d50bbe159c2e78569214e2a444d0887d110226b443f8a8b10f62d545bf833f0caa344c303818d0f361e6477287730e9e1be42b186130c4e18a41ca83e112ce11e413b828704720af42c98591034e0ec413783fd018e01c215ec6370cd60af408e86ae85f313ac1fb90990cea1c7c2ab8b310aae154c5318b3f16662d0c1f281d3023e0be438487170016138a531c557056642bc5998b7d14c60ddc59a4a639c1603e41a886391f8e29860ef875894bf159c2b4877180d2019c2dd471f89d61c7c76185690ace16a4810800b12322a1c54586550c0e41a238fcec30ace13ac1fb909900162a1c2d485df0b9e1c7c39e8e77031608e47088b448e3f1e647a744e78ad215ac76e43f78ad2159c27585a9204217542ee85cf04ee07a47628a6107f60fc41fb847109ce10ec0058a27149211ec5ba44e78c96159c2b4853d09ce1dc455e8ac314c6297c55185ed0e3d1dc63b88ac914ce195475547718bd6181c314877d0ef61dc43508f4f14da383c5554abf8ace2a260058a8694cb033c1394a6181960a4c32690e2948b2d348708b3089d718fc33e85d50bba192c32686450ad2153c2ac84eb09ca150c78a850f08da29545c04a358bba159c2e7856b07e611041d64a1581ca) (ReplayFast.packedGroup 6 0x37dc3cd87931dca376c7588871226a10ac77b886c88af21e422b8ee910121964030805f00ba018c007804b03f221d430485ed0d1a41d43cd87930cce1d3c6ed887108621a6222bcee910120c9c19a8de7103d02ce059852d110910de007842b1d6222da218c3571d7510be04b880287d737dc346833710010ef601d8f268773063c72743979f8e0aa474781bf18550e1e0078eb1085622aa1c2c42b11790dee61b8bad02a632ea1b9c5ed0d210d362fc8f30857705ac0b18c82851f2fdc0b38bd685130d6c1968d02836b337415d8cf682b730e41bd8cbc813f34848f48c38810b19847ae40378bfa1984365400f810a00dc0389103001e027c0da826920a6056c418852f108909a6134852f0a562262134c8630a5a21320adc51d093a056c297885f04d2052440e851706d204f42ee815104ae2012134c15b0a5e217c2fc86571f8e379c193868d0f3a1b3437d80f71dd220120a8c2990cbe17e40a8415b831a095c0ad88d084af198c1508f2082b7205c3548f8906961e7436686fb1f8e20bc09e815a836b003c881803700e2021404f826904ae12746fc81b5026e05240c688d11bce37f419386632072205a12bc269006e01c404f8257001509a601b8071010a0984422852d036a20d2130c02f006a413a12bc52d06c6095c3df81f9111a224c30485ed0cae1a2c7418d230f362224410874f23a5095e04a88931f9e0d343b2879d10421b3414441b5810a105430f800f220600dc038809f20a612746fc813702920db412b81b506c600c40178261073a22cc38e8e4d102a27343e9426182fa3bd20dac03700e2021404f800f220637e40a48de7064e195c829849d1bf204dc12b85f90d1a1e74366815b20a612747478df9026e095c1b68de701ee09840da880e84c30c9c32b85f91df1095e6f3832706da210c7cd85f101ee200c0dac6631bfa05f43fd4151866a3cea04fc03700e2027c43e852f1091027e01b8071010a027c881800f10fa14b44338e8f10e2052443c8de7064e414c41985f91dd2202432c8ef8813f21f4296852f10ce37e44244085806e01c4881800f010a027c293887d0a4e234432b814b1f8e0e5c41740cb8bda3a0a059c5270a42226204fc8a7013e0c141b4815102fa46a204fc82302963f1a042c03700e20d5c1b680851046229c296852f110a214c747889f0cce183c4528e510f4a1a84774880b224a228204bc66305421fe2042c03700e2149c025c00b10f900de28e80430082011c025803710ca382420a88a90a42454c44d4037809600da03cc045008217942ec82748097012c03c80838a5a14bc4284079808e010c28e84d5093a149c29788548097011c020851d1c121054025851d008e010c8a9404b8a5a149c4434037808e010c28e85250a5622a4386889a800f00f401c8ca519122f7c0418007006e2e6c02580790bfa38a40248c87195a025c647820d0f9e1f140428571194e10c46504097819622d203cc03917be329403c8ca7019a0ee203cc079195a021404b407980f2012c01b8b9b000e020c01c8bdf007a32240ef85790af6328464384210f72083464780cb051d025e025803717361f3c04a883e80f3012c01b8b9b007a32246528e290092321c6568085115e20fc2b88373070e3282025c0371736020c01e8c89194a18042ff8049195a012c1f68373194e021441f404b810617fc300803917be32941c38ca10096329c06683848097329401e8c89010617fc0248cad0c0200dc5cd8085084220fa01bc007010600e45ef803d191232948618459194e00dc30082310bfe321c0248cad010a02cc457404983be0fc42ce85ba806f00e487c8bde800f00e45ef80071736031c01b4007800e082c134803917be00f46448265193e095c647820d190e163c1638375192500de003820b00723fec5ef400784d2020c01c8bdf000e2e6c06380790466098404f4007807a32240da81bf00722f7c1328c9f04ae323c1208ca5000e0124025803706ea320c64980c9025e0ef40388e1b07da0dcc6568ca7012e021437943bd807a00fc3d889c50f5d0dce1f683eb194e10846504269807a322401c8bdf04ca327c12b8c8f06e6326a130c03d191206fc041803f0c021f5c4e287ca816715c465083eb070d020e01c8bdf01060324641408380722f7c01e8c89194a2c6458b8261010611a46f24085877a189464740838166007400d8083010a38ac46a83ce84c300e45ef803d1912329458c8b1704c209a423080b083c311640f080b30b3e104404185e6877b00f4644803917be095c0ed8f9687730fb41c2c4590925078606683ed08b243bc1e741ad86c60d6c4a341919fd6198c88040ef8d120d42028c21b1e99013e2918a04809b013c2af804f009a03bc02880b91c3903be03b83950bba173c21d910916ea02fc57a405185fa013c026802f0172014403c9003015e17542ee85cf0ad215ac2a8853f0e1e11b48dd83d080a3437457780bf16b9013e05c804f00a22cfc05f80c515d62cc44d08b7080a3013402784331689013e0268b1b009e014443d404f809e013400c90d91689013e026864b0c9a159c2b68b3f017e03145758b3100f2014487c81e101de082c0d68b2d0eb22cbc0bf804f01720acc3578190835b42a417e4051805e15b42b58abe809b0ee402680510ab615345a240518186157459f404d8772030c325804d09a2)) (q (ReplayFast.packedGroup 6 0x3c8202fc0811ba1017612382451ab5013e6048c0104863042025ca870bee082c548830507ee0cc40f88299031e19742fb879b0f321e4c37586f91c0e085415f8153061900de00e90e6806b198c1a782d2806718040ff8099047100c6006864f0e222794012402f840a02b40454011879a448c1e8859908e50036006804a801f17ac1b086171d4a395c73f400d801a2304008800f00ba01841498281005e00c46228557185900be0068ee9102a03dc43c4011801e1fdc006c00f009e18240428011006e09a400687e31dd21f6c00787b3069241a42d4802f0fde063c620400d806e0aa402780850022003404b89df064e0bcc744879f06c20a04777402f806600d4108400d8126021401a802f009e17b4304805f04f600444fa879b0e9e18ac23c901f00c6003c02e800d1f4214bc057851d0a4e0bd4429409380be013c3048085002214640178035227610e2031c7a50d4227d202fc04f010a00dc13487b500be41ac3d2405f810a00dc134805f0f82018c3df8e5f04c21eea031c085006e09a402f90530f81017e2938fa0806f0214008804f0bda0d9c0598ee9006e0b0c3db403781660214008804f0bda18240f68063103e08f41938037081e102c411805f103900de02780850022182411e83271d121e6c3a780370bda02cc0f68063104a207c300800f00ba00bc0198035087e11e4313862b0b5216ac13b8093047215a42f185db0b46168407b81e1070e091c7a086350c6e3cfc2b8829e870f00c40198035179e15c45e8423d8c0217b40178033006a08d411e8277087e11e489e89f483db02cc77488010d2a202201bc0370109018e19a80628167003c0598ee90fb502ce00787dd009e44943c98e0705320cd404283670f66180402e802f006601841b1830703da02ca1b3c04f0bda182400783670fba0cdc0f88efb1b050d9e0428011009e17b43048033006a232c13d8ee910020fac89f879b104a1d3c2fe917f0b0d004632986570caa00444364269801e0174017803300c218040fe80b3852608e2042c36706c2013c7748085100602cc3d28a071ca639fc334883b106a14bc29388311baa20da059d06b009d021677480850f4a1a847108f89101102161b3804f140e394c73f86350c5a19a40428889016614742f6800f00ba003405782690c36423c23c86f4810b021428e85270a5e0e1c438886b109215a43394387870e227c4298fab0b5216dc75f889c870f013c710879f0d4a3ba41b38387101e0cfc2774387810a3ba41548689009e17b42b486731402201433089e110ad0d9e042804f0bda003c3ef87e30cae38843c98ddb06c63a0c5038e530fe2147433485690fce149c29787ed0ce61f82042c00f06ce1f7c3ee8ee90fb63bec14c8335009e003c3f18e210f26381c32b85ed1c323a0c2e187b30fe21f9c04287ef13fe3afc35a87e086cf013c2f68367070b0cbc0314367870a0d84027881f1c421e4c6ed879b0e9e195c2f68e831ca6024c3348821050218cc31d85a91f562072031c36700c50e1602785ed10360d9c0319043064e10ba161ced51e05018e0fa8fe4809f013c43a405f8cae148c71d404f801e1fcc30b872f0f26376c70383610d323ba4408804f0376461c450404f86ce1dfa007cee9001d004601980350bfa162a007c00f058600443e9400f80220e1c460804b00c2017c02e8063001e013c3bc82959bb610c2027c5eb0096018402f805d00c6003c0fc8457005e00cc1c2833b1b4a09dc11c86011086387c23d876110be3a546ed8e1508c23ac44528669117a3754449401185860e1c7a782950f26376c2f984570096017c02e806100c6003c0088eb108d222dc2158e8f0b52013c75f8cf1107911a6025806100be0174031800f08630d8c5034295870e0b0c7a787931bb6012c02f805d00c2018c14a87cd001e3ac450387c906ba10dc3db404f88ae196c02588a1009e216219dc6090c510b0e2188387031e11a422b833b05863ca4460443784060db481242c38096017c02e806100c61e6c3c98ee51bb60b0c2d4843688d3082c22b805d006200cc01a806105060a5469e8c3f095635042a78d3e886320541c3881108ae196c2df879b0e9e012c304905720d23d64407438788ae012c0198035070e20343308589010a205440885a90f6a195c3049068870f0e1c23487c3115a07e4459804b0c12017c02e806100c6344c2f6879b0f261d3c6ed800f1d621a6421888aa88d3115c32f804b00be0174019803500c2018c33085890b1616dc04285e90f921f4c4408667067e11a21c3c04b006600d41c384d50ef2376c26e86610b1216dc45e866708c113761c388b289ab0e1c459804b006600d43308589118216a42684387806600d46fb879b0ee61d3c1c386610b1617f426a43879bee1e4c6ed879b0e9e012c02f805d00c2018c45684d10b520e1a26ac5d30b9a082c025805d006600d403082950c0619842c485b70b52134436888b706ae1d9c3c044d18c1239a2234c00f20e90216019803501090e162d485ab07091186030805f00ba018c007804b0d261824460401180c2017c02e8063001e012c3cd87930e9e376c75884610022182474c8a070f7e0d5c0fc8eba802300448b3806100be0174031800f00962234334869706ae0d741cb882a88c3012c4448e99116d115e774806100be0174031800f0096202443c84570f7a) (ReplayFast.packedGroup 6 0x344c4964289925e0504474828911e624c47c486bf0f2624746ed84d4828324bc7c789310cfe2404829891d0a5a19a4497814106ae1abc7c1467f8cc60a24479868102820c543e386bf0cfe247235fc92f126217e41a28f728d0324bc340892309e30a2447989150cae13c232dc28911e6196c4984681925e245414488f302820d5c49887c70cae1a0419385490326146428e8531120224742fc86691f051a0648a814106ae24c47cd87931bb63da44868df9123a19a4296869687971e94350872e851324bc49682890f4a1a847c79036851324c4304814106ae3ecc48e82890a4e14bc49183cb12190a260a08357140e24c20a0c9310d0223cc1b4813d125e0d4c0a08289124637ac2ab852f0a5a1afa1e5cdd507951afe48e853712191abe32b89148d031a0449783450d5e23a41aa891513863122357d033200e19d2340c363126113c649884f1123a149c77184d48ceb10d47148612879739fc49541418a4e0ce40a086a30f3a0f2a0a0c1411f162452194c29906520c1a079c41901e513563e3865b0a4e14bc491890d20a637546fc84151256051c333878711be051426a86030731196e7d08eb111be09d449545c98b921cba314c52706c6108c09f8f930d8d184e15082fb032117de0ac8ba484eb1874101836d037e3f1c1b38ead010209d20f5c1e503d606422bbc60f0c122602163c2c7034112ce1c583aa8963009c0608e9c84c300ec89683db0d7d01e61018fc706da01e413044578a4e13ca212c5670cc2194220bc62d0c6a115a1e5c6910d1e16f43168e9a858317fc80a42bd8c1e3ea211bd0910409043630d8eeb1cfa0f2c7d581bd03be00342cf84171e8e11dc1fd80cd021a01c2006cfab1cfa077c0de83cb0c363bac35784cd158e043c0938545001a11da050c0a1014600647d8420f8dd61e6c348416181a6124a057c07b029100d601a8345006a02bc4398027005217b43098690815f009c01481610d9e1e7c3974035806a22fc43b84e51122125c26b86d1005a00a405787d1041e1ea43d38ee50e7e1b5c25888b10cbe204c33a8f76841f139444886810da102be44886d10506009c01580af0d0100d63688425006a21da057c7a90dd6083a01ac8cf006a22c405788bf0c1e199c01686d70b5617ac00787610e7a1fd46ed872d0efa187c0fc8e7f1cce18a41ab8eb8815f22c432d802b005a1f442fb85770e7a1df482b88be806b0af444888cf0c1e00b403b80af04ae0e0c17d82a1114616a424c88bf1a3e1f4436d819f1e5a069c01a83270f0220b43b7835d02824782057c6611026197c014833d015e414c45182370e0a1d0a057c813067a009c0148841015e228c09f8fc2815f00b403b80290d0e474424e8ddd222202bc62542bd919e183c01680290d021ea43d38ee50ee61d3c39f86f9117e1b5c45882c10b520af473481a70fa21b6c409865f09651b6e17d82a1033e0bb436cd00703210b0633082c0841f0d0410742c1805600a41c1867d10260bcc16046d78cb640d2340c8cf0a5a3ac2212c85d0da21b5c21288910db200ac014838310261a04330867d05e6233c72f87a70df221dc160c65f05811a0645885ab117d109621288be85830cf4160442590ba233c7f387a90f4a1ccc73c84251082414c43b868111451096013802d080217bc23d84248db316a436bc85d0da2233c333861106c61ddc1d883b71122474445187d510ed1b4636888ba846f126411b46d1804e00a41a281610d9e1e7c7cd886e8d9736e42108bc487f3046408e8c22801b00341fc46c5801a285235ac00d200903ce00680f28d6300348c946af801a3ad2354c00d0d610e8e00683a2832700340c9469f801a206234ac00d11dd1a4e00689368d1b00343874491801a1242345c00d0f290a9e00682a68cff00348bd4673801a3b4a332c00d20b518ee00691468c6f00348a2462b801a41fa313c00d20f51866006906c8c1b003473945f1801a3ff22e1c00d1f0116860068ff08b3f0034788458f801a3c4a2c3c00d1cd915e60068c5e8a9300346ec4545801a3a12275c00d1ce913760068e7089ab00347304475801a1e5a235c00d1c350096006802480e300340384469976e35bc2108d6c88c735946b1844b180507fe11d81ff03fa052220ec31506a10226044841c88c339247328ac088af3c64279443188523a22217c34b1e91023e32d808e87ef195c332430f8cd20c3a1fac6690c31076633181d8861b17ac18641ed810e07b21f5c64701090e663448e92871b17641c643978ada402a0e2c1c51df90e1e196916a847f033411f4035854600d2017c417005d0d9e1b683968693071488f42d58c121832156c2ad05a90cc63318f66800f00ec003430d8c0e3a92178c6630cfd0b6633182d885af0cb41cc42d3827e2752000c11900010b0e3319050857f0b3c1fa429f844a454213dcdfd0f0509a617882e901d24602130c00d028e176420a8474848f00348c84243975e34a42108d20847b112c5fa4215878a2fd2108c047008234ac5fb844b1a4d08162448f1f08de44847c841ed801a081c8a141e188d6118c2f34011801a011c1e68e850021064633182d6831f049487882dc825b15c425589a88167009c05d869e815f19446fe82a106a102b6072875e812f19c480c40938052009c5c54085825a0642031c2fb0cc60aa47da82d7069e38a2030c00d0e36))))) (q (q (q (ReplayFast.packedGroup 6 0x19a4419486f8cc2411a436ccc102aa30f205fc0bf00a51a6604690c086130d741848698854b0d441a982a5032e0642435cc2f174a054c65946c79a1a1b1c5d84207840e0abc0c446f38bae178423945718a2e1bcc09c4141828235820e5c5710396351c0e68d5e90cf1a1c2e885d9081e1b22431ccb502ce31d242ac8551a35217e25d84b918f5137e26f8cb702e631aa3facbeb02d632d236bc6d70fe9217608a8c36839707540e5485999fe30e415c8ce28343078c0d047c183d219f201bc331006e1f0242bc63f0cf905066c08d4902822eea1f9c3f31e891c460b48cbc800b11b4002846e816730440598bc0847f08fc00e911c89bf059c0b68c76836b0acc0da8711044a006c26f41258ce20494886416f82de34623f1c5ff0fc5215665f81651905214e336865090a3034c807484d8cc6405a406c80d0889212632b86550cb226a2422c5770d31210e6408d25097a34ba420c609134920fe2f686091d4120f62fd8ea083e337b435081f0907719c488247fb8ff633d241bc36f035a346241ad1a707063b8216ec2dd0cf920ce32a9074906330ec5d88153197d20be655919519b1030667980c1175d1e8e29383630f4520b6020804708dd20ae0de802490530d8c68d43cb87963f9a3d1c7a31bc21e942e29186904b39fc4ba482380362762410cc570a7a316240fc19106a9207612e836e881b1034220481b84ae0d42206c40d23b520662f68e5b06e51d462f68750902f17b489e8372901f05ac5f643d387a6203a40ac51708361a4a0ebc40b1e15072e0e881d7039638dc69d481381ca3f623fac69f05d51d963fa87f70c4a1d92218c609086109a6327826883b7076c73547dd81d61f722b8c1d30ae116e627291d0858f078c163419d8b720672362c0410d8920461b48d22848f0db4123480f980a2f640b28be2835b0d7c0d6403f807e00e460a480d83ca0622405cc5d19a2054c5e248098faa11343f748058bba175423948038d123e12400cdc5179610846da46bb8d76336c0e78ce88ff734041bb8d0c8ef31de4680433b9ca6395c19d44f79b3e13dc6b547f9a212410487c47f79a6e33d43128d2a8feb32c4660862519711fce140828311b51fc60578784858345443c2419d833a0b023f7cbd31712054c5f347ed997a32040b38d32889f113c6dc47e786a60d4411681908fc706642c547e18bda44f474447df8bda3cfa227c44f182d1e1e65c878718691f7603d83170291129e1c584a68fb7180411d4341867a0d0447247d797f233040b18c8484b7096c71f422f845e342a124c2270dd9017663e8bf102c632e2027c05d009e09246b447d598c22f1c0a98cd28fa7456c62d8761829615143b0459d8b3a0bb23e8c355064505be640816f17e91f3e6758ba302b230b23e6d1751cdd1f2e058828e882310e400e84111eb51f261968345068223da21dc5cf0bba10ea3dac7b51a1d1f1e18a8352849309246a947c59a1630e40aa8cbc8f8718940d547c18c7638923dfcc851a6e059c660470199e6342c1bb8cfe8453400c147421984520862242c4851a510aee77982bb0e023092117cbaf02ae32f210ec22f043a060c2f847bd990234640b28cbc80bb0174027437199f634541b88d068f7701ec13d47b98c260d4210dc21b0456179a3dbcd2d01391ed667586251a0d1ece2e88f708f6317344b9478598721e145d747af9a1e30f40ac8bb28f2f30f45d9815319811e5610e8f608f0f054c5d5477f8c0211023bec2a103211de667a83751a3508c63128d9c843f08c410f42b58ba233220dac1b5185230bc15a8c308eeb00fc01e803917fd1dbe111828c805300a4016802717211d7e3af80c501822eaa3b3c0290056009c5c6476582ce31f23b0c08108e50ade15b81cf03ae353a3a1c74317e11b0e2e98ed6890b33cc3128d34882711cc237841307a1083610684848d7707340e98cdc841b03141064571839e075c6a140b381661aec36142b79a8a07446bf41b5836a0adc15c8cde87a70f4c662816f18d90f4e0b4816319150e862b883a087270f4c1c941ab985a33ac0aa8cb082ff05fc0d5475f9746030c67740bb81761d2606180bf170902ee5d580bb17e11d0e63e81711a5512165f48485180d1cf6141828111b9083605e8bf0828308340a04115823a045463f472da2360442395c5ff0b0719842c147298c920baa38ec6470e37048c09884ce8e2f2c6c57e815516691c461128c788e1f1c3c6ae81cd1a891c3e0e781d31a81072e38781cb03aa071c6ab41cb8e1e35440e58d5e8e1f07240eb81d31aa9163e154858e8d971e9409f8e7908ad0cde5f58cb502c631d215dc15502ae2e2a147c33705760a3a19bcbe118d605c465f430788f21b2c6d441f1866e07c42fd8faf060d1c3614188d88cbf197c7e244f389361484279470581be3f6237dc3e903ae1d3237cc11d023e30ba37bc0c921d6119c8cf46f5a05641ba379c41908361a7a375d0951bde3eca36ecbcb19b2054c63446d78086011417746d19d1e20a2038c04503be01c2363c15918751afe246848b00e11abe2e885cd0082011c23b46819752340c0ac8c328cff362c62884ab1b31196e01d80d91e4d012e4d68919009627b2278ccf919c20ae461944d58236047c633428984c63c342f341418282248c278892e828324bc498814111d20a244809053123a14b432d87a50d42) (q (ReplayFast.packedGroup 6 0x3ecc527426191420d8c12387a50d4222bc13082c18fea19fa130ca25049b0dcc51141fb88de08a41c7801d04f6145a0e1c0070d0e024403e8e23038607ec3c18474839b14f4336851b043a145c327904d000e146c10e86770a7a145c32787e70d0e07342ed832506ae0c14251860504920c9c3369109011a16a4114828f221a3f1c0328621116e028c437834f031a0934761888d0bf2212434784010f361ccc213847b0376275c5ea424d84c20b0412682c7a0be272c86a8a68849b0b1c550897105020932163c5ef0cd23ecc19d87a905023b9470f897c8583195c2fc8ebf1c423d043cd86690e9e2a7c37f896a84c309844b28a8d148e29dc59b82810a5235c2130c5f910921a3c7a0879b0cd21d3c53a86ff12bd0636450818d048e1e943d686a10d4a3e6c4a884ef1475091e7b48fb3142106365078a1b0a520632114c8d10721087600386870a061f7442941d58c420dbc2cd82e8839b001c3fc80908387001c10f8090831b28945078a1b1446287c51385f30c1620ca09cc4890f81034e15186b4818b011410e407782320982029c4a5048d013616087c4805b0da43754007800e1574003854f1689001e003855f168a154c003c02d15b6001c2b0900722c22e0458a8167164d001e01688f315b601dc1ca80070bba173c21f864b0c9a18fc09c851a805b00b45a2855d000e00b45a28adb0abe01dc1ca85dd0b9e110c325850f031a2dec5718b0117022dd406184ab023a108450e85230a3e120a016c54f0aae001c03b83950bba173c2a9843f000e3a8c8668adb0c9a18fc28d802d158601840af85b906a21b1440284e7070500b656d80071d4643342ee85690ada15ac17c8047222e0f5440280810c6e0e0c1a84007805a2d142ae8006805b153c003c0c5000e23b484e4007818a01ec03b83950bba001c01680cf0abe1eda016c0c5000e17743258adb0a1e27dc02684cf00ee00b408a856101a62144533848f21622b2462d8b432362070c24885790269001e2ab80c508662b6c4fb863f031a08a433e82c7083e146400390df0c7e19f406289f7022a2b6c32584cf0ad215ac17c83d5088e20140ea875900a607345af81d116a1001e32584cf00ee00ec0038afb162612ac71941d5969e075402942f995b623da163c0c5045218fc33e851b213646140a290df0bbe173c3dc83d684532b6c062867714be403c28c89f714be192c26785690ad6445c21985dd000a3c8c0a686390baa298417e8f08818b2b6c03b8395018a155c2af843b22122bd4593816b1701031656d80c50452401c3f64229858e215c2a980c515b617542ee864b0ad215ac80384cf222e11b411442c7818a18fc32282fb1175014e0268077072a2d6c016805316e63fcc1cf41d5807a00ec58440c5968a18fc38b844900ee0e542b3856d0aa6031433e81d5169a0be45228afd215a2a120eac22d058d07360ea81cd21be2d52062c64d0c7e192c56d81390a36107c2a9871708922cc42b385690ad619dc1f3881f045a1aec47b84e7222e012422384b716862cfc0628077005a46c4241803d16ad23de03b8395217d207e32685670ada068c40f48f3a026434c84c885691df039405748ed802a015c07d4767979a05645c242b78ece0adc35648e98a123f02472c4c705390f6e1f283da885f2f242178cd691bf1ec411a87b31c9a069246ec2a90615236635e80a891ab0aec27f878481fb02dc07e80b4846308c46b342b9857204b2468c5690d0e10547ed48b381be02ba118c2311b29098e13181e08d9307f47a6445f8392045c1de405181a201443644187830e117a433cc6902b22f2a2fbc5f719ed071e0e681d3038e34e242ec5dd10cd1fe611082330bcd16762ce867c8b43134c02385a08f8310e478287f905e91be65de88b3199516566e08c61095636b2227c97505022ac2224c2270b2a1f0475e43e987ca0f646de43e3889e11242268c14822b045442e8119183d0f7e1ef83e91b860f8c6d5415582aa341a1efc3e507bd0f9e37c83e6919f034412e86c887cf33f408d8c3687bf0f7c1f38db2873f1d341cf83e11b5d0f6e1ed83e11b4d0fa61f083e91b5d120e1f284831d9a1382393c72703b60622460c0290176342467b88c103923392460c8c10e9a0f846c248cb868a23b2460c8c511962304618811d1a11232e1f283df1b0d231601e803917f923063a680531b32113460648bd984231bc0a98b968bef17dc61748bba15204047f590a31bb922de2cc862082ab32e40aa8c34915f0cf4457486d90da343a085c10101fe3fac08544e187ca13821a0c32d068122d62698d4d099e0fc4257442d9b3212f464d405181a2014421648b382a6313a458c12921fd22be1968345132110be0a98c64812b025421748ad882e378a25cc4b9097e325a455ce571cbd1d4e24d8752915309e448f482b82b60c5468c46e78dce3e221e3cf450849084e005896680ff084c03f83c710551cde72e8736914f1a1430948a5867a273a451cf7506e626ea43cc87902b522860058a26913f030c029489d801629e21c8d11708dd03a607483909133140c42648938e961382448c1a7086922360058a48911336446c684bb1929221630785c8910342e479c487d833e231243dc7a50d4240f243cc5530f0d21de25d84b9194521d614c830e90e73e1c3c948718206130a235c7710b7611ac1fd846e9067) (ReplayFast.packedGroup 6 0xe3404880511b9a2ad41b788450aee064c3d283270d42063478d82c7151901fe0188383011600c429e851b0356140c0d68ec3035e0d1445083730f361d3c03f81cb843a12d203fc687028a051c1548de700fe10940058213150e0c3454541af9d860c9c1a8841d06aa0dcc0a28147062e1cac3cd8773001629e4543807f18562a2c0d38284835b146c281853d039606d429681ad136a06bc53b41ad8a5a0d1420a83730f3e1a940d6821d0f5e341c31287cf042e0dbc180825d08e506b60038137082a05140a38dfd055201fc329867103d20d5c06581ac8397001c20a83df0d0e0c9c1a8841d06aa05140a383170e5642240f481ca842f0d8c68a90491a39072e00383e706a20c5c1aa841d00fe0bac1748035022238dc036806b00ca001404e83d1042e187c10c877903961d7c29688950e9a11f20f4c3730f361e4c3b98ddb02ba04dc03f82eb05d204440d38065000a0ec42cb81ad945229cc81c89b08357001c20a868713d2128c25781ab024a0d443df828f0d6240a43c3862518e6079c86741ab8576055443691090c4a11cc23781ab1e2e136a045c031070600c429e851b0d0e06b4281850503d206d404588a11d8622341a2847b0a5631346c98d85095629e2045c08b1e0d06d6363824f0fed022e1a281b5011608741b186808117422c04586610b121cac2c181a10ba6469c18f408b9bce022a0dac00706ae20ec30483730f26376c0ae8f69048e26743da81b5096907a60038687064e0d4420e8355062e05140a3872b211207a44508ec3111a182c23d9067102d07a619381e91e0e077e3bc81df1f92044417541e98116077e17582e9085606e4088802500da0e4a045c363011506b6018853d0a361a1c0ef88af06a2341c15d886d04d218941b781ab000e06b20efc53d0a36064c3588355064e1cac51981df11423b0c4468373080211ec3cd869910f1077e1ab83270a7a3f1c0458f07106209243fb41c98c4a32ba045c37310921e7c21886a5127207a2018c0070a361a1c018866d220201940358ddd0a7a0a94803815f04be10540e482f90115072600384150d0e0a7415185030392077c7e382ed08da166c874425f800e146c34380310cda377444c800700620bf428d86870cda44046ee853d054e214c280808a8143137c42a408b854e1a1c152900705d60bb41b78265037206fc12f8475212e022c7af80a085fb001c28d86870cda44040328ddd0a7a401c14e85031f8e02d414742a5800e0b32114c4cf021e23bc0a486c70d0202040ba822884d30aec88481c284531d9c5f5421da21223bc6e541e98a5e14b44aa41c9882a27a423989970946176c11441c3838607240b6817517c107260e18cbf02d22fda0e1cd1b101e32da0d6c6ed0456233a051c1a71f9500c600380a30a361a1c29e866d038610540e4849d02be3c846fc902b03d200c40a482f1010211cc30f81ad0d0100c620a8e03055e00c20f4c007062e206a0efc6770cda0a920e4c0070a36070c051853d0cda00a40e482bb0a0637f417c41c98a3619dc3368269060a073435881e910621e1c30688a1037611fc3c3837b07ca19dc43583e71f8e077c1738ba1007a072438f41df90d60dec41883e705da0a3c0ef90e5043a12ec5ca42a587e2167478a4269800e1054343835306a20a9417c8b9d03aa11d40c8802f0f2a0dbc30d859104d10be60038687203200840a4808701020b5e4cb822883d319dc1f3866d039a189c5ce837b0c1a128c1828831037621ac7e3852d043a07a487290fd045108763c383e50ebe32bc0e9874d05021fa20e1c0a30a7a146c0e182d704390bc6003910a85af001c343866d02be40ac8328677000e17dc15d84b707ce0b04010814920e6020405d826104ae22ba160c00712fd09860148d051a12339446281c92361087600381c3014614f433b866d0a361a1c36382bb0a064064429821d114222341308a0d029234146838081084211345c3426185760c1418d81bb08f60dc210ec0070d0e19b415d901903f605240408fb50d8e22bc10e86810a5a14bc1b489da843b001c8858dca83f7001c6fe41c3800e14f4336851b03863c840ea81cd1035075630682a706a1070e00380a30a7a19dc33680290b52146c34381c306a60d447af81d51d86223444c8831054e14ac1788aa283ab001c051853d0a3616a4014866d0cee070c1a883530d0e22641f3883106f61e1c43582a707ca0644111875f195e074c296852f109e1d320e1c305039a20c43c381c30376228423d888c839b001c281880283870f9c418837b0f0e21ac82f83e50c1214b42978a1114a6213c520847f0e9a195c0e98ffe8147001c0e1851b0d0e14f43368677039a09840039109132e17442e686870a2e064c327849d1c4a0a3c886806d00d6019476080a30bfe425c2228dcf05ce06b44578d02839b001c33b85d10b9a1a1c10e87f90a2e180c1aa864f0af606420e1c0070a361a1c0e184fd0a0a106c280869310a5070e003853d0cda146c0e1849d02be145c6fe88ee8387001c28d866d0a7a07340e185db22121a1c0fd80070a3619b429e81c30cee1a1c0ea82618a061eea0eac605221216a428b81930c9e38940ea861d04c222bc884808d05823b0c44685f91f7610043cd879d0e661b34213847b05ae282a160c2c106c60be43d487a50e9e1a847dd8a8d166e411217ccf691cfe))) (q (ReplayFast.packedGroup 6 0x97c00383730f361e4c3b9874f1bb60e0c2d481df02a2113c26890271249054673f878106ae224201ec03d068a093c535815111461e4c13a8ddb1f423f9c4ab403d800e1a2433182a3053a12840e5803d064e1b9438185c30b3e137403d86c7200e434c1659153116a16dc0d185991ca900f60a8803d14b20f2c53f41cb800e0a74250849f0546198c3448a6b049e0c9c37287030b86167c0e5807b0b9a1c1c36390110595093e127803d04bf29fc55883630cce221201ec03d06e5093e09f86a7082e4622099ca7b026629f210ec13f08ad077e304881883873b0c07f80050a32164c81085ed20761e7c35287931d2a1e6c3a7813f07fa2234535800b000e102c545834523ba13bc4f689670d120e6481385fd1232415c54341ad882e18ba07fc0050a3214f407f8ec3035a2a6455b83630cd214b468d8a071ed61eb449386a50386053410b8cbe8387001c5a581fd05520db44bc84ef064e0cf419181c3137906b600381ad151a2a9c314851f027e2d2c65f89cb03873f0442641ad8c12022c09f884114ee23d47c540ff81fe05540d68a7f152e06d639781af9c963a5a0d6c6090bda0634719852d0cae40f41a2879f1df21a9454a84ef12d2204413a89ee831b18242f6834506c610a4348412d827e063207fd0210bda22742c9813f035e40ea050cfdf13f101be003868911c500f614a8792806318243078ac480470074011841908e9003e0b98c74800b003c01880050a7a03fc28d91111d8616e401e806f14122a9c09e852d197d01be3ff8661222216e434381c3094a3d148c6806d095e0444050403d8042097c1d688af22da1f22002c031001e0c1429e851b22223b0c2dc8363000a06ec5538d311a56349c33484bd0d2e1eac369817b014a112c2378a68800b146c007853d222216e400284a51e8a140c8c6806d00de1ac4088803c800b003c29e851b000a1ffc33081c2800b001c00780310a7a146c76191110b7208741b18689000a3c1c68d83150636214c0da4005800e146c282800f2222001403483bb075d022e09681de8063001c0078345049e14f4018851b22221a1c2dc825f0ffe19842b88f45231a01b42578383221a02840d6808b2041097e28d86872222141401083a7075a01a40368661000a091c7918dcb06a645b41a84031801e14f41a283050a3644442dc825f204206ec01883631a1a346c3c983151bb63f1c759425f8a36003c29e834506e61e7c352825f0d620d5c1ac82f304c2463425742618ffe19840fd425f800e44442dc86890a0614140a282a9211210941d7806900da00140888f231faa0c546e5425d95721484554424f801e14f407f424981ca41940884247800e44320e1c0070d0e2e7428b914b00d23c2c147910b038508a6408862d0c6225ea07fc0070a361a1c07f421d800e1a2407fc0ff0cc62134003918d059a19f210bc13f027a27ea0f4cf4b1f75077e5558521157507562968a4a8397456c3b041c98c1210a41b941af9c8213ca0d5c27512ad0636293875082ab149c0a8ce630d463ef2050c0070f7e0a3c81487870142189401e81e7195d04b62938b6081ff401c08080ff2172019400c84a513d21f2a048cbf31a6100c61a2872f1f76288a007c00f00620e0c28d9007020203fc85c8065003212945ce80b10a7a0a3a03fc5d9083619942d14051882a0a6a01ec7bf051e433c3b28c72801f00c429e851b00fe057c007902100a20e0c072851b093a12dc34380910ce20f9c09681ab03760c144578229029223bc173803c825b1a1c24e80910cc2190c20e812c8123001c16e4051801e146c03f815f093a14f428b80f3000e127428b841b083217642e88687021e205401281510576064c1349109012201441738ab506dd054624e85170bca0d441aa88dd060a0b9c0dd8189045a20c2007c031070600c4007807f1d8622841a28fbb0f3e1a9428d815f0a7a05440aa81cb1bce07541af821282ab001c0af810f1d8616e41d8849d0d0e0c9c1a8841d06aa3eec0a382a90e561e6c844877305d2002c0d38155150e2a2c30385ab0ae5054624e8150801f00c41c1851b00fe057c018853d035e001c28d849d096e1a1c0e481b50a5e003c11482a91bce3d54844918511960a341f390851a0a3424683875f0842120a007c00701ca146c24e84b70d0e442c17082e70cc20f9c00788af029223bc01ec0810319003e0da852f1bce00f40ef8fab068a0cf44e089c7001e25020efc345067a268a01ec4b707ce1ed4672824f060200f425a88c083ab3aa43da41c9800e12743438351083a0d54154872b211204b61748e3706c630cc68e8d171a223384278812c835f146c03f815f093a00c429e81518d0e145c2e885e50bb2106420d815106a207541aa86b1021e0db41738025031208b43b7878703921e5a0c6c5f7017609820aac3c90cc9054600382bb02aa21b402887c280ff00c41c1803100fe408428d853d0d0e06340d681370a0606bc0d5852d037626cc5538a7514560da40a841af86a2107418281bb105106b6003868713d212bc092828f205220c415d87a10375063628d80310a7a01fc343905f0116140c282818d03571b1c12780070d8e01ec13d86710ff50636003905f0d0e0d4420e8317028e051484481de8117001c82f853d0a361a1c4189109051e070c09282e705ca0d5c257867d0a2e109432985d10bb2) (q (ReplayFast.packedGroup 6 0x2052011c009004500de0048036892300248cc447b80121afa030c00900c107b600481ec81a7002406940f3801203ca23ac0090d61107e00486a8874700241d141938012064a1cac0090d3d0b360048584858f002434a42118012163a029c00900a5032e0048490813700241664091801218da041c00921ed016e004862a80b3002430c4057801217c202ac0090b3d011e0048586808b00242bc404380121522020c0090a89009600484ea802b002423a4013804a00260048543001214f4009841f008e010c4214013883e0024020804309ba002462d8531112e00540098149083e0104021800918b613fc26f401782b61e1418a816e8013005c02b882d008e01540098009013a13f447680450abe139a022c057105a0104021828f0aaa159200bc01300aa011c02b80090d5e20b4020914f00860114269801700b60164447889b0a4e221c46882c711161fac1d3886906d6157c0488bef0952032c44b4059808e015c4168045008601642aa88771b7a12fc6544059808a011c020804310be024202bc05700aa005400980410086016404e8083083e13bc1474083808e010c02284d309e1016602a805700860104009801508f6015c02a851902fa010c020876a808b015402380130106002404184fd008e01140218ed920a6193c27880590b4a19ec1764059810613f428c905300b6015c2808015002641f40a48ed9092a103c02a801700b2135c6968395075617f4220809b04223dfc430884b0fbe201a108c05700aa05f410844d789ae3d8a280c047119a223c82f885b11720edc6df44fd80ae015400a80130082010c23dc14b02fa0a3a041c05700aa05f4041801300aa027402b80150082010c1478c5b0b020ce4423852d09dd020e0208043083e020c416854d0ed5020e20f801300aa027402d8493008601041478c5b0b0200540098149060a23b43a184e7010606ec23d886489e3020c432852b113513be07d84e7802a004c0a4804100861b1c18a908689bf05bc1a2844489bb14f466743498cf21fea0cac19520120d2226dc5fd0735134628481fa89930bec17644c587c61cd225cc52f0a4a2aea25ac8a912dd123e205848e81ff198c31d80fe891f180408744838c02077a23fc6171f6511f62be83928843108444f400d801a40fa017c07d005d115e1f2811f0d5511562328f3c889f26bc29689be8893047c37d444586fa333a114c5210451110e51f8a37142e25443339000887f0d8c2e4441f80ae01540be43cb8a7e107a184c5ef239100361418909050610fc47883cb0672003419682570e2a23fa006c32d0c12239c14c813d0e2a25ec18488ff0cce1474297849d1206003447d443f87960ce4141828111ae24144838257025a23fa1e5c2830cd210fc3d283ca887f23f4350872f120d0ce65168229945e0d14515822913a60ce431686671d1228a43cf82750d4a13bc4a543399436195c1b1863c84530ce451585ed0c1208a221dc0050ac110ce2848390885b0d0c8ae442997ea34cc0b58cbc884f04f409f89fc883f14ec00240f5a11e11bc30d80f480131c640048f1e84bb107c12e44258a9e001220fc5270a5a2a5a20bc36d1fa9075652a81d50a4e2952200c9611e1e29ba156cf7f1365037601285a101ba0ab21f8c59f05390fae140870c87bb222425c842c83ab14bc0ea43cb86c6394a1e4c8732079003e340800f0d8d0efe0668f2284c71e342c540058aa60012003c00704c50eee00388e4875b001c35c439f800e1fe21ccc0071161049600381248727001c429421b800e086a1c8c00710990e3e0039088871b001c4014219800e086210fc007043d0dee003879486e3001c3964289800e0a2219dc0070de9063e003818e812f001c04b41e1800e0782186c007073109ee003827a85fb001c1f54257800e095a042c00701090be6003870285bb001c8a442cd800e1a2a165c007204d0b1e0038e44853b001c14e407d800e01f2161c00708a90aee00390fe854f001c80c429b800e440214ac00722090a1600384c884d3001c8154261800e0b0a12fc0072051093e00383be83bf001c81641cb800e0f720e1c0071bc9038600380e08357001c72a4151800e1312087c0070bcd03fe0038650807b0d14392903c800b00f40e18005021e03fc003851913f60d741968217029a32d458e8cb706a60dbc8138a5b0a7a14bc65f40ff800a1464087803d01fe070c0a88a5b06c614bc29e8d1b156e0db44bc8281014e33d412d8bf682a329ac5598ab7000e199c34483631ed639fc49387a90f5a409c3a786a512f213bc186833d155a3dfc4de410f807a070c07f800502a204fc29381ab06c6043c35187ab1f463da44f14151807a070c07f8005027e149c0d5810f0d461eac0a88275155e461a0d5c527027e29ac29a81510f4a1eac73c86d308ae125426783631d8d05462938eb1104e2b12087c3fd1f16291a050c10f0b4100f60e180ff000a146429e803c80df1e4c6ed879b0ee6188c0a8403d807a053403785270a5e02844fc8a7f03470da41fb86570b82171c40840a1868a17b430483730f261e7c6ed86a506c613bc7288e7f0c5a20444a286d113b901be7ab818d014100f601e85270a5e0d1434481ab14d6068c45187930f3e376c352806f20ee2ac2037c06f06c613bc41241ab94b2290c2f683730cae1e7c77c86a514ae13bc0d541a394d6) (ReplayFast.packedGroup 6 0x1804013802b0442089c7f69121200609b401d80770a963a7c10281bf1c7901de0018069968e097a01dc003200614d4001825f21f244847f69109018e075c300803b0d1a15745a3403b8006097c1dc8b46805700ac1dc90070f8900ae013800321f2097c7f69121168e062c39440278006009c1ab90f90416097c7f686890d0e09041328427042e2d641a28b6311f20d445a982b3038a2c3c0ca402780062ca412f4003804e09cc0018cbc800f456439d4003804e044c11782c9022633fc5a3822f02a6009c003815704b633cc0018d29010a2d1c0e9825b0182401c640803b1a5e15841f280770162338c01584570d6605fc07e80b5016e198c1628069003a03348968d24819b054487540b18ba21734167837b06a901de0e9811700761b042588bae8007044c0a9825b19e6074c0608027200e320408b80db019a3b7c058824104ca007467381591a5e000c692823f227212dc2c681b10211000e03b912d00061b820acc113004e401c2a087ec82af044c0138b47000e401c0ab81c30a6a05620abc0270226401c0ab84670fd9055e089800719fe009c8038c81039e34a45b484470ba217342368d250a3a055c25e830282af0f640898027200e320408b80db045e0c9c0a9813f175e2a6c44180c308be339c132815712d23d0c70941cf804e044c803845b0fd9070e22c870a82ff0904132817f19cd05660428560800f044c0038153004e2d1c803822f02b20bb413280fd016a198c032829a82b3190c16288ba800f044c5a3822f02a6070c0ac8561000e0784189836e8387044c5a38085004d056622e828903860b0a0abc1cf03a6338c15f8cf282a7009c1398027200e1ef2089c273004d03c6343824e81b3308c0a98b98804f056c1dc80d90192044c5c98c23004e055c06d86f90aba10bc1fc8e1d00ce466c2a5855f0dba1f5425d80c307ca0ef40e781d3188603c4071411381b2054c0ad83b9173203640ad854b02ce1b7206cc15b019205f40ad8c27173e101c097919b02b21be4089822301b1101e0ad8131085e048c638806d096e12ec25e8cd90dee202a111c06b03a6073c66380f11985044e061822281b3044c0ad812318e2309c5cf80d9026210bc01383bd07ca088e2af8cd281e3088c8cb408d98e2023407881530fde05c466c83fd8a96056a033c06710fd0ee60919022870b374c51a43358a9a0cd21a1c4a500250cfe74880d2866b15540024299868a2292128c6e50349023e0058a91011e27b44d683350be60a6432e81431ea1023e4d6808f152224642f98f37027e0ee43c985a91d2a13cc1fe840714f1023e54885f30d1226b40478f370f2604fc74a83fd14920b2c4b3803d151d023e1c2800d1522023c19f85f50f263a541a185a9140629e41288525080f29247d590a4870b101c1ce808f08121d5439f838488133b9c203c3430b52023c09f840911a613cc50c8a2f1f56101a204c75b0d9e108a203ca390b5628f2200c40708121a721c2c4990cbd0d0e1a18a27070a17ac0478a3f1e6e1e743668422869b148427c4343811e0d3424c8342869b0e140478a91027e19741a586e7069a126c2928a79149217ac32e8f890f363b942b1874f069618cc4b381e91d1e27c45454385951e28f424c808f06870e7470f87690e82197a047c999135a023c3ab8ee6811f26b4399808f139d0a2e14580d48667219c6cd432f8a4e113a128c13f04a1057643d815c85b3051c0484279905609365fa81751a65083e3659186840703dc19e8c5083ef0a9c057418b825e387406a80c921922ad2006ca251446289c30485ed0316274400689951a260cfc32c879b0e9e07dc4a4820306da3aec77c8a2083ef288c00689951a261e7c352833f144e0a041b0837e83df139421d400d944e288c0068257025a04ca006c345144e062c4e88a230c12286c334800d12920a0481f400d9446289c3048fad0019062e511835d03de1e9473f8a210ef6062c3198e53140e252433483391d1e14bc50741ef865e1a84126418b86ba16a40f78a210cce183c51185ab1ca6287c3d686a51f2a23f47bb818a83df16a45128a230bda0e1421589488317265414c833312f504ce5418a8114fe028c4f38609107a0d0a051c43112c22a041a281f7122609e454089130bf610c44b081ef02660a8c051868905f2062c1078f7883ef2a0c0998f7f14f62a042f980a30eba0b640c58655068a3bfc3cd8ee50aea16a43c98ddb0dde0d5c331843112c207dc20041339506135c3338a7d02662a0226bc43112c2269c19e8617207e0a0453f40a39506135c0518a8089af2a0c2188961069e2a040ee89128147028c1aa4431950609d453e866706c629fc7b589131ca63eb43d28a8120d6269a1a1c0a3122504ce0518913068604cc53d913503ba25820fbc4e50cfa0e0c53f82f31de2269a051c3630146269c32c833f026629ec53f85ed08623bb42978e3314fa07dc521413386c615bc09940a386c6028c1a28a7b06c604ce0998eff0f26376c7b48e9714860dc453740a39eee21f436d85a9014629f21b8c5350219018607282a903f60184029811100ca3cd20e1c5db0ba603340e1412789ca049c1b844d38d0a3ed211bc53d0aa6155c2a7843a827308dc09c40ff81c23cca004c00901fd10ee004843a879700241e540dd801203721f8c00907e100160048004884b002421244a98012)))) (q (q (ReplayFast.packedGroup 6 0x12741cb82c6809f16b41e691671fba0094163836f0c9e0baa025d1bd0aae152c3e683a90aba17640258ea72262143c32784af05da166c3b8404b8bb6173409b806722b605340d2823900770d540ab88cb1bce02541f58d66800f1f341d48029026e11bc4cb80070bb6186c01d83d10a6e456c0d2823906aa232c1188094800f265c22387cd029e11cc16e908f0bca0e548ad87d3034a011c072823907260d5446583df0462001a01ec0d7007a053c33085fd054e155c1cd915b092100f606b91bd0aae152c21c87cd0755008e0be80d7019202e48de80670106004406a80230aae46f48cd854b0aba1b7402582a90d12013c046901b1f22104401e832305ea17441c4835503aa103415a819901b902361e383ae809f00a406687d501c602c45e1842f0072074c1f0811f08423b3c2558b92807b406c3bf87d08047155c02590590552107c1aa854b0d0e008c28985110ba2106c32084a50676004c0c382ec8023155c2a5801102fa035c06491bd00ce020c01e83991c5e042c07886890bae178407788af08e607545b2403d80960aa418582e10079012e1a888af0df100f6066803d02c6036201ecb9f011a309a008c54b00ce004401e817d01ae46f4041804b22b60d4418b814f237a155c1c78355008e1dfc7a2404b807a004403380d502fa035c06491bd0106456c1a88315062e0c640a780670ce2155c33b838f21260d5424a823909b209c44cb804b009e0b8c04d8a89011e164a04dc36b193a368c0b88c108097026c0258963127e2624314897680970b54025852f0a4a164a04dc439100213a44a6404b911a083c4ab403d8022019c1a88315062e0c64182814f026e03540be80d7019246f404186710aae19dc2a5838f01360b043e6835500a61434615877f030e06f47a285e90bfe265c1ea804b007a02d4262888d02ba255205acec31306110c78383071b7500f61af803d09ed012e0dd880103620d7c4a740119da2053c033817d01ae03248de808301aa012c17082df05b602d40a688230042057c2a585570ce2025c33c8677071e052400888af08223d1484980c2816b035403391bd010605f433b80d7016a152c2ab805f119608c205acde70192035c02582df05c23b4409b91bd0a96155c33c805f0f9a232c05e80b52096025205ad12308de02d205ecf910b460bd41e78d4d016b0f7406d846314a1012e0258df5029e025c2ab854b00b64032025c6710042208c8de8ed10cee053c03382a7017a05241a081a10cf2155c20883a70b123fe405a8363009502f611a916903fe208c4634095868e3fe454689ab122e02540064091829a44cc0408dfb01da0522045cbf519ce0914679400183fa458c02f80cf03fa1a2403d899304be1e4449990bd02fa46f409885570abe1f34045814b0142120c38c81d51afa35d40e98c1b02b2371c2628dbf017a0002045c60101161cc476d408b90ba024476c405f846a23243d9805f0116064c0a28e030d1208dc33c866f09ca13b42878247018e193c770408b80be157402f834903fa23243ed805f09ca022c0a986fd0aba03ec2ac824281f71544212405f81f6232411a819700be0bec0ca405f832e07f4464823501f6061418f8323046e1f6c8de87cd07521a241c7809700be1ecc3d88e1d019211cc09b8357047617a41828e0301223a9c76080c70306169c55a81b1037600f61f1888d1e0e2124741803d12b106c640088a1001a0ce422186690cae3e0a0cbc05f087503ee02f819701f610ea0cbc23521161bbc7aa88df03ca469a07dc0fb0eba458419840fb846a23243d980fb032b019c12840fb846e38dc20f8ea7063616b4176405f8abe03ec0ca84af00be0a742678e0b000a1e1202fc0fb046a232402f83831c6d017e3d980fb032a12bc0fe80050a1e065c245823511921ec48d383230b46017c1488834832f07f407d8195234e0c8c3ed88c9046a374c7dc8834832b07f44648235030a0c8c00287630f0903ee34488c9046a07941fd81fd0b761ecc3ed866d032a193c19182a70cee06c40cb833101223f040868dd301f506c634488c9046a07941fd81fd0abe001433681950c9e19dc3d88e3711be2034176828502421e120cac1e50d120a7423e415382a608a4518418b83760972048ce030122140c8ba417f829a3f040fd4159991a326449983771921055e7f091bd06aa232c37c8ff91cde0e9a0a9c52d0671030e6a58d9d1b2e32646c48d8f1ff20e82003cd4b1b2a36746cb8c99177a030c24381d1000d028600c801f0141050619a850e822f0dbc30f91d505da044c20940ab9532097405583391536075408b8a950cce0d8c1e441178bde18241b1834506e600f43c989691bb6394c3168367102227ba055ca9b06c614740ea8237040a2a6c12e84890816045c30d83c301560bd47f6843c822f0ec454a8e3d0eee3a7c2d585fd152502ae13a825d046e27bc0ea84890a3a3f34055840b1536050408b877f05960534324808b068a04f458e8b2114ca38743f34141907e2a6208bc1170a4e14b448d411792521484490411384ca43a2084c8eb20f103f633182951f39036e3f984b481a720ac3c240cd80061fba063c34f01a5009601282d8805f0b7401740c18c9e12a205ac235028102c6001880880ef0344393403ba12e11aa015c14f04f5009e0018b29168e152c57b816b1705000e001910921f2) (q (ReplayFast.packedGroup 6 0xd0c00440b78a663f8a051c2fb00b1022e28380f280b3028c33880bb016e0164284838c80b302dc05e86710176028c02c83110a961a1c07f838f09f6063c28e83270136400c04540598ce202dc02c80ba817b14cc05bc6870176028c05e8311071e0b840088315051e08dc28985650836014c05b40bd8d0e02ec051867108ea0e3424e8125039a19e402780bd064e004404540bda1061ff421d40bb86a2028a05cc2b10025016602c81fa81531f140fb878481470044343867101520a9c11b80a301fe1fc2054c2370ce21a1c07f80110f89028e11b80a303c619c433c80430ec60bfc26880110876032c4288784814719c415481fb01463a4411b84a509460b7c021801303da0622051c2a903f637d419084a303d9024e17081211f39022615585ae80ab08dc66c40378796015401b800280ab00dc2a3854b0a6a0f2c298851d011201546678bf5098e132c80387111a521f1468c82e107220d541168cbd1a4a216409f844b133d01563448b0716822c7402a813d027e2772044c0370a960f2c28e803d0135015659e844b15d900f68038cce806f00f429880370482151c2a58543079612dc02a881301ca401c6948d2f02963f5c3a4807317ea02a461c86bd023a1d2c2704055806e14c40a6854b079614d42a1854701260db40b7403d8a62151c2a585430a6a0f2c0448055026e101428e84f50d461eac01e814d012605bc04583571b6e0a62049c14f096e400c7918fd71e4a02e407584a101be33cc08a8d29190234bc1c783e519fe30e404981d30cb5022629883cb0a96151c01e814d029e00dc02a808901163f5c04b8416811711140b74089867a028a02ad15b029a053c33182a307e205440408214807b132c0728d251a523f5c11e40378112151c2a58535079614c428e80bd17ea00dc66787110996401c69487c5064e00f42258d24807b255c4ad895d027e06b201bc5310796152c29a80bd17ea02242a3851d026e053401b84cb200e204c1dd8d251a521e14225832712ae256c4ae88ad127500de298915b029a04dc1e5854b0a6a02f45fa8027011214740b7844506ae3d9404580d300f6015401b80bb007a0d2c4a18737127900f601e897913921a6a05dc95b069624ea01bc663052a00da045c531029a152c1e58535017a05bc18d8bf5004e02242a38543096e1c1406f80bb1a52052c0398d2f19020f9408c90b90cc605441e280a911261af2044c54b0a6a0f2c05e8bf50a6a0f2c05e854b0a6214740538089026e04f409f8ccf14ba296c4ee8fa107761e947e8899e8113029c1e58535017a152c2988089200e333c0b7814d21721114331888d03f6185c24a820f068a296a044c3cb0a9632f41e58531029a152c29a80bd020205bc1ab80d306363d94044808b05be1c02080c14d10260402013c14f004d022640980d10112076c176410186be034a078c003199d028607882570a62042c829849d06c604040f784e50b720cd41f68161014238d416380d31045040638d800681e308dc29b40e3981e05c464c40dd90de39ea06dc32b1d6d0366390869681af456c0a580e50b4100ee091803a815714b429380aa80f3014c03c850e819f1494293888c803f12e452d852714d9005600f8019054e0052061c369028621d205ecf2f000502d620785190c02026417b40b38c9e0aac07582c6814726fc4dd80b50f4a02cc350898d137a1cbc05140b586c63f9c5038e7f133e0cbc1b889b8816704f44df83630f4a37b4350878f137902c673f8fe715620dc452c409b87fa1b7204ac38b0025023e15186d8811b059c0b58bdc8113079c149402f8c3e00ba03ac0051d4d013e02981fa802304bc008404ba0a614cc20a86870a3217f483e8ed91d3e0814244844122ea01ec07683a503be0e8c37182011fd900fe1558952807b262c0538a6c80773fbc1754029888e0f3c262402397ce05c4638400782020354008817d237a019c0418023007a035c064855d0aae152c3e6800710de00a41d3803b079e14dc1e8403b849211bc2dc803b06a222bc7fc83dd001a29e4520852f100100ee33087cd026e0aa40128fd505da1f8c0dc841d11963fe404a800d07d611a2014c661029e21bc8de814d055202340a681fb092a0aa40a7813700ce05fc01d805f083a0bac174828518c611bc01f84c5048200a48d28d730b2a074c05a83e906ea02ca014c133001a266c3738a46800f008c2ab854b0f9a157406a801102fa46f40338083007a053c09b80d7019202e41d48029000e012c027915b029a02240d282a90e1e01d4336817f042212dc087860300be10741758285007e023c6d08dc702ea3062047c3db0e9a047c08e8c4680eb019c8ad81a50aae15748de854b0f9a0ea4014814f026e0f7c257808f096e0284266814b079e0b742c686030416026c03a8c471af2302c6bb8bb91af6113401c811d084101d61ef8029016200e405a80750e9a370205ac11f02363192058cc1917a6304c5fd82b9183901d601482b70e9a1adc6d88c1900ea2f2204dc0291afa13a426a8dc91002371441c85b4811f053415485570a961f342ae91bd0b5a07541e682eb10ce1074061404f81aa00440be91bd00ce020c011803d0096032406b855d0aae152c00387cd0752053c02791a7095e143c04785ad079a20d417582b5083a232c061408f8142419403f83ce809f19b43b882a7009e) (ReplayFast.packedGroup 6 0x48c00340b1915e02c45908be504be02cc09485570df102ce45780b120462f92058c8af02ce001c091812917b62c2c12f88bc814f05ac0b88c6e814b00dc29c40a1836e1692025c00b0096084c29380a5014225e2052c527014a028409940a58cae149c2f6851d0a5e02844ab810d0e4625d2025c2130a3a002c30480ab0a5a14bc4b887e90fca25542f6841512be012c32b902f06721e643cf873f0d4a1c8c1a2836306b210fc052842d0c6a0dfc30d88db050e39344b58709073a112425640a592da14b44c2405d855e02e202cc01d016901462528140809f0d143f04045869e02f200ac687002900e605980c0805b0114174400b80162a3c01c8155005900e60058039009e028454740398072013e00581328073002c547800b14ea00e40058917001600b474b83630f4a1a840f885bf13d6194c02781dd12c500e60058a75005a0d1474b87a50d423bfc54280391efe3dd44d54039801600b41a2852d06c637c44f5400b80720174182818b001600b40288059068a0d8c397810b0f261a946ed837f1d6209dc21b8aa480b3002c0da802c80a300e402e830503160144005802d0cae25bc334836300b10176016834500ba00b47cd800b007227cc0d7802c80bb002c0d1802c80b33e0c2de843e80a301440fa800b06d60fdc0164051801600e40c5805113e63e843d286a1005a195c2df891f01e63dd4156405180160dac23f87a50d421cbc016404b8a32012c09c4039801600b43d180a106c60d1432b868f0f26376c05840319c1603c2016cacb046e00e40168051006228241b1803706da368a018cacb00623fa455b4051823200e456589871f3e1e9473c8031156e2a3424c8160807300c455b8527159500c656580a1005b0f04565805900622824196802d007214cc546805113960d44440405180b200e401880211046002401c8081010e0164016853300620084504835d154e19a420a832d026e1db406c898704ee187c0288e091d5e3c0202cc031029a00e2018c03900622adc02e898706be0c140dd8137154e2b2c23f87ab0da605dc08187ad0d4a05140a382a9014a031c02c40a580622adc0168a8d0a6600e40528315060a06ec4e590b90405029601c8031156e01744c3835f060a06ec154802d154e30ac56581a70cd211fc3c587a5126a39e4377816280bb00e40188ab700a60db418281bb0d120e4454690b913962b2c07b83631041016649a8aa70cd2261c470878b0702069c4c7403195960d8c01c8137154e26dc1fa898704ea00c2016caa714d22b2c2948669005a00e409b836320022b044c387ab0f5a09d41b68de70da61a94562832702f205dc23080a50206069c177826b05e609dc1bc402d941229a401c8aa70a560d6c0a7802100b2261c09d9167158a2b2c33586111582118401687a7034e272c3a38184807300e45654059865a0d9201ccaa70a5a016401c823716d100e655b80c300b22a9c334813f02f600e41d88dcf02a6261c0d38fa5014e1d4a01cc13f01862a9c02c805d0f4a39e483c8403014e069c01c8152814f100c51d83ff0b96016430d8aa7014e04fc38980db06de055c0d588e081b73f1c0df8a09163e036c165893480bb029c7df8aa68073050c553849b0cd213042618105020e040c2c680a7027e1c4c02c8447117e28ec244805d09021cec39c86df0072042483c86a30f563e9434189870366171c7e381810f122822084c8bf1186172c20081a90302261c3c4815080730f943348039030e042436a85c51e39017602c8cd508ce152c02e4187807205e20bdcab7154e029c56282bd0f4a39e424d816082a7186c2d34143814e2a9c33487450e8e39e43d38fa50d06261c2e28fc720f2050c50440c3814e2a9c0a9812102f628240a180c30e262c8c666830f13963a3414b8663064e063c712417b814e0aa47e3832503fa0a344708d6b0a7a35a20a9c0a702a6282434482a91f8e0c942e985db03fa0a344708ced075a0f4a0a9caa7018640cc4e5405980b229a2053c35d02a50166553836300b2029c4c3817b034e06fc2308ac482f701645048615154e05ec01689ca82f72a9c30a85290cd20d8c34187a51cf2016450487a70e8e37b40538987027605ec1a68ab70d0e0616150839105f6125443882ec82f72a9c2e5832913960a8454684970986040c264413b954e0ec41db8dcf1589029e5048615154e14a433483630d061e946f6838680b3185455385290cd20d8c34187ab0da61ea437888bf05523f1c4c380a70fb224d43ae82d302f205ec55b813b020606140d3805905d9061605386150a5219a41b186830f521bc4228825304960ecc1da81f304fe09f42d84163939614b454690b9092e03dc0b0853318b1058610e8ab682b3340c5f581751a1901d6272807482af261c6ff8aa68087010c1e5819282a704640a8cfc7141104962958aaa80bf0c0402f411f83ca081a08ec0ed1db1046e7838a6c82332b2c1b08986822b175c2f1826e80f7403c1e5807b1a5900ee008803b000d043e2a5822e82171e7c3d68df2811b0d4c14e8354804720bc0468022820307f42ff819d1c8e45ba06ec66101b903fe338818e807b000c01e815a817f152c05f8ca910ee32aa05fc0bf1b8e12fc6de40bf90ee3db201cc039017d03ce7a789f5153d032e343821f073e098417c80af0a2902f6151833e8177218c68640098d0e))) (q (q (ReplayFast.packedGroup 6 0x1160018005029900e6487890b025a2442017cd3302e63202016c3cb000900ae2988004802b009400a800a804b00dc0a790b911d20e4200ac03707961e14474814f002a0c6c015401d803a232c00383cb06f90076003800b0636456c3448025005a007400383cb062a0d5c46f806b01f2152c069402d879600dc4288993201e03447e0802b87261212012c007001602941e5831d062a39bc8ad8689091e0b2c24490411f22009478b822502020eaa012d14d0afe152c242401d803a08ac1e58007063a0c541ab854b1f1a034a00ec007014a0f2c18e831506ae1a241eb829f0a96034c06f80f9029600bc7e4400d800a151c1e585a9004614c428e8013003a0034012818d007100961688a48803b00141e580230a6200ac01e80f1024200b4012809d00da0072015c0050d0e142401581470722001a015c0050a1219b40154039801a29dc52388ab0611007600e83a7013d009600285310d0e0092016c68700ca0096878811101ce0e4a011c54b000b000c0029161004a001c01185ad0d0e08dc05183911f6a1df4718803905da14341a9837b04ce0dba012c005237a00940018013070a051c01185ad046e028c2ae917500ba0f3401683151fa900b60019161132616b48998e25098a02fc1998a53133a0d2c07140258006051400291bd004616b42af8025014644a402280548047001412b80b302bd0016343800504ae127400382a90006051403a81ef0b721064229839300fd00860468784800b001400180810046208c0108009000d009676c851909b612cc21c4023846e000c009800500f23cba002c237000a1daa00ac007116602a407e4005802a0b9417081210026000c07290fb1f7210ec0368065000a0db400381491c4a06443e3819f00b2124a002c00321f600147dc9175002610ec23c801500ca039417282e10d0e008c4289127015e1b2405681cb0016011401286050c4201dc43787fb0182012c1408849009d008e00190fb000a0dbc1ab812101a50056009800321f610ec00283bf0161004e2998003005a198c00990ed09da105401180750a661a1c7dc839105420bec81986131f6a005425182ed01120c541a9855901ea07640628265038100b611b802d002613b420a802300ea001c7dc814721da14cc343917501ea028c12f80690dad00b62ac8013804614cc002843b0aca37ec051864f095e0184009901303d611ea009c061004600146fd8533014612bc327843b09121594428841500a212348ba80b700ea1a1c02d8025002602d4043802d10de186c033847700920bb409080bd06f6184a016d117212e1e3470480dd06de00b202dc023000a14cc2b28823003601ac0308023000a37ec29980a3095e193c20a843b00a21224246917500ea016c063806710de066c1669117011e081c3c6811305d5019e30188d1212d018601180051bf614cc05184af0c9e190421d848907e61594428841500a245d405b8075000e42e402d802500ce04d403080710306024417440719c2e445c131909680cf123423d8071023d008e0118067000d008e299808309ca03ec8ba8022810714cc0018145082a157c2ab80a322ea37ec29b913100b612bc16b84172105019e299800304ae16b4299800322c2198c0af84150d0e0e448198fb50abe005425183150f8e3964011838306de07e416b4055800e3f5420b841d0001008e2ad8131204603d2001c237000608dc01180bb237a019c09180830156401c11b805502d60332055c0bb0156048c80380b8815702ac11b8022815702ec055825f04e6155c36e40b9846e019c8de80830135015605c80548183046c7838124817302ec05c80b3046e02ec2ae91bd00ce02e409180830ce60ee405590070cc60a84060825707220a1424f846f07063ed430980cf003e40441938593026610e45e185950a5e07a450940c18cc602ec055833a817302ec2ab8003004502ae0558b2b01821a1c3248689017646f403380b900ca1c74091812f03aa045c19a802681731a24003864701aa05f406480b915d205c458140ab8d121a1c05d8427027e04f40558237170502ae3438689015614bc38e89dd146a05f406486f2818302ec0608b67165605a40b28af907722c62060c0bb018205b40b58167161a0ee457840c181762c8c0b9817516060ee457440bb817608dc5a340bb817603040028428818302ec093828e8177030480380c301b2036c05d82fd0539036e3ae8fea81b3030480380d88187030480380c301b300143f640c38182001c17e839081770d5405d40c184be08dc0ad40bb919602ea05cc66305e20b9c08a409186ae034c705876a80031ba4000406986ae034a02fc3150d12097c02f404d85c2401c198400f8172340a003c069001e01340488ed1029a0d4445780070246152c0608993023a02ba060c0e3066501362ab800f80d20d4402688af001e42e40a684ff029e235468c88ef04be02e68388c74801f053c0ac8e5907de097c06f800e809b002c034814d115e0d4405c88ef029e097c6e5850b09fe02bc07680eb1166030440e821b009903066e583930a8e121205cc0b906a202f611b8784817342e403440a9829a053c3208503015102d60a68e591e1a0142058c24d1a3101a61a88068814f1c445fa40698162029c4578e0b066e08dc034822e8163029c11b87c4814f22bc2a5835104aa22bc05880a70167) (ReplayFast.packedGroup 5 0x14c01f9007024e023c0318009008e0e0c2bd830d01490016008876b0a8e000c002814f010a009421d40058006001c0a78001001a001401b801722a223a41c8808d1196005400740058006001400340118006001c8038011000b001400440118002002c146803719e61fcc470815d2355003600180070002151c8dc800c8007000c2a38003079600dc28e80010022002c00c8fc7051a006c193835505f603c4803808f02b633cc47c88e12356029c0e4401b800600dc1e5801100320aa43448001045e1f148b1804321f208242ed85e50d920294361806508e2377c14d401980020d4c3e4822f0f8a43e409083368023152c001400980120064006c2790f090026000808121f2052c06980e5005d00060068009000e379c00880010a960046006800703fa0aa40048de722d2053c0088547006e00544748391072600747c6850b11aa004c068821b00f6115414980a10c4100460068007001245a4002805f002208dc048801990261daa008c00d000e00248b4805f009a08dc3b54007800e006c022400d801216cc004800d000e0dbc269400d80060034008861f00123f1c003917d0cc6000c11b854b1f6a3e6411780e10082087a008c00900060294008802d021d00467e380070012134c7e380070012095c049802d0d0e0a84001808b0196008c13387c5054a0bb2006c2370a962d1a004c0090a9600240158003008a0c542d6834f00223f52004c237001600641a782fb008a151c2a1801b0012029441b8027069e0a84331917d0c3e00f43f3839f01c20102004c383008a441c045800d0c023b6c220809920220024453917d06dd006e0a78433029900660058237005603bc00382a900320014051854700360c54615814509a2142c89581110cda00ec242401b803200142a185470a3a001c15481fd01de002c11b83250062026c6948227045a08cc679862501e234d4173866d001a0e4c10382691db600cc04a4019800e03bc00c82bb1c1604ac7ea83151c1608dc0784019800e07f415480ef001608dc015804900060c947e3815b0a8e089c116825f046634a41068cf30c4a00640018547046e056c15480f11a6a19b41c98269048e03a403284a70f6d006611b815b04be2fd400580030a8e34a431280a5088e150c00d801900e601f402b8465006a012c3ba80f105c20f9c0e383e90d5a0a0446c404b85ce16443eb4049800e0aa4077802b062a30ac02580810091012e0a5817f01ca025c8954049846e34648ad802b016205bc05280ff1f72039467f804106ea33cc01dcfc904b20862015c4e50092001c01580370006035c18a8081007608dc0584049869e095c0a680370005)) (q (ReplayFast.packedGroup 2 0x138c093854b050a21bc2378029111a00e400680cf003e295c0378372801b0a0c6ba4009800608dc0008005000e04dc6f38fb521060a2c05988cb1ace002c07188e123561d4439e4005846e000c0008009000a020487c8f2f0026052c07680df004100260018007029e00041b68de706aa023417d9033086a) (ReplayFast.packedGroup 1 0x1800522c2001401182370006000400291bd000e0aa40a78e6f00120c9c1aa87c7011a198c17d86752066157c0058fc10772))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24683 : (runProg 6 (evenMask 217) (s24683,get4 s24683 0) p24683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h91 h96 h106 h112 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s24683 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4258,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1062 117),(R Z5576 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R Z6967 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4588 u106 106) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1191 32),(R (R Z5766 u106 106) u126 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2051 u48 48),(R (R Z7198 u16 16) u46 46),(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5132,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u124 Z1435 124),(R Z6154 u46 46),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2326,(R Z7441 u16 16),Z2326,Z2326⟩,Z3582⟩,⟨⟨(R u1 Z825 1),(R Z5303 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z6690 u46 46),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2606,Z7733,Z2606,Z2606⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,(R Z5667 u106 106),Z1110,Z1110⟩,⟨Z1937,Z7043,Z1937,Z1937⟩,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R Z279 u78 78),(R Z4634 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5805 u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2125 121),Z7269,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3331⟩,⟨⟨(R u68 Z574 68),(R Z5164 u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1496,Z6256,Z1496,Z1496⟩,⟨(R u15 Z2414 15),(R (R Z7464 u16 16) u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3619⟩,⟨⟨Z911,(R Z5369 u120 120),Z911,Z911⟩,⟨Z1736,(R Z6780 u16 16),Z1736,Z1736⟩,⟨(R Z2660 u123 123),(R Z7787 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4505 u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R Z5708 u106 106),Z1129,Z1129⟩,⟨Z1974,Z7085,Z1974,Z1974⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4714 u120 120) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1314,(R (R Z5859 u120 120) u127 127),Z1314,Z1314⟩,⟨Z2210,(R Z7305 u16 16),Z2210,Z2210⟩,Z3427⟩,⟨⟨(R u14 Z609 14),(R Z5206 u126 126),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z6328 u16 16),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u112 Z2485 112),(R Z7508 u46 46),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3713⟩,⟨⟨Z966,(R Z5406 u126 126),Z966,Z966⟩,⟨Z1796,(R Z6852 u46 46),Z1796,Z1796⟩,⟨(R u53 Z2725 53),(R Z7833 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4548 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1167,(R Z5739 u120 120),Z1167,Z1167⟩,⟨Z2016,(R Z7159 u46 46),Z2016,Z2016⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u65 Z421 65),(R Z5071 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1373 91),Z6010,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7402 u16 16),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3503⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u46 46),(R Z5269 u106 106),(R (R (R u14 Z678 14) u16 16) u46 46),(R (R (R u14 Z678 14) u16 16) u46 46)⟩,⟨(R u32 Z1562 32),(R Z6554 u46 46),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2502 112),Z7643,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3775⟩,⟨⟨(R u68 Z1008 68),(R Z5538 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R Z6917 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2749 117),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4274 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R (R Z5582 u120 120) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),(R Z6978 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z219 65),Z4602,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1205,(R (R Z5779 u106 106) u120 120),Z1205,Z1205⟩,⟨(R u112 Z2058 112),Z7224,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z517 u27 27),(R Z5137 u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1470,Z6182,Z1470,Z1470⟩,⟨Z2334,(R Z7448 u16 16),Z2334,Z2334⟩,Z3587⟩,⟨⟨Z859,(R (R Z5309 u120 120) u127 127),Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z6727 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,(R Z7744 u46 46),Z2610,Z2610⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4403,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1117,Z5675,Z1117,Z1117⟩,⟨(R Z1949 u46 46),(R Z7068 u16 16),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2881 u64 64)⟩,⟨⟨Z304,(R Z4648 u127 127),Z304,Z304⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5813 u120 120) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2150,(R Z7283 u46 46),Z2150,Z2150⟩,Z3351⟩,⟨⟨(R u68 Z583 68),(R Z5171 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1501 32),(R Z6280 u46 46),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2418,(R (R Z7475 u16 16) u46 46),Z2418,Z2418⟩,Z3642⟩,⟨⟨Z918,(R Z5376 u106 106),Z918,Z918⟩,⟨Z1761,(R Z6784 u16 16),Z1761,Z1761⟩,⟨Z2666,(R Z7799 u46 46),Z2666,Z2666⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4514 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1146,(R (R Z5716 u106 106) u127 127),Z1146,Z1146⟩,⟨Z1982,Z7128,Z1982,Z1982⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z365 68),(R (R Z4718 u120 120) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,(R (R Z5868 u126 126) u127 127),Z1326,Z1326⟩,⟨Z2230,(R Z7349 u46 46),Z2230,Z2230⟩,Z3452⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5248 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1518,(R Z6338 u16 16),Z1518,Z1518⟩,⟨(R u112 Z2489 112),Z7522,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3725⟩,⟨⟨(R u4 Z978 4),(R Z5411 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R Z6874 u46 46),Z1805,Z1805⟩,⟨(R u53 Z2732 53),(R Z7849 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4170⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4556 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1174,(R (R Z5748 u120 120) u126 126),Z1174,Z1174⟩,⟨Z2022,(R Z7167 u46 46),Z2022,Z2022⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z428 65),Z5082,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6040,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u124 Z2278 124),(R Z7423 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3528⟩,⟨⟨(R u15 Z719 15),Z5277,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1569 15),Z6606,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7656 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3782⟩,⟨⟨(R u68 Z1015 68),(R Z5546 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R Z6934 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2753,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4298 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,Z5654,Z1098,Z1098⟩,⟨(R u117 Z1907 117),(R Z7005 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u14 Z242 14),(R Z4613 u126 126),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5788 u106 106) u126 126) u127 127),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u112 Z2071 112),(R Z7244 u46 46),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z541 u79 79),(R Z5147 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1474,Z6210,Z1474,Z1474⟩,⟨Z2344,(R Z7453 u16 16),Z2344,Z2344⟩,Z3594⟩,⟨⟨Z885,(R Z5338 u126 126),Z885,Z885⟩,⟨(R u65 Z1703 65),Z6740,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z7751,Z2634,Z2634⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4470,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1121,(R Z5686 u127 127),Z1121,Z1121⟩,⟨Z1962,(R Z7072 u16 16),Z1962,Z1962⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z329 u79 79),(R Z4685 u126 126),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5828 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2160,(R Z7295 u16 16),Z2160,Z2160⟩,Z3357⟩,⟨⟨(R u68 Z590 68),(R Z5182 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,(R Z6302 u16 16),Z1505,Z1505⟩,⟨(R u112 Z2428 112),(R Z7480 u16 16),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3671⟩,⟨⟨(R Z942 u27 27),Z5385,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1765,(R Z6790 u16 16),Z1765,Z1765⟩,⟨Z2673,(R Z7808 u46 46),Z2673,Z2673⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4520,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1154,(R Z5721 u120 120),Z1154,Z1154⟩,⟨Z2003,Z7134,Z2003,Z2003⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u68 Z372 68),(R (R Z4730 u126 126) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1334,Z5962,Z1334,Z1334⟩,⟨(R Z2239 u123 123),(R Z7379 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3462⟩,⟨⟨(R Z651 u79 79),(R Z5256 u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z6354,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u112 Z2493 112),Z7567,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3733⟩,⟨⟨(R u4 Z986 4),(R Z5522 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z6893,Z1815,Z1815⟩,(R u117 Z2740 117),(R Z4181 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4570 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1179,(R Z5755 u106 106),Z1179,Z1179⟩,⟨Z2026,(R Z7184 u46 46),Z2026,Z2026⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z440,Z5103,Z440,Z440⟩,⟨(R (R u91 Z1393 91) u123 123),Z6068,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2316 u46 46),(R Z7429 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3540⟩,⟨⟨(R u15 Z723 15),(R Z5283 u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1607 32),Z6642,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2576,Z7675,Z2576,Z2576⟩,Z3787⟩,⟨⟨(R u53 Z1032 53),Z5554,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R Z6940 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2757 53),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4312 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,(R Z5662 u127 127),Z1104,Z1104⟩,⟨(R u117 Z1914 117),(R Z7027 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2822 53)⟩,⟨⟨Z264,(R Z4618 u127 127),Z264,Z264⟩,⟨(R u57 Z1242 57),(R Z5794 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z7253 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z5156 u106 106) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,Z6224,Z1481,Z1481⟩,⟨(R u112 Z2376 112),(R (R Z7457 u16 16) u46 46),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3614⟩,⟨⟨Z897,(R Z5362 u127 127),Z897,Z897⟩,⟨Z1717,(R Z6760 u46 46),Z1717,Z1717⟩,⟨Z2645,Z7760,Z2645,Z2645⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4491,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1125,(R Z5701 u127 127),Z1125,Z1125⟩,⟨Z1970,(R (R Z7078 u16 16) u46 46),Z1970,Z1970⟩,(R u57 Z2927 57)⟩,⟨⟨Z334,(R Z4696 u120 120),Z334,Z334⟩,⟨Z1302,(R (R Z5834 u120 120) u127 127),Z1302,Z1302⟩,⟨Z2194,(R Z7301 u16 16),Z2194,Z2194⟩,Z3378⟩,⟨⟨(R u15 (R u14 Z600 14) 15),(R (R Z5192 u126 126) u127 127),(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨(R u14 Z1510 14),(R Z6318 u16 16),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7490,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3689⟩,⟨⟨(R u91 Z954 91),Z5392,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1787,(R Z6835 u46 46),Z1787,Z1787⟩,⟨(R u124 Z2707 124),(R Z7819 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z4143⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4538 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1162,(R Z5728 u120 120),Z1162,Z1162⟩,⟨Z2010,Z7142,Z2010,Z2010⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z389 1),(R Z5063 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,Z5994,Z1339,Z1339⟩,⟨Z2244,(R Z7392 u46 46),Z2244,Z2244⟩,Z3489⟩,⟨⟨(R u14 Z669 14),Z5263,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u32 Z1555 32),(R Z6436 u46 46),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7593 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3739⟩,⟨⟨(R u68 Z999 68),(R Z5531 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z6905,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2744 117),(R Z4188 u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4582 u106 106) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1184 32),(R (R Z5760 u106 106) u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2030,(R Z7194 u16 16),Z2030,Z2030⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R Z487 u78 78),(R Z5114 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1418 u27 27) u60 60),Z6092,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2321,(R Z7435 u16 16),Z2321,Z2321⟩,Z3566⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z5290 u126 126),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z6666,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2598,(R Z7719 u46 46),Z2598,Z2598⟩,Z3826⟩,⟨⟨(R u117 Z1053 117),(R Z5562 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R Z6944 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2761 53),(R Z4249 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4266,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1064 117),(R Z5577 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z6972,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u65 Z213 65),Z4589,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1197 32),(R (R Z5767 u106 106) u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2052 u48 48),(R Z7199 u16 16),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z493,Z5133,Z493,Z493⟩,⟨(R u124 Z1436 124),Z6172,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2328,(R Z7444 u16 16),Z2328,Z2328⟩,Z3583⟩,⟨⟨(R u65 Z840 65),(R Z5305 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z6692 u46 46),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2607,Z7739,Z2607,Z2607⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,(R (R Z5668 u106 106) u120 120),Z1113,Z1113⟩,⟨(R Z1945 u46 46),(R Z7049 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2866⟩,⟨⟨(R Z280 u78 78),(R Z4641 u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),(R Z5806 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z7274 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3337⟩,⟨⟨(R u68 Z577 68),Z5166,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,Z6260,Z1498,Z1498⟩,⟨Z2415,(R Z7466 u16 16),Z2415,Z2415⟩,Z3620⟩,⟨⟨Z913,(R Z5371 u126 126),Z913,Z913⟩,⟨Z1744,(R Z6781 u16 16),Z1744,Z1744⟩,⟨(R Z2661 u123 123),(R Z7791 u46 46),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4506 u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R Z5709 u106 106),Z1134,Z1134⟩,⟨Z1975,(R Z7091 u46 46),Z1975,Z1975⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z4715 u120 120) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R (R Z5862 u126 126) u127 127),Z1316,Z1316⟩,⟨Z2215,(R Z7316 u46 46),Z2215,Z2215⟩,Z3428⟩,⟨⟨(R u15 Z615 15),(R Z5207 u127 127),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1515 32),(R Z6330 u16 16),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7510,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3715⟩,⟨⟨Z970,(R Z5407 u127 127),Z970,Z970⟩,⟨Z1797,(R Z6859 u46 46),Z1797,Z1797⟩,⟨(R u53 Z2726 53),Z7835,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4550 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1169,(R Z5742 u127 127),Z1169,Z1169⟩,⟨Z2018,Z7160,Z2018,Z2018⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u65 Z422 65),(R Z5072 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),(R Z6014 u46 46),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R Z7407 u16 16) u46 46),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3505⟩,⟨⟨(R u15 Z716 15),(R (R Z5273 u106 106) u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z6556 u46 46),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7645,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3776⟩,⟨⟨(R u68 Z1010 68),(R Z5540 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z6920,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2750 117),(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4282,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z5583 u120 120) u127 127),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R Z6988 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2809 53)⟩,⟨⟨Z225,Z4604,Z225,Z225⟩,⟨(R Z1229 u96 96),(R (R Z5782 u106 106) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2061 112),Z7229,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z523,Z5140,Z523,Z523⟩,⟨Z1471,Z6196,Z1471,Z1471⟩,⟨Z2336,(R (R Z7449 u16 16) u46 46),Z2336,Z2336⟩,Z3589⟩,⟨⟨Z864,(R (R Z5312 u126 126) u127 127),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z6733 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z7745,Z2611,Z2611⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4406 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,(R Z5676 u120 120),Z1118,Z1118⟩,⟨Z1954,(R Z7069 u16 16),Z1954,Z1954⟩,(R Z2883 u64 64)⟩,⟨⟨Z317,Z4674,Z317,Z317⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5816 u126 126) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2151,(R Z7287 u46 46),Z2151,Z2151⟩,Z3352⟩,⟨⟨(R u68 Z586 68),Z5178,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1502 32),Z6284,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u15 Z2419 15),(R Z7476 u16 16),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3645⟩,⟨⟨(R Z938 u27 27),(R (R Z5378 u106 106) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1762 u106 106),(R Z6787 u16 16),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,Z7803,Z2667,Z2667⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4516 u106 106),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1150,Z5717,Z1150,Z1150⟩,⟨Z1984,Z7129,Z1984,Z1984⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4719 u120 120) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1328,Z1328⟩,⟨Z2233,(R Z7358 u46 46),Z2233,Z2233⟩,Z3454⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5249,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u14 Z1519 14),(R Z6340 u16 16),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z7527 u46 46),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3727⟩,⟨⟨(R u4 Z980 4),(R (R Z5413 u120 120) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R Z6878 u46 46),Z1808,Z1808⟩,(R u53 Z2735 53),Z4171⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4558 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1176,(R (R Z5749 u120 120) u127 127),Z1176,Z1176⟩,⟨Z2023,(R Z7173 u16 16),Z2023,Z2023⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z430 65),(R Z5084 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6042 u16 16),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7424 u16 16),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3531⟩,⟨⟨(R u15 Z720 15),Z5279,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1573 15),(R Z6614 u46 46),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7657,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3783⟩,⟨⟨(R u68 Z1016 68),(R (R Z5547 u106 106) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z6936 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2754 53),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4305 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1100,Z5655,Z1100,Z1100⟩,⟨(R u117 Z1909 117),(R Z7012 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u14 Z243 14),(R Z4614 u126 126),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5790,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2079 u120 120),Z7245,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3232 u64 64)⟩,⟨⟨Z546,(R Z5149 u106 106),Z546,Z546⟩,⟨Z1475,Z6214,Z1475,Z1475⟩,⟨Z2345,(R Z7454 u16 16),Z2345,Z2345⟩,Z3595⟩,⟨⟨Z887,(R Z5339 u127 127),Z887,Z887⟩,⟨Z1706,(R Z6744 u46 46),Z1706,Z1706⟩,⟨Z2635,Z7754,Z2635,Z2635⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4474 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1122,(R Z5696 u126 126),Z1122,Z1122⟩,⟨Z1965,(R Z7073 u16 16),Z1965,Z1965⟩,(R u57 Z2920 57)⟩,⟨⟨Z330,(R Z4686 u126 126),Z330,Z330⟩,⟨Z1288,(R Z5830 u126 126),Z1288,Z1288⟩,⟨(R Z2161 u46 46),(R Z7296 u16 16),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3359⟩,⟨⟨(R u68 Z592 68),(R Z5183 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1506 14),(R Z6306 u16 16),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u112 Z2429 112),(R (R Z7483 u16 16) u46 46),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3675⟩,⟨⟨(R Z943 u27 27),(R Z5386 u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1770,(R Z6791 u16 16),Z1770,Z1770⟩,⟨Z2679,Z7810,Z2679,Z2679⟩,Z4122⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4522,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1155,(R Z5723 u126 126),Z1155,Z1155⟩,⟨Z2004,Z7137,Z2004,Z2004⟩,Z2946⟩,⟨⟨(R u68 Z373 68),(R (R Z4731 u126 126) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,Z5966,Z1336,Z1336⟩,⟨(R Z2240 u123 123),(R Z7384 u46 46),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3465⟩,⟨⟨(R u14 Z657 14),(R Z5257 u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z6388 u46 46),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7574 u46 46),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3735⟩,⟨⟨(R u4 Z987 4),Z5523,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R Z6897 u46 46),Z1816,Z1816⟩,(R u117 Z2741 117),(R Z4182 u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z4573 u106 106) u120 120),Z175,Z175⟩,⟨Z1180,(R Z5756 u106 106),Z1180,Z1180⟩,⟨Z2027,(R Z7190 u16 16),Z2027,Z2027⟩,(R u124 Z3092 124)⟩,⟨⟨(R u14 Z447 14),Z5109,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1394,Z6078,Z1394,Z1394⟩,⟨(R Z2318 u46 46),(R (R Z7430 u16 16) u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3546⟩,⟨⟨(R u15 Z724 15),(R Z5284 u127 127),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1608 32),Z6654,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,(R Z7678 u46 46),Z2581,Z2581⟩,Z3789⟩,⟨⟨(R u53 Z1036 53),(R Z5555 u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1857 68),(R Z6941 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2758 53),(R Z4238 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4374,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z5663 u106 106),Z1105,Z1105⟩,⟨(R u117 Z1917 117),(R Z7031 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z275 u78 78),(R Z4620 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5795 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z7254,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3237⟩,⟨⟨(R u4 Z560 4),Z5157,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1485,(R Z6234 u16 16),Z1485,Z1485⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z7458 u16 16),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3615⟩,⟨⟨Z899,(R Z5363 u106 106),Z899,Z899⟩,⟨Z1723,Z6761,Z1723,Z1723⟩,⟨Z2646,(R Z7763 u46 46),Z2646,Z2646⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4494,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1126,(R (R Z5703 u120 120) u126 126),Z1126,Z1126⟩,⟨Z1971,(R Z7079 u16 16),Z1971,Z1971⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z335 4),(R Z4701 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R (R Z5837 u126 126) u127 127),Z1305,Z1305⟩,⟨Z2196,(R Z7302 u16 16),Z2196,Z2196⟩,Z3382⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z5197,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨(R u32 Z1511 32),(R Z6322 u16 16),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2481 112),Z7501,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3691⟩,⟨⟨Z956,(R Z5393 u120 120),Z956,Z956⟩,⟨Z1788,Z6839,Z1788,Z1788⟩,⟨(R Z2715 u120 120),Z7820,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z4146⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4540 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1163,(R Z5730 u126 126),Z1163,Z1163⟩,⟨Z2012,(R Z7148 u46 46),Z2012,Z2012⟩,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z398 1),Z5064,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1368 91),Z5998,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2246,(R Z7399 u16 16),Z2246,Z2246⟩,Z3491⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u46 46),(R Z5266 u126 126),(R (R (R u14 Z675 14) u16 16) u46 46),(R (R (R u14 Z675 14) u16 16) u46 46)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6442,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 Z2498 112),(R Z7601 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3741⟩,⟨⟨(R u68 Z1002 68),Z5533,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z6907,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2745 117),Z4190⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4585 u106 106) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1186,(R Z5762 u106 106),Z1186,Z1186⟩,⟨Z2033,(R Z7195 u16 16),Z2033,Z2033⟩,(R u124 Z3098 124)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5127,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z6102,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2322,(R Z7438 u16 16),Z2322,Z2322⟩,Z3568⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z5291 u127 127),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6674 u46 46),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2599,(R Z7723 u46 46),Z2599,Z2599⟩,Z3827⟩,⟨⟨(R u117 Z1056 117),(R Z5564 u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),(R Z6955 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2762 53),(R Z4250 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4270,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1065 117),(R Z5579 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z6973,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2806⟩,⟨⟨(R u65 Z214 65),Z4590,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1200 32),(R (R Z5775 u106 106) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2054 u48 48),(R Z7200 u16 16),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z500 15),(R Z5134 u120 120),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1447,(R Z6174 u16 16),Z1447,Z1447⟩,⟨Z2330,(R Z7445 u16 16),Z2330,Z2330⟩,Z3585⟩,⟨⟨(R u65 Z845 65),(R Z5306 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z6716 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z7742,Z2608,Z2608⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4398,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R (R Z5670 u106 106) u126 126),Z1114,Z1114⟩,⟨Z1947,(R Z7053 u16 16),Z1947,Z1947⟩,Z2878⟩,⟨⟨Z281,(R Z4642 u126 126),Z281,Z281⟩,⟨(R u121 Z1270 121),(R Z5807 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z7275,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3339⟩,⟨⟨(R u68 Z580 68),Z5167,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,Z6270,Z1499,Z1499⟩,⟨(R u15 Z2416 15),(R (R Z7470 u16 16) u46 46),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3635⟩,⟨⟨Z914,(R Z5372 u127 127),Z914,Z914⟩,⟨Z1750,(R Z6782 u16 16),Z1750,Z1750⟩,⟨(R Z2663 u123 123),Z7794,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4510 u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z5713 u106 106) u120 120),Z1135,Z1135⟩,⟨Z1976,(R Z7114 u46 46),Z1976,Z1976⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z4716 u120 120) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,(R (R Z5864 u120 120) u126 126),Z1320,Z1320⟩,⟨Z2226,Z7334,Z2226,Z2226⟩,Z3430⟩,⟨⟨Z644,Z5227,Z644,Z644⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z6334 u16 16) u46 46),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u112 Z2487 112),(R Z7518 u46 46),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3718⟩,⟨⟨(R u4 Z973 4),(R Z5408 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,(R Z6865 u46 46),Z1802,Z1802⟩,⟨(R u53 Z2728 53),(R Z7837 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z4167⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4552 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,(R Z5743 u120 120),Z1172,Z1172⟩,⟨Z2020,(R Z7163 u46 46),Z2020,Z2020⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z424 65),Z5074,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1379 91),Z6018,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z7413 u16 16),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3506⟩,⟨⟨(R u15 Z717 15),(R (R Z5275 u106 106) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1567 15),Z6560,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7646,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3778⟩,⟨⟨(R u68 Z1012 68),(R Z5541 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z6922,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2751 117),Z4217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4290,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R (R Z5586 u126 126) u127 127),Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z6996,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2810 53)⟩,⟨⟨Z228,(R Z4606 u120 120),Z228,Z228⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5784 u106 106) u120 120) u126 126),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u112 Z2065 112),(R Z7234 u46 46),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u91 Z529 91),Z5142,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1472,Z6200,Z1472,Z1472⟩,⟨Z2339,(R Z7450 u16 16),Z2339,Z2339⟩,Z3591⟩,⟨⟨Z879,Z5332,Z879,Z879⟩,⟨(R u65 Z1698 65),Z6734,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7749,Z2613,Z2613⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4413 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,(R Z5678 u126 126),Z1119,Z1119⟩,⟨Z1959,(R Z7070 u16 16),Z1959,Z1959⟩,(R u57 Z2914 57)⟩,⟨⟨Z323,(R Z4678 u120 120),Z323,Z323⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5826 u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2157 u46 46),Z7290,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3353⟩,⟨⟨(R u68 Z587 68),(R Z5179 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z6294 u16 16),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u15 Z2420 15),(R Z7477 u16 16),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3647⟩,⟨⟨Z940,(R (R Z5381 u106 106) u127 127),Z940,Z940⟩,⟨(R Z1763 u106 106),(R Z6788 u16 16),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,(R Z7804 u46 46),Z2670,Z2670⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4518,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,Z5719,Z1151,Z1151⟩,⟨Z1986,Z7131,Z1986,Z1986⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4720 u120 120) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,Z5954,Z1330,Z1330⟩,⟨(R Z2236 u123 123),Z7367,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3456⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5252,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u14 Z1520 14),(R Z6342 u16 16),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u112 Z2491 112),(R Z7561 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3729⟩,⟨⟨(R u4 Z982 4),(R (R Z5414 u120 120) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z6886 u16 16),Z1813,Z1813⟩,(R u117 Z2737 117),(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4566 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1177,(R (R Z5752 u126 126) u127 127),Z1177,Z1177⟩,⟨Z2024,Z7176,Z2024,Z2024⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u65 Z431 65),(R Z5086 u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6044 u16 16),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z7425 u16 16),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3534⟩,⟨⟨(R u15 Z721 15),Z5280,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u91 Z1590 91),Z6622,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7663 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩,⟨⟨Z1023,(R (R Z5550 u106 106) u127 127),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R Z6937 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2755 53),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4306 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R Z5659 u120 120),Z1101,Z1101⟩,⟨(R u117 Z1911 117),(R Z7018 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u14 Z248 14),(R Z4615 u126 126),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5791,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2083,Z7250,Z2083,Z2083⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z5151 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1476,(R Z6218 u46 46),Z1476,Z1476⟩,⟨Z2346,(R Z7455 u16 16),Z2346,Z2346⟩,Z3596⟩,⟨⟨Z888,(R Z5353 u106 106),Z888,Z888⟩,⟨Z1712,(R Z6749 u16 16),Z1712,Z1712⟩,⟨Z2636,(R Z7755 u46 46),Z2636,Z2636⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4478,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1123,(R Z5698 u120 120),Z1123,Z1123⟩,⟨Z1966,(R Z7076 u16 16),Z1966,Z1966⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z332 u79 79),(R Z4691 u127 127),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1299,(R Z5831 u127 127),Z1299,Z1299⟩,⟨(R Z2162 u46 46),(R Z7297 u16 16),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3373⟩,⟨⟨Z595,(R (R Z5188 u120 120) u126 126),Z595,Z595⟩,⟨Z1507,(R Z6310 u16 16),Z1507,Z1507⟩,⟨(R u112 Z2432 112),(R (R Z7484 u16 16) u46 46),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3677⟩,⟨⟨(R u91 Z948 91),(R Z5388 u126 126),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1776,Z6819,Z1776,Z1776⟩,⟨(R Z2690 u60 60),(R Z7812 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4524,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1160,(R Z5724 u127 127),Z1160,Z1160⟩,⟨Z2007,Z7139,Z2007,Z2007⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z4732 u126 126) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z5970 u16 16),Z1337,Z1337⟩,⟨(R Z2241 u123 123),Z7385,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3467⟩,⟨⟨(R u14 Z658 14),Z5259,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z6394,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u112 Z2495 112),Z7576,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3737⟩,⟨⟨(R u4 Z989 4),Z5527,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z6898,Z1817,Z1817⟩,(R u117 Z2742 117),(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4574 u106 106) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,(R (R Z5757 u106 106) u120 120),Z1181,Z1181⟩,⟨Z2028,(R Z7192 u16 16),Z2028,Z2028⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u14 Z453 14),Z5110,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u32 Z1405 32),(R Z6086 u46 46),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2319 u46 46),(R Z7431 u16 16),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3547⟩,⟨⟨(R u15 Z725 15),Z5287,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1611 32),(R Z6658 u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,(R Z7682 u46 46),Z2582,Z2582⟩,Z3799⟩,⟨⟨(R u53 Z1038 53),(R Z5558 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z6942 u16 16) u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2759 53),(R Z4245 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,(R Z5664 u106 106),Z1107,Z1107⟩,⟨Z1919,(R Z7032 u46 46),Z1919,Z1919⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z276 u78 78),Z4626,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1245 57),Z5802,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),(R Z7261 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317⟩,⟨⟨(R u4 Z561 4),Z5159,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1487,(R Z6236 u16 16),Z1487,Z1487⟩,⟨Z2401,(R Z7459 u16 16),Z2401,Z2401⟩,Z3616⟩,⟨⟨Z903,Z5364,Z903,Z903⟩,⟨Z1729,(R Z6764 u16 16),Z1729,Z1729⟩,⟨Z2649,(R Z7764 u46 46),Z2649,Z2649⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4498 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1127,(R (R Z5704 u120 120) u127 127),Z1127,Z1127⟩,⟨Z1972,(R Z7080 u16 16),Z1972,Z1972⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z340 4),(R Z4702 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1311,(R Z5856 u127 127),Z1311,Z1311⟩,⟨Z2198,(R (R Z7303 u16 16) u46 46),Z2198,Z2198⟩,Z3385⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5200,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z6324 u16 16),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u128 (R u112 Z2483 112) 128),Z7504,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3696⟩,⟨⟨(R u91 Z958 91),(R Z5395 u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1789,(R Z6844 u46 46),Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z7823 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4545 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1164,(R Z5731 u127 127),Z1164,Z1164⟩,⟨Z2013,(R Z7154 u46 46),Z2013,Z2013⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z415 65),Z5065,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1370 91),Z6002,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2264 u48 48),(R Z7400 u16 16),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3498⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u46 46),(R Z5267 u127 127),(R (R (R u14 Z676 14) u16 16) u46 46),(R (R (R u14 Z676 14) u16 16) u46 46)⟩,⟨(R u32 Z1557 32),Z6470,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7639 u46 46),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3756⟩,⟨⟨(R u68 Z1004 68),Z5534,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z6913 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2747 117),Z4198⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4586 u106 106) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1187 32),(R Z5763 u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2042,(R Z7196 u16 16),Z2042,Z2042⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R Z490 u106 106),(R Z5128 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z6110 u16 16),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2323,(R Z7439 u16 16),Z2323,Z2323⟩,Z3570⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5301 u126 126),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z6678,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2601,(R Z7727 u46 46),Z2601,Z2601⟩,Z3828⟩,⟨⟨(R u117 Z1058 117),(R Z5565 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1865,Z6961,Z1865,Z1865⟩,(R u117 Z2785 117),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4272,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),(R Z5580 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),Z6976,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z218 65),Z4592,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1202 32),(R (R Z5778 u106 106) u127 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2055 u48 48),Z7212,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z506 15),(R Z5136 u126 126),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1469,(R Z6176 u16 16),Z1469,Z1469⟩,⟨Z2332,(R Z7447 u16 16),Z2332,Z2332⟩,Z3586⟩,⟨⟨(R u65 Z849 65),(R (R Z5308 u120 120) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z6721,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z7743,Z2609,Z2609⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4401,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,(R (R Z5671 u106 106) u127 127),Z1116,Z1116⟩,⟨(R Z1948 u46 46),(R Z7064 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u15 Z301 15),(R Z4646 u127 127),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1271 121),(R (R Z5812 u120 120) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),Z7280,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3341⟩,⟨⟨(R u68 Z581 68),(R Z5170 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R Z6278 u46 46),Z1500,Z1500⟩,⟨(R u15 Z2417 15),(R Z7471 u16 16),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3637⟩,⟨⟨Z917,(R Z5374 u106 106),Z917,Z917⟩,⟨(R Z1760 u106 106),(R Z6783 u16 16),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2665 u123 123),Z7797,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4512 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R (R Z5715 u106 106) u126 126),Z1137,Z1137⟩,⟨Z1977,(R Z7124 u46 46),Z1977,Z1977⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z4717 u120 120) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R (R Z5865 u120 120) u127 127),Z1325,Z1325⟩,⟨Z2228,(R Z7339 u46 46),Z2228,Z2228⟩,Z3451⟩,⟨⟨Z645,(R Z5234 u127 127),Z645,Z645⟩,⟨(R u14 Z1517 14),(R (R Z6336 u16 16) u46 46),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7520,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3719⟩,⟨⟨(R u4 Z976 4),(R Z5410 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z6870 u46 46),Z1803,Z1803⟩,⟨(R u53 Z2729 53),(R Z7843 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4168⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4554 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1173,(R Z5746 u127 127),Z1173,Z1173⟩,⟨Z2021,Z7164,Z2021,Z2021⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z427 65),Z5076,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1384 91),Z6022,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u124 Z2276 124),(R (R Z7419 u16 16) u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3527⟩,⟨⟨(R u15 Z718 15),(R (R Z5276 u106 106) u127 127),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1568,Z6592,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7648 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3780⟩,⟨⟨(R u68 Z1013 68),(R Z5543 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R Z6928 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2752 117),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1097,(R Z5653 u106 106),Z1097,Z1097⟩,⟨(R u117 Z1905 117),(R Z6997 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u14 Z237 14),(R Z4608 u120 120),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R Z1231 u120 120),(R (R (R Z5785 u106 106) u120 120) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u112 Z2067 112),Z7235,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u91 Z535 91),(R Z5146 u126 126),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1473,Z6206,Z1473,Z1473⟩,⟨Z2342,(R Z7451 u16 16),Z2342,Z2342⟩,Z3593⟩,⟨⟨Z882,Z5335,Z882,Z882⟩,⟨(R u65 Z1700 65),Z6739,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z7750 u46 46),Z2623,Z2623⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4418 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1120,(R Z5679 u127 127),Z1120,Z1120⟩,⟨Z1961,(R Z7071 u16 16),Z1961,Z1961⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z328 u79 79),(R Z4679 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),(R Z5827 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),(R Z7294 u16 16),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3355⟩,⟨⟨(R u68 Z589 68),(R Z5181 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1504 32),(R Z6298 u16 16),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u15 Z2421 15),(R (R Z7479 u16 16) u46 46),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3651⟩,⟨⟨(R Z941 u27 27),Z5382,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1764 u106 106),(R (R Z6789 u16 16) u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2672,Z7806,Z2672,Z2672⟩,Z3955⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4519,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1153,Z5720,Z1153,Z1153⟩,⟨Z1995,(R Z7133 u46 46),Z1995,Z1995⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4729 u126 126) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,Z5958,Z1331,Z1331⟩,⟨(R Z2238 u123 123),(R Z7373 u46 46),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3458⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5254 u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1531,Z6350,Z1531,Z1531⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z7562 u46 46),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3732⟩,⟨⟨(R u4 Z984 4),(R (R Z5417 u126 126) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z6887,Z1814,Z1814⟩,(R u117 Z2738 117),(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4569 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1178,(R Z5753 u106 106),Z1178,Z1178⟩,⟨Z2025,Z7178,Z2025,Z2025⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z436,(R Z5087 u127 127),Z436,Z436⟩,⟨(R (R u91 Z1392 91) u123 123),Z6054,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2295,(R Z7428 u16 16),Z2295,Z2295⟩,Z3536⟩,⟨⟨(R u15 Z722 15),(R Z5281 u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6634,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2560,(R Z7674 u46 46),Z2560,Z2560⟩,Z3786⟩,⟨⟨(R u53 Z1027 53),Z5551,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R Z6938 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2756 53),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4310 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R Z5661 u126 126),Z1102,Z1102⟩,⟨(R u117 Z1913 117),(R Z7023 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2821 53)⟩,⟨⟨Z251,(R Z4616 u126 126),Z251,Z251⟩,⟨Z1235,(R Z5792 u120 120),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z7252,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z5153 u106 106) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,Z6222,Z1479,Z1479⟩,⟨Z2347,(R Z7456 u16 16),Z2347,Z2347⟩,Z3613⟩,⟨⟨Z895,(R Z5359 u120 120),Z895,Z895⟩,⟨Z1713,Z6754,Z1713,Z1713⟩,⟨Z2639,(R Z7759 u46 46),Z2639,Z2639⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4482,Z88,Z88⟩,⟨Z1124,(R Z5700 u126 126),Z1124,Z1124⟩,⟨Z1968,(R Z7077 u16 16),Z1968,Z1968⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z333 u79 79),(R Z4694 u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1300,(R (R Z5833 u120 120) u126 126),Z1300,Z1300⟩,⟨Z2189,(R Z7298 u16 16),Z2189,Z2189⟩,Z3375⟩,⟨⟨Z599,(R (R Z5189 u120 120) u127 127),Z599,Z599⟩,⟨Z1509,(R Z6314 u16 16),Z1509,Z1509⟩,⟨Z2438,(R Z7486 u16 16),Z2438,Z2438⟩,Z3684⟩,⟨⟨(R u91 Z952 91),(R Z5389 u127 127),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1782,(R Z6825 u46 46),Z1782,Z1782⟩,⟨(R u124 Z2694 124),(R Z7813 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4530,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1161,Z5727,Z1161,Z1161⟩,⟨Z2008,(R Z7141 u46 46),Z2008,Z2008⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z378 68),Z5061,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,Z5982,Z1338,Z1338⟩,⟨Z2242,(R Z7388 u46 46),Z2242,Z2242⟩,Z3488⟩,⟨⟨(R u14 Z660 14),Z5260,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1553,Z6426,Z1553,Z1553⟩,⟨(R u128 (R u112 Z2496 112) 128),Z7586,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3738⟩,⟨⟨(R u4 Z990 4),(R Z5528 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R Z6902 u16 16),Z1818,Z1818⟩,(R u117 Z2743 117),(R Z4187 u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4581 u106 106) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,(R (R Z5759 u106 106) u126 126),Z1182,Z1182⟩,⟨Z2029,(R Z7193 u16 16),Z2029,Z2029⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u14 Z459 14),(R Z5113 u126 126),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u32 Z1406 32),(R Z6088 u46 46),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2320 u46 46),(R Z7434 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3550⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z5288 u120 120),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u32 Z1617 32),Z6662,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2585,(R Z7708 u46 46),Z2585,Z2585⟩,Z3823⟩,⟨⟨(R u53 Z1043 53),Z5561,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),(R Z6943 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2760 53),(R Z4246 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4382 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5666 u106 106),Z1108,Z1108⟩,⟨Z1924,(R Z7038 u16 16),Z1924,Z1924⟩,(R u117 Z2848 117)⟩,⟨⟨Z277,Z4630,Z277,Z277⟩,⟨(R u57 Z1253 57),(R Z5803 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),Z7262,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3319⟩,⟨⟨(R u4 Z566 4),(R Z5161 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1495,Z6244,Z1495,Z1495⟩,⟨Z2413,(R Z7462 u16 16),Z2413,Z2413⟩,Z3617⟩,⟨⟨Z908,Z5365,Z908,Z908⟩,⟨Z1735,(R Z6775 u46 46),Z1735,Z1735⟩,⟨Z2658,Z7784,Z2658,Z2658⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4499 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1128,(R (R Z5707 u126 126) u127 127),Z1128,Z1128⟩,⟨Z1973,Z7083,Z1973,Z1973⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z4713 u120 120) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,(R (R Z5858 u120 120) u126 126),Z1313,Z1313⟩,⟨Z2207,(R Z7304 u16 16),Z2207,Z2207⟩,Z3422⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z5204 u120 120),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u32 Z1513 32),(R Z6326 u16 16),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2484 112),Z7507,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3710⟩,⟨⟨(R u91 Z961 91),(R Z5396 u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1790,Z6848,Z1790,Z1790⟩,⟨(R u53 Z2724 53),(R Z7827 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4154⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4546 u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1166,Z5738,Z1166,Z1166⟩,⟨Z2014,Z7155,Z2014,Z2014⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z418 65),Z5067,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),Z6006,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2266 u60 60),(R Z7401 u16 16),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3501⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z5268 u106 106),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6486,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7641,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3763⟩,⟨⟨(R u68 Z1006 68),Z5537,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z6914,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2748 117),Z4206⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4587 u106 106) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1190 32),(R (R Z5764 u106 106) u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2046,(R Z7197 u16 16),Z2046,Z2046⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5130,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z6146,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2325,(R (R Z7440 u16 16) u46 46),Z2325,Z2325⟩,Z3581⟩,⟨⟨(R u1 Z814 1),(R Z5302 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z6682,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2602,(R Z7728 u46 46),Z2602,Z2602⟩,Z3829⟩,⟨⟨(R u117 Z1059 117),Z5572,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z6964,Z1871,Z1871⟩,(R u117 Z2786 117),(R Z4252 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24683 ok24683)
