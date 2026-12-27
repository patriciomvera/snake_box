import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s10214 : Store4 := (node (node (node (node (node (lf 1138821) (lf 139103322218715) (lf 136354072559706) (lf 1138821)) (node (lf 10268893333) (lf 1126030763894587562) (lf 124808529707088) (lf 10268893333)) (node (lf 11879702701) (lf 1121531563521933496) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849485) (lf 136350985658488) (lf 121509793849485) (lf 121509793849485))) (node (node (lf 1171591) (lf 1761487) (lf 16912842836) (lf 1171591)) (node (lf 1319055) (lf 15973810352) (lf 1022438074846249028) (lf 1319055)) (node (lf 136351858475160) (lf 1040505) (lf 136351858475160) (lf 136351858475160)) (node (lf 14027432081) (lf 1144050653720461432) (lf 14027432081) (lf 14027432081))) (node (node (lf 1646745) (lf 843875) (lf 1135030265090670668) (lf 1646745)) (node (lf 127005875298467) (lf 1859795) (lf 127005875298467) (lf 127005875298467)) (node (lf 17114325167) (lf 3424615) (lf 17114325167) (lf 17114325167)) (node (lf 48934106488855) (lf 16912859182) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 14027071633) (lf 15638257833) (lf 1022438071088152588) (lf 14027071633)) (node (lf 12550758563) (lf 7986798679) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 13825531982) (lf 13490512069) (lf 13490512069)) (node (lf 1117012018962432152) (lf 136353133035596) (lf 1117012018962432152) (lf 1117012018962432152)))) (node (node (node (lf 1204359) (lf 138553499295962) (lf 16913268832) (lf 1204359)) (node (lf 14563877013) (lf 7449927727) (lf 124806919127076) (lf 14563877013)) (node (lf 450611) (lf 2056315) (lf 450611) (lf 450611)) (node (lf 990906280989769868) (lf 136351925182584) (lf 990906280989769868) (lf 990906280989769868))) (node (node (lf 1187975) (lf 1843297) (lf 981896881435787340) (lf 1187975)) (node (lf 1237135) (lf 2023669) (lf 1044959922616074328) (lf 1237135)) (node (lf 1126004372998078634) (lf 3514795) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5839167571) (lf 13691617356) (lf 5839167571) (lf 5839167571))) (node (node (lf 11476770955) (lf 57731139018789) (lf 123152013983828) (lf 11476770955)) (node (lf 11879653543) (lf 8121131109) (lf 11879653543) (lf 11879653543)) (node (lf 14161633475) (lf 3506547) (lf 14161633475) (lf 14161633475)) (node (lf 1777753) (lf 13691732044) (lf 1777753) (lf 1777753))) (node (node (lf 10134659219) (lf 909411) (lf 1022424877485293588) (lf 10134659219)) (node (lf 97318390243469) (lf 16712130743) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 14362402902) (lf 15638012101) (lf 15638012101)) (node (lf 12765696388745191309338) (lf 16913121358) (lf 12765696388745191309338) (lf 12765696388745191309338)))) (node (node (node (lf 1597579) (lf 17114603739) (lf 17046683748) (lf 1597579)) (node (lf 7969822190145161576596) (lf 2089199) (lf 124807724531780) (lf 7969822190145161576596)) (node (lf 1396180759362289702) (lf 2089211) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14027448519) (lf 123154228576340) (lf 14027448519) (lf 14027448519))) (node (node (lf 1187973) (lf 15101305041) (lf 1008926175781453914) (lf 1187973)) (node (lf 15100813465) (lf 2007219) (lf 972885284000301124) (lf 15100813465)) (node (lf 9224227823600260169882) (lf 3424597) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14430134419) (lf 12483674158) (lf 14430134419) (lf 14430134419))) (node (node (lf 774698310208405636) (lf 108203214782563847118798886) (lf 1135030265761759318) (lf 774698310208405636)) (node (lf 12416524453) (lf 958549) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 3408255) (lf 1630279) (lf 1630279)) (node (lf 66526963769429) (lf 15033909344) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1220629) (lf 2056431) (lf 124805576917028) (lf 1220629)) (node (lf 95119165653132) (lf 2039929) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107537483) (lf 1106020) (lf 6107537483) (lf 6107537483)) (node (lf 14698569883) (lf 15435874388) (lf 14698569883) (lf 14698569883)))) (node (node (node (lf 1155205) (lf 1843407) (lf 16913465464) (lf 1155205)) (node (lf 14698373275) (lf 17114718383) (lf 120958627897436) (lf 14698373275)) (node (lf 9076653868811560468630) (lf 16980590836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027448525) (lf 138553498574944) (lf 14027448525) (lf 14027448525))) (node (node (lf 1253521) (lf 15101206689) (lf 16912957540) (lf 1253521)) (node (lf 1351717) (lf 2023603) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 3440987) (lf 12819325103) (lf 12819325103)) (node (lf 48933972254741) (lf 123156980039726) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 10805715085) (lf 1908841) (lf 1135033564967780448) (lf 10805715085)) (node (lf 11745468587) (lf 8121147447) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 12214919222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904298930377) (lf 17047175294) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 10201768068) (lf 1859755) (lf 15235219616) (lf 10201768068)) (node (lf 131404458762415) (lf 136905641238713) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043708269824413548682) (lf 2064517) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 53332555817037) (lf 126458199326806) (lf 53332555817037) (lf 53332555817037))))) (node (node (node (node (lf 1204357) (lf 139103322218701) (lf 16913219674) (lf 1204357)) (node (lf 12416393367) (lf 7315693645) (lf 124809066578008) (lf 12416393367)) (node (lf 11879686313) (lf 1121531563521802424) (lf 11879686313) (lf 11879686313)) (node (lf 121510062301325) (lf 139649520541822) (lf 121510062301325) (lf 121510062301325))) (node (node (lf 1237127) (lf 2089175) (lf 1144037462198173792) (lf 1237127)) (node (lf 1564833) (lf 15973613744) (lf 1044959921408114758) (lf 1564833)) (node (lf 1116994424628641944) (lf 1040481) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101206673) (lf 139654889250942) (lf 15101206673) (lf 15101206673))) (node (node (lf 1646761) (lf 1892579) (lf 9371954907919625748556) (lf 1646761)) (node (lf 6715398561535624495238) (lf 1859763) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1144019321196298414) (lf 3457383) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 12618104419557713788998) (lf 139649654702126) (lf 12618104419557713788998) (lf 12618104419557713788998))) (node (node (lf 14027202705) (lf 16712016073) (lf 124805308383252) (lf 14027202705)) (node (lf 12550758539) (lf 7986798647) (lf 12550758539) (lf 12550758539)) (node (lf 14027399367) (lf 1089620) (lf 14027399367) (lf 14027399367)) (node (lf 1117015867454455960) (lf 16913104972) (lf 1117015867454455960) (lf 1117015867454455960)))) (node (node (node (lf 1335431) (lf 1135030266232520908) (lf 139653010145376) (lf 1335431)) (node (lf 12416458905) (lf 8523735119) (lf 1022424878559035428) (lf 12416458905)) (node (lf 12550856883) (lf 1040507) (lf 12550856883) (lf 12550856883)) (node (lf 990904631520952460) (lf 16912957573) (lf 990904631520952460) (lf 990904631520952460))) (node (node (lf 1253511) (lf 6510321753) (lf 1008918479200059468) (lf 1253511)) (node (lf 1564823) (lf 2056437) (lf 1044959922884509788) (lf 1564823)) (node (lf 1126004372998078618) (lf 3195157) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6107603027) (lf 1409108) (lf 6107603027) (lf 6107603027))) (node (node (lf 13624254603) (lf 107598678076773038304280644) (lf 1035951066443415636) (lf 13624254603)) (node (lf 12416524455) (lf 8121131093) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 3449251) (lf 1613893) (lf 1613893)) (node (lf 53332287348821) (lf 1523796) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 10403094675) (lf 1007727) (lf 1022438071625023508) (lf 10403094675)) (node (lf 96768634470564) (lf 17114783975) (lf 96768634470564) (lf 96768634470564)) (node (lf 14564335817) (lf 14630838362) (lf 14564335817) (lf 14564335817)) (node (lf 104576584816600607743361050) (lf 14362001492) (lf 104576584816600607743361050) (lf 104576584816600607743361050)))) (node (node (node (lf 1597603) (lf 1843419) (lf 136354877866086) (lf 1597603)) (node (lf 1269787) (lf 1958095) (lf 124809335144540) (lf 1269787)) (node (lf 105015777091735) (lf 2056411) (lf 105015777091735) (lf 105015777091735)) (node (lf 13893198023) (lf 136348368306260) (lf 13893198023) (lf 13893198023))) (node (node (lf 1253509) (lf 15101304993) (lf 123157785378912) (lf 1253509)) (node (lf 15100813457) (lf 2056439) (lf 8117540278809540624454) (lf 15100813457)) (node (lf 105015911309487) (lf 3424599) (lf 105015911309487) (lf 105015911309487)) (node (lf 14698569923) (lf 112161863598126) (lf 14698569923) (lf 14698569923))) (node (node (lf 918813498284261508) (lf 108203214782563297027211302) (lf 1135030266030194778) (lf 918813498284261508)) (node (lf 12416589993) (lf 16980582645) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 3441023) (lf 56630687948871) (lf 56630687948871)) (node (lf 103972048137830297449857048) (lf 1523812) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 10182981044251920580612) (lf 1958091) (lf 124805711134758) (lf 10182981044251920580612)) (node (lf 96768634421388) (lf 8121032793) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107553867) (lf 15436144742) (lf 6107553867) (lf 6107553867)) (node (lf 9224362949183415074970) (lf 16643981396) (lf 9224362949183415074970) (lf 9224362949183415074970)))) (node (node (node (lf 1220741) (lf 2089185) (lf 139654620758136) (lf 1220741)) (node (lf 981886983751221386) (lf 16040714415) (lf 138003474743388) (lf 981886983751221386)) (node (lf 136901614297241) (lf 16980590812) (lf 136901614297241) (lf 136901614297241)) (node (lf 14027448465) (lf 138553498591328) (lf 14027448465) (lf 14027448465))) (node (node (lf 1384593) (lf 123709622460577) (lf 139654889685118) (lf 1384593)) (node (lf 774711505958748292) (lf 2056419) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200551866543) (lf 3473755) (lf 140200551866543) (lf 140200551866543)) (node (lf 102762974726248130400632900) (lf 11677761582) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 11879456909) (lf 66527500755045) (lf 1135043460572577888) (lf 11879456909)) (node (lf 12550774955) (lf 8523800679) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489772093574) (lf 1523847) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904298930329) (lf 13690896460) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 118209782145171) (lf 2056395) (lf 16845832352) (lf 118209782145171)) (node (lf 8781505959783715651750) (lf 136905641107641) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 2064519) (lf 44535388872717) (lf 44535388872717)) (node (lf 51133398294605) (lf 136353804124246) (lf 51133398294605) (lf 51133398294605))))) (node (node (node (node (lf 1335429) (lf 1135030266232520908) (lf 139652607492186) (lf 1335429)) (node (lf 10805780629) (lf 8523735143) (lf 124809335013468) (lf 10805780629)) (node (lf 11879686289) (lf 1121531562716496056) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989769924) (lf 138550143148078) (lf 990906280989769924) (lf 990906280989769924))) (node (node (lf 1368199) (lf 2089167) (lf 138553901547622) (lf 1368199)) (node (lf 1269903) (lf 15570960560) (lf 1022438075651555408) (lf 1269903)) (node (lf 136351858360472) (lf 991329) (lf 136351858360472) (lf 136351858360472)) (node (lf 8265082710607389065360) (lf 139654889267326) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 7379454317793767374980) (lf 1859779) (lf 1135030265224888398) (lf 7379454317793767374980)) (node (lf 8486285992611741450374) (lf 1728691) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 3482023) (lf 13356277955) (lf 13356277955)) (node (lf 14430134471) (lf 136351656640566) (lf 14430134471) (lf 14430134471))) (node (node (lf 1204243) (lf 16712016041) (lf 124806918995988) (lf 1204243)) (node (lf 6862972516324592599178) (lf 17114800375) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 1106004) (lf 14027399365) (lf 14027399365)) (node (lf 12765696388745191374922) (lf 139651667968076) (lf 12765696388745191374922) (lf 12765696388745191374922)))) (node (node (node (lf 1597575) (lf 138553297944780) (lf 16643981412) (lf 1597575)) (node (lf 14563942553) (lf 8523735087) (lf 1022438072698765348) (lf 14563942553)) (node (lf 12550824099) (lf 1007707) (lf 12550824099) (lf 12550824099)) (node (lf 990906280989720716) (lf 16912957575) (lf 990906280989720716) (lf 990906280989720716))) (node (node (lf 1384583) (lf 6510288977) (lf 138552291049550) (lf 1384583)) (node (lf 1564815) (lf 2007267) (lf 12349472928) (lf 1564815)) (node (lf 1126004372998013082) (lf 3473719) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6107619411) (lf 16644407416) (lf 6107619411) (lf 6107619411))) (node (node (lf 7453250302387237781643) (lf 107598678076771388835266596) (lf 138553498271828) (lf 7453250302387237781643)) (node (lf 15637749927) (lf 7852564565) (lf 15637749927) (lf 15637749927)) (node (lf 55531042086981) (lf 3219847) (lf 55531042086981) (lf 55531042086981)) (node (lf 66526426882133) (lf 14362820694) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 14161191059) (lf 909387) (lf 1044959918186889238) (lf 14161191059)) (node (lf 792728653582860428) (lf 17114783927) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15638077641) (lf 15033491552) (lf 15638077641) (lf 15638077641)) (node (lf 14832853203) (lf 15033172052) (lf 14832853203) (lf 14832853203)))) (node (node (node (lf 7158066364012550996100) (lf 17114603735) (lf 16913317990) (lf 7158066364012550996100)) (node (lf 12550627475) (lf 1958063) (lf 124807724597316) (lf 12550627475)) (node (lf 9076653869361651925142) (lf 2056379) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8781587041621250719886) (lf 1117012563281772634) (lf 8781587041621250719886) (lf 8781587041621250719886))) (node (node (lf 1384581) (lf 15101272273) (lf 138553499009120) (lf 1384581)) (node (lf 123156108083344) (lf 2023651) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819325111) (lf 3211609) (lf 12819325111) (lf 12819325111)) (node (lf 14698569875) (lf 11677630510) (lf 14698569875) (lf 14698569875))) (node (node (lf 13892968591) (lf 9076870068535266394310) (lf 9371954915616207143002) (lf 13892968591)) (node (lf 15637815465) (lf 2023543) (lf 15637815465) (lf 15637815465)) (node (lf 127008023044291) (lf 3473791) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904298930391) (lf 16644522104) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 83572884127876) (lf 1958059) (lf 15235154080) (lf 83572884127876)) (node (lf 105015240155303) (lf 136905775456473) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893214411) (lf 16644087928) (lf 13893214411) (lf 13893214411)) (node (lf 1810525) (lf 2064468) (lf 1810525) (lf 1810525)))) (node (node (node (lf 1351813) (lf 1794263) (lf 17047715966) (lf 1351813)) (node (lf 1319067) (lf 15638077617) (lf 127558584041576) (lf 1319067)) (node (lf 101717040758936) (lf 1720444884832141422) (lf 101717040758936) (lf 101717040758936)) (node (lf 14027432137) (lf 1144037459580928096) (lf 14027432137) (lf 14027432137))) (node (node (lf 1646737) (lf 1013430876934635680) (lf 138552155996236) (lf 1646737)) (node (lf 92370051022980) (lf 2056403) (lf 92370051022980) (lf 92370051022980)) (node (lf 17114325179) (lf 3490139) (lf 17114325179) (lf 17114325179)) (node (lf 102762974726248130400632852) (lf 126455514972206) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 14026940557) (lf 16712016103) (lf 1144052858850623584) (lf 14026940557)) (node (lf 11611234443) (lf 8523800663) (lf 11611234443) (lf 11611234443)) (node (lf 8486466157489704943750) (lf 13691297868) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117015867454570696) (lf 13691027532) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 14429905047) (lf 2056363) (lf 16845881504) (lf 14429905047)) (node (lf 8781442908838841073806) (lf 136904835801273) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 17046741118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 53332555767885) (lf 16913186902) (lf 53332555767885) (lf 53332555767885))))) (node (node (node (node (lf 1138823) (lf 123160135155916) (lf 136354475212896) (lf 1138823)) (node (lf 12416393365) (lf 7449927759) (lf 127558583844968) (lf 12416393365)) (node (lf 797232803100295312) (lf 1121530463204868280) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 936861435992506508) (lf 138550680018998) (lf 936861435992506508) (lf 936861435992506508))) (node (node (lf 1630343) (lf 1144037465285902542) (lf 1135030263614275638) (lf 1630343)) (node (lf 1564827) (lf 111830139851395718072385586) (lf 1022438076188426328) (lf 1564827)) (node (lf 105015911276699) (lf 3416479) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728595) (lf 1523884) (lf 1728595) (lf 1728595))) (node (node (lf 10403029131) (lf 1859747) (lf 138553095569492) (lf 10403029131)) (node (lf 8486322021408760414342) (lf 9224480056518695862450) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624729795) (lf 3424627) (lf 13624729795) (lf 13624729795)) (node (lf 9076770979996205891734) (lf 139650191573046) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1812111379) (lf 1117020816129196200) (lf 124807321649172) (lf 1812111379)) (node (lf 97318390292621) (lf 16712130791) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 14362386518) (lf 14564270277) (lf 14564270277)) (node (lf 12765696388745191374874) (lf 136353267253326) (lf 12765696388745191374874) (lf 12765696388745191374874)))) (node (node (node (lf 1204363) (lf 138553499295948) (lf 2064484) (lf 1204363)) (node (lf 14564139161) (lf 1958119) (lf 16845881520) (lf 14564139161)) (node (lf 303125) (lf 2072827) (lf 303125) (lf 303125)) (node (lf 14027448523) (lf 1117004866700378188) (lf 14027448523) (lf 14027448523))) (node (node (lf 1646727) (lf 15101305049) (lf 138552827920470) (lf 1646727)) (node (lf 855771900466610318) (lf 2007251) (lf 120958091526236) (lf 855771900466610318)) (node (lf 1126002723126591642) (lf 3457357) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14430134467) (lf 17047060606) (lf 14430134467) (lf 14430134467))) (node (node (lf 112711552868493) (lf 108203214782563847118798918) (lf 136347495727188) (lf 112711552868493)) (node (lf 11879653541) (lf 958565) (lf 11879653541) (lf 11879653541)) (node (lf 109964384813188) (lf 3416479) (lf 109964384813188) (lf 109964384813188)) (node (lf 66526963769431) (lf 14631256154) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 7748434236364146507923) (lf 1958115) (lf 124807321698330) (lf 7748434236364146507923)) (node (lf 96768634470540) (lf 16577650871) (lf 96768634470540) (lf 96768634470540)) (node (lf 15638143177) (lf 1089636) (lf 15638143177) (lf 15638143177)) (node (lf 14832853147) (lf 819284) (lf 14832853147) (lf 14832853147)))) (node (node (node (lf 565253) (lf 1843415) (lf 139653412798566) (lf 565253)) (node (lf 12550627467) (lf 17114718439) (lf 124809066774616) (lf 12550627467)) (node (lf 9076626847213796245654) (lf 139105000128732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1712209) (lf 1117015861816655968) (lf 1712209) (lf 1712209))) (node (node (lf 1646725) (lf 15101272225) (lf 1144037463137697888) (lf 1646725)) (node (lf 11208532131) (lf 2023635) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 3391835) (lf 140200551866551) (lf 140200551866551)) (node (lf 981902380672499858) (lf 119858445107246) (lf 981902380672499858) (lf 981902380672499858))) (node (node (lf 14026940559) (lf 9076870067985174806694) (lf 1144037459110953056) (lf 14026940559)) (node (lf 15637881001) (lf 8523817079) (lf 15637881001) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 3506559) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136903762043033) (lf 2064570) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 83572884127876) (lf 1859787) (lf 16845766816) (lf 83572884127876)) (node (lf 105015240155279) (lf 136905641238745) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980291) (lf 16644104312) (lf 13758980291) (lf 13758980291)) (node (lf 53332555817045) (lf 17046683732) (lf 53332555817045) (lf 53332555817045)))) (node (node (node (lf 1613957) (lf 2089179) (lf 16912957612) (lf 1613957)) (node (lf 1319063) (lf 15973810384) (lf 124809066823768) (lf 1319063)) (node (lf 136351858475176) (lf 1148555360443678910) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101206733) (lf 138553901244518) (lf 15101206733) (lf 15101206733))) (node (node (lf 1384601) (lf 827491) (lf 1135026966555738188) (lf 1384601)) (node (lf 56628540203047) (lf 2056371) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325175) (lf 3457381) (lf 17114325175) (lf 17114325175)) (node (lf 102762974726246480931749908) (lf 136351119769646) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 11879587985) (lf 15638257865) (lf 1144052860461236344) (lf 11879587985)) (node (lf 12550791339) (lf 8523800631) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 13691314252) (lf 5973286981) (lf 5973286981)) (node (lf 1117015867454570648) (lf 126457528238156) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 5972893717) (lf 1663147) (lf 124807724400708) (lf 5972893717)) (node (lf 8781505959233624260750) (lf 1121531563521933528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301387) (lf 17046757502) (lf 121510062301387) (lf 121510062301387)) (node (lf 123709890977997) (lf 139652339056726) (lf 123709890977997) (lf 123709890977997))))))
set_option maxRecDepth 524288 in
private def p10214 : Prog := (q (q (ReplayFast.packedGroup 6 0x5c40d5833f050605341254113819a0ecc1da8113029a0eea089c0cd0766044c14183ba822706bc10083b703ea0ed406683b302e206ac19f81e5060a0cec19481c9016e0d5c14282d505ca0b9c1e1811307790a1619f82ff050a0eea125c24b03c90d1605b833a86870c941df433f85a20ed219ec26506f2011219bc273030d06060c08280866b022c05a433184e60622196c04700a50cae16182b5022d0c9e06780bc81d303a405d431f81b60c7c0db4121862a042c090412d81b604b218fc2b1025d09060848240863b0a2c16e8252857304ec06f8353057204c218cc283063105260a48128826f0bb409b8256858f042c163430b83920c2a18dc10901f50c4e18981b681df03640774319829a0932088c32d0221090612082e301f50c5e021803f03c50c4e15482b104ae09d4094431180920142125c33b016e092a185c25905fd0b2616481ad039a0c22066c203035d030e06680c281ff037c07f4309829a0c120e1c1c306660ce2183c0df025109f6141827c860b07ec0dd81a8857f0d4419b81a8857b05c40f242b385a60c02155c1ab054f05cc0f241bb83760a2613d8338850b0964125427d829a092a0d4c1710351063e18a8326828b009c0a2417f82fe063a0abc31102ad020e012808282a30c2c0a841a9861a06a2125c23f049509ee1a5833084e30d24153425386160c720f4c30d03d1079618681e483d70c340f5424d847e09320cac3110329031e18880c680270c3c009406b861e094a00dc01b00d5030e01280c2818b0094062425786220c7a098c315026107ce18981f280a7006402942558486095a03bc01b00ed094612182548177007405d40bd803a02f20a7c01f029d04a618a8128825b0c54096412f862a04ba127c30f063506de1878318835f0c3c18b41a5862612f20bcc025067900e6163806f0071052613c80e301c20b1c03fc1af0362005201cc2790291005e03f80170071052613b804d0681003e0a48179001e06da0c7c18f04620692113c2ad056a0bfa0fcc10b026a12da076c24704f202f407641e7860a0aa418341d780e608f2046c08d016901ce0ec80728347068c1f141d38046009408c41a387ea07ec201419985260664151419b84820a2417180bf04a1065617280c6814b12d4052415f8032007c0cf818c82b3097414782a082af04dc0634151835a079a01cc1b90071029605280fe82270c2c142831c81fb006400e810101b203b207bc27f01e103d60188035020d031e148831e8027004c18a838a816f0d1419f408381ea031202bc3a300ae0c0a039c1db0089015e045839a807300e40398335069a0caa01cc15f03a5004e1cc825d04ca096421c84c906260c4418482bf056609f413882ab00720a8c009830300ae020c063804503ae130405b40c7834202de1898205093602b605680b7088207ec22640b783ee07e421e40ad88a610fc0fe84468107076c0d1804480af08fc0118021004a0e941cf80fd022e0a1416d8385070e02fc127825080270e6401c82650992004c0ac808b08ed004e13880390546066c02b81a3005202b41cc82fd04ba099412c8439047e1324189831106120af41598315091e004c0898425044e054421d4013891e09f4138808301fa031c009815706260c4415e82b3015602da056c39905fa09c401c82a304ba0994264827d015a056402e80f701d9056618a838c81f70d2c1a382a681ef0c4c18882bd056602f4009800b008a068c0cd848f02ae056405bc1c7044d02b613e802b0236020c05680c7016e03aa056c27d04e203f405680fa81070c4418a8143091d00e61cc825d04ca096421c84c906220acc18a82ab053a11ec18184c7083e00e40458083023603dc080814308f903de083842508fa03dc11f8309057a0acc13d8271062a05440ca834306a9054616d828502a2071a127c1910639065616d8285032a05460a8831d0322093a1aac315085d0d0e16d8285063a0d541a28343097610b220fc265062a107c1c6c38d0089107e18a8105083d131e1888315087511ee1cc82fd04ca132423d8315071911ee23d83a3811a0e6e02f80448733132418882b304e20aac150829f05fe0c0426380d300c60e6402283a5046a0c8c1cd439985560acc17f831107460c8c11a839889930acc13882ab04c60a7c0b582fe898f0acc15582ff011e0c0221cc3150871131604780448987085c10444c18332089a1a9c31105320d4a25fc31105d60a5c18f433386960cca196c32d068a0d0a25cc3150971058e1208162897b09dc16081f28977054c12744b982520ac418c415d862a09fc07080e302b9064e085819283bf037c1404161862a042c0b0412b862a042c09a812a83bb077402081de896f0bbc03e811886a704ec18f433d8486091c062432986520cf21a7c315027204c219bc34f066d06ce0d98336832306441a94341848a091c00a432f868a0cba129c203063506a60d581fb03c9064e177807d022906461a5834082c7054c1294161826a04a20adc1a903850566089811c828f017c05a4079803601e20a2c14702c2056c0ac8191028a06120b0c16102c606120a3c193028d01d618a80db050101ae035807480a3006402844b5804a031c0028044864f036c07880eb025e011c02d8052836b05b402241b3864e0d42090c2ef058d047e090803f023d05760f981b3036a00520a3c14702b9) (q (ReplayFast.packedGroup 6 0x71e16983d507960f4c1008203079e0a941e441c5855a06bc13b82c107360e92034c02300d10706225825b0891066e25481c10945064e01580b482170c841bb406d821601b20bec26f022a0a8a08ec233016901b6036817d046e11fa036c06d02fa08e423f406d832601b411e817c80db064c13b81850942047423482ad00da06bc0d1419382fa08cc23f4183856a0b040118027038d05f608e846908fe02140a3849082f3060c107416d82d60d4a034c069068105a6121834c82cb0214183411d82ca1252069c0d302390596068810f091505861c2841c82930d0c23140ad815a121a08ec08b023904ce02f8334826305bc08a412b864a106a08dc26f05420a8c23c80d700f9045606a8266821709bc0b2824502d20a7a071c26f053d02ee12380ba81c3016c06040db81fa0e0a065c11b05d903260b78266818b03240bc403b807a00ec13340c184de0a8a041c2b50586090c123811501060caa056c34b08e1025e246824909410256190840680fb05b41334015826a03840fc81930196049400a80ac80df08fc191825908bd005606d82ef021604d40e9819303f201f4047806f012e025400a406f826a064c043808f01b607e406582ef0216074c03e8131018a01bc071801480ff01ec203401585de030400a807e821b0b6c05c40e181b60bbc085813503a6064c03e812b02c2052407082af05f6071a062c19b021a0312070c095012e036c0fc81350326032c07080150159036e09980da824301ec1c840db826a064c0fc80cb01b600cc09240db826a036c0be81c505a604820e2c21d098504861778135000a07e40c980cb018a05e4090417d826a064c00281f9019603140bc821d05de09440be82d30243048412e828f038905f60d1817d02c1094609a819300620a5c1a784ae838b07141284297842e0cd2143c26304ca011213fc29705d609520bec27f02f9058e170816284cf090c133410d821a03840984163850e058a153c28d04a5030e14780c283a3074403d42a5835203a419d82f3016e081a0a8c3b702a109c60b68386847f096422d41eb85a606ba0e6c41d039a0a9408482d903d6080412741eb880a0b2c1ec8411047e06ac1868271065207ac049831f075d0a96192807b00d60f92144c1ad054d0a0e02080b484fb0c942054259864a0aaa0efc31503bd09361668318841309e419e4207859a09f2102c21b00f507c60cf8189031a0cc40bb839903e107960cf82a2839b0c9403d41b3857e094a05cc1b3017106f60cf82a4831f073425840af801200ac03b402180460084057417d803e00640c541458552031a03fc07f038d03ee07d833903c9049e0de828903c902e61458252815b04cc16a80c480f701ec05c80ad024e0c7c0f7824e815b02b41894127815a0aaa05cc0ad0642108a056c21f00f70c8403d814502fa02b41ce8455055607ec211831f0612024c09384570172063a056c145015a055e103824e815b05f403d814505960bc4056820508a6055c18681ab023e109c24c831b067206a205cc0b9050609320bec145088601ec104844080f70c8421b8145085610c403d82cb086605c6141814d02e20a440d4833b016e0cbc13e825902f90516190814508150c4e1908436836706cc15341df852a077a155c32108b9051610f814507a2082609e8312828b0bc42298209073e10d4111813d03ba114425f81cd044a11640a2844502a612ca0d8c1f7055503a60d580e880f701ec0fe81fb086101ee21581f7085101be03d81b100dd0cf615a810b026a0cf404b81d3012a0d0212ac025004e0952023c047013507ae0fd81ea86370b6418d434f81a6041a126c2cd029a09340f5c1ab02e207aa029c04900a509361a2824c83e709cc0c2416781a6048a0aac167029d04ce09981f2802b009c0aa8014867b042c09a81308337037c1a74197818e0aa40db4111817e044412d819a81b7036c0cb430981b612e2176c2630679052618a814881d30b3418440cf819e03a2041c0c90105055e17681568497092c1d840ef820203ba12bc29105da04fc12b43b78366094a1dac0d3098902ee06780ba8087010c01e8295020d0c1e03080b4847708ec18343b3801a053a1d2c39f08050c1e030808c836b03540da41418532050412b40cd85a603320f9c10b060d01b60428077003601b40f9439f881207dc1fa40dd81ba01321cdc09d03e500fe01f803b01690e660b4814e871b023c17e816f03c10e2e02c8050870f035c022400380060024022404b8002001c02240498092012c14041b580c606d21c2c2ad036d07060e0846c86ab12240878464864f091c19343538112078a1a8c08501690d361ef825b07b9019e033801680f3021403c416582ca0912068c24701a10d2e124847e86930fc412d83ee868f12741798496868711fc0dc8482848b09140a7422d890208b424140d181a202f219fc2ad035d07a60b981e8860b016c02842d5821a038409440c384aa030c12842c7814e04ba142c28f04ba0a7a125c24b0786086c09e83b9032a0d0a125c24b02260f02125c323077107c60cf829e83db0b4c0db415d858a07b40f8815d026107261748315058d044e08982d3077e086c1254197821604a2089c1c904b206bc0898285077d05f60be8197053d0a161188285053d072606683b3035e08041db83b503ea07241dd42858522092e19083c28393) (ReplayFast.packedGroup 6 0x3fc00b826f048e0a8406782f3012e113a018c06d029600040888035002e00c201cc03b00720004253806d08d606e4255801700bd00ee0008019006a006c01d835108d500ee000803b08c201b401e817b094a0a74249403d8002129c03681b907b500ee00b82bb006a09bc01e403980f200d6036803b0002052c01c811102d600d400b81e3011e11e201cc0350072018c00b8243009a01040fe805d008d018e01d8035002e0c5c2438017019101761218348808f005c1f9404182d2005c1f0403b800200d419f8047081100e60008484806b000419f8035046a00d4071801704de04c41514035800208f4109819f03461212000c001005600bc00b803503c600040c180170302009c011824306d20ddc1b8837304b6066a001c1ef000500d600b8001005e08c40ad4031807e01f200dc0170075000600d8327003200e4000813302ca0d52000c2ad036e006c01c8017008200640b68031006a017405d801702da017412380cf002e090c1a3841301de000406283bf010611cc05f83c4806b01040438019006a006a020c01b00820c9c1aa4041803600e401880170082121c241808100bf0bcc1f9404180c6010202ec01700da052c1a380ad081901060b580f4807300c40714035855a06dc00b816704ae01ba018c01b002e0454020829d026200640a3822d00fd006e00d8031003209bc042401b803209bc151807b0062027400d4031802e046a00cc385002e086c0b083210831005e00c801700da052c01882330472044405340318032062400b4019802e00c411d801880370ad415d801a8063038c00c801704de00d41514019844e005c00c82b5055a00c4181401b8142027c01c4019856a0ab418180170182017c15a82ad011603f200bc0170056002403b8067064e00641aa401780ce0ad415680190602005c0b7832706aa022400e801a8033019c00b82b5055a023c0db805d06f60062053c0a700d9019e13782a102b2005a02ec01705fa038a023c4830456121200bc017056a0ab417f829d08e9005e11680f7056a0ab4181801700da052c1188067056a09dc15682ff00ba07ac14e80d7031603b402340a786e20d940a6835e80cf005c0cf823103d602a200bc2b5055a0c0c00b823c8037039c13c82c3003604bc1d3401783da005c036814b04ee061c032c2130419005e00b808701c207b415a82ad05fe02bc176404780da0eac207814d07c5005e00b80d103da039c0654017844e08f4033822900da07bc17880dd008e029c0328467002e127a06ec2c304f204a2065c0810841019e16180c100b609e409781ed074e040410d822900ce0d6c06540678286019a054c485034a068a040c06d02960522033c2f100da127c233806708dd01ee1c2817880bb0ad413782ad05fe08f414e81e500b90136203807b038100060408001004601b40a5827704f2054406e818701f602a402640dd833a02a407d80dc830300bc0168266828b05140d74129858e04a2029c05b0302014a01ec03f007a01641338052807b00f4141418180b6074c0c0408582ca02140a382a2825b0274051812c831300a40c940df85c2037a025c28f009505fe0ec80f482bf0ca41ab82a68233067c0c440f7881207b403f40f3826a03dc0af811901e505f607b815e82ef0a5408082a282a709cc14f406182a6018208bc2e906060ac408b417183960fea0b1c3f3039e0faa02ec05d065905060a0841882bf0b4c0e440fd81fa0bfa09bc263026d05761f981f708010506190841c809f013c0d0814082b709bc0be829e82b30bf423c41278356049a0a8c103020a01120a0c337054504e60d581bb036104de1d980fc803305ac00c412582160dfa090c18d031205dc0a74039855a0b0c1608038803b016c00e411184ee061207fc277031503ee0f7820a81cf09e407840b181ce0a02030c1ad03860a22025c2e7016100c604580610061000e0258003013503a6136826901f502ce16e82db002a0fe2019c033061603a2058c2d304ba0564142825505660bfc0b5808f003101a605880b300890006000806881fb000414340f78002082207ac001076903ce000815c81db00040764039800200e2072c00103ad01ce000807280af000402b40d580020e8a022c001008901d61468074814b02fc0b18191063901d616e815080ab0c8413e403785c6044201ac00102de03541d1403383520d141034031800209c200fc055053604e407f401d800201141da80d5060100660008063036a0ed41804005851e067412f829e80030de4019801f014a006400e800101ea07b4148838501ee01d409b80fc8003006400e80f300660c3c05280310002001401a803703da0a44151815b032e093c03e817f050204f407240fd82420e5a06dc13d032900ce07e837c803f07b41b780fd003e0e84108839501b60e3c1c982cd0281007e06d835d006a00cc09280fd003e00dc1be8363042a05340f0818f06cd056e14882a0828307ec0b840fd86f207b4190837481b7080c0af40a586f207b407e8321014a036c1728140814b036c052815b04360e44192839282b704dc0ad821b080d056e1028137864a0e2207ec0fd0701037e0a9815a814b0df415c837d026e04ec06f8299006600c401a8037097e029209bc299026d04660128023058a0adc08c407f80fe0fb20e9c0e70621071e1eb824f05a60f540e3832507a1))) (q (ReplayFast.packedGroup 5 0x26c10f8124802f000c00e83770436005a001c015005600a4016802f00060474010401d83d60dea00ac37b005600a4003802f002a02d411c8233025a084c10b805106d60da41b8812103d60d7c1b282c906ed0056010809301320dac00e81f500460ddc00a819506fd005600f8361051607a4194835704a60b7c16e8359002a0da2011c023002d007e012801f0442092c03a8368804709fc10d8223044a0dcc1b6836906c20b840e78060803b0dec0f58377028a005e190837e802707440b8401186460252006c1f503d6068c10b821b002e0044006826304ca067c14280cd002600cc0ed82f505ee0bf4011803100d200742564033833e008c0188069006500c6003802906b20dcc1b0837f06d2014405281770495008e0ba8293033200f40208304802f005c0f840118022067c0668031004600ca018c23300220034131819f0241008e11781f08023008c00680cd033e004413280310066075402d838d095900ce01d823c8063033401d80e480230034131826500d208cc006802b0022079402c819f026e07ca008c2e9001a098c132801100ae008e066837a80230034131826505ee0be40348023004a045a006c19f02a6005c0c28031037a067c0a980170232016c00682e9006a0ac414f82750252071a006c00d037a067c0a980170232016c0c2829f00660044081807301a6079a008c043029e00441c5403585fe05fc1804033833e054c00b8185006300bc1d9400d833e054c00b8185047a00c40068154806306f40cf8017047a076c0ec815102a604640c2814f00220c1200bc19f019a00ea007c21b001e011c100840503da0132007c21b008e080c0078217002e07b402483c9079a0f5416483d2802f0f941fb80170836085c1ff82c90821005e1698032801f011c101820103ea005c09a83090062003c19083ac801f04d41848015009605f405981a70432003c01f81130752057c15e4031826a0c241d74017808e080c01881ed0072011c0fa81ed009200d400b83210789005e16881090356005c0d9403183da106c01883f6809b0c84200404986420fca019c04b082e0b440d5830d03520ce412083c705d200cc2084047846200ea000c00100a5010600080b0807f00040ef403d8002012201dc06503fe100c10d814107ea06ac20e81f5050a086420a810d07d100e619083e0806b0b5c16f83c4806307341e3401b83ee04e200cc105009d005e13580e88003000400c81890069000600080170032071401a40178036005c00c803504de0a7c150816b007e035200dc019002e00d400d808c802f000400c803500da052c01c81110062059400084a700da11ac0dc84ab0296) (q (ReplayFast.packedGroup 4 0x52000c00f00220002007c0f7064a003a000c00102810056000839e801f000420c400b8002100a004c00107f9001e00083d6800b00041f44003883a000600480f70002065c0f6800e8003005c00083af027a0e9c000c1ed000600240ab80150006100400e83e702e6005c20d800b07f6002407b83f302ba001c0ee82d10362006c0938339029601c419980df08260bac0638019000a04fc05180ab0002047c048401d802e089420d400b8446005c001800a802f00240094003802e0c8c0014017801203da001c21f07b2087c00b83c701e6000a00bc21f07ee07b40e6841a8007005420d4001851e000c1308000802b002419280f6802308a4008400d84260032000c0010541004e19180f68023086c07b400f802204aa005c411080a10740f6841b001601ac02a400b87ee0f940fd814d03560b3c005833b067202dc13d824d021e06fa005c1a907c90026007824e800f03dc0098162800300040a84003808a000600180a300060dec1878027001600b40038359001206dc0f680bd049e0dc4154837700020424125803701860dca000c0d901d603c407c8000801300241bf837b03da042a004c02d000e00ac0048123000600a4256810702760d6a003c007001307b41bd40078006042c09f837e8007005400480070006007400b81890042) (ReplayFast.packedGroup 1 0x1c000821f0006004c10980018002001406d8002800b001410c8012800b002c00680050026085c00482dd035a02e2006c001001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10214 : (runProg 5 (evenMask 217) (s10214,get4 s10214 0) p10214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  intro h26 h30 h32 h64 h78 h79 h90 h96 h106 h111 h114 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u26 Z1501 26) 30) 32)
  have u22 := (R u32 (R u30 (R u26 Z1511 26) 30) 32)
  have u14 := (R u32 (R u30 (R u26 Z1512 26) 30) 32)
  have u62 := (R u32 (R u30 (R u26 Z1513 26) 30) 32)
  have u31 := (R u64 (R u32 (R u30 Z1610 30) 32) 64)
  have u28 := (R u64 (R u32 (R u30 Z1619 30) 32) 64)
  have u24 := (R u64 (R u32 (R u30 Z1621 30) 32) 64)
  have u16 := (R u64 (R u32 (R u30 Z1622 30) 32) 64)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s10214 := ⟨⟨⟨⟨⟨(R u65 Z20 65),Z2377,(R (R Z4880 u14 14) u78 78),(R u65 Z20 65)⟩,⟨(R u68 Z574 68),(R (R u117 Z2752 117) u118 118),(R Z6326 u16 16),(R u68 Z574 68)⟩,⟨(R u120 Z1212 120),(R Z3100 u128 128),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1959,(R Z4178 u22 22),Z1959,Z1959⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u111 (R u79 Z2445 79) 111),(R (R (R Z5155 u22 22) u62 62) u106 106),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u111 (R u79 Z740 79) 111),(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6614,(R u111 (R u79 Z740 79) 111)⟩,⟨(R (R Z1443 u90 90) u96 96),(R u64 (R u32 Z3271 32) 64),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u120 Z2072 120),Z4726,(R u120 Z2072 120),(R u120 Z2072 120)⟩⟩,⟨⟨(R u68 Z172 68),(R u57 (R u53 Z2518 53) 57),(R Z5691 u62 62),(R u68 Z172 68)⟩,⟨Z958,(R u121 Z2942 121),Z958,Z958⟩,⟨(R u79 Z1599 79),Z3787,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2198,(R (R (R Z4782 u14 14) u62 62) u78 78),Z2198,Z2198⟩⟩,⟨⟨(R u68 Z378 68),(R u120 Z2699 120),Z6014,(R u68 Z378 68)⟩,⟨(R u117 Z1067 117),(R u57 Z3013 57),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),(R (R Z4008 u14 14) u78 78),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2292 u106 106),(R (R Z4846 u14 14) u78 78),(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2397 u78 78) u106 106),(R (R (R Z4887 u14 14) u62 62) u78 78),(R u65 Z25 65)⟩,⟨(R u68 Z587 68),(R u53 Z2819 53),(R Z6358 u28 28),(R u68 Z587 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3105,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z1974 u118 118),(R Z4410 u29 29),(R Z1974 u118 118),(R Z1974 u118 118)⟩⟩,⟨⟨(R u68 Z160 68),Z2454,(R Z5524 u29 29),(R u68 Z160 68)⟩,⟨(R u111 (R u79 Z749 79) 111),(R u121 Z2930 121),Z6682,(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1495 u94 94),Z3337,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2086 57),(R (R (R Z4756 u14 14) u22 22) u78 78),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u65 Z207 65),Z2576,(R (R Z5768 u106 106) u114 114),(R u65 Z207 65)⟩,⟨(R u68 Z1002 68),(R u57 Z2948 57),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1703 65),Z3840,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2242,(R (R (R Z4814 u14 14) u29 29) u78 78),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z415 65),(R u53 Z2726 53),Z6138,(R u65 Z415 65)⟩,⟨Z1114,(R u121 Z3029 121),Z1114,Z1114⟩,⟨(R u68 Z1860 68),(R (R Z4016 u14 14) u78 78),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2319 u47 47),(R (R (R Z4857 u14 14) u62 62) u78 78),(R Z2319 u47 47),(R Z2319 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u111 Z2430 111),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u65 Z30 65)⟩,⟨Z595,(R u120 (R u117 Z2834 117) 120),(R Z6462 u24 24),Z595⟩,⟨(R (R Z1363 u28 28) u31 31),(R u121 (R u117 Z3142 117) 121),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u111 Z2008 111),(R Z4562 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩⟩,⟨⟨(R u68 Z164 68),(R u111 Z2482 111),(R Z5559 u29 29),(R u68 Z164 68)⟩,⟨(R u79 Z791 79),(R u121 Z2934 121),(R Z7707 u28 28),(R u79 Z791 79)⟩,⟨Z1499,Z3710,Z1499,Z1499⟩,⟨(R u121 Z2125 121),(R (R (R Z4770 u14 14) u29 29) u78 78),(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨(R Z275 u78 78),Z2635,(R Z5800 u62 62),(R Z275 u78 78)⟩,⟨(R u68 Z1010 68),(R u57 (R u26 Z2956 26) 57),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,Z3882,Z1765,Z1765⟩,⟨Z2254,(R (R (R Z4819 u14 14) u29 29) u78 78),Z2254,Z2254⟩⟩,⟨⟨Z440,(R u117 Z2743 117),(R Z6294 u16 16),Z440⟩,⟨(R (R Z1127 u94 94) u118 118),Z3052,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u53 Z1879 53),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u111 Z2334 111),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u111 (R u79 Z2436 79) 111),(R (R (R Z4901 u14 14) u62 62) u78 78),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u79 Z641 79),(R u117 Z2847 117),(R Z6517 u28 28),(R u79 Z641 79)⟩,⟨Z1393,(R (R (R Z3206 u94 94) u118 118) u128 128),Z1393,Z1393⟩,⟨(R u120 Z2059 120),(R Z4666 u62 62),(R u120 Z2059 120),(R u120 Z2059 120)⟩⟩,⟨⟨(R u68 Z168 68),(R u111 Z2489 111),(R (R (R Z5575 u29 29) u62 62) u114 114),(R u68 Z168 68)⟩,⟨Z864,(R u121 Z2938 121),Z864,Z864⟩,⟨(R u79 Z1593 79),Z3737,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2151,(R (R Z4777 u14 14) u78 78),Z2151,Z2151⟩⟩,⟨⟨(R u68 Z371 68),Z2666,(R Z5845 u62 62),(R u68 Z371 68)⟩,⟨(R u117 Z1053 117),(R u57 Z3003 57),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,(R (R Z3992 u14 14) u78 78),Z1815,Z1815⟩,⟨Z2285,(R (R (R Z4825 u14 14) u29 29) u78 78),Z2285,Z2285⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R u117 Z2748 117),(R (R Z6306 u16 16) u28 28),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1164,Z3093,Z1164,Z1164⟩,⟨Z1919,(R (R (R Z4042 u14 14) u62 62) u78 78),Z1919,Z1919⟩,⟨Z2350,(R (R Z4871 u14 14) u78 78),Z2350,Z2350⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2388,(R (R (R Z4881 u14 14) u62 62) u78 78),(R u65 Z21 65)⟩,⟨(R u68 Z580 68),(R u53 Z2759 53),(R Z6330 u16 16),(R u68 Z580 68)⟩,⟨(R u120 Z1221 120),(R Z3101 u128 128),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1965,(R Z4186 u22 22),Z1965,Z1965⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u111 (R u79 Z2446 79) 111),(R Z5177 u22 22),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u111 (R u79 Z741 79) 111),(R (R u120 (R Z2909 u118 118) 120) u128 128),Z6646,(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1445 u96 96),(R u64 (R u32 Z3274 32) 64),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u120 Z2076 120),(R Z4730 u62 62),(R u120 Z2076 120),(R u120 Z2076 120)⟩⟩,⟨⟨(R u68 Z173 68),(R u121 (R u117 Z2544 117) 121),Z5692,(R u68 Z173 68)⟩,⟨Z964,(R u121 Z2943 121),Z964,Z964⟩,⟨(R Z1601 u96 96),Z3789,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2210 u47 47),(R (R Z4783 u14 14) u78 78),(R Z2210 u47 47),(R Z2210 u47 47)⟩⟩,⟨⟨(R u68 Z379 68),(R u120 Z2709 120),(R Z6110 u16 16),(R u68 Z379 68)⟩,⟨(R u117 Z1069 117),(R u57 Z3014 57),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1851 68),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2294 u106 106),(R (R (R Z4847 u14 14) u62 62) u78 78),(R Z2294 u106 106),(R Z2294 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2398 u78 78),(R (R Z4888 u14 14) u78 78),(R u65 Z26 65)⟩,⟨(R u68 Z589 68),(R u53 Z2820 53),Z6370,(R u68 Z589 68)⟩,⟨(R u121 Z1274 121),(R u57 (R u53 Z3116 53) 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1975 u118 118),(R (R Z4414 u29 29) u62 62),(R Z1975 u118 118),(R Z1975 u118 118)⟩⟩,⟨⟨(R u68 Z161 68),(R u64 Z2466 64),(R Z5525 u29 29),(R u68 Z161 68)⟩,⟨(R u111 (R u79 Z750 79) 111),(R u121 Z2931 121),Z6694,(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1496 u94 94),Z3413,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2089 57),(R (R (R (R Z4758 u14 14) u22 22) u78 78) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u65 Z208 65),Z2581,(R Z5769 u106 106),(R u65 Z208 65)⟩,⟨(R u68 Z1004 68),(R u57 Z2949 57),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1712,Z3861,Z1712,Z1712⟩,⟨Z2243,(R (R (R (R Z4816 u14 14) u29 29) u78 78) u106 106),Z2243,Z2243⟩⟩,⟨⟨(R u65 Z418 65),(R u53 Z2727 53),Z6154,(R u65 Z418 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u121 Z3036 121),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u68 Z1862 68),(R (R Z4020 u14 14) u78 78),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2320,(R (R (R Z4859 u14 14) u78 78) u106 106),Z2320,Z2320⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u111 (R u79 Z2431 79) 111),(R (R Z4895 u14 14) u78 78),(R u65 Z33 65)⟩,⟨Z599,(R u120 (R u117 Z2835 117) 120),(R Z6478 u24 24),Z599⟩,⟨Z1373,(R u121 (R u117 Z3148 117) 121),Z1373,Z1373⟩,⟨(R u111 Z2014 111),(R Z4578 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩⟩,⟨⟨(R u68 Z165 68),(R u111 Z2484 111),(R (R Z5566 u29 29) u114 114),(R u68 Z165 68)⟩,⟨(R u79 Z793 79),(R u121 Z2935 121),Z7823,(R u79 Z793 79)⟩,⟨Z1590,Z3719,Z1590,Z1590⟩,⟨(R u121 Z2126 121),(R (R Z4772 u14 14) u78 78),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R Z276 u78 78),Z2639,(R Z5821 u62 62),(R Z276 u78 78)⟩,⟨(R u68 Z1013 68),(R u121 Z2973 121),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,Z3883,Z1782,Z1782⟩,⟨Z2268,(R (R (R (R Z4820 u14 14) u29 29) u78 78) u114 114),Z2268,Z2268⟩⟩,⟨⟨(R Z462 u14 14),(R u117 Z2744 117),(R Z6298 u16 16),(R Z462 u14 14)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u64 Z3069 64),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u53 Z1885 53),(R (R Z4032 u14 14) u78 78),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2346,(R (R (R Z4865 u14 14) u78 78) u106 106),Z2346,Z2346⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u111 (R u79 Z2437 79) 111),(R (R Z4902 u14 14) u78 78),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z650 u78 78),(R u117 Z2848 117),(R Z6520 u28 28),(R Z650 u78 78)⟩,⟨Z1430,(R (R (R Z3208 u94 94) u118 118) u128 128),Z1430,Z1430⟩,⟨(R u120 Z2066 120),(R Z4668 u62 62),(R u120 Z2066 120),(R u120 Z2066 120)⟩⟩,⟨⟨(R u68 Z169 68),Z2498,(R (R Z5586 u29 29) u62 62),(R u68 Z169 68)⟩,⟨(R Z911 u90 90),(R u121 Z2939 121),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1594,Z3738,Z1594,Z1594⟩,⟨Z2157,(R (R (R Z4778 u14 14) u78 78) u114 114),Z2157,Z2157⟩⟩,⟨⟨(R u68 Z372 68),Z2668,(R Z5850 u62 62),(R u68 Z372 68)⟩,⟨(R u117 Z1058 117),(R u57 Z3010 57),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1816,(R (R (R Z3996 u14 14) u29 29) u78 78),Z1816,Z1816⟩,⟨Z2287,(R (R (R Z4839 u14 14) u78 78) u106 106),Z2287,Z2287⟩⟩,⟨⟨Z535,(R u117 Z2749 117),(R (R Z6308 u16 16) u28 28),Z535⟩,⟨Z1177,Z3094,Z1177,Z1177⟩,⟨Z1937,(R (R (R Z4044 u14 14) u62 62) u78 78),Z1937,Z1937⟩,⟨Z2353,(R (R Z4873 u14 14) u78 78),Z2353,Z2353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2395 u106 106),(R (R Z4882 u14 14) u78 78),(R u65 Z22 65)⟩,⟨(R u68 Z583 68),(R u53 Z2817 53),(R Z6334 u16 16),(R u68 Z583 68)⟩,⟨(R u120 Z1224 120),(R Z3103 u128 128),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z1971 u118 118),(R Z4248 u62 62),(R Z1971 u118 118),(R Z1971 u118 118)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u111 (R u79 Z2447 79) 111),(R (R Z5185 u22 22) u62 62),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u111 (R u79 Z746 79) 111),(R (R u120 (R Z2911 u118 118) 120) u128 128),Z6658,(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R Z1446 u90 90) u96 96),(R u64 (R u32 Z3283 32) 64),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2078,(R Z4732 u62 62),Z2078,Z2078⟩⟩,⟨⟨(R u68 Z174 68),(R u121 (R u117 Z2550 117) 121),(R Z5736 u62 62),(R u68 Z174 68)⟩,⟨Z966,(R u121 Z2944 121),Z966,Z966⟩,⟨(R u65 Z1689 65),Z3830,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2226 111),(R (R Z4810 u14 14) u78 78),(R u111 Z2226 111),(R u111 Z2226 111)⟩⟩,⟨⟨Z387,(R u120 Z2710 120),(R Z6126 u28 28),Z387⟩,⟨Z1070,(R u121 Z3026 121),Z1070,Z1070⟩,⟨(R u68 Z1857 68),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2316 u47 47),(R (R Z4848 u14 14) u78 78),(R Z2316 u47 47),(R Z2316 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z2399 u78 78) u106 106),(R (R (R Z4891 u14 14) u78 78) u114 114),(R u65 Z27 65)⟩,⟨(R u68 Z590 68),(R u53 Z2821 53),Z6386,(R u68 Z590 68)⟩,⟨(R u121 Z1279 121),(R u57 (R u53 Z3122 53) 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1976 u118 118),(R (R Z4416 u29 29) u62 62),(R Z1976 u118 118),(R Z1976 u118 118)⟩⟩,⟨⟨(R u68 Z162 68),(R u64 Z2471 64),(R (R Z5540 u29 29) u62 62),(R u68 Z162 68)⟩,⟨(R u111 (R u79 Z751 79) 111),(R u121 Z2932 121),(R (R (R Z7423 u16 16) u24 24) u28 28),(R u111 (R u79 Z751 79) 111)⟩,⟨(R Z1497 u94 94),Z3577,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2095 57),(R (R (R Z4765 u14 14) u22 22) u78 78),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨Z225,Z2585,(R (R Z5772 u62 62) u106 106),Z225⟩,⟨(R u68 Z1006 68),(R u57 Z2954 57),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1729,Z3868,Z1729,Z1729⟩,⟨Z2245,(R (R (R Z4817 u14 14) u29 29) u78 78),Z2245,Z2245⟩⟩,⟨⟨(R u65 Z422 65),(R u53 Z2728 53),Z6226,(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),(R u121 Z3038 121),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u68 Z1863 68),(R (R Z4024 u14 14) u78 78),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u111 Z2322 111),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u111 Z2322 111),(R u111 Z2322 111)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u111 Z2433 111),(R (R (R Z4896 u14 14) u62 62) u78 78),(R u65 Z34 65)⟩,⟨(R u79 Z637 79),(R u120 (R u117 Z2836 117) 120),(R Z6502 u28 28),(R u79 Z637 79)⟩,⟨Z1390,(R u121 (R u117 Z3149 117) 121),Z1390,Z1390⟩,⟨Z2026,Z4638,Z2026,Z2026⟩⟩,⟨⟨(R u68 Z166 68),(R u111 Z2485 111),(R (R Z5570 u29 29) u62 62),(R u68 Z166 68)⟩,⟨(R (R Z810 u78 78) u96 96),(R u121 Z2936 121),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u79 Z1591 79),Z3726,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 Z2128 121),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u79 Z327 79),Z2660,Z5822,(R u79 Z327 79)⟩,⟨(R u68 Z1015 68),Z2999,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1805,Z3884,Z1805,Z1805⟩,⟨Z2274,(R (R (R Z4823 u14 14) u29 29) u78 78),Z2274,Z2274⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R u117 Z2745 117),(R (R Z6302 u16 16) u24 24),(R (R Z487 u78 78) u90 90)⟩,⟨Z1160,Z3086,Z1160,Z1160⟩,⟨(R u117 Z1900 117),(R (R Z4038 u14 14) u78 78),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2348,(R (R (R (R Z4866 u14 14) u62 62) u78 78) u106 106),Z2348,Z2348⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u111 (R u79 Z2440 79) 111),(R (R (R Z4903 u14 14) u62 62) u78 78),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u111 (R u79 Z735 79) 111),(R u120 Z2904 120),(R Z6526 u28 28),(R u111 (R u79 Z735 79) 111)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z3237 u31 31) u47 47),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u120 Z2068 120),Z4670,(R u120 Z2068 120),(R u120 Z2068 120)⟩⟩,⟨⟨(R u68 Z170 68),(R Z2506 u128 128),(R (R Z5670 u62 62) u106 106),(R u68 Z170 68)⟩,⟨(R (R Z914 u90 90) u114 114),(R u121 Z2940 121),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u79 Z1595 79),Z3739,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2159,(R (R Z4779 u14 14) u78 78),Z2159,Z2159⟩⟩,⟨⟨(R u68 Z373 68),(R u120 Z2697 120),(R Z5852 u62 62),(R u68 Z373 68)⟩,⟨(R u117 Z1059 117),(R u57 Z3011 57),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1817,(R (R Z4002 u14 14) u78 78),Z1817,Z1817⟩,⟨(R Z2289 u106 106),(R (R (R Z4843 u14 14) u78 78) u114 114),(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨(R u79 Z538 79),(R u117 Z2750 117),(R (R Z6316 u16 16) u31 31),(R u79 Z538 79)⟩,⟨Z1178,Z3098,Z1178,Z1178⟩,⟨Z1945,(R (R Z4046 u14 14) u78 78),Z1945,Z1945⟩,⟨Z2359,(R (R (R Z4874 u14 14) u62 62) u78 78),Z2359,Z2359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2396 u78 78) u106 106),(R (R Z4886 u14 14) u78 78),(R u65 Z24 65)⟩,⟨(R u68 Z586 68),(R u53 Z2818 53),(R Z6342 u16 16),(R u68 Z586 68)⟩,⟨(R Z1229 u96 96),(R Z3104 u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z1973 u118 118),(R Z4364 u62 62),(R Z1973 u118 118),(R Z1973 u118 118)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u111 Z2448 111),(R Z5492 u62 62),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u111 (R u79 Z747 79) 111),(R u57 Z2929 57),Z6674,(R u111 (R u79 Z747 79) 111)⟩,⟨Z1485,Z3331,Z1485,Z1485⟩,⟨Z2083,(R (R (R (R Z4754 u14 14) u22 22) u29 29) u78 78),Z2083,Z2083⟩⟩,⟨⟨(R u65 Z206 65),(R u121 (R u117 Z2551 117) 121),(R (R Z5766 u62 62) u106 106),(R u65 Z206 65)⟩,⟨Z967,(R u121 Z2945 121),Z967,Z967⟩,⟨(R u65 Z1698 65),Z3837,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2239,(R (R Z4812 u14 14) u78 78),Z2239,Z2239⟩⟩,⟨⟨(R u1 Z392 1),(R Z2716 u114 114),(R Z6134 u31 31),(R u1 Z392 1)⟩,⟨Z1105,(R u121 Z3027 121),Z1105,Z1105⟩,⟨(R u68 Z1859 68),(R (R Z4014 u14 14) u78 78),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2318 u47 47),(R (R Z4856 u14 14) u78 78),(R Z2318 u47 47),(R Z2318 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2400 u78 78) u106 106),(R (R (R (R Z4892 u14 14) u62 62) u78 78) u114 114),(R u65 Z28 65)⟩,⟨(R u68 Z592 68),(R u120 (R u117 Z2833 117) 120),(R (R Z6460 u24 24) u31 31),(R u68 Z592 68)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R u121 (R u117 Z3136 117) 121),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u111 Z2005 111),Z4502,(R u111 Z2005 111),(R u111 Z2005 111)⟩⟩,⟨⟨(R u68 Z163 68),(R u111 Z2481 111),(R (R Z5557 u29 29) u62 62),(R u68 Z163 68)⟩,⟨(R u79 Z752 79),(R u121 Z2933 121),(R (R Z7430 u16 16) u24 24),(R u79 Z752 79)⟩,⟨(R Z1498 u94 94),Z3675,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2123 121),(R (R (R Z4767 u14 14) u22 22) u78 78),(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨Z270,Z2634,(R (R Z5776 u106 106) u114 114),Z270⟩,⟨(R u68 Z1008 68),(R u57 (R u26 Z2955 26) 57),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z3875,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2248,(R (R (R Z4818 u14 14) u29 29) u78 78),Z2248,Z2248⟩⟩,⟨⟨Z436,(R u117 Z2742 117),(R Z6258 u31 31),Z436⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z3041 121),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u68 Z1864 68),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u111 Z2325 111),(R (R (R (R Z4862 u14 14) u78 78) u106 106) u114 114),(R u111 Z2325 111),(R u111 Z2325 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u111 (R u79 Z2434 79) 111),(R (R Z4897 u14 14) u78 78),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u79 Z639 79),(R u117 Z2843 117),(R Z6514 u28 28),(R u79 Z639 79)⟩,⟨Z1391,(R (R Z3205 u118 118) u128 128),Z1391,Z1391⟩,⟨Z2030,Z4662,Z2030,Z2030⟩⟩,⟨⟨(R u68 Z167 68),(R u111 Z2487 111),(R Z5571 u29 29),(R u68 Z167 68)⟩,⟨(R u65 Z840 65),(R u121 Z2937 121),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,Z3735,Z1592,Z1592⟩,⟨(R Z2131 u106 106),(R (R Z4776 u14 14) u78 78),(R Z2131 u106 106),(R Z2131 u106 106)⟩⟩,⟨⟨(R u68 Z367 68),Z2665,(R Z5842 u114 114),(R u68 Z367 68)⟩,⟨(R u68 Z1016 68),(R u57 Z3000 57),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1814,Z3885,Z1814,Z1814⟩,⟨Z2278,(R (R (R (R Z4824 u14 14) u29 29) u62 62) u78 78),Z2278,Z2278⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R u117 Z2747 117),(R (R Z6304 u16 16) u24 24),(R (R Z490 u90 90) u106 106)⟩,⟨Z1163,Z3092,Z1163,Z1163⟩,⟨(R u117 Z1903 117),(R (R Z4040 u14 14) u78 78),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2349,(R (R (R Z4867 u14 14) u78 78) u106 106),Z2349,Z2349⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u111 (R u79 Z2443 79) 111),(R (R (R Z5113 u22 22) u29 29) u62 62),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u111 (R u79 Z738 79) 111),(R (R u120 (R Z2906 u118 118) 120) u128 128),(R Z6582 u31 31),(R u111 (R u79 Z738 79) 111)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z3259 u128 128),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u120 Z2070 120),(R Z4704 u62 62),(R u120 Z2070 120),(R u120 Z2070 120)⟩⟩,⟨⟨(R u68 Z171 68),(R u57 (R u53 Z2512 53) 57),(R Z5685 u62 62),(R u68 Z171 68)⟩,⟨Z935,(R u121 Z2941 121),Z935,Z935⟩,⟨(R u79 Z1598 79),Z3780,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2161,(R (R Z4781 u14 14) u78 78),Z2161,Z2161⟩⟩,⟨⟨(R u68 Z377 68),(R u120 Z2698 120),(R Z5872 u62 62),(R u68 Z377 68)⟩,⟨(R u117 Z1064 117),(R u57 Z3012 57),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),(R (R Z4004 u14 14) u78 78),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2291 u106 106),(R (R Z4844 u14 14) u78 78),(R Z2291 u106 106),(R Z2291 u106 106)⟩⟩,⟨⟨(R u4 Z561 4),(R u117 Z2751 117),(R Z6318 u16 16),(R u4 Z561 4)⟩,⟨Z1181,(R Z3099 u128 128),Z1181,Z1181⟩,⟨Z1952,(R (R Z4048 u14 14) u78 78),Z1952,Z1952⟩,⟨Z2376,(R (R Z4875 u14 14) u78 78),Z2376,Z2376⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10214 ok10214)
