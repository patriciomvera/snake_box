import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s18903 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 837756396002197534) (lf 286739) (lf 286739)) (node (lf 31339638579221) (lf 9371981940512506298464) (lf 31339638579221) (lf 31339638579221)) (node (lf 107598678076773038304280644) (lf 82469278171158) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408231)) (node (node (lf 43433863553039) (lf 1144026463994478636) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638576148511) (lf 1022408385615937568) (lf 34638576148511) (lf 34638576148511)) (node (lf 8523735087) (lf 846777890921480248) (lf 8523735087) (lf 8523735087)) (lf 102263641554988)) (node (node (lf 12416458905) (lf 8486340042399976734772) (lf 12416458905) (lf 12416458905)) (node (lf 44535388872717) (lf 127558583386200) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 1144016568860000314)) (node (node (lf 15100813471) (lf 9150548933142830039098) (lf 15100813471) (lf 15100813471)) (node (lf 47834326425623) (lf 6789077440436839301140) (lf 47834326425623) (lf 47834326425623)) (lf 3293463) (lf 98959536537628))) (node (node (node (lf 172037) (lf 7527109338470707314718) (lf 172037) (lf 172037)) (node (lf 9002857885867424645268) (lf 1022420478901846028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66527500755045) (lf 846761396502233114) (lf 66527500755045) (lf 66527500755045)) (lf 3219847)) (node (node (lf 1204243) (lf 1135043453861691436) (lf 1204243) (lf 1204243)) (node (lf 8338874188302428700867) (lf 1022425978070679588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974947) (lf 120958896242748) (lf 974947) (lf 974947)) (lf 8925921326)) (node (node (lf 33537319477275) (lf 9371909858729212428340) (lf 33537319477275) (lf 33537319477275)) (node (lf 5436465167) (lf 693631312589963276) (lf 5436465167) (lf 5436465167)) (lf 136905708437688) (lf 1026938371845161046)) (node (node (lf 1026919682161262724) (lf 9298086866831360507980) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680011) (lf 720657310145576980) (lf 680011) (lf 680011)) (lf 3522861) (lf 102258474139676))) (node (node (node (lf 204817) (lf 9371909846634584522782) (lf 204817) (lf 204817)) (node (lf 1531963) (lf 1022431474152505358) (lf 1531963) (lf 1531963)) (node (lf 614443) (lf 846764696781946912) (lf 614443) (lf 614443)) (lf 98965106622492)) (node (node (lf 10268876947) (lf 139646432886830) (lf 10268876947) (lf 10268876947)) (node (lf 127008023060679) (lf 1022420481854636088) (lf 127008023060679) (lf 127008023060679)) (lf 2056371) (lf 98965106638900)) (node (node (lf 34636831121431) (lf 1144016568389681206) (lf 34636831121431) (lf 34636831121431)) (node (lf 123709085573321) (lf 6936804511016068513804) (lf 123709085573321) (lf 123709085573321)) (lf 140204511772910) (lf 1035953267681312868)) (node (node (lf 7046766629) (lf 9372081008709192351820) (lf 7046766629) (lf 7046766629)) (node (lf 1040463) (lf 990895282047123476) (lf 1040463) (lf 1040463)) (lf 3506491) (lf 963883575726948380))) (node (node (node (lf 9597722763) (lf 963869282075574316) (lf 9597722763) (lf 9597722763)) (node (lf 33539064504365) (lf 1022431474689376278) (lf 33539064504365) (lf 33539064504365)) (node (lf 1941613) (lf 6936804525309719674918) (lf 1941613) (lf 1941613)) (lf 86870344450078)) (node (node (lf 1253401) (lf 1135030259721961518) (lf 1253401) (lf 1253401)) (node (lf 14027399367) (lf 124807186939964) (lf 14027399367) (lf 14027399367)) (lf 16980549861) (lf 117656804573238)) (node (node (lf 88521357615247) (lf 1117019159478976566) (lf 88521357615247) (lf 88521357615247)) (node (lf 14430134419) (lf 675618015336906766) (lf 14430134419) (lf 14430134419)) (lf 3227913) (lf 86864505847836)) (node (node (lf 34637770711055) (lf 9150593984532266614870) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510288929) (lf 6125057705276382412822) (lf 6510288929) (lf 6510288929)) (lf 3227993) (lf 1035953265466703900)))) (node (node (node (node (lf 1335429) (lf 810734797969588254) (lf 1335429) (lf 1335429)) (node (lf 33538661720085) (lf 9150621013826612281444) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003074085041039229124) (lf 6789122479731647971354) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359083)) (node (node (lf 81605370723245044522893318) (lf 1144027563506122796) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 69823216705567) (lf 137999447212064) (lf 69823216705567) (lf 69823216705567)) (node (lf 1958095) (lf 101160975843384) (lf 1958095) (lf 1958095)) (lf 123154228576300)) (node (node (lf 2080612379) (lf 7896125296833490157620) (lf 2080612379) (lf 2080612379)) (node (lf 121510062301387) (lf 6124985642184786214924) (lf 121510062301387) (lf 121510062301387)) (lf 17114783975) (lf 1035940073407561804)) (node (node (lf 11208532131) (lf 9150593969139103825978) (lf 11208532131) (lf 11208532131)) (node (lf 135254360342726) (lf 675621313871790100) (lf 135254360342726) (lf 135254360342726)) (lf 3178785) (lf 123151745138716))) (node (node (node (lf 1220741) (lf 9297996769550045495326) (lf 1220741) (lf 1220741)) (node (lf 30239992635415) (lf 1022431474018287628) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904835916005) (lf 936833390257618970) (lf 136904835916005) (lf 136904835916005)) (lf 3441021)) (node (node (lf 10134659219) (lf 837768490630152238) (lf 10134659219) (lf 10134659219)) (node (lf 13758931139) (lf 1044959919126413348) (lf 13758931139) (lf 13758931139)) (node (lf 13651122103079349665842) (lf 14764671038) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 112159112134702)) (node (node (lf 18143888187405) (lf 9298167918430513791028) (lf 18143888187405) (lf 18143888187405)) (node (lf 1071971074416656582) (lf 6789122472035066576908) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2072827) (lf 1135024762768031830)) (node (node (lf 56628540153895) (lf 9371909871923351961676) (lf 56628540153895) (lf 56628540153895)) (node (lf 139103322218701) (lf 6789149498030877360148) (lf 139103322218701) (lf 139103322218701)) (lf 3473717) (lf 136347495350300))) (node (node (node (lf 79791760605869320014184452) (lf 9298167906335885885470) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11584834534455803985946) (lf 1022405086275698708) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 2056429) (lf 120957016981536) (lf 2056429) (lf 2056429)) (lf 113258757996572)) (node (node (lf 1237015) (lf 1116994970222805038) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 1022424879901212728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9224480056518695862450) (lf 963869285229969460)) (node (node (lf 4228128799) (lf 1144026463994478646) (lf 4228128799) (lf 4228128799)) (node (lf 14027432137) (lf 846753701665669132) (lf 14027432137) (lf 14027432137)) (lf 140204511772910) (lf 1144039658604183652)) (node (node (lf 3959791659) (lf 9150548944137946316878) (lf 3959791659) (lf 3959791659)) (node (lf 5839118367) (lf 8560172037099036901396) (lf 5839118367) (lf 5839118367)) (lf 3342661) (lf 1135020364117164060))) (node (node (node (lf 10403045515) (lf 1144013269854748716) (lf 10403045515) (lf 10403045515)) (node (lf 68723570860077) (lf 1022405086678351898) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389501005) (lf 990893084231794726) (lf 8389501005) (lf 8389501005)) (lf 963857190736281630)) (node (node (lf 5972893719) (lf 1144040757645852718) (lf 5972893719) (lf 5972893719)) (node (lf 15638077641) (lf 124808529051710) (lf 15638077641) (lf 15638077641)) (lf 16443547829) (lf 138547391594550)) (node (node (lf 87971601793174) (lf 1144050653250650166) (lf 87971601793174) (lf 87971601793174)) (node (lf 120960373522580) (lf 990876589946519566) (lf 120960373522580) (lf 120960373522580)) (lf 3195149) (lf 1008893184392282140)) (node (node (lf 91277957943849737030778894) (lf 9371972927815693402198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101296800) (lf 747680005676646422) (lf 15101296800) (lf 15101296800)) (lf 3359067) (lf 1135043453861691420)))) (node (node (node (node (lf 1204363) (lf 9297969747952281223198) (lf 1204363) (lf 1204363)) (node (lf 101716973740181) (lf 1022395190134030348) (lf 101716973740181) (lf 101716973740181)) (node (lf 108203214782563847118798918) (lf 720660608680460314) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3285391)) (node (node (lf 113259295359110) (lf 1026943867054456876) (lf 113259295359110) (lf 113259295359110)) (node (lf 69823216607263) (lf 124805307891744) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958121) (lf 882808885621538876) (lf 1958121) (lf 1958121)) (lf 126452897726508)) (node (node (lf 102815008776331) (lf 9371864822732938641460) (lf 102815008776331) (lf 102815008776331)) (node (lf 121509793800333) (lf 666609716570521612) (lf 121509793800333) (lf 121509793800333)) (lf 8121032793) (lf 1144026464464650316)) (node (node (lf 12013887651) (lf 9371972912422530613306) (lf 12013887651) (lf 12013887651)) (node (lf 135254360244374) (lf 6936669407425293664276) (lf 135254360244374) (lf 135254360244374)) (lf 3260709) (lf 139646432821276))) (node (node (node (lf 188423) (lf 9298077834343338311710) (lf 188423) (lf 188423)) (node (lf 93696104730988573316399126) (lf 1044959917515800588) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15638241481) (lf 6125057710773940551712) (lf 15638241481) (lf 15638241481)) (lf 3383707)) (node (node (lf 10403111059) (lf 102258474139694) (lf 10403111059) (lf 10403111059)) (node (lf 8412634141899923931268) (lf 124805710331942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007251) (lf 127558113624152) (lf 2007251) (lf 2007251)) (lf 125353251864622)) (node (node (lf 10478020867438799962124) (lf 9372062981116543303732) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1071971074416623758) (lf 720652912099065868) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1711436585663037500) (lf 1035951068523839584)) (node (node (lf 11208507526) (lf 9298167931624653324364) (lf 11208507526) (lf 11208507526)) (node (lf 794703) (lf 6936804515414115024916) (lf 794703) (lf 794703)) (lf 3473719) (lf 963872580610506780))) (node (node (node (lf 1253509) (lf 9372062969021915398174) (lf 1253509) (lf 1253509)) (node (lf 103916399583387) (lf 1022431474555158548) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056431) (lf 120957017194528) (lf 2056431) (lf 2056431)) (lf 125353386082332)) (node (node (lf 87421443301523) (lf 1144026463994478638) (lf 87421443301523) (lf 87421443301523)) (node (lf 7047028807) (lf 1044959920468590648) (lf 7047028807) (lf 7047028807)) (lf 8121131061) (lf 1035926879402246196)) (node (node (lf 34636696870927) (lf 1117010363385823286) (lf 34636696870927) (lf 34636696870927)) (node (lf 1728595) (lf 936825694213242892) (lf 1728595) (lf 1728595)) (lf 8389599329) (lf 1144040758115811430)) (node (node (lf 12550758539) (lf 9150593980134220103758) (lf 12550758539) (lf 12550758539)) (node (lf 6510288977) (lf 6936669408524805292054) (lf 6510288977) (lf 6510288977)) (lf 3375437) (lf 1117010363385823260))) (node (node (node (lf 13624369291) (lf 139646432886828) (lf 13624369291) (lf 13624369291)) (node (lf 68723570810909) (lf 1022420479841370138) (lf 68723570810909) (lf 68723570810909)) (node (lf 2072813) (lf 8560136018197622521894) (lf 2072813) (lf 2072813)) (lf 1144001175831429150)) (node (node (lf 3825475609) (lf 837768490630168628) (lf 3825475609) (lf 3825475609)) (node (lf 13893214411) (lf 124807858028614) (lf 13893214411) (lf 13893214411)) (lf 8121147495) (lf 963872583899070522)) (node (node (lf 1318945) (lf 9298077849736501100602) (lf 1318945) (lf 1318945)) (node (lf 134155184144532) (lf 6936723447322287325198) (lf 134155184144532) (lf 134155184144532)) (lf 3326223) (lf 98959536521244)) (node (node (lf 3959873587) (lf 9298276023513268551766) (lf 3959873587) (lf 3959873587)) (node (lf 827491) (lf 6936804516513626652694) (lf 827491) (lf 827491)) (lf 3539291) (lf 837756396002181150)))) (node (node (node (node (lf 1597587) (lf 1008893184392478750) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759972) (lf 1022405085738827788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076870068535266394278) (lf 6936804518712649908250) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424627)) (node (node (lf 5435957263) (lf 1144039658134208556) (lf 5435957263) (lf 5435957263)) (node (lf 1515681) (lf 1022418281489170468) (lf 1515681) (lf 1515681)) (node (lf 1908945) (lf 120958896029756) (lf 1908945) (lf 1908945)) (lf 138547525812268)) (node (node (lf 102265185853578) (lf 9371873829932193398836) (lf 102265185853578) (lf 102265185853578)) (node (lf 8707854109071898083468) (lf 5903651734897633214476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905775456441) (lf 1135020364855738446)) (node (node (lf 88253503491431971867082756) (lf 9298276008120105762874) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12691900407449987498008) (lf 6125039689778361270292) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3375405) (lf 1026919677798285340))) (node (node (node (lf 1237127) (lf 9298086841542593069086) (lf 1237127) (lf 1237127)) (node (lf 12416622745) (lf 1022408384407977998) (lf 12416622745) (lf 12416622745)) (node (lf 892971) (lf 7674674284960909033504) (lf 892971) (lf 892971)) (lf 8925839388)) (node (node (lf 1220629) (lf 125351036895278) (lf 1220629) (lf 1220629)) (node (lf 98531217785703672605851654) (lf 1022431475763118118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023635) (lf 138547525812270)) (node (node (lf 18144022454287) (lf 1008908577555300406) (lf 18144022454287) (lf 18144022454287)) (node (lf 12396644407632502259728) (lf 6936714439023520940044) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1139548160517701820) (lf 1135030260460388448)) (node (node (lf 2751782949) (lf 9150621000632472748108) (lf 2751782949) (lf 2751782949)) (node (lf 8523620383) (lf 990893083023835156) (lf 8523620383) (lf 8523620383)) (lf 3359035) (lf 1144016568389681180))) (node (node (node (lf 1138699) (lf 102258474074156) (lf 1138699) (lf 1138699)) (node (lf 1126003273486385306) (lf 1022408384944848918) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1859755) (lf 747687702258040868) (lf 1859755) (lf 1859755)) (lf 138547391594524)) (node (node (lf 711652314142883974) (lf 1008923970718318638) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 5973352521) (lf 1022425979681292348) (lf 5973352521) (lf 5973352521)) (lf 16980582645) (lf 102263507337270)) (node (node (lf 2080563215) (lf 1135030259721961526) (lf 2080563215) (lf 2080563215)) (node (lf 1761491) (lf 5682272792713718054926) (lf 1761491) (lf 1761491)) (lf 3416479) (lf 1144050653720461432)) (node (node (lf 11068532865973856059428) (lf 9372062995410194464846) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510223393) (lf 6789122477532624715798) (lf 6510223393) (lf 6510223393)) (lf 3244369) (lf 1035951066443415580))) (node (node (node (lf 9463480452) (lf 1135009369000722476) (lf 9463480452) (lf 9463480452)) (node (lf 139100906021045) (lf 124804905238554) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980484301) (lf 120957419634726) (lf 16980484301) (lf 16980484301)) (lf 98965106622508)) (node (node (lf 10805780631) (lf 1144013269854765108) (lf 10805780631) (lf 10805780631)) (node (lf 13893197963) (lf 138002668650576) (lf 13893197963) (lf 13893197963)) (lf 8523800663) (lf 1035930177937129530)) (node (node (lf 87046200935750735069642768) (lf 9150512904345811009594) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7986683991) (lf 990895281644470286) (lf 7986683991) (lf 7986683991)) (lf 3293461) (lf 126450682658844)) (node (node (lf 12550824099) (lf 9150612004428334268512) (lf 12550824099) (lf 12550824099)) (node (lf 1859779) (lf 846759197478977558) (lf 1859779) (lf 1859779)) (lf 3424613) (lf 1134993975837818910))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008893184392413214) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286629) (lf 9298276029010826690656) (lf 33538930286629) (lf 33538930286629)) (node (lf 107598678076773038304280612) (lf 120956345892886) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424615)) (node (node (lf 43433863667727) (lf 963883575726948396) (lf 43433863667727) (lf 43433863667727)) (node (lf 69823216705591) (lf 1022418281220735008) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449731119) (lf 990895284463042616) (lf 7449731119) (lf 7449731119)) (lf 112159112134700)) (node (node (lf 828750302635278484) (lf 9150422829054728552500) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12249124497688531386436) (lf 127558584336488) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17114800375) (lf 1144016568994218042)) (node (node (lf 15100813465) (lf 9371909862027747311674) (lf 15100813465) (lf 15100813465)) (node (lf 5839052823) (lf 6936651393026784149524) (lf 5839052823) (lf 5839052823)) (lf 3326231) (lf 3624255516))) (node (node (node (lf 303109) (lf 8264979101420431556638) (lf 303109) (lf 303109)) (node (lf 34638441930791) (lf 76972458229772) (lf 34638441930791) (lf 34638441930791)) (node (lf 57731273498665) (lf 846761398247063578) (lf 57731273498665) (lf 57731273498665)) (lf 3375485)) (node (node (lf 1543675923) (lf 1144050653250650156) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 1022431475628900388) (lf 1613893) (lf 1613893)) (node (lf 811091) (lf 1044938474623008828) (lf 811091) (lf 811091)) (lf 9060139054)) (node (node (lf 15944730714125) (lf 8412724202890844700724) (lf 15944730714125) (lf 15944730714125)) (node (lf 5302181903) (lf 693631314334793740) (lf 5302181903) (lf 5302181903)) (lf 1121531563521933496) (lf 1035945571099918422)) (node (node (lf 1026919682161262724) (lf 9371873843126332932172) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 190221015138330) (lf 990879888884105236) (lf 190221015138330) (lf 190221015138330)) (lf 3440943) (lf 113254932594716))) (node (node (node (lf 335889) (lf 8412724190796216795166) (lf 335889) (lf 335889)) (node (lf 34638710399003) (lf 124804099932174) (lf 34638710399003) (lf 34638710399003)) (node (lf 13355938164704931299370) (lf 990895282852429856) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 9060139036)) (node (node (lf 12147925139) (lf 963872580610506798) (lf 12147925139) (lf 12147925139)) (node (lf 118211393151171) (lf 1130506872911527992) (lf 118211393151171) (lf 118211393151171)) (lf 1859795) (lf 837768495663366196)) (node (node (lf 2214846487) (lf 1008918473160097846) (lf 2214846487) (lf 2214846487)) (node (lf 14027448521) (lf 828739301411323916) (lf 14027448521) (lf 14027448521)) (lf 140204511772910) (lf 1117018060839911524)) (node (node (lf 7046897705) (lf 8265105228598277226574) (lf 7046897705) (lf 7046897705)) (node (lf 647199) (lf 81369766543380) (lf 647199) (lf 647199)) (lf 3522875) (lf 1008919572671741980))) (node (node (node (lf 10403029131) (lf 1008905279020367916) (lf 10403029131) (lf 10403029131)) (node (lf 33539064504349) (lf 124804636803094) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389501029) (lf 828753595062485030) (lf 8389501029) (lf 8389501029)) (lf 86870478733342)) (node (node (lf 1677910037) (lf 1144037459110920238) (lf 1677910037) (lf 1677910037)) (node (lf 15638012103) (lf 138001326473276) (lf 15638012103) (lf 15638012103)) (lf 2072821) (lf 123154362794038)) (node (node (lf 88521357582479) (lf 1135033558256894006) (lf 88521357582479) (lf 88521357582479)) (node (lf 14832672917) (lf 990874390923231246) (lf 14832672917) (lf 14832672917)) (lf 3260681) (lf 86865042718748)) (node (node (lf 11142328850567594852390) (lf 9298167937122211463254) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223393) (lf 6936714444521079078934) (lf 6510223393) (lf 6510223393)) (lf 3277145) (lf 1135032458745249820)))) (node (node (node (node (lf 1138823) (lf 6862999530218191224862) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337380) (lf 9298276032309361573990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003074085041039229092) (lf 6936696432321592819738) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391851)) (node (node (lf 113810124955787) (lf 1008923970718318636) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307647519) (lf 1022424878290599968) (lf 34638307647519) (lf 34638307647519)) (node (lf 17114718439) (lf 120958627594296) (lf 17114718439) (lf 17114718439)) (lf 123151745122311)) (node (node (lf 3959660571) (lf 8265060178308352278580) (lf 3959660571) (lf 3959660571)) (node (lf 121510062301381) (lf 6789068428839538032652) (lf 121510062301381) (lf 121510062301381)) (lf 17114783959) (lf 1117004866700378188)) (node (node (lf 11476967587) (lf 9298167921729048674362) (lf 11476967587) (lf 11476967587)) (node (lf 118211594469526) (lf 5903651739295679725588) (lf 118211594469526) (lf 118211594469526)) (lf 3244321) (lf 125351036829724))) (node (node (node (lf 1351813) (lf 9371783745845017919518) (lf 1351813) (lf 1351813)) (node (lf 34638307581975) (lf 124803965714444) (lf 34638307581975) (lf 34638307581975)) (node (lf 16712016103) (lf 84668301426714) (lf 16712016103) (lf 16712016103)) (lf 3473789)) (node (node (lf 10403094675) (lf 1008905279020367918) (lf 10403094675) (lf 10403094675)) (node (lf 13758963909) (lf 1022418281623388198) (lf 13758963909) (lf 13758963909)) (node (lf 2023669) (lf 127550328864830) (lf 2023669) (lf 2023669)) (lf 117656670355502)) (node (node (lf 33537319477269) (lf 9371954894725486215220) (lf 33537319477269) (lf 33537319477269)) (node (lf 936862535504150670) (lf 6936696424625011425292) (lf 936862535504150670) (lf 936862535504150670)) (lf 2089211) (lf 1135024762902249558)) (node (node (lf 56628540203047) (lf 8412724216084984234060) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980353229) (lf 6936723450620822208532) (lf 16980353229) (lf 16980353229)) (lf 3522869) (lf 138546787041308))) (node (node (node (lf 1106053) (lf 9371954882630858309662) (lf 1106053) (lf 1106053)) (node (lf 11584825526706189451290) (lf 1022408384810631188) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1941707) (lf 990899680899006496) (lf 1941707) (lf 1941707)) (lf 117656804573212)) (node (node (lf 47832447049751) (lf 1135009369000722478) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 1022431476971077688) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 1026919680013271092)) (node (node (lf 17044242358287) (lf 1008919572671742006) (lf 17044242358287) (lf 17044242358287)) (node (lf 15101206733) (lf 990895281510252556) (lf 15101206733) (lf 15101206733)) (lf 8523849849) (lf 1144039658738401380)) (node (node (lf 3959808043) (lf 9298122896727891165262) (lf 3959808043) (lf 3959808043)) (node (lf 8523538463) (lf 1044916484390453268) (lf 8523538463) (lf 8523538463)) (lf 3260743) (lf 1144027563506122780))) (node (node (node (lf 11476787339) (lf 102258474139692) (lf 11476787339) (lf 11476787339)) (node (lf 68723570860061) (lf 1130491477735243802) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389500973) (lf 8560118003799113007142) (lf 8389500973) (lf 8389500973)) (lf 1116979578067157022)) (node (node (lf 2214797333) (lf 1135043453861691438) (lf 2214797333) (lf 2214797333)) (node (lf 5302231115) (lf 15234433086) (lf 5302231115) (lf 5302231115)) (lf 2007221) (lf 138547525812278)) (node (node (lf 87971601793166) (lf 1144052852273938486) (lf 87971601793166) (lf 87971601793166)) (node (lf 134155184259220) (lf 6789122473134578204686) (lf 134155184259220) (lf 134155184259220)) (lf 3162383) (lf 1116979577059786780)) (node (node (lf 1466419) (lf 9150621006130030886998) (lf 1466419) (lf 1466419)) (node (lf 123709823778976) (lf 7674593214670058078230) (lf 123709823778976) (lf 123709823778976)) (lf 3440987) (lf 1144050653250650140)))) (node (node (node (node (lf 1335435) (lf 9371756724247253647390) (lf 1335435) (lf 1335435)) (node (lf 103916265447573) (lf 1022398488668962828) (lf 103916265447573) (lf 103916265447573)) (node (lf 108203214782563847118798886) (lf 990879889286758426) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 113260302033030) (lf 1117015860944044076) (lf 113260302033030) (lf 113260302033030)) (node (lf 1548473) (lf 124809335013408) (lf 1548473) (lf 1548473)) (node (lf 1958097) (lf 891816085010497596) (lf 1958097) (lf 1958097)) (lf 136348368306220)) (node (node (lf 837756402512576650) (lf 7896134304032744914996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8707854109071898132676) (lf 990873291277369356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121032761) (lf 963883579015348302)) (node (node (lf 8338730055520019054755) (lf 9150620990736868098106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1108003719927611542) (lf 693635710636474388) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309861) (lf 837768490630152220))) (node (node (node (lf 319495) (lf 9371864810638310735902) (lf 319495) (lf 319495)) (node (lf 1515577) (lf 1022399588314824718) (lf 1515577) (lf 1515577)) (node (lf 16712016073) (lf 738678303980027936) (lf 16712016073) (lf 16712016073)) (lf 3244417)) (node (node (lf 12013723795) (lf 112155286749230) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 137999849865254) (lf 1630279) (lf 1630279)) (lf 2007219) (lf 125353386082350)) (node (node (lf 10478020867438799912972) (lf 9372080995515052818484) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1071970524325265550) (lf 990879888347234316) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1139548161054703836) (lf 1117015861816655968)) (node (node (lf 126455045701766) (lf 9371954907919625748556) (lf 126455045701766) (lf 126455045701766)) (node (lf 1040481) (lf 828743699457835028) (lf 1040481) (lf 1040481)) (lf 3211577) (lf 1008908577555300380))) (node (node (node (lf 1646725) (lf 9372080983420424912926) (lf 1646725) (lf 1646725)) (node (lf 102816351084699) (lf 124804502585364) (lf 102816351084699) (lf 102816351084699)) (node (lf 1958091) (lf 1044956070567280672) (lf 1958091) (lf 1958091)) (lf 126452763508764)) (node (node (lf 118207768879251) (lf 963883575726948398) (lf 118207768879251) (lf 118207768879251)) (node (lf 5436416069) (lf 124807186726972) (lf 5436416069) (lf 5436416069)) (lf 8389566565) (lf 1116991672560844852)) (node (node (lf 2080595983) (lf 1144031961552699446) (lf 2080595983) (lf 2080595983)) (node (lf 712787) (lf 120955675017228) (lf 712787) (lf 712787)) (lf 1729451534465302624) (lf 1144040758250029158)) (node (node (lf 102266058326154) (lf 9298167932724164952142) (lf 102266058326154) (lf 102266058326154)) (node (lf 794713) (lf 693636810148102166) (lf 794713) (lf 794713)) (lf 3457357) (lf 1135024762163740700))) (node (node (node (lf 7453250302387237781643) (lf 1008908577555300396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570745373) (lf 137999044558874) (lf 68723570745373) (lf 68723570745373)) (node (lf 1941709) (lf 882796790993633318) (lf 1941709) (lf 1941709)) (lf 8925855788)) (node (node (lf 5972959257) (lf 963869282075590708) (lf 5972959257) (lf 5972959257)) (node (lf 13758980291) (lf 124809335324742) (lf 13758980291) (lf 13758980291)) (lf 8121147479) (lf 1026922978548154426)) (node (node (lf 53328528793629) (lf 9371864826031473524794) (lf 53328528793629) (lf 53328528793629)) (node (lf 1761367) (lf 6936804512115580141582) (lf 1761367) (lf 1761367)) (lf 3195157) (lf 3624239132)) (node (node (lf 12550840499) (lf 9372062999808240975958) (lf 12550840499) (lf 12550840499)) (node (lf 843875) (lf 828744798969462806) (lf 843875) (lf 843875)) (lf 3318163) (lf 1008893184392396830)))) (node (node (node (node (lf 1597603) (lf 1116979577059983390) (lf 1597603) (lf 1597603)) (node (lf 9002857885867424759956) (lf 1022407284762116108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8781695141208057757862) (lf 828746997992718362) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3252619)) (node (node (lf 2214731789) (lf 1117019159478976556) (lf 2214731789) (lf 2214731789)) (node (lf 12617973920) (lf 1022420480512458788) (lf 12617973920) (lf 12617973920)) (node (lf 130857723298000) (lf 1044938474622795836) (lf 130857723298000) (lf 130857723298000)) (lf 139646903238700)) (node (node (lf 102264984453258) (lf 8265105214304626065460) (lf 102264984453258) (lf 102264984453258)) (node (lf 1695823) (lf 6125012663782550487052) (lf 1695823) (lf 1695823)) (lf 136905641238713) (lf 1144027564110495822)) (node (node (lf 88255274378863047984037892) (lf 9372062984415078187066) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12691900403601495359512) (lf 6789122476433113088020) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3440941) (lf 1116991671687872540))) (node (node (node (lf 1368199) (lf 9371873817837565493278) (lf 1368199) (lf 1368199)) (node (lf 16711622837) (lf 1022420479036063758) (lf 16711622837) (lf 16711622837)) (node (lf 909387) (lf 828750298272432160) (lf 909387) (lf 909387)) (lf 8925855772)) (node (node (lf 83417800140907063963435012) (lf 126450682740782) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 98531217821732469624815622) (lf 124805710544934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023603) (lf 139646903238702)) (node (node (lf 34636831121435) (lf 1026922976333217846) (lf 34636831121435) (lf 34636831121435)) (node (lf 12396644407632368042000) (lf 738667308863750156) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2089087) (lf 1144037459580928096)) (node (node (lf 3825541159) (lf 9371981929517390020684) (lf 3825541159) (lf 3825541159)) (node (lf 712783) (lf 8560117993903508357140) (lf 712783) (lf 712783)) (lf 3391803) (lf 1026932871938015260))) (node (node (node (lf 1006739467) (lf 136347495284780) (lf 1006739467) (lf 1006739467)) (node (lf 9224218816401005428890) (lf 1022418280549646358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056395) (lf 8560036937906308562980) (lf 2056395) (lf 2056395)) (lf 138547525812252)) (node (node (lf 7895918115861830975622) (lf 1144031961552699438) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7047094345) (lf 1130512370738184252) (lf 7047094345) (lf 7047094345)) (lf 16712114405) (lf 102263641554998)) (node (node (lf 4228112407) (lf 1144037459110920246) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 5903633721598635327502) (lf 1728707) (lf 1728707)) (lf 3514795) (lf 1144050653854679160)) (node (node (lf 11068532865973856059404) (lf 9372081009808703979598) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 794657) (lf 6936696430122569564182) (lf 794657) (lf 794657)) (lf 3260753) (lf 1117015860944044060))) (node (node (node (lf 112159649513604) (lf 1144016568389681196) (lf 112159649513604) (lf 112159649513604)) (node (lf 16980091061) (lf 124809334964250) (lf 16980091061) (lf 16980091061)) (node (lf 8523735143) (lf 1044926379994890278) (lf 8523735143) (lf 8523735143)) (lf 8925921324)) (node (node (lf 12416393367) (lf 7527109350565335220276) (lf 12416393367) (lf 12416393367)) (node (lf 927853687049044106) (lf 124809335406672) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523800631) (lf 1116994971229945914)) (node (node (lf 10625756950164884619280) (lf 9371873833230728282170) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973401623) (lf 120955809021966) (lf 5973401623) (lf 5973401623)) (lf 3162391) (lf 136347495268380)) (node (node (lf 12550824083) (lf 9371972933313251541088) (lf 12550824083) (lf 12550824083)) (node (lf 1859747) (lf 7305757412386998288406) (lf 1859747) (lf 1859747)) (lf 3457381) (lf 1144001175226777630))))) (node (node (node (node (node (lf 1138821) (lf 1116979577059917854) (lf 1138821) (lf 1138821)) (node (lf 33538930286613) (lf 9372063005305799114848) (lf 33538930286613) (lf 33538930286613)) (node (lf 107598678076771388835266596) (lf 1044917583901868054) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457383)) (node (node (lf 81605370651179753903570950) (lf 1026933971449659436) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34638576082975) (lf 1022420480244023328) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958119) (lf 8560136028093227171896) (lf 1958119) (lf 1958119)) (lf 117656670355500)) (node (node (lf 1269787) (lf 9297996781644673400884) (lf 1269787) (lf 1269787)) (node (lf 12249124497688531386380) (lf 5682263784414951669772) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16712130791) (lf 1008918475643289676)) (node (node (lf 123156108132504) (lf 8412724206189379584058) (lf 123156108132504) (lf 123156108132504)) (node (lf 118211661586583) (lf 675621312126959636) (lf 118211661586583) (lf 118211661586583)) (lf 3375389) (lf 102258474074140))) (node (node (node (lf 565253) (lf 8486340030305348829214) (lf 565253) (lf 565253)) (node (lf 34638441930775) (lf 124803965501452) (lf 34638441930775) (lf 34638441930775)) (node (lf 13282196222757367775272) (lf 990895282449776666) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391869)) (node (node (lf 1812111379) (lf 1144052852273938476) (lf 1812111379) (lf 1812111379)) (node (lf 11953940561512800755716) (lf 124805576327204) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811059) (lf 1044956072446328892) (lf 811059) (lf 811059)) (lf 102263507337262)) (node (node (lf 33537051025429) (lf 8486511179185817124916) (lf 33537051025429) (lf 33537051025429)) (node (lf 114912858267791) (lf 990876589812301836) (lf 114912858267791) (lf 114912858267791)) (lf 136905708339384) (lf 1117010364258517078)) (node (node (lf 125356406513796) (lf 8265105227498765598796) (lf 125356406513796) (lf 125356406513796)) (node (lf 15101305037) (lf 6125057704176870785044) (lf 15101305037) (lf 15101305037)) (lf 3457327) (lf 117653515976732))) (node (node (node (lf 598033) (lf 8486511167091189219358) (lf 598033) (lf 598033)) (node (lf 11584834534455804051498) (lf 124809334865934) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1958125) (lf 936836688792502304) (lf 1958125) (lf 1958125)) (lf 102263507337244)) (node (node (lf 12147957909) (lf 1008908577555300398) (lf 12147957909) (lf 12147957909)) (node (lf 127008023109831) (lf 101161714040888) (lf 127008023109831) (lf 127008023109831)) (lf 1859763) (lf 837768495797583924)) (node (node (lf 34636831121423) (lf 1117004865827602486) (lf 34636831121423) (lf 34636831121423)) (node (lf 15101206735) (lf 990893082486964236) (lf 15101206735) (lf 15101206735)) (lf 17114808566) (lf 1135032459349426276)) (node (node (lf 1400875) (lf 8412679181188222074958) (lf 1400875) (lf 1400875)) (node (lf 1040415) (lf 120956211675156) (lf 1040415) (lf 1040415)) (lf 3350935) (lf 1035941170838618140))) (node (node (node (lf 11476770955) (lf 1116991671687872556) (lf 11476770955) (lf 11476770955)) (node (lf 68723570860085) (lf 124809334931478) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693645) (lf 7231952430489609371686) (lf 7315693645) (lf 7315693645)) (lf 837756401169678366)) (node (node (lf 2214797335) (lf 1035953265466703918) (lf 2214797335) (lf 2214797335)) (node (lf 14027399365) (lf 124809335242812) (lf 14027399365) (lf 14027399365)) (lf 16980549813) (lf 125353251864630)) (node (node (lf 87421577519247) (lf 1144040757645852726) (lf 87421577519247) (lf 87421577519247)) (node (lf 16443482261) (lf 5903651735997144842254) (lf 16443482261) (lf 16443482261)) (lf 3326217) (lf 927828389891653660)) (node (node (lf 11142328850567594852366) (lf 9371954913417183887446) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709890896033) (lf 738672806421889046) (lf 123709890896033) (lf 123709890896033)) (lf 3293529) (lf 1144039658134208540)))) (node (node (node (node (lf 1204359) (lf 8264952079822667284510) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337364) (lf 9372063008604333998182) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003074083391570215076) (lf 720660606935629850) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 86871016292486) (lf 1117010363385823276) (lf 86871016292486) (lf 86871016292486)) (node (lf 69823216672815) (lf 1022425977802244128) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040911055) (lf 1044936275599540280) (lf 16040911055) (lf 16040911055)) (lf 125353251864620)) (node (node (lf 3959676955) (lf 9150503893848021368884) (lf 3959676955) (lf 3959676955)) (node (lf 114912724033677) (lf 6936642381429482881036) (lf 114912724033677) (lf 114912724033677)) (lf 16577781975) (lf 1135019265209892940)) (node (node (lf 12013838499) (lf 9371954898024021098554) (lf 12013838499) (lf 12013838499)) (node (lf 135254360342678) (lf 6125012668180596998164) (lf 135254360342678) (lf 135254360342678)) (lf 3277089) (lf 136347495284764))) (node (node (node (lf 1613957) (lf 8265060166213724373022) (lf 1613957) (lf 1613957)) (node (lf 93696104730989123407855654) (lf 120955675107340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15638257865) (lf 120956614328346) (lf 15638257865) (lf 15638257865)) (lf 3506557)) (node (node (lf 12013707411) (lf 1135006070465789998) (lf 12013707411) (lf 12013707411)) (node (lf 15369576645) (lf 1022420480646676518) (lf 15369576645) (lf 15369576645)) (node (lf 2056437) (lf 127558113624126) (lf 2056437) (lf 2056437)) (lf 117656804573230)) (node (node (lf 33537319477261) (lf 9298194940028278063156) (lf 33537319477261) (lf 33537319477261)) (node (lf 8781587041621250719886) (lf 720652910354235404) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056379) (lf 1144031962157006934)) (node (node (lf 88859811084653856798556166) (lf 8486511192379956658252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138553499295948) (lf 747678906165018644) (lf 138553499295948) (lf 138553499295948)) (lf 3408183) (lf 139646432886812))) (node (node (node (lf 1253511) (lf 9371972897029367824414) (lf 1253511) (lf 1253511)) (node (lf 11584834533905444192282) (lf 1022420479438716948) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1941675) (lf 936836689329520672) (lf 1941675) (lf 1941675)) (lf 123154362794012)) (node (node (lf 84023517438318590189256710) (lf 1144016568389681198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4899528773) (lf 124806918504504) (lf 4899528773) (lf 4899528773)) (lf 8389599349) (lf 1026919680147488820)) (node (node (lf 34636696870935) (lf 1144027563506122806) (lf 34636696870935) (lf 34636696870935)) (node (lf 15101206729) (lf 76971720032268) (lf 15101206729) (lf 15101206729)) (lf 8523849825) (lf 1135033558861054054)) (node (node (lf 3959775243) (lf 9371909873022863589454) (lf 3959775243) (lf 3959775243)) (node (lf 8523472927) (lf 5903651740395191353366) (lf 8523472927) (lf 8523472927)) (lf 3293511) (lf 1008923970718318620))) (node (node (node (lf 13624270987) (lf 123151745204268) (lf 13624270987) (lf 13624270987)) (node (lf 33538661785629) (lf 1022407285701640218) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315497005) (lf 846767993571999782) (lf 7315497005) (lf 7315497005)) (lf 1134993976576671774)) (node (node (lf 3825410069) (lf 1144050653250650158) (lf 3825410069) (lf 3825410069)) (node (lf 630859) (lf 1022425980218163268) (lf 630859) (lf 630859)) (lf 2023543) (lf 139646903238710)) (node (node (lf 87971601760398) (lf 8265060181606887161914) (lf 87971601760398) (lf 87971601760398)) (node (lf 134154513055892) (lf 720654009865863182) (lf 134154513055892) (lf 134154513055892)) (lf 3211535) (lf 1134993975837704220)) (node (node (lf 3691421747) (lf 9298194958719975735382) (lf 3691421747) (lf 3691421747)) (node (lf 15101198496) (lf 990883187553255446) (lf 15101198496) (lf 15101198496)) (lf 3473755) (lf 1144052852273938460)))) (node (node (node (node (lf 1597579) (lf 837756396002263070) (lf 1597579) (lf 1597579)) (node (lf 101716973625493) (lf 1022399588180606988) (lf 101716973625493) (lf 101716973625493)) (node (lf 108203214782563297027211302) (lf 6125057707475405668378) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359091)) (node (node (lf 1140973581) (lf 1135030259721961516) (lf 1140973581) (lf 1140973581)) (node (lf 12685090977) (lf 1044959918857977888) (lf 12685090977) (lf 12685090977)) (node (lf 1941737) (lf 936852081955291196) (lf 1941737) (lf 1941737)) (lf 136348502523948)) (node (node (lf 86871821664394) (lf 9150512901047276126260) (lf 86871821664394) (lf 86871821664394)) (node (lf 8707800064226900869260) (lf 6124994649384040972300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8120901689) (lf 1117005966346223694)) (node (node (lf 1351717) (lf 9298194943326812946490) (lf 1351717) (lf 1351717)) (node (lf 12691900407449987498056) (lf 693635712381304852) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211559) (lf 963869282075574300))) (node (node (node (lf 581639) (lf 7896134291938117009438) (lf 581639) (lf 581639)) (node (lf 66524279136309) (lf 1022405085873045518) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117020816129425608) (lf 747685503234785312) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 139647037456389)) (node (node (lf 14161207443) (lf 117653515976750) (lf 14161207443) (lf 14161207443)) (node (lf 56630687948871) (lf 1022424878693253158) (lf 56630687948871) (lf 56630687948871)) (lf 2056439) (lf 136348368306222)) (node (node (lf 1302559) (lf 918836583665713206) (lf 1302559) (lf 1302559)) (node (lf 1712209) (lf 6125057699778824273932) (lf 1712209) (lf 1712209)) (lf 1139548161054703804) (lf 1117015861950873696)) (node (node (lf 15436406918) (lf 9298185946023162839116) (lf 15436406918) (lf 15436406918)) (node (lf 794655) (lf 7674674278363839266836) (lf 794655) (lf 794655)) (lf 3277113) (lf 1116994970222805020))) (node (node (node (lf 1646745) (lf 98959536537644) (lf 1646745) (lf 1646745)) (node (lf 1126003273486450858) (lf 1022405086409916438) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1958059) (lf 6789149506826970382372) (lf 1958059) (lf 1958059)) (lf 126452897726492)) (node (node (lf 118208171548823) (lf 1008919572671741998) (lf 118208171548823) (lf 118208171548823)) (node (lf 5973286981) (lf 138001326260284) (lf 5973286981) (lf 5973286981)) (lf 8389566517) (lf 1135006071070359604)) (node (node (lf 4228112411) (lf 1026943867054456886) (lf 4228112411) (lf 4228112411)) (node (lf 680003) (lf 1044956069225103372) (lf 680003) (lf 680003)) (lf 3195139) (lf 1135043454465704056)) (node (node (lf 33538124849165) (lf 9371954909019137376334) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510288929) (lf 990876590483390486) (lf 6510288929) (lf 6510288929)) (lf 3490125) (lf 1144031961552699420))) (node (node (node (lf 42334217805837) (lf 1035930175722176556) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107381) (lf 1022425977399590938) (lf 12685107381) (lf 12685107381)) (node (lf 16980484325) (lf 936839987327385638) (lf 16980484325) (lf 16980484325)) (lf 9060073516)) (node (node (lf 5973155865) (lf 1008905279020384308) (lf 5973155865) (lf 5973155865)) (node (lf 13758980235) (lf 1044959921408114758) (lf 13758980235) (lf 13758980235)) (lf 8121147447) (lf 1026922978682372154)) (node (node (lf 53328528777241) (lf 7896134307331279798330) (lf 53328528777241) (lf 53328528777241)) (node (lf 48934106587159) (lf 828740400922951694) (lf 48934106587159) (lf 48934106587159)) (lf 3227925) (lf 102258474057756)) (node (node (lf 12148170915) (lf 9372081014206750490710) (lf 12148170915) (lf 12148170915)) (node (lf 1876195) (lf 7674674279463350894614) (lf 1876195) (lf 1876195)) (lf 3514795) (lf 1026907583170314270)))) (node (node (node (node (lf 7158066364012550996100) (lf 1134993975837900830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002839869819446395028) (lf 1022408384273760268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076870067985174806694) (lf 7674674281662374150170) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251)) (node (node (lf 5435957261) (lf 1135033558256893996) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 124805576114212) (lf 4765294659) (lf 4765294659)) (node (lf 958563) (lf 891816086218522684) (lf 958563) (lf 958563)) (lf 139647037456428)) (node (node (lf 18143888236565) (lf 8486466143189543338036) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436465223) (lf 6789095450437302304780) (lf 5436465223) (lf 5436465223)) (lf 136905708437736) (lf 1008923973335646294)) (node (node (lf 98967120789636) (lf 9372080998813587701818) (lf 98967120789636) (lf 98967120789636)) (node (lf 103972048137830297584074776) (lf 6936696429023057936404) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3457325) (lf 1135006070465789980))) (node (node (node (lf 1630343) (lf 8265105202209998159902) (lf 1630343) (lf 1630343)) (node (lf 16711622809) (lf 1130506870092955662) (lf 16711622809) (lf 16711622809)) (node (lf 811083) (lf 846764695037116448) (lf 811083) (lf 811083)) (lf 9060073500)) (node (node (lf 10182728842672787832836) (lf 136347495350318) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 118210990497987) (lf 124809335062566) (lf 118210990497987) (lf 118210990497987)) (lf 2056419) (lf 139647037456430)) (node (node (lf 2214846491) (lf 1035930175722176566) (lf 2214846491) (lf 2214846491)) (node (lf 123709085573325) (lf 747674508118507532) (lf 123709085573325) (lf 123709085573325)) (lf 1040495) (lf 1144037459715145824)) (node (node (lf 7046766631) (lf 9298276018015710412876) (lf 7046766631) (lf 7046766631)) (node (lf 1040471) (lf 846758097967349780) (lf 1040471) (lf 1040471)) (lf 3440955) (lf 1135019264605519900))) (node (node (node (lf 1812045835) (lf 139646432821292) (lf 1812045835) (lf 1812045835)) (node (lf 1126002723126591642) (lf 1130506870629826582) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663147) (lf 828752495550857252) (lf 1663147) (lf 1663147)) (lf 139646903238684)) (node (node (lf 963853893275631750) (lf 1026943867054456878) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7047159881) (lf 1022431477239513148) (lf 7047159881) (lf 7047159881)) (lf 2040053) (lf 112159112134710)) (node (node (lf 4228112399) (lf 1117018059967332406) (lf 4228112399) (lf 4228112399)) (node (lf 1728659) (lf 6789077437138304417806) (lf 1728659) (lf 1728659)) (lf 3383707) (lf 1144052852743716988)) (node (node (lf 90673421238057828838834188) (lf 8412724221582542372950) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510288977) (lf 720658407912374294) (lf 6510288977) (lf 6510288977)) (lf 3342673) (lf 1135030259721961500))) (node (node (node (lf 13691363460) (lf 963882476215304236) (lf 13691363460) (lf 13691363460)) (node (lf 138551150198964) (lf 1044959918455324698) (lf 138551150198964) (lf 138551150198964)) (node (lf 7449927759) (lf 1044926379995103270) (lf 7449927759) (lf 7449927759)) (lf 9060139052)) (node (node (lf 10805780629) (lf 8264979113515059462196) (lf 10805780629) (lf 10805780629)) (node (lf 1679437) (lf 1044959922079203408) (lf 1679437) (lf 1679437)) (lf 7986798679) (lf 1135009369605242938)) (node (node (lf 10625756950164750401552) (lf 8265105217603160948794) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 48934106488855) (lf 6051207677487115059220) (lf 48934106488855) (lf 48934106488855)) (lf 3211543) (lf 138546786959388)) (node (node (lf 837768498751226002) (lf 9150621011627589025888) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1876069) (lf 846759199223808022) (lf 1876069) (lf 1876069)) (lf 3539301) (lf 810734797835321374))))) (node (node (node (node (node (lf 1204357) (lf 1144001175226794014) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 9372081019704308629600) (lf 31339638464533) (lf 31339638464533)) (node (lf 128108474179749) (lf 6125039693076896153626) (lf 128108474179749) (lf 128108474179749)) (lf 3260777)) (node (node (lf 81605370723237347941498886) (lf 1135020364117164076) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 69823216705583) (lf 124805307678752) (lf 69823216705583) (lf 69823216705583)) (node (lf 2089199) (lf 936849882932035640) (lf 2089199) (lf 2089199)) (lf 123151745122309)) (node (node (lf 32437673631771) (lf 9371783757939645825076) (lf 32437673631771) (lf 32437673631771)) (node (lf 12249124496039062568972) (lf 5903624713299868942348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16712130775) (lf 1026932874152804428)) (node (node (lf 2617548835) (lf 8486511182484352008250) (lf 2617548835) (lf 2617548835)) (node (lf 135804116066455) (lf 7674521155976508391444) (lf 135804116066455) (lf 135804116066455)) (lf 3490077) (lf 117653515911196))) (node (node (node (lf 1155205) (lf 9150422816960100646942) (lf 1155205) (lf 1155205)) (node (lf 31339772698647) (lf 1022425976460066828) (lf 31339772698647) (lf 31339772698647)) (node (lf 15638257893) (lf 882790193923866650) (lf 15638257893) (lf 15638257893)) (lf 3416479)) (node (node (lf 1812127763) (lf 98959670804526) (lf 1812127763) (lf 1812127763)) (node (lf 112713432342723) (lf 124809335046180) (lf 112713432342723) (lf 112713432342723)) (node (lf 679987) (lf 114355115524158) (lf 679987) (lf 679987)) (lf 102263641554990)) (node (node (lf 33537051025421) (lf 9150593965840568942644) (lf 33537051025421) (lf 33537051025421)) (node (lf 113813078204559) (lf 6125039685380314759180) (lf 113813078204559) (lf 113813078204559)) (lf 136905574121656) (lf 1117010364392734806)) (node (node (lf 1368103) (lf 9150548943038434689100) (lf 1368103) (lf 1368103)) (node (lf 16980386013) (lf 738671706910261268) (lf 16980386013) (lf 16980386013)) (lf 3424565) (lf 123151745204252))) (node (node (node (lf 598041) (lf 9150593953745941037086) (lf 598041) (lf 598041)) (node (lf 11584834534455804051482) (lf 1022401787740766228) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1941731) (lf 87966836310048) (lf 1941731) (lf 1941731)) (lf 102263641554972)) (node (node (lf 810731505810817156) (lf 1026922976333217838) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486430125394151096454) (lf 124806918291512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1728691) (lf 918833288956182580)) (node (node (lf 2214846479) (lf 1135019264605519926) (lf 2214846479) (lf 2214846479)) (node (lf 123709085556937) (lf 846753699920838668) (lf 123709085556937) (lf 123709085556937)) (lf 17114808558) (lf 1135032459483644004)) (node (node (lf 3154485291) (lf 8486466157483194499150) (lf 3154485291) (lf 3154485291)) (node (lf 8523538511) (lf 7305793440084505690132) (lf 8523538511) (lf 8523538511)) (lf 3547567) (lf 1117005965339246620))) (node (node (node (lf 13624254603) (lf 1135006070465789996) (lf 13624254603) (lf 13624254603)) (node (lf 33539064438813) (lf 1044959918186889238) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693613) (lf 7674674288259443916838) (lf 7315693613) (lf 7315693613)) (lf 927828393717252126)) (node (node (lf 3825410071) (lf 1144039658134208558) (lf 3825410071) (lf 3825410071)) (node (lf 15638012101) (lf 124807723647038) (lf 15638012101) (lf 15638012101)) (lf 2007269) (lf 126452897726518)) (node (node (lf 720663361889681550) (lf 1135043453861691446) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 134155184259268) (lf 693632412101591054) (lf 134155184259268) (lf 134155184259268)) (lf 3178765) (lf 963857187447488540)) (node (node (lf 11142328850567594819598) (lf 9150611998930776129622) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101296848) (lf 6936723451720333836310) (lf 15101296848) (lf 15101296848)) (lf 3342681) (lf 1144040757645852700)))) (node (node (node (node (lf 1335431) (lf 9150395795362336374814) (lf 1335431) (lf 1335431)) (node (lf 93091568025196665124454420) (lf 9372081023002843512934) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 57731273252903) (lf 7674566195271317061658) (lf 57731273252903) (lf 57731273252903)) (lf 3539307)) (node (node (lf 927828394254614662) (lf 1144031961552699436) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823216672799) (lf 1022431475360464928) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114718415) (lf 936849883469054008) (lf 17114718415) (lf 17114718415)) (lf 126452763508780)) (node (node (lf 102815008776339) (lf 9298077846437966217268) (lf 102815008776339) (lf 102815008776339)) (node (lf 121510062301325) (lf 666609714825691148) (lf 121510062301325) (lf 121510062301325)) (lf 2039929) (lf 1135019265344110668)) (node (node (lf 11476983971) (lf 8486529196882861523002) (lf 11476983971) (lf 11476983971)) (node (lf 1108003719927611542) (lf 6789095454835348815892) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195173) (lf 138546786975772))) (node (node (node (lf 122887) (lf 9150503881753393463326) (lf 122887) (lf 122887)) (node (lf 93696104730989123407855638) (lf 124809334849548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16712016101) (lf 936833390794637338) (lf 16712016101) (lf 16712016101)) (lf 3539325)) (node (node (lf 14161191059) (lf 1144013269854748718) (lf 14161191059) (lf 14161191059)) (node (lf 15369609413) (lf 1130506871703568422) (lf 15369609413) (lf 15369609413)) (node (lf 2007267) (lf 120960238420048) (lf 2007267) (lf 2007267)) (lf 123154228576302)) (node (node (lf 33537050976269) (lf 9298276004821570879540) (lf 33537050976269) (lf 33537050976269)) (node (lf 1071971074416656526) (lf 7674566187574735667212) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2072701) (lf 1026943869269082208)) (node (node (lf 88859811120682653817520134) (lf 9150593979034708475980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 794711) (lf 7231871355800711905300) (lf 794711) (lf 794711)) (lf 3424567) (lf 927843783054671900))) (node (node (node (lf 1646727) (lf 9298275992726942973982) (lf 1646727) (lf 1646727)) (node (lf 103916399648923) (lf 137998641905684) (lf 103916399648923) (lf 103916399648923)) (node (lf 1958115) (lf 990906277968871456) (lf 1958115) (lf 1958115)) (lf 125353251864604)) (node (node (lf 84023517546404981246148614) (lf 1117004865827602478) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5973286983) (lf 124809335210040) (lf 5973286983) (lf 5973286983)) (lf 8121131109) (lf 1035926879268028468)) (node (node (lf 2080595991) (lf 1008923970718318646) (lf 2080595991) (lf 2080595991)) (node (lf 1008921229322191048) (lf 120955674804236) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523817057) (lf 1135033558995271782)) (node (node (lf 12550758563) (lf 8486511193479468286030) (lf 12550758563) (lf 12550758563)) (node (lf 1843297) (lf 6125012669280108625942) (lf 1843297) (lf 1843297)) (lf 3342663) (lf 1035945568885194780))) (node (node (node (lf 11476885643) (lf 136347495350316) (lf 11476885643) (lf 11476885643)) (node (lf 68723570810925) (lf 1022408385213284378) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941733) (lf 990895283255083046) (lf 1941733) (lf 1941733)) (lf 1144001175697211422)) (node (node (lf 5972893717) (lf 1144052852273938478) (lf 5972893717) (lf 5972893717)) (node (lf 647243) (lf 1022431477910601798) (lf 647243) (lf 647243)) (lf 8523817079) (lf 139647037456438)) (node (node (lf 87421510402190) (lf 9150503897146556252218) (lf 87421510402190) (lf 87421510402190)) (node (lf 1098999269451923604) (lf 720654011610693646) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3244303) (lf 1144001175226662940)) (node (node (lf 3959857203) (lf 9371981935014948159574) (lf 3959857203) (lf 3959857203)) (node (lf 123709823778976) (lf 8560036930209727168534) (lf 123709823778976) (lf 123709823778976)) (lf 3490139) (lf 810734797835304990)))) (node (node (node (node (lf 1335443) (lf 963857187447685150) (lf 1335443) (lf 1335443)) (node (lf 6936804533563976614036) (lf 1022401787203895308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076870068535266394310) (lf 747682204699901978) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391859)) (node (node (lf 2214731791) (lf 1144037459110920236) (lf 2214731791) (lf 2214731791)) (node (lf 1548449) (lf 1022408385884373028) (lf 1548449) (lf 1548449)) (node (lf 1941713) (lf 103359999098940) (lf 1941713) (lf 1941713)) (lf 138547391594540)) (node (node (lf 102265185853586) (lf 9298086853637220974644) (lf 102265185853586) (lf 102265185853586)) (node (lf 8707854109071898132620) (lf 675616914080448524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66527500640313) (lf 1135020364721520718)) (node (node (lf 55528894341157) (lf 9371981919621785370682) (lf 55528894341157) (lf 55528894341157)) (node (lf 12691792317210438467608) (lf 990876590349172756) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3309863) (lf 1008905279020367900))) (node (node (node (lf 1171591) (lf 8265069173412979130398) (lf 1171591) (lf 1171591)) (node (lf 11511308765289616048152) (lf 1022407284896333838) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 893027) (lf 828750296527601696) (lf 893027) (lf 893027)) (lf 86870478536732)) (node (node (lf 7748434236364146507923) (lf 123151745204270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98530627489893313900199942) (lf 1022425978204897318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023651) (lf 138547391594542)) (node (node (lf 18144022454295) (lf 963872580610506806) (lf 18144022454295) (lf 18144022454295)) (node (lf 101553310987325458780586000) (lf 6789140486433576091660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1139548161054572732) (lf 1135030260326170720)) (node (node (lf 126455045701766) (lf 9371972922318135263308) (lf 126455045701766) (lf 126455045701766)) (node (lf 8523620439) (lf 828743701202665492) (lf 8523620439) (lf 8523620439)) (lf 3309881) (lf 1135009369000722460))) (node (node (node (lf 109961364422788) (lf 3624255532) (lf 109961364422788) (lf 109961364422788)) (node (lf 1126003273486450842) (lf 1022407285433204758) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1859787) (lf 6936723459416915230756) (lf 1859787) (lf 1859787)) (lf 136348502523932)) (node (node (lf 118208171532435) (lf 1144027563506122798) (lf 118208171532435) (lf 118208171532435)) (node (lf 7047028805) (lf 1022424880169648188) (lf 7047028805) (lf 7047028805)) (lf 7852564533) (lf 1144013270325116980)) (node (node (lf 34636696838159) (lf 1117015860944044086) (lf 34636696838159) (lf 34636696838159)) (node (lf 679955) (lf 6789068429939049660430) (lf 679955) (lf 679955)) (lf 3326211) (lf 1135043454599921784)) (node (node (lf 11068316684945203691532) (lf 9371972923417646891086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 794705) (lf 6125039690877872898070) (lf 794705) (lf 794705)) (lf 3178833) (lf 1026943867054456860))) (node (node (node (lf 81000833945388945089052676) (lf 1116994970222805036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16980091067) (lf 1022431474957811738) (lf 16980091067) (lf 16980091067)) (node (lf 15906676941) (lf 91265371193382) (lf 15906676941) (lf 15906676941)) (lf 98964972404780)) (node (node (lf 10268893333) (lf 1135006070465806388) (lf 10268893333) (lf 10268893333)) (node (lf 13893198019) (lf 124808529117264) (lf 13893198019) (lf 13893198019)) (lf 8523800679) (lf 1035930177802911802)) (node (node (lf 53328528777233) (lf 8265069188806141919290) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973401671) (lf 846754799432466446) (lf 5973401671) (lf 5973401671)) (lf 3277077) (lf 123151745122332)) (node (node (lf 12148170899) (lf 8486529217773582450784) (lf 12148170899) (lf 12148170899)) (node (lf 1892579) (lf 990893083158052886) (lf 1892579) (lf 1892579)) (lf 3375461) (lf 1116979577059901470)))) (node (node (node (node (lf 106501) (lf 1144001175226859550) (lf 106501) (lf 106501)) (node (lf 9002857884217955877012) (lf 1022418279878557708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1908841) (lf 990893083426488346) (lf 1908841) (lf 1908841)) (lf 3187075)) (node (node (lf 5436088337) (lf 1144040757645852716) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 1022424878559035428) (lf 13356277955) (lf 13356277955)) (node (lf 958547) (lf 936852082492309564) (lf 958547) (lf 958547)) (lf 98964972404782)) (node (node (lf 18143888236557) (lf 9150548929844295155764) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535523106831) (lf 6936669403027247153164) (lf 44535523106831) (lf 44535523106831)) (lf 1121531563521933496) (lf 1026938371710943318)) (node (node (lf 125355399856260) (lf 7896134317226884448332) (lf 125355399856260) (lf 125355399856260)) (node (lf 12691900407449987383320) (lf 720657308400746516) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3506477) (lf 1144013269854748700))) (node (node (node (lf 139271) (lf 9298122870339612098590) (lf 139271) (lf 139271)) (node (lf 136351858458776) (lf 1022425976594284558) (lf 136351858458776) (lf 136351858458776)) (node (lf 811051) (lf 7674692299359418548256) (lf 811051) (lf 811051)) (lf 98964972404764)) (node (node (lf 10182836929063844724740) (lf 138546787041326) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 118211393167559) (lf 1044959919260631078) (lf 118211393167559) (lf 118211393167559)) (lf 2056403) (lf 98964972421172)) (node (node (lf 18144022421519) (lf 1116994970222805046) (lf 18144022421519) (lf 18144022421519)) (node (lf 14027448525) (lf 8560036924712169029644) (lf 14027448525) (lf 14027448525)) (lf 1040447) (lf 1035953267547095140)) (node (node (lf 3825541157) (lf 9372062994310682837068) (lf 3825541157) (lf 3825541157)) (node (lf 712735) (lf 846758099712180244) (lf 712735) (lf 712735)) (lf 3473723) (lf 1144026463994478620))) (node (node (node (lf 1812062219) (lf 837768490630152236) (lf 1812062219) (lf 1812062219)) (node (lf 1548349) (lf 1022425977131155478) (lf 1548349) (lf 1548349)) (node (lf 9224444023323630321834) (lf 846766894060372004) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 139647037456412)) (node (node (lf 963857191877664902) (lf 1117015860944044078) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 13490512069) (lf 1130517868296405052) (lf 13490512069) (lf 13490512069)) (lf 16712114357) (lf 113258757996598)) (node (node (lf 88521357615255) (lf 1144039658134208566) (lf 88521357615255) (lf 88521357615255)) (node (lf 14430134467) (lf 675618013592076302) (lf 14430134467) (lf 14430134467)) (lf 3211529) (lf 1144052852877934716)) (node (node (lf 11068532865973856010252) (lf 8486511197877514797142) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53332287299617) (lf 720658409657204758) (lf 53332287299617) (lf 53332287299617)) (lf 3178841) (lf 1144037459110920220))) (node (node (node (lf 1171471) (lf 1008918473160097836) (lf 1171471) (lf 1171471)) (node (lf 34638576148527) (lf 1022407286104293408) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449927727) (lf 846777889176649784) (lf 7449927727) (lf 7449927727)) (lf 102263507337260)) (node (node (lf 12416393365) (lf 8412553066105004310580) (lf 12416393365) (lf 12416393365)) (node (lf 42336231399437) (lf 15235514456) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647) (lf 1135009369739460666)) (node (node (lf 10805829785) (lf 8486466146488078221370) (lf 10805829785) (lf 10805829785)) (node (lf 5839151127) (lf 6124994653782087483412) (lf 5839151127) (lf 5839151127)) (lf 3227927) (lf 139646432804892)) (node (node (lf 1482805) (lf 9298194964217533874272) (lf 1482805) (lf 1482805)) (node (lf 57731139018789) (lf 936831191234363414) (lf 57731139018789) (lf 57731139018789)) (lf 3359079) (lf 86865042849822))))))
set_option maxRecDepth 524288 in
private def p18903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7b41f8862b0c52184c30e86050b5e1054209822d0566107c1ff82070dc12abe1fb8aae8b3b184c2ce4319804e00b41a5831895b7048c534439189120e4256ac1cb196d2b0e6038b2702462e62557c42b0a0a106252ec029004e00ac55746d18bb62cac0918c0a8bb704740948b1e8b7700a401585da83671b44215874d083e00b4204874507e200a4025800900561adc0d9847f0b761ba427f81ab082617fc31885f714ba137c11d821d03e61bf413f8c5894bb107c01684090e8a0fc436a84d70806119c34b462783fa13222ddc6d108561d3423f841f005a10243a283f1005200ac37484ff0356104c30086270b76297436a84df0476085c10e81f304be07ac37e8ab3839609fc1224aaf974e30cc0948b3a8bf7082c2d4c5fb0c2616a22cdc5f90c3a166a52ec1970d2d28f62098d3504891c5e2d285be8c07334425441e788fe13fc0d5860303cd1c0e0dc8abe8deb12241a2849a8dc300a40168baf178e103c5e446d189ba1b4236fc02b005a315463583ff18c9106624284188da31044368875d0a83140c2a046d18da21c5c244849b068a1cdc28e8507076e1ca2368c3c70e521b36283851c88130fd426d842f0811176e11d821c897b184c2fd4411897a00a401684bf095a0db219cc47b082105ee19c817b0bb618442c645618c36158402445d98672176402446ad8bf21874314461f81f6015a25ec4bd1a762acc6a686ad0d9a12d42568cd50a41177e35985208af7177c30f857a8d67040402b46ad9a5e1ab2114c47d09fe348430082290c2f189c30b84a88d5b116c01b8451007a0cb401d803907fa1ab43598adf158628f45578adb14ba089c18f86de8d67003c260852d095a067c10c86e08d5b10ac25f8039007a12d41c7800f0a5614b411d86f50da21ab438186b315c62b6c1be8a5c8e0714ac29687030d021b6c36286a7051a09bc56a4d4d893234ea370c6b30d0209bc36246b384ca09a433c46ad807614ac296872d0de21b8435986ac8ae718842b94d4b84ca21ca6a4c86904ca21ea6a3c2d5073d35162c5817c8dc71b8c2a686ee9a87028c0664d3f9a7e35061d783b10766273269fcd3f13aa0eec4f24d3f877a0f044e14d3d940e0ef44f14d398c3a16ba69bc4d70c33187430c84a88bc3186c2f0456b8c3e15aa696c3bd1a592ace69d86cd096a12b4290823d085612d42568521156614b402b81b50dfe1d3c35c86eb0d670a1c3594d359a4a16fa559c52b0ebe33523a3c27f12d515a631085688dcf09a413286768da31be43a986d10dce1a440cb82650506317a359c1ab156512f636684bd096a12b469b86b3085e102428f840b005a015c00786f584760672359c6b30d9b12d425684330a391ace69c8d371a5e1d1c295852d0d9a34d43598119050e2b52366c23b0d9a335437982650d951b3637a82650d991d1e3a2874700ad34ee25a84ad0a3934e625a84ad0a4134de25a84ad047a1482697c4b5095a34ba359c6b30d62015a69ac6f50de6015a65dccbb0b59158e1cf80490ac6178a2ecc5d90ac134ce16c80f307be0e7c698c33b0bc2176630d85d882331d243a58056822f046400881169a5f0a4c2904d2d8782272a1b8c1c904d209221b4c36909620dc2695c1fb03f2340a694c52b0a12122c2a14cf38a5233ca306c60d0a8533260858cc88b87171c2e14d278b62349630986049a47134c2984cfb888633ec2df4cf7850633da690c2b50821347e19f832c86270bc41894d1d85ce015a68dc41f093534662b180488bcb17942dbc5f30b6d15762ae85989a2f11cc24d46258a5a151a306c4bb04a914e61d382770a7117be30684428a83121c2a045398a5a14e429b844d0bdd15662ac86249a2b0d641c645e98c6217a2689c0550309151e243854686bb11c429a435b86b60d7400e4d118a5a152212ec52d04b90be617c89309a1f0a2c0d58be887230d14198438b872212e41c542f9878a203a17bc2f905ee0072686c3f30829342e285854099ff11c467f4d0987ee0fec0d946098aba18242214d0783020fb2682c5310886188c318860884b314b412c45ef896609522adc55b0bdd340e17a82f3003934061fc83fb0039174e30985d299ff14b427182770a69180e20985a38b4618743014cfd8396078a305c60b088533ee309860c99f31154228825499ef07c41224cf5839607c41264cf3874e138c29945a58c2616922b1c6110ac5088614f82c6834300ac0c481a0842f085c2598220815f02bc05684c899e307cc12a4cef8976131c1c44ced805203fc02b4ceb8312067a674c4eb0435339e1fa83f90561339601d805699c702ac0634ce1815603fc0634cdf807a0b8c02b4cdd87ee14ac28484c880f3009c03c458f8c42163a0dac03b03690d1e1a3805699b7157466cc6230a611616176810b0b0a15742dc85e91993092c2e8c4a7074516162c285d1199204c266bc52908ea138429a4cd5847a015a669c2e900ad10de21b85310c4615742dc8615048a10fc2544437886e10e4254824519a3186430e85bc999f18c42dc4ccd8a0e1482665c2c3003932e62368cb8880b0fc426b8467080933261f18304998f07cc10f4cc587ea1022661c19503b1330611d821a997f04341264cbd87ea0abc2064cbb8c4e16ea65cc07503b932de0f78244880b065c20245d78ad6187c2eb460b8c4e182a65ac52b0a8d32ce0e581c910b5) (ReplayFast.packedGroup 6 0x1d40994d5381f2037a6a8c14b16d9353e2d3820c9a9b070468c4d4385da0c1a69dc0b101b534ce246850d058a105a697c19709ae100a693c26515a913962728534996f138c29a4c9f84ee327c65b853499f3139413d85348ab3156429842f785ee117a65ac545196a12ec67c4c07891a301a691c4d519c711ac6714d21883e17fa685c0610039342613a829a9a0b141c26f4bc789aa2f1a26fc4df0476148267ac0f701b133c627f81ab0bfe339e693822c99c709bc2984ce187e613fc30c4cdb83e6095a303c4830c0d33460e88258895312a43114cc189be3302664c1f1048d32de222844d0bdd327e25584b319f21522639c1ab18d931ae080818498cb0d641b54c57820e091a10dc1f30435315607c80d8989307241244c3f83e61322618c1cf03a20d6a60ac06500f1301e162832897c309d4592418d831a06725e4c35906cd02be0578211018d2f1e1388530975f01a40464b998a16151259ac2eb0c1d2cae1d283e6964f03fc0634631874a0fba047c069011d188623a8cf28c3b123c65a461b89c614da30ac4790a69184e2478b268c2311e41d585328c1f072c1358d048c1b136428f4607838e1772195c453065517e614f82c884530fcc1144361806e0d822fac2ed1991079e1f981e68be7027c69945ef8a5618322edc12b0bb5179e0188d4286730fcc19c440184fe33d205dc3f10801008601080ba8337008c0cd41998046066203bc01f00ed033e01880ce819b00c406640bf804202fa043c02f010d02160178084811300bc04441ad806606b20d7c033035d0a9601282a4817b008405e42b9806a0ae215dc03505750ade01a82b6895318c425445918c2216422e5c6110c0d171e30885ca8aff186c2bf45758c3615d22d0c5c70b4117562fa85d48b0f17d42c345dd8c2617ba2d3c61d0b4d172630e85f88b8b17142e445cf8b8a179a2cbc5c50bb9164e2e285ce8acb17cc2cb455f8be6164a2aac6210aa912a630a84a88887183c22140498aca01222abc55f0091000e2ab80028aab1554001440387e2100a2a0c52b0a8116ee26f85ba88330fdc20c4413867e104a18cc4730631104629484108a8f14ac2a3435d8a520d72593c52b1a15088601e8220964b14b46784b1f80523382571c02919c52b7e0318078836300ec0d841b7807606da164c03d05910b1e01e82c68a8b14ac2a245498a5615220cfc02b033d14de294853683270fec0c942a187f20a82063c029018d024601b8090883b0fdc20e40db8072036a06ec03901b9037e01c80de812700dc049408d806e0232047c037011d01ee013807a80fb009c03e40d980720362205c3f50815106e1fb841a882f0fdc20b419d805606720d2c02b0349068e01581a2856300b415842558a5a095212bc52d04ad096e296825a881b0fd420645358a5214d2299c5290a651026237840894bb00ec6844a3d805a339a2a1c449088a150a398c52b0a87140c2a146e781962fca0f4c71703d11b861128c7a86c30234035806d80da117a1afc35f06c2007236cc6d9187e0f7462046d987c60f8464f46a588b2115c0398d008d43136c217851c83b3119c0cb81d88d1f00f41c545b9876616e233bc5070ce71374290465386b20db22dcc3c113a5149e26e836c8a4b149425585268b5f2d3c5e28129189116ae08e81291649105607d852088271224178832e8367137428e404b836600b42048029009600240158411082a16ac26f823b0b76085c0f584bb0362097c28f8aaf083e16bc2a085b90826181435082830d751816143827f0dd916e633d867304fe19fa2d7c5af08d6104c0e482450b7216fc31886130c4618143298d230d61194e69186e50e7e17fe1f9847f09fe194a209c46b0de61a9436c86f707e2134c0d5847f09fe104c66d85fe8b5f1a3c33d86730cfe0fcc23f84ff0356072c51e45ab882206cc20a85af0a8216ac34f86c30dae072c33b86230c6216e467b86be8cef00b420486cb0cc3134c23185308b5710442a081b3082a16bc016840909aa16ac23586610d621bcc3a482870b462b52330c411036610542d785ab032e11ac26a86770d4a07243304677836616bc0e3819708d61354330ca5d03b116ae3398541082a16ac33f82870d3516ae20a85aa8ca706ac20945af8dce1b0c137867e8abb15742dc45ab89aa00b420486730cfe1a3456a84630b47336c2dc4415882a137c0f985ba882b012c00481b1155e00ac013802d0812150456f84150b4609bc34f86d70d9e0a340d58c5903aa2cf22d1c029005619cc34d86770d1e0a340d58c5904122eb220ac04b001206c4015802d082a2b8c27d85ab0d3e1b2c3678481038e0a341f881ab18e631641ff84130b46078a2d5c04b001206c4014802b0b561ac439f828d035631646368bad040e0a4c63145ab88d6012c00481b100a2001c0cb85af01b216ac147828d0cc116ae0f684d5005631645f282270b56082a2d7c04b001206c429f85ae8b571b842d545af805631642a6865303561abc2d7863a8ca71cc42d7865295c700a4013802b0d761b5c3a48751032e06ac62c8c57174a2cd4145866f0cba048c0948c151862057c14a8be1044a315220ac02b0ce61a6c33b868d0d1e120414684fb09aa118c0d58c59082a14c256fc6e50d7e1a8433d8463032e071c13781d904de134c2318a5d8b421b862e3862f0a6116be0c08a5c882b)) (q (ReplayFast.packedGroup 6 0xf0c4ea4e1982da05a403480909c2f0bbc303483790960f0441b4e1584a2117a6e0c33f1b812f7e239833f17bd384e19f8e1185e20c5258cc12f1631383e016802b081911f61f9847d05de1772661ccc3081526ee21089ba9c1b35941964e0b80ea2d3a704c12316650e7616a839c9c0f141420b42eb85d6177259ac46909062cd2702c4830bb9107601d803d0839380617683048c4f0fcc700401b8032006c3134e038b7a0e8c21e86189c0313f430c4dff8bd617c430c85c3087e09326fec33d17bf0bc418b41db80ea11b40ed4bd997822d2c0948c4296df2f7c0ac8b6e96d704bc6214b5d96ba2f640ac8b6a96bb050c0a38b5c872b0fcc27f81ab072937ee17683a29bf3019403c4df79772307c0918b449beb01c403183169be700e401b816c9be337b4173819d081537b60ce840c9b830bc423984131aca0c5a221c2ed088617742e185ed0be916c611681e30b4a16c26b6c4ab1ad9036e05480da9b7f072c23f8da89b6311c42a284ab0a69182623283f1032e071c13686090b3232e2673c1ab19ce10842ff45d18902072c14385dd0b7e17b42e8824c967301d41368b389aeb0d3402b4d7183de09846b8440389ae16fc2de84bd0b4e100c289820a8bcb03d42f24d578866355a19bc2d9066d33ae16e8dec81a70144069439983e20e6265dc03919751e1604c8dbe85730b5c15c40cd81d203322f3c1b91b6103ae07980ea8adb02542b642f385ce37020ccc1b903310a9e17982a68a6f11bc29b44f781c6179a19cc4f70671185e6ba878488231124208422185be08822d6c02b19d50e660e4828304890e5630b85ad0459011e1ca804707310c761bb83d1063a0e1e1c38396863b0ddc18e82b68ac300c407485609bdf136c205406d81222c14036433787a20c8419b4ded838603d42b04deb861e357a037c07100de117a6f4c01b033d379e24482f108e6117a181c46905da0c0a65dc0f900ad08c60f882311976091261fc52d187d37962398361082512a65e381ed0951378e25884b90a4137861fc83f7098612dc1c48ddf85c20b1a6eecddd10820eec41d4ddd877e0f0c4e64ddb885614926ecc2690f65375e68084dd053e13240fc801c9bab12e4258851c873b34642f1839c9ba712ac1b64dd180b637423c5c4770f15374604a80769b7f017c6df4dcf8a220e7a6e6c207046d033e0678dcb86620aea0fbc1f719d1372600880789b8f0b8c1644dc5909621242a588469a77057c69d4671812a021203dc06100f519be338866f00ad370e003800d00ad0016002800b00ad019e1098b1e80cb0194033845e8bcb0e7c2f282369b83101c1584dbf863e02123b2c14b1ab90ae614e840f057115961d3861a88731d941e0876e83bf11bc37a40cd86fa03320ebc1d70872077a0d7c565035d353601180e900620b746a64dbd86b2149a582c06b0121176e2ed8b0502422c32538ca71025a048450b4dbb86fa299a1eac3d5160136e60348d009b6f0f545754db5812e29026d9c4c3095e36b6151836c9553081407680208e0736b43818aa89b6308240cc4daf80c20232538ca71023e28826d6c1c1037a2a5a54fc02500462a7a6d5c09b013e28a210ac2151b2d36a62ee85bf049503ae07280eb14c63694529457b819a15ec1cb4da78bc60e7a6d2c0f70152031a6d1cacf0a2e2bfa545c3ff1515368607280cc9b3f00d40188a5e9b3b0f8454a4d9b896e130c1c64d999b3214442898acc9b332b4428a8b009b2b2bec1ef8afe8c8319046ca444188820e8a6cbc3f507f6068a51ec6111479365654783dd152119061f083e315ed18fe31f864100ad364e18585c585ca0ac2152c0490b8a0a926c8c30d06cd2b2654c83ff1591363e219849a9b1b12dc25782e90a3925f626b83ff0415171e1de83b312f90e1e2e385e2870b0e141c384c88c23138c3084d8b83f2073c12a4d8983621072153c47306920a9c18a4d87892e124c22f4d7f807200dc0b74d758c4a1e446ba87890c771e0431d8d7f0f1d18ee31d863d1b060d3466a8d85893214926c1c3ed0306015c2198d8185321492603c2f1067e301a6bfc54b0f1935f6242842b09351a8628386a089cb0db4188836a84f311c413c84e49af710cc02b4d7986960e940c083ee9aef09dc1ae4d758a9e15343c6878f04ee344626c835c891f123c6884d7381f6037a6a2c5611a8932f626e86108f17139c65e478188e233ca29bc427090a126a267c4cb099e1e246b9878b09a6135c3c78781074e09ec29b4d739ae61e3c23a84cf19e61e226b9c4cd0f1a13543c08d6b885e35aa267c4cf0f1e134c3c583b30f2213343c6850309aa1e04265823b085e147a267c3b30f2235cc22284750f16133c398878c9ae735cc3c684d11ae935ce6b98d7599f21e026b9c3b30f22140c26b86a10f1535c60e482449adf0abc2044189831206c2189c33d062535b625d82189ad708ec2924d578096015a069c0170022034c6ab4d6981ba359e05a80b30991359603080789ac7164c2b8458383f2073c12d44e989d21032198c5930b050cae19583309ac312ac25c836a9abf018c03d4ccb80de04522b6c05b010a01dc2b4856c81af0d7c6ab838901ae332a68ec02d1a39357602f808495fb0b6457e4d5b95e22aec2078b009ab3281421089fa9aaf0d7c1c641e5839607922fcc2df0bf106660c381989aab00b401383148267) (ReplayFast.packedGroup 6 0x13d617884f4931f12146c4460787e2181a4c3c1070495123613a825a858b123416282eb02ca0cca4b1c6f70192258a0bdc0f3013e05ea303c4670c0d25fe1428248927b22f414188c89203072c702460383e2180c67b4875892a117a412c2c307251be613a82568def1be437b83c510491bde37b86f98a8e265a37bc6f7077a25fa37bcb99132e1be44ca86f709ba152c4c946f78dee1be643a8781130d1bde4ca8b99132e152c37b850713251bde43a8987132a2e644cb86f70df2152c4c981810a420fb411e8d7490eb274c4ca8b99132e153c4c984d906ba17ac12f887512021a844c784d70a0e19dc28e8233127a107c0f6858093a715345cc8996936b0d141f649b1857e0caa4d6c013002e046a4d0c18f0361037e06f80d90a0e359a299c47109b214ca48bc0fd15c5243e21081ab167d0c76167831c910f348c13781971c7218a2418c5bf0b82174c2c38131821638041ec81308fc711bc2138cc28faf0bb42ee46f582522daa19bc099066d034e02680d28bf711cc70945f188ce34ba2f5c47119f112a626a84a88b4700f46eb458188ce34bc0cb85fa8807168c201457b84c6099c434455f83e238c4189453d839633ec18944178502201a1a7c46f084e0b0628684851a66126c20b82c1069d10fe2f585f10c32170c21f824a89eb0cfc19444cb84c2229223ac4751c1d102e03a8888880707c41408c56867309fc457424d85020932189c1f115650bde0e5824485d714347224247853e0ac2117c48905ed08b6074857a841b13ac1b3836b055608320efc46905d5073671c85bc833700e406a8d7481931f5c2a5854f01921f740e681df03350836062805683bf11cc2df83bd1a4a278c1e089d309120cfc68d8338839b153c3eb854b01921f740cd854f0fae152c06487dd136217042ad889504ce07320cdce33112903260ef854b0fae03240cd41df8a961f5c2be80c981921f5c2a58267110e032413387d70a961602064c7d70a9603242be819b868a341c1e2876c819303240cd81df069611cc106848905e21bd46aa83a506263834155803d19be38dc0c1829a841b077c3eb80c908160e9426541df8a961f5c66481df068a157c3eb854b1992077c1a285c10ab607341f68181078a20c20efc54b0b0217042ad853d066a0fb40c081cd1c8103263eb854b03be1df42a587d703be1e7411a8659050613d40f88399080616f41de87e31a721f4c237822f0afa03241a286f507da0e2c0c18cde83bf077c27a82830a961f5c116823509a233241d281f10b7a169c69c822f0192083405c8dc1048d077e2a587d7045a077c2c08887868a157a0efc1f109ea0a0c11a854b0fae134466485bd1a7208bc06485a7041a02e42e0855b0806091c1a281cd0e1e1c344da81df08620fb41abc18300ad091e1aa840a845b0a0c0f88357048e17042ad822d068a0f9c43383a5039a243a3ebc19b0d0f138c1ae419b8a9e066a105c221071d066e0cd825f0a96082c44a87dd073216fc2e08d250ab60f044e983bd13c607344d88d17083e0ce619f82f10912301c19489ff05660ce22afc3ed03020f143fc420b84161a1c2af468b9856145460d4687868a0a5c1f6455f8a96066c141855f04be0e64664877c8abf102c2a585810afa132c1d2855e8b030f04443457d87821f222afc54b0a7a0cd41f68181052a01f47208075169a14545a1453d8b7e174c1e089a105da01d4236830489970d6427583e906d60d9c0c08183018603641c5838d0a1a0882205c54b1a590d5e085879c86ab0d641c5838d09561434110836c845b0f0448b420b8336390a0e6c10b05da37fc25183a28337153c12f827b0336132c24e84d11c3a0e9c6d4419b84be153c13d8781158a128c6d48235050613d40f884710c22138c20587770d161a1c43f835706aa0d4c08582470b7a169c69c820d041608bc1168187037214f41e284f70b0215f42af8555033607342328442881708d4251854f050613d40f881c9073216fc2de84031a4a169c69c820b045e06540648353135a0bb42368dff0bba1f5c23d840b084e1f624d6c9a51356102c20f8427135a0ce4159838a9bff07242368dfe9b5307c43cb88630c22042c0e4890b05da11b429e8da89bff14f42214ac583e213d4141854f04f61e047248611158a1ddc43f810b1bfd2b1611a84f504be07c414183990b7a2b1430c4e498f2e18440858dff1215391e0858dfa9bff37fc6fd4e45858a0e4a201c19708ce100a68bc4891a2d3326141810b1991390e120827c9c8320c41e689a09c7f143416083889c7b35d41f6442d885a143424282c1082d0fae1a583ea994332840968b529c7703dc06e4e2b83961cf270dc4891bc9380e2868e1a849b07c40868e2b1c06093239ec5a304891ce639e854b0e7138e62d3820a9c6f08e402b4e35807200dc0b34d4f9a9e18a2719c267073138c60d585bd1a7208b2717c0170225345e19f8d16888311044c54e2d89ea06ac2ff851304592b161498ac48883152c4c6424d88820932715c28103e204346ff41d98b360762714c27b19ad16a60cb8d2f0b52083a713c1970805389666785f69c0b0bbc7024cc588de3312711c3bd107938860e5824a9be337c470780569b7f0fcc6df4e1f8a16132270ec4710a65087e0158029043d036e07b80da9c370b146c44d599ab22802706c33f1c1a2f7a41bc837078a))) (q (q (ReplayFast.packedGroup 6 0x1d2c31982250446296401c80f7035218cc3a583f707f606dc50684c5132612dc25782971c7a147c5408b3f07c22aea51fc197140528ee1158a5a941b2b441118abe94072a641118a5d152d1d2e0d48a8b0e9606a414b89691b32126432083ed12b52406480862a8e9706a425b84af0a4212bc223853512d60fd40d484c507f625a43a58871033e09bc10c88f8937700a41fd83f900d202ac00e49af821a042c3b7489f91ce065c42e47538ea609c4131899c8ea71fb413287b889972b5c4ce84cb12651bbe52c8a67081e297a319c63303522a2a319c1a907ee1bbc3198ac70a2a2baa3a5cac10a2a2b82377c3f707f606dc55846bd84fe1bdc0d588cc8c6b16c43bf4633941a25a40d588ec835313140d4829308b2111c227825509360a64257835d096e147411984c307ea0fdc319836d153a18d41a6834909e21af444f897f137601d42d88a208d7b3674580463594ba33b401e89ae8c6706a4223844f0936297426183f507ee0fe425782e50bb20ac41b58d1719da0b1c4d745618ac22a3216dc4c3095e33b41b542d185a20b7416d8af685a32bf458042cf85a20b3c58045d987ea0fe46c945619502103c54a455395da0ffc55043758dde1d4c0d586bc8677280c54a4339821e044468042b5888e33ca114c339120d06a62ec83cf0676143c1fb83fb036e107c22384af093206a411e8293147506a625b844f08ae130c1fa83f7007200dc01e86350dde1d2c3a9832d071e1c6c39682b515de2adc51f8af114be0b640d4809906ea1584114863309a6154a4d7c3f700721bbc3a986bd1b3606ac3968abb14b20df455b45d986760fdc1fd81b70476365c4d784990bb128ee29a8d56935f0fd41fb8a0113f6238c4ad892b03562a5c0cb88968bbf12dc25785de8bb30a64320433b87ee0fd44d7843500aa0a4c11f85eb05c60b2c55983fb036e1164262819f0532190412a833b0b6222943bf826b10f516c62d8899d04e61ee219dca9f150a2b8456e8a9b155a2b64079809f006606e402485d90b2e0c7c19d8a3b1aca2ad22d8c26904ce1fb2278c1e5112e28044c688e312b613c40f881c908fe06ac13f85b0969b17c47128d709493001403c4a47949204a408f8a46913f0fd41fb889f11312cfe1fa83f71ab126ee1fa83f7137626da56dc447089e126a56bcd4904de09a44834ab387ea0fdc5594ac589ca0ac255aca2115ae0c0456e4ab385ce10d2524cadb14912a7626184af00fa0c3c6c84a8b896e12bc290430d861a0ac24dfca9707fe2ad24ddc9bb137d227e4518421113d28161d282b094072a2c53f49fd87ea0fec0cf49f9898612bc1b549e1816236e24e8c7590eba154439d49af85d21c5a4c4c98907c60f84657498998a20f74627497f8fd61f9421087e692af0bb430449279a9e14c246fc489007a00dc1788d1e8917122c284841c917b10ac7034893807200f41c9484787a231123edc0a919e91cd639a828f051a201239ac8bd0522206a37cc1f30df1157e1338c4883c711fc0f144a78392099c723846d0946110a24fc129168d10ee0468baf19a10e862a681e486e30f4c5a642c984fe23b213dc2e105910916065823083cf13fc2af41e583ce26240f28a03048a224c0e4825f0fb6042c13d892703de092c2df859d0c22076c4d7424583ca1a1c50141e59126151c50281e7131209142ad83a10782274424f843b05da26bc46f828706e216fc2d281e500fe104a24fc46b04d207241d1849f094e14fc39e44378946127425084a5086d1cce0e5897e8e2f0fdc1fa843489db11a4700448f8c5612f42f842458b82079c4c488df12ae07c413f824511250e860f3898902161f6a0f1c27f062606ac38b81e2839b07bc693826509aa07320f3c1e70742336c247892703ce0e8446f895713fa06ac2c181b7167e224c2768c6c891f123c4fc81e70742160c59f889304ae07cc0d18927032e317c276c26d0fb5123e0f383a10e6a1ccc12b81f30b06095c12c84b3097607ec226845503a237b46c4829f00390e86247862b0b4a2cfc44988df038e0e845028d2912ae27f40d5847f03c5123e13a892704ee2b1450143a192ae079c46f848103f209dc5018893038e09d449384d508d61f6c0f683c1178e2744315862909120e844fe83bd1c0627820fcc1f9039e09721d0c3f319c20e842ee42c589660d720f3c1e7140a0414449852d193e280c23582c5135e1f6c423824f04ea249c54e8d230c56188c2f4848f095612e4276448f993e280c449846b1566123c1d182ef13a113b62648cdd09da142c4fe89e112ae0fcc1a984a8908f327c50188930fb609cc59f87350e66362c4238b6b03e62f844ab88df186233744fe81b718e52dae4238d8b16d611dc1578dec908f13ac2738b6a858b079c5028c9f05fa2cfc44987db1abe0eb470541e799fe0f1442383bd13c20f044e881e71b821f6c59f8893135e357c70541e7967e0eb41788359058a27f44ab8d170826107c03f81e711bd2dae4fc8d8b167e224c49381a304de065c62f4a9d924e2cfc44983fb07ea068c4fc819715392cfe46f8957051a18945024ac589aa338c4494ab386a62784251861311be385c4e845ef890e17ba4e9c469178d265e25d854480c7018c00e4245839235c4122892704be09a4275835d1405083e0ca80b9041d26560b4806902d9264e275802b005208721ecc3d9194d) (ReplayFast.packedGroup 6 0x195c064864280ff0dd403f85d913f101fe1ba830d07ee0c6c110807f005a028401c80a901121a92050c37507ee0c6c11083f507f20b94158834b14be130c25b838f07621f32043c3f7063608841918a8c810b011c1ba808501422a3404383f7044201fc2278457065d021e1fa83f9151a0b7c04340a186ea0fd41fc80a105ca176418682b105fa02f4513856d026a159a05ec3f507f20b9415883f7067e0882050c375005a0fd41fb8adb05ce02f401e80a0817b115c227807f065a0fd41ba8adb05ce00b41fb86490143177c21a4085808e0dd4227844707a214c4246849b010a0fd41fc82e505620bf42b68135056600b465d82e51b360fd41fc82b1061a176422380d71bfa0ad2044cab1096e130c1c44085861a0b9403f802d0142285c02f857101120104042856f0afe033450a80390d4a1acc0548a1f01da284a044c30d0112297450e81e11449028618682b3096e113c22b84c30642057c50a839306660e0c3e04089861a01fc0168a170ae2017c044856f0aea15fc0668a1500721a9405080a9017a284a2b8c15114490c861fa83f905ca0ac418685d9088e15c46fe83208ae3176406b40cd814e033451545678696035e06b81848a630fd41fc8a8f05ca021e18682b114320bf402d809500ee159c2b5808714ba2a040f08a8687a3011c19a84570566113c03f832d07a20dd454982b307ea0fe429882e705620e9432087c28a630fdc54d87c487a30cd41ba833d889e111c246849a866f152c3e34321896e130c1c48ab1056b297c3e040d395fe0df453240bb84d214c2023c375056a011c05d8a93061a0d8c52d40bb9432291c1b18a92808f0ad41ba804701a60d8c1ba807f01a60c8405d8297066e04940918a20866f284c0938a4c86431764227845707ee165a05dc37501a6176453b807f14ea0c7c53a845706ea1764227832d14ee29e425b84c307a20e241bb80ba81a7034c17382e515b5034e1fa83f90562035c1fb80d3044200b465d833700ae366c53d8af315fe29941be832102161bc206bc02d09860fd41fc8055009a15c415840d387ea0fe422b844f00fe034c19682e517be0ac2069c45908ae01cc01684b707ea111c1fb83fb07f200f416f85f90d4a0ac418b833d01a6035c0c2404780fe0dd4227845707ee0c340238597865e0882023c2b5008d15c61068336891b0b9c54f4337898612bc155836b01fa370c063432188b21314246404788ae0dd4186844f00fe0cb419084b709862a5c1b1838914f60cdc17e8af315f60dd41fa83f905620b9c0a987850ade178457f83f507ee0ddc1e889c5138e011c2108b02866f130c25b83890ae22bbc57887650bae0cda2b8cafb02a61e142b88597066e2bfa54bc375061a296e22784471532126a3b2c0991aba1d9409a80db14c90c86186832114ee0a5c56e812514a20d8c57d432187ee0c6c110831f00fa0c44579430d87ea0fe4172830c856b2a5c15a832093870a1c0d442b5898612bc1b5807f06ea113c22b83f70bb20cbc1108a5b06ea0fdc11084c3096e0e245588a5f0bb200b405d8713096e113c22385490352153c4e48d8f0bbd02ee1ba85d913860ad422c84c5139602ec135825f04aa25d252fcab306ee0dec52f4ab395e20e0c5314ab181f234ea05dc44f07ea111c4e289cb08c6134c298862b097a346c05d432180fe0dd425b844f08ae130c1fb8aad065e2a3c1108321151a2a44320838906ee0fb44e14aad8bb22a4a54fc4b70e2e0a643394a9b94ba158254cc4c307ea0fe425782e715892a5e1ba836300fe12dc227845709860fd41fb83f915262a6407e82e505622a6c19e8333152e0e342fc4a9b87ea0fe417282b1096e37841a585451a7d2a6622b836300fe113c1fb832f0442296c26184b707ee08841c480ab005a0fd422383fb07f22bfc5798377138e1c4c6808df505620b9c581840f036e2af254bc15f0309296e190832315dd292e0dd85e4947f12dc2618892941b00dc6854a039a9a369a4ddc0fd030923a60548d00913f0c3c03e484d898612bc1b3474b806e26ea13dc3f707f209ea35ec88b00ea2692031c3fb07f2009c0314633896e147e227854889e305945d741bd806606f42ab419983aa06621bacae7096e113c164c5490a7e06a61fd82c907ea068c3a5863307ee06dc0d48a97109a090413f889f045106a61fd82c907ea068c3a586330352088c54c851f07ee0dd4278874b0c66116426286bd035609743a88338909b0fdc1fd81b705920fd40d184f10e9618cc0d48459098a2aac54b822514b200e4426825d1b4a0ce452582070dad2136114884d032e21ea426c99104fe239a28fc89f115d13c6319874b09e20a2c16488af0c661d2c278828b07f60b241fa81a30352227c50144f187f60b241fa863303461d2c0d48813109a28fc3fd42c993fa11643198be107ee0fec0db81a9098a1d2c257821d05922aac35e822b14b602a407b80dd09e219dc47644f187ee0fec0db81a905922aac1ba84c5132612bc10e86330e9608ac52d80f7043211645f0851f0a1e126414b8e3d0c8213c2164c1a90c661d2c25784c5043a11645f083f707f606dc112822314b202a407b80dd0cee0b2428a8aba85930b244cd451f88b22f8428f81a90c661d2c1fb83fb036e283425b83f5095e2aac35e88e911ce108429188ec8a3f12bc0d484c5043208741fb83fb036e)) (q (ReplayFast.packedGroup 6 0x19c24c8d9b04f6011c02080450086007c02e829915222a042b08a8d053a0df415d80cf0b9a00040d7405d8092011c14c8a548093019c02e8a5d096e126425785231b3609ec4fe8d9907ea0fdc4ae896112a2012416d405d94ba12646cd827b013627f425b84af0a460fd41fb808f14c6299c377809500b9023e25b84af0a46025c047409b94ba0ad204bc01f05460fd41138ab7157e26fc1be851713cd023e56682271575019e0478067013a011c5478a6114ba2ae414c8acb044e2b2c57b84b7088e12bc14b86330a4214d40d485150742259a04ac01f05460ffc4df8ac9044e295a047c4b709860e34023801f0546130c257809b011e027c04b809514a9027e54883e515fd025e1e780470082011400f8097151a126452e829d06fa15841c382ba812f007c15184c3095e02561f28366811f026c1e78067012a0274023844f08ae2a3c5308aef14822bdc52e837d012e0ca4047409795721164262816115d2097453b822b126e042c3d2408f808a025c0478a7681370f3c0338095013a011400f82a3098612bc13d8a6114822bdc04b8a770e960db204bc37b014e053c11640779b3609ea033c4b7089e0b2451240619b66007a023c045003e026c04b80611b56284424c8a5d146228740238a27053a103c0338a1500ee285c0538137013e0aec1988da0813f011c513837d145501de00f8047144e0a743a58a1302860e0c6e584f680cf026c0308dab093228c404b8a1114ba28740238a27081e01dc01b89e100cd01de00f83f507ee00ac39f83ff1435019e030809b012e284452e8a1d1b5612645188047144e103c00f89fd14360ffc25b844f08b213141fa83f7144a097437b854913862392030ca9d1aca0c8202ec5171411016e00f82a31099011e192804680b3130c1b74049803e0a8c2a9840f137d011e1fb83f91bbd00d614e82b6803f011c1ba83f507f2007c2ec803505ce0ac41b182fd0622012402c83d114a604a4515404986ea007c2ec803505ce012402381710c821c5c06b802d0c9a335202cca2902522942024c4b70acd00d61ba801f0bb22b6a00fc047098612bc030836b006a28bc08f812d14f62b9403380c1006a011c02c817502ee05cc26184af06ea0dac1fb801f023e2bfc5818acf14f60b7428b81c30e962914017805b19d6012468c856f0b9e16d4338839b046e0c6c0ff82211b4a034a02cc035098612bc1b5804700b2007c04d811f025a2bfc53d8ae501e61d2c0338a45159e00bc0608b0305ba145c0e1856280b301845174035806a126404f806107ea0fdc52e805d007200f451f86550ca2192c37782db06fa108c02c8a2680bb29741ba803505ca0fd41fc82b100c200b40668a2f00b32974023809f01e60fd41fc8375006a0b9415882fd098612bc1b583f7003e026c02c8d9b0bf20b3c1cf85570ad201dc6e8805d148a1d2c53d4059808e026c00f80f306ea00b42b8805900ee15a45818abd05ba06f2066c4c307ea0fec381820d0345030624c8034813f00d424c84c3095e0dd401a82e506d60fd41fc82b105fa01845158047013603342b4809f003e2c0452e82cf1ab62aec06081bc819b01dc6e8805d14861d2c53c40c194560fdc0758393042608545708aa503aa1de204fc3f507f20dd417282b105fa011c1fb8221019a0c6c52181470ad900d657f804715f6027c1ba83f507f2111c0308457062e0ac416f82cb13f2365407980c1072e178c2f0858b01c205e45178af3003e047c096803514f62b9468c806703862b3a0bcc09f02f903861ba83f507f2111c22b831705620b9c58140c1808e2bec1ba83f507f2111c0308457062e0ac416f82e7059601544fc8b030182070c56783f707f608540db870281830dcc0708d9507ea0fec060801f067a08540d18a1f03fe145c2f240e19b3e02a406e40c181e6027c6ca8d190bc6373a030c04706ea0c340608321006e00b40308dc91a01030626184af06d62b7c06080e10ad6011c109817914f6048457241798ad608542618375061a123416880471b2a00b40e0817901ca00e4106807c82f30dd41868215008e05e452e87030aea00dc03d82ab19d915d651b85751471070653e8a7914da03cc0e0857514ba29ba2bac023006635122b8c03911d115ae2468375061a011c03e8b0305fa368c57d85f315fd03866e480c681830dd4186848d05a2011c6ca802d09860fd41fd83f9095e015402680e1056208341b580c11b4a2c9c0d18b031b462bfc5538a0314c9159e33987168a63135c2d4448d95fe011c1fa83f906ea0b9c15882fd061a2bec1e8c7170a1e17ca167c2cf15e20b7457a40e581e60394531439f806a00cc55b40d381a62bca1c9c0f301e303c4566433d8046007c50d4179805e011c1ba83f7027205e42c4858d0ad6357418d8221067a34640118aa30f0a2a8219eca5d0e050c8604f8db485b72c046dd8af4856b2aac51d8ac685671e9406487b0810b130c2628adf016d011e0238375010a28d45568adb07ea0fe417382b105fa1c5c2878a3d151e00dc25b8447095e2a44320852105b20b6c6ab831101c228641cf809d1a61035e1fa83f905ce2812066c325044102160428374817b0f740f240a181f20612042c33d0bb22914172802d09861764257836b01fa0212043c54f0f99021601b805680ff0a64290404786ea011c042808706ea01fc19e40898c8e) (q (ReplayFast.packedGroup 6 0x168a158c0071b05091e0038c30845b001c1af421f800e34aa10ec0071a05086e003835a8433001c6724213800e337a00ec007003907ae296811683cf24f41468287127d078e2958e1e82f70b640bd409d83de02720ecc4d5110d07062338530808f072402340bb88d602ea052c27f03cd00860718020813f029404f4035859a00d20dec4eb043506be2758c3e835b13ac10c40cf86b2033a0bcc4ff19cd05d626b85808043028c010417384e609bc3cf4119820e1cca06bcb33189e0c0462540cf807a00e4283838e819b345c19f82f109120fe41fb801f1b8e0a8c1968daf0bf5029e0038d17067e122417883291bca0b8c66f84af098612dc38b84150719027e0928aa880bf13ac10e405d800e335202bc31b076220da029c00719a501461ac85070711012e0038356808b141c0d940198702343200ac0150032046a015c84b10320a0c4114029800e015a013c46f085e37ba004c0070072187a003c007001207ac4c984eb0526087a004c027001200ac26984630052151c35d860503961cf4135865c804f009c01485470e0100b62ff8d35062500ae0138007005600b4022805d0de5011602f8009000e00ac016804509d21a3413486e5062607c413f85bf0b7a349469c805100961d0a028c6e50052014402981191c5a34a439f4045808a11bc3464045801209a4022809f00be072c004846f0e861b9426681f104fe1cf204fc0290a8611bc3a4405f800e00ac01686b100bb11bc27440458012001c015802d08c213a402e402782f2001a004c04500121c3435b80070d2e05e437e86e90cb2071c13381db0aba0c4a004c04500521d7400384eb02e611cc025805300be0114014875d000e13ac0b9847300961d543a286b7004e00240158d29036e1d3421081790dfa1ba434b80490356243c0ea8c5a80970114025409d89aa0994715409788ba0c5202cc3530745001e02c8045009611cc222802d0812001c01480510012014c0d88aaf0e621aec3ae869b02321c44053875080b3001c028823f012e02740148051004e00ac02987590dda1a6c32e8119013e08d40cb80590e21027e0228029013d017e6948434800f014401486d7019a08fc36986bf001206c434f800700be34a45cc86cf01ba06ac06786cb08de383a067c05307fa108421a8bef0dc21b7a066c0290a821b5a053c1c708fe06ba04bc0970a89027e06789d080bf12ac01485450dad01260e581e2808b025c2a280290bd61b5c34d86110e22197402280290e92065c23386bb038e1e0439d8027005601d41368b3903ba09dc2cf87010b0e175409840298052029c34b8049077a1ca2024c0a70052012438682ed013a1d1435b848101ae03343048658809300a4239804b019e027a014c04900be00a431c81750d26153c3c0868882eb029c0ba846507e21204688825f04ee19fc0e5844280bf00a40e38045014e138c024846d035a193c3c0835d00ea1cbc12f82770b0a017a024c6110f0201220d6c46707e2138c01481c70902014402981bd0bd60d74176863f04be09dc2ee86450b7e06b20dec46707e2138c01481c7090206f417685dd0bda129c2f58d770d8506f62408956835b0a1c56a4029805200b43c086af0a9e1ad46de83af0d5505de1038b42814f029c275854b035a035c1de8724814f152c0538029005a02740de86b51b7a05da0dec54b005200b40de86d31b7a0ef436441bd8a9611a4014802d037a1a3434983f11b7a149c342863906a213e4254867a837b12042a58029005a071c0d787431b7a0ef438f41af84de11a41f88197037a1014691862b0b3a06bc2ee41bd8b9218a469141af85fe07720bbc3bd0d55034e24288bc814f034c297854b02ee012c05340d381a6152c05381ad8b7608ec0c3c4bb0ce5034e0698009036214bc015802d030e2abc204804b08e61aa436387070e120a340cb81ab18b1061e2a580a78e16033c05340d38a5e061c2a580d3013d061e297804b08e61b720bcc029005613ac13a8cc682ef11cc34141758d2e01143464173805600b423b840c82e3348c356840482c31414215851c81d713ec30140e18a2a144c65840d7805200b432940d38e16033e1d28318819b13ac27186d4818325f420240a78c22027e04f854b0a9e1cda04fc1e50a9a1d5204ec02b005a139c237840c81370fc469b4097805200b404ac4ab0109023e5d08b3102463042042c4b906d90206263836c80ef30346a88bdc80cf2e8c7048c1280c72c345ce811f1721017e37980450df90176231846b0d19016603a8b3680930ecc38240478be209840ec404589c211d2020c041008719a41e3866680830f2c1e68712807f0b7c123400381921eaa000c003000200fc53080991aca28ca01fc001113e2994001c0610006000401f8dc901fa13141fa83fb095e031c0cf8297043100fe14c80038002011c0228047009229a405380011b92011c534800107ea0fec0208a3500be067c24c8a7f14ba01dc00f8047151a0a7454a803f008600945408561030e000c2aa85930b2a0ae404081ac80930004023801f05460fd41fb83fb00922a3c02c8063007600f40cf8499067615843a04059803e011c0008049151e37ac05582a3095e0162024c001008e026451a80410e960212022ca8f0132359451a4041804e0fec1fc8a0c8003011c024800114ba0a6452a8a8104562a1a000ca5d0092) (ReplayFast.packedGroup 6 0x1de09f807680370fe400d4207829a302a03bc07708be2d940ab8bcc8047008c1ff82d705490516102820717c504fe22f813f028a05045ac42e78382230214fc2e7053e00fc21482c6894f00f416fc2df0051037605880dc863f0f5c18f449f897e12d41718388863f0f4c57c4035863e1e146b18034891b2cc40938c10841308141048c5c837f06fc6e6447799a2007223ac76b00ea1fda232c063025a176a230c125024e2c1a031c6d100c504fe5e98c0d027e2d9a22fc45f02a204ec0a68b5a88bf01dc09c813716bd11764e7897711aa02944a541f383e611742f587b688bb07cc25d89970f72152c26f87b4888b0aa400e44398aa21faa21ac2870f0510ae215828505021e0a215c76104fe1d8a126c50106a60932073c0e70146081405f42f3880e37a417941918992064422f4373972630340948b2083fb004c0fe436f86e60dba213c3d707b6303a211c9af1055105e0f781f111f10dae02a80c706d510561de87cc881f0ef446c439b87660e6a206cde306d90c066138c2906022c821b7c36f10f50ff6091811f173d040e0bf8102821b043408487b287970f2c1fe884b077e2792202c40518760f7461c440587c60f8464741918322074c0fec01103f90ff61e28e2287b30f1421c435f877a0f043e0434186822cb461e812f173d0d061af812b06810ede1468616805700ac14483b683bb07541ff81dc87a3141c68a439784ce0e5a1dbc3b712b50f2e1da83b3075e21021dbc28113190e061c088a7052220221c0c28d051e1ff21b9c37307010c6e18d898d12b609fc471431b86362314146893886370a1c14188b6863305d44a08291102908a64668801051e22c20e0c283082d05d6143827f050a207a060c4d91a2217ac12f822902ea0c6c65e8781038215041e580c110fe22041db831910f90f2e2a0890b12220edc4848319852633320e0c175079607043c0831b1a2217ac18c84d90a820f44290850707b20ff449283af12390ff62f583fd11ea0edc47943fd88f6072423283f104be0e643eb85be87b317ac49583af12410f461498d108797344414981c10bd61e0443184d90a42140c2838869076e21820e0cd1105261504688825f045205d418d80c10f02149433b841f03820e861d983bd11150706688825f045205d418d80c10f0207041cdc3af111d03060f78b4d1ae2107c2df85bd0a4a12f42d38233018104c62c3813082ef04a40bb8b3a872730dc6198207173d0e1e1c383e107b10e1e4238c46800b00146e1811a86370e1c1c9831b0a821f9218dc54103ba05d4114831b0b82161c2df85d30726344412f853308e20e6c67989fa873704c41d589b6826301d42368130872707740ba822906320e4c1cd8781076627da1cdcd1104be14cc1f9847b07660e5c1d5878113550e5e0e4846d08850e4e0e485eb0fc21e641f9847b0c2235c43dd85bf08da1f5a0bac175070f10bc1c38d1082eb344413b81750a820e5c3c08045072626321cbc175072d0e3e49a81ed11f50dd64a081ed120d05d60ba8d1104ee17ac1ba885f03da21aa1bac175083e344413b83190dee0fcc2f5837503da22a447f847f0bfe071c30884670c02182c17688fa86eb344413b83190dee17ac47887a11162184423f893505da0e6a0bac41f1a2209dc18c86f70452097c2f584d906ea1484119838f074233c4478817512750e864548175118d0e3e4358cf110b10dd6688827704be17ac28185070f02171c43d8907071e2632114c5411a2209dc1148374870f0a4c29242298c221e04688825f06320e1c114828705060e8402288b5075e22da1d0c283050e072421788bb117222cc3c183f308f6119c2214229870e344413b83190dee11ec30885eb045223c43d0893505da0e5c1cdc42f127618244584229870e344413b825f0bd60a341cb83bd085e107c2a088c30452231c33b81ed046605d21cbcd1104ee1e0402285c6870f1e042a08d1104ee097c2f58387131a241c4a081ed071e01141c9c3af13050e3e20f842f132205d411983af0cee260a1c3c6110f021504688827704be17ac18c8387129223e43d6896505da11b40f7810b1b7e23021c3c54104fe0e1c02288db075e238a1c3c27f0392150420f842f04521e4446888e7032e17c42cd8cb886eb0dd443d838190e209fc42e43759a2209dc1b9836f86de21aa1b9c2870506215a1b7c28d10b103361a58630814f029c0668e1a86cf317c63f820717790d7e24f8bbc83eb07d40cf435b83060aec6c0435787da0d461a6805d1b0907762a381dd113107a60d5847f0516072c0f881e9197d07761e283b307821fd444882d11109070667f898d112e07240f7826108ce065c2f881c10bee17f466785a10496077409187de868f07ec087825686832e7c0968b0e867b2ef45d8822317550cee11883831a190ce62a889f2813b09fc04e4331884e3312114c22905060a34454432d835a07d40d8432181462aa218dc10b0abd0c66688850508560a4c3064317882636bc5ef431189c60db2186c17f00510a862368075021620c4125421b84360a8217fc5990bd2333c2fa42f18a06148216cc18107da0d0402e42d1868a341a167c52505320fba010c5e7041216442bb8020800f001c2b842cd800e0ce2164c0070bbd0aee0038d7a841b001c106422f800e08ba0cdc00703350ae60038346856f001c6ba42b5800e))))) (q (q (q (ReplayFast.packedGroup 6 0x272206bcc9d06f62fea04dc3f10a8500662a380188117139c662405997c2091c0d74019882a006467f801901ae022c04d8a07112e11ac06b89e5003224ac5e3862b097a0eec4ea852d0352379c0e784731256225c68b841f0be201644fd40d7803233fc04d8a07112e09cc2b489b313ca006409a83ad01ae24ac13a83fd0df1035e1a9827308d213544e983bb0c5618a4311862d0ba617a42c384ed1a8637ec03e8335054604145168b4b16a605ec1bc80d70266186414a80b9040237da04dc01919fe00640cb86f903f2065469f809b074106561d6807d0329065e00c81970222043c69f88df059a03ae296833f1bce01e40e780ea832f0eb46af81958a7e119470583a082e309dc162825682c3065c0eb408b9a7e104c04588df067e09d46c58b25068e3594075c01d0552025a04dc3bd1236278c23984131aca01642fd817113b9016615784e71bd900662bf801900b2079427780eb13ca160c1a985eb013624aa075c01909c638741d5840f09020a1c1de83a108ca1af41cb807d1445026e13181ef09a210fc72389b30756225c0e4824b0b7a169c04d89fb055e1e2c107836880b3030400cc5cf0afe006469e40278a22144c644401980320794277854b099a2794471895b03e2009a016c0c50051009e2c18e2106a616f42e086190ab610f402c401989ba00640b089ff11c225640528313046616fc2928d251a41006600c84dd02c235ac11d8525083e009c23184d30c0200b450088e30bfe256a016c3bd129e23642ff89de804f23744aa802d13ed006626e8161004e27944958a0109aa256c280837511c60c6c0e584f308fe06ac2df85bd0462349400c8626804f13740b0831b01d6009c21781950a4a08cc1bf81cd081d0dfe47a88ab014a2492075c0eb129e236448d89dd08c60272075c4b909f213740b0855911ba25544fb81cb07e606ac075837f0461156625c846319b2333c2ec84f386262b5447a44d389a6156225cc4d509a6248a229c4b908a513be27784f287fb15a46af8b4a86e70dcc1fe8b2d023a2c3a229cb9b1652048c604444b8896114c24d45dd98422ef40918b468b772d045d881231831160e085898c82a3175c606815b179905360a68b7b1806052c616414d82a22da40a68b6288c30f4c230451b87c216ea230c3db07ae3132218c431114a154445144318a9e153445043ff886200a20c5c18b033d0c661ff84608437160c12c81d10435074e1458318831f063c0e945198a36146426445d7829e05545ee45bb87ba303a2c0c3e3185d0ffe1ff826104de20a21cdc61b0b1216ec20a8d3d15be0e6c1398b4b00ea160423245bb879605a420a80a9025516ae2d585d70b75176e6b2816a8bb3103c47145d78b5609c413988628b8f171c2e7c5cf04e609ac43945cf912a099c4c545cd91c6152c47045c992da26cc06489428b8f1f746ec8776805700ac4c68823051e24e2279c4f313c916ee3cb826f0eed16ae44a87dd04da24a22d4c5ab0b5209bc6a545ab925223f413488628b532254130898a8b4715342a789f08b431edc3ce82610ef9167e3f681730efd0b9e3a9890704d624ca114c2e70451166e26f84bb19811666139885e89ef09a427b459784d209bc3c9457192e226f4064894680071edc00187e889f715c442744f989f213ec4a745958a9607922c9c2bb0a3916361a480288b130f4c1ed8c508b03370469f457f8b8e26322aac555131515d62a7876a8ae320a4064881c859b116426282cd04b915be4778747133915762a7855c8adb2f146168123169d15ae4fd898501922552001c0030fd91106220854b0aab1554503455d8aa215722b4c9b300ea225a2b3c50d131d157e3d380c90f65055e0ab85510a9e1fb20abc7e90a9a1faa0a8c15102ae2f52199c489066515764ce893311de25ac5078557846a02922aac0c912b1154e2a6866e8a871984231890083d3020c0f442fb8a9a19320b8c2a302e107f60fe82fa85eb0bd4048453382a62db2298c1c1051a08a222dc44908b60c52282c7cb0f8e1ebc06487a2882f1414535815515110f7e1e287de80af015c41b83b3107505ee1ef817a837f03b40df4375882e0dd20e0c27f038101c6038811a89eb122427a452389aa249a15ac52d0569141609e814914e50a2614882890451140e1da883689ff05b46f980b1003913de3bd877501921dca274c4e907620ecc3e544e98fbe0f043e144e1844a088c5f6439b87420e6c44b41e783ce13844cd827f12d113860f388ec8113022432f435f86be1f541dd87ca88cb26cc1de89a4882b10543ef83af0fa910561d98414825713840958ba302422e5a095c4e102561192270cbc118860474612445f95be117a26cc3470df2031a26bc1f5034912fe60a8258897312e408f811d1615118640887ef04d2202a222c1bb18e10876130889c80cf11840334097889a025a0fac1f519d1086e10e8445043511de6c5834708ed07d60fa821688cb049460940a9815238ea19dc4ff03560cea230c5ab172e047c589406388ca018c2308b19171512e658e8129171d12d63f487b504ca1e6a254cc5316aa04b4652445f8952117c5d144a997b204b40958b1288bf1bd4599442997e231fc1158c6087ff1fc413287f88437086c00e42d7802638ba152c2a5190e2ffc1138c74854b0a945fa822317d50a96112822b18cd04fe112822b18d1) (ReplayFast.packedGroup 6 0x64a04cc29b04ee030412f82a10636073417a81771765025e05d835909c60c446f885c51a3a10141c3836f03ce144c2a7851518fa088c1c9409198a21444629406787520faa017c4710a522b8c055835900aa0e2c1c68015023612dc286806f09120b1a011c0bb004600dc6b28067052e05fc0b1830d03a210b40488687005d0246063801107160afc04840678176019c1f6819b02d1019e05d8067074205a2033c06702e20304011829b04be02ec6b28b99013218440e3845306e6088c1cb40678176008c14d8d6504fa025c1d68067013336940b44097806e0b342968d6508e602dc0368b05090a124c12e817319dd008e05d816b02fe08640b582970d0e008c03e80bb02d6082c0bf8181052e2e6404b84d9068e095c1d684b3098e37dc2b6809906d60c3204cc03909c204ca04bc16f005d008e30880bb02d6082c0bf8181052e2e640b78023005e02dc1a384730176025c01c858d0435025e05d8677012e163404c85dd067204ce37186ea813302642d5409784ae131c04b4099886209b4068402f830202ec5cc81610bba0c6c2ae867703cd008e0b780bb02d6082c0bf8181052e2e6425f807914920584009819d08260d2423982fd06b204cc15580650922008c18d855d03cd008e0178c7f16ee317c64a8c9119360c1c1ba8099004505be6d2816e8747066c1f643a181aa08660da842d04310e5e0e681e706de153c1c9c949055225021c1c51317950dfe4b589690aa2256a105c48504150dee39c81e486f30dec1bc88ea86f7153c2a888ee86f3153447641cd8182079415086110b9208d449c895b116e0734436437787b60f4c0474375838611121a5c34b024e04bc5c7434b9616049458e4339885208941118be686271374272413f827e13845fb422d858a3192115cda507a1074612b84bb04b207446bf816f045a0242110cc83183e049c5a2421f97022ea41158bb28437087c110821a84171434216841d0619025e12b82590976082c04b406580c20db42568064860f03d40768bbe85ff14b470a42f585420c6c1c942ef84a209f20e3c1c715850b4615f838a845b362c1a3801d045a2092162c4ab09620e3215acc831772049460f412986b2374c68a411d823a2c4408f8b94823b04a408e8b22838f071c584811f1719071e094811d163505ce11082ae82c305cc0b081c6850f31041438c22843f025c18a8255043e12ec2638892855f384417a8314841f083c620402f806600bc5b842a183ca24ac47a80c911f90a565388a84850f047c5a4420984122e9c1018bb2848f049c597420f977e04a45a4420186b2141c1c481110569075e6378c9903c22de2099cdbd0442014205dc0bb02661e0400c41338a8e04cc05d80c119fe1844100898103ae269a100c61119fe0304100854f124108062a782870529075e154888c839f099c0e74133875e006410080bb83ae04cc1078247076202ea123c0bb139615042a889c8841f04cc1d780ba83af04cc6a080ba8267187409981d7041e0a8412382af0a9e184467f890d12060aa613382a8855f083c150824719fe241c2bd82a90c222442154c1c900ea11b42c242a190ca153c43441d78266091c10781d7052a09b4150854f19fe26040f781c90216092c2df85c10ba604c430889a685430a5467f8611050d0a56446854f111d091e10781d7032b168c19c89f481a306542a6854f125d02de68b88df0a5a0b346f381d1182a17ec5ef8d1d01d6091c1b1810f03f6034405b428784da26a44c181ef03920a820e3c26b0b3106564998551126104ce09983b3041d05ce0b0819512090586136826304e221e2099c1a9018210440b0833f08e635f4099416182e6075c4fa8921111e26a40e3846b05da01d431585d30b3a0c1c151840902c227a20ebc3af041d05ce0eb817304e221a2118c37707062ff2107c019019a080629c809a81bb14fc1b940cd819a02ee2a380dd0176037469641df8372158a0e3cd2313a6220206ec09b0032071c0c08be11a122c1411c80dc838f026c00c81df035214b40c082011242273446d888f05de11ac69181c70c56188c702847d0c0e17a425189ef13d20e8c242846f020a01b40b5420184020eec48c4201877606044448d791a4618ac2e989a300ea13b419a83ec83bf00641de83c11226234c240888303be267c0fcc34b1655077e691862b0ba6071c23582ed00ea18243eb84ed138a0fcc19a8537138d075e499826d1149073e0e482ff03b5073623681ae813700643c0809a835f042c17685d1032f12740cb419584c6099c43340dd82da03740b54085815202146b4413389ea104c6f385f91aca025a04dc09b019b0b4400c409b8a8e026c69680bb93ea0eec4ed409b8032065404d81af0a960f044bc409b84d604cc08580bb11b627344f9848305de133404d89e9032e2cd406689a8832f128c25084a5087e0e8a066c4cd069614dc4f783f30c1e11ac44740bb8776276426680cd01762222066c18106a6042c31185e91bf603344d1413387820ef40994195803206540cb81af93060eec4bd4197832a0ef41e08974832b09ac0ca819711b6273424181cb0302254c189827f0b7e10dc0ef80cd1351065e1dd88d706a6042c0cb84011299065e13585c10b86156c3178e470cc2268c6b789d6832b060406683bd078209ac469899f02f7072c1438481086e11a422141338a96)) (q (ReplayFast.packedGroup 6 0x4864cc82671141009e0b98027195503d60908141194502be0578dbc80c3018442940f192c6283a074c109084502be00080ff015e146206dc3c5077e1f5203fcb6f028e050c5b0407b8a760a22019c03302a2050c5e9407382920542032c06502aa05240ae8b6480cb01942998c0c80cb04f40a38b6680c320e41e3883e80b701ec33b402f84ce00ba019c13d0bad00c609a81d2805f1754098402588be04aa00fc4dd0819001e2af81e48003016c00f8007006600040268031088e00940c28cf9005d00ce000801f0062082c01e803b007212dc26183f507ee224c52f87270e3a1c84391842107aa1582012ca3f0062082c01e803907ea0fdc32586570ca2195421082da803f0e9c003c031000200f401c84b7089e130c4498a5f0a921c9c032872a800301840008447095e01cc012800701fa14d41d6858d15b5001e012807300c200040188447095e14d456d801f006636640f289fd000d00ce22384af0a6a2b6c10a8ced000e0b840194025852e0a4c0398001006212dc22785491b3206a40f2802503ce0b3439a4073800200c425b844f08ae130c24c87170a920b8c1c483291a7d00ce25b84c30712113c2a481a90062079400c80db14be152c4f140259b6e2a1a00fc001061e0eb2003c01f07ea01fc01983e1160228ac0ee8aa480030f3c00383e5093201841a68ced005227f40748d9901ee1264018801f004a0fdc0008d9b04f629740788a5f0e0627ac1ce8d5a80cb152c0d44007874e0fb403280f500c2001c0af87da800f001c22b845900e6058c3ed40f587da018414b80f50156245c0c0821881eb0fb414b84c3096e0e342278549035200c422c84c507ee0fe412d89fd053206b407a8161096a0acc6cc8dc714bd03d622784b70a9206a429f8ad280cb0e9403e4031806228fc01e803900ca297c3254031806212dc257851d08660b22079c6b90e9e0124375403180622a2a078ca5d073d039611d85a8806303cc018407f803e0fd407a403180c200c432084b7095e03fc032864d0b2500ce1f08ae0806303cc25b84af0a4208b403f83cf04760854287801f004a0fdc1fd8da5000200cc0db803101ca2a4453f81df15010396032850f003e00940be8d450b1617846a38aa503722aea019c0e5006503a607480f1152101fe00f82d305aa2bda032c07f096e12bc290806100ca08ec58f40f594fe2a1450c81dd1529019625b84af00ca148201ac37d0069019603282930435019600f82a3089e130c223823b00ca01e203fc07f096e12bc29084df000a31aa03fc07f01e708b425b84af0a42363407f8dc309be031a03fc3ed095e12dc03f40e981ea03cc5414033952203a452a4031806600c452c422d803e0a8c2618526843729c414a8a19024e29a210cc11719962c92107c37b041e15442a6875a841f1d7c2a787568417013c38b420798ee30041138c888403124443a41e385560db20e8c4eb097635a20e6c37f0a9a153c4b341c784da204208fc1c7044a088c58a8bcf023e2f5a0e3c1c7044e2cf461a811f182d071e5ee8b17023e2f4a0cdc27104e61fba0b2cdc502ca153c2a88852827732b46548517191504de09b813b040e2f6a0a0c1210a2a3212090c5130a22320200ac1210db2005428d83dd048d04ee0a0813b17a104de61e8bf9026e30820b9c5110a2a32320b8cb7717f2052c61040bd8a2a02f20b4c57113810596427854d10a104b6085882682430a1c246812d02422c8a05dc0bb07590476136826310ed04462a7882b10660aa43fd410f8a16147c0f14101823a14541c140eb869616ea05dc5fb06c62f7a032c011164e0192002c0bb005e001403dc3d1008a01441718008803b11dc088801c805f00bc0028101047d01a64ff854b140100be05d802f07da01a4002823d07a200e416c82b900f62c7c04780bb008a01a2047cdbd053e0142034c16900f600bc0028b1f02ca02ec1f6838b064a0d52017c07b017605c40b283d100f605c40b28005163e02ec1168005017600bc03d8b1f02e20a4c0348165006e2e641a0853f0352023c0b7810f1c3203ac1d6408f82ca0b1466b8615011d05c6002829300f602ec002802f163e05a45cc834102e614fc06082e7041e0f4c18d4169800a02ec0e6816c80f705ac01b80bb000a01ec115823d008a34746de407b800a02ec0e68168805f071c03d80bb033605c40e3807b0176066c002802f039b035411f41c795be05aa0cdc0051b4a2c7c0b4419386f217340f2416f82de0c6a0bbcdc9164d05ce08782011b7905c61ac831282df079c2a785510add04765db8511177502de60d8bb3024a31fa04cc33908522fe41138c6c812f0d6417082e5071212ac329408f86b20e2c01f8310805f0d6416284e480470474047401587c60f845a8811f0b010016011800502be0a6c05d8b9915be00e406a8029074600bc13b80c108e20e846d289ad002a067404c8611012d00be05d83a102be05946d280d504fa04441278251005e084c25382bd09fe064c04581a4805f0d641c484ab1ac2194c15583ac800b02ec05b8005052e0b141ae4005816e02ec0118e19053609dc0178004826721bc43b885b0092226a002c10305a2001205bc023017602dc081838b007a0b141ac82df06d902de1c5803d122e02ac14d816d132a0d6470c874b071a09f424482eb064e0b0c25d825105fe06d400e846f034a) (q (ReplayFast.packedGroup 6 0x3c2a3852f041e022402680a5030a00142a3800f007600e411d80d304e6026437140d38a8e003c2a6869c814b002c00680a51be60452064c54b0e2902962a3804d006e00e40278e35014a01dc33740a5806e00e471a80a500ee010e007803d006e00ac2a5866b00a20e4402140a5801e38d42a3804d006e00e402780770aa5020e2a3800f009a013c0ec866e80f30064015400f810633fc04186250d32002c03c86b9007a003c3af86eb051a02940ea8567077a1caa052c08900762cf403a870f18f2237c1d285b88107022401e80830182034c37f812d01e5020e0528699001a002c08d80a51afe1ae4044800b0dfe099c0e5800d006e044c3368107050a04642df859d01921c3c46f871901062d9a064c1db011102962f58089023e19d406486810cfa1a5433c848b04c608d40528690823f17ac026823f0112003400580050226031c0078037007206740fc8267023e1a8c33186c1050a06bc1b3411f811217ac0058079009a08fc00680050226031c238811f19e6061208fc089007600e408f845283f3013411f8089001a002c0028113006e00e433286a70db61bec362828b046a066a064c69d0d3219f406080c883b3152c33540c98d02032434a41d58d721d3c0d586ea811307640ea865b0002030404441d983aa33fc32d41d58a8e197c17d81d5030237cc0eac637007a00dc1c883c30c9100fe6b08c6506d20e24273803e82ab055430e891517320eec48f41558f36001417c40d982aa053c5fc405580aa03620e4c07b006106e615487f6835f0a5c03b419b98362fcc0a58b74800f030400087df19fe001a07dc52908e20802015c02b109603ec312882281f700ac42588190ed21fcc0dc8d29033500ae29d80fb02ca00ac67f882281f700ac411853b01f500ae0ea87f3035e2124235876904ce0724120853b103200ac1cc85bf0b861674692862f09ba198442187e30d422114401883d08f60cea0eac1af0a7605920d7c6110fe620b4236876904ce06bc40140fb81f60f2a0dcc26d04e620342f58848836f00643b440b1816231520d4c017033900860ea802080af140c02b40af89320fba028c0af00a2149428386cd0962224c11e802d056e0b3a057cd8100a31a8428381f9082219cc057803f00a102be1ac84dd0a0e02ba06cc0d91a29066e4018049108904260b08108832f1544455419184ca09a442a417b80721a3a09ec1ef0392261a000c13d1a521e043ec8001075e1f3a0aec1cb09fa06ac122413d827a17ac2388c9f018232dc3c0825f0f661e9c0f287970aae006a09ec5eb08e2327c65b825f003600040ae813d075e1e942ab879482bb0ebc3d84001993e142c3098359000104f606083af17321f4200dc01b0f2204f43c4854d0a9e1e3c060878c803704f43c48b99075e1e1a000c4870a56138c30885eb08e206e400d81fd000104f60ae8787027a1d8430b84cf049a1e0a0aec63b17321e4209ec63d030204c601683e8824305ec090412d84d6099c34c412b83120cb2084c1310b4103a64d780e90f71040e244832e80e7050421a87a0806308a40ba8031105500ce039803281af37741e083bd078a20d205cc7db1ae633a204ec0c10fed00b61d3802c811f0424096407f8462035a016c5470059011603f851516b900b6095802d0fda0fb41a2857c805b0e9409583ed005a023c05c8045013a0d141e08504813b040c3df84690f5a1ee43cf809d0f2101166828044817304ac0ae83ec811f04ac1f6808f068a0f62047c76f068a0f0c3e5402d82560fb419a819102ba00b4022808f068a04f2047c3590171011633b804504560b64047413d8a9604f20c8c12b07da0cd41a2815d06b203ec01680b9066e152c1e6876a81731efc3f587ad0f3e08d40f684690f3e1dfc0cd859f03b218ac29187e50ba602e42738dad060505761a2835e82570e941f683cf02ba06440db812b07da0d140cb81a9078a13ea0cbc3451a59042e084810b105106461f683cf02ba065a000c0010321074600081d0810b0004042405980020162105c0011bf1037e00080de84030004117406f800201ba036c00100d9077e0008de683bb00046c341d380020e120e3c00106c106e600084c8836f04ac1f681b7032e0d141e283c1107106de0168004832f04ac1f68853068a0f0c4ed412b874a04aa07dc0010a5a137433b83d101f6037a095c3ed079e04ac0aec0cd000a040e15b80d581aa031411c8102825705741ab8197078a152c413826b0255065e4da835702ba03a40db882b1066214441d826b05da13340cb8b35100d06de0ae89b506ae06dc26683c3129a268c4bd846904d6100a0dbc3c313b106a61e880450fb6023a0aec3ed066a26d41a881a9078a06dc0ae854b105d057623482ed0a96057431585d308ea0c120dbc02d07d906a619a81a9106611a4176802d1026274c31585d3060a01d43fd41a9866a00b40d483c3134506a623482ed078624645e3862b0ba6102c182402d869a00b411c82b6805b00b40a4419b8efe348c3cf414185060eda06dc0db02821dba0bec44d08aa126a0bdc26b04e621da0b9c173038e1fe20b9c005033505762a5882f13a6203a0a8c0010401017e11d852509be08ec25d82f300bd052613a81bc82830f141de8766827b0f043e341318b2e1dd41328770803b362c00e412b8a9620bc402817b104d008e011851508a5) (ReplayFast.packedGroup 6 0x6c694804b84fe1ee201dc03b171200ec14c804b011608945db403b8532012c045801f01ae031c01d85250202030a01dc0ad0075035e025801f07ba001a063cbb5044a2e1a056c17f01120a2c00d408b803e2f0c1e9800680ab14545e1404b85320a5c02a804b011604ac14c8bb31342007c14b8bc30a2a02b4061818704aa0582061c3d303c902b666b80c103420382045c299052e015402580ad170202040458cd701822e240d0851516fa080c0aa40ad8532012c00f8225010200145db83d302b600aa045c29702c2362c0d84081852e0a64095405597622ef41128b828097087c0258bad044e2e12025c22504462dfa01ec13f022500d614b835c803f00f40c18181052e0a6400f89171b4a031c00b81b10096084c01a8b9900aa026406c807f102d015601e801f122e0a5c0c180c7015a095c2b28108806b0a5c2b2803d003e245c0c180c7015a095c14c81811b4a005c0d88011011a012c01c803b0426042404c8081102a1ffc0ba8b7717f2308464b8c91192a00d4649404b807a007c48b82970306031c0568257030200440468017036236942b282990a4a151c08f810901ea05c404c881a803f151c025808b055a0a6400f852500aa0a5c2b2803d03020424061408b8532007c2928055052e159401e8181012a1514084808b01870694061401f830600e414c801f042600ec02a82970aca00f40c081090a8e047c0774055852e060c0c0843b00aa00e401d8213196a0cac08a8257016204a406b405583020a5c21d804b03060104225817d0bde095425d81fb00aa040c06b410b95be12fa083c29100f5038603d815481b7095c0fd8c548187047c03d8c7f1936144c0aa407b84120d9a02cc7db03ee315201ec181007a0a6414b805900f61f6c06182190096060437c810b0112041c049861d01c20e2c06d410b80360224215828b0f4103860c080930c3a0afc06d403d83020a6414b805900f6030c07082190df20e941f2812b0aca07fc0c183cf007a00a42a3807d0596047c08581230a96023c0864123823a03a4610410b82d2042c180411f83ce00c40e4854b09f5043660b8c2b1496306a070c04b069a0f9a040c1c902e101ee275808119d10166025818300720a6408f852506c60a5c2b28181055a0aac0708d6d035a0cb402c85450fb601ec0f9810d000613dc31a410d813203d43d4407b8a4a01ec09081e7193101ee0c080f50276047403d810c81c301f414c8525052e15940c085ad0316067c5f0801305ae1f6c046814d0112088407088050242075a08fc2970532085c26b82ad009504762d8887b04d6229208dc11d02a903be64b8c95177a324c64880ef053a0c7206cc0d91842056c5e8411589660202089cc79027e300c1138c8a821b143c2a5878109f500d60a5803480d301a40f2403f86b200fa058c15f0161037e56f8b16810f26ec3ed80870056037c0a18159175e2db206fcbdd0056051c5d78b5e810f04544dd808701be00ac6b2810681bf04345c98115000e2c8409782971841021e08981150056021c06f41158056001c08c87db022a0dca08cc0330055043601580070232046c08683728237046408d40df81f2137406f411b800e26ec08f8b0f024a046a08fc12702370a5c2ee41198056359408c8d13149203e40834119805604566b28064822707940158007021a044c08a80a100c9021e2968086822b00ac08680071aca02841b941138066041c635868b029e2e140918d65162d04363ed89bb0065041e0838153029e2d7a083cb6702b22f4a05cc0b9051e0a2c47140b9916e0a444ad4087821a29ca003c01b000e1f640898d290fbd001e04387b302261f7c3d38107000e02e43e6861303d21f0a05cc2810b8e0572043c1130fbe1e9c08381350a8a12ec284850b0fb21f34065808704ea02e40da8d0f0035021e04381130fbe15040f284cd0a8a142c3e685090fb21e9c083879703da08d400d828b06a60e52089c1070a760f7a083c1b7020e016c0f241078a8e1f7c2a5808681f70eb41b44087800e1f72027c04f0a8e1f52027c0870fa6152c3e8854d009e1f32043c0c10fa21e0404340f3868e0072069c48f1a45033e06780d31186006c00280fa819f033c2f580f281f70efc40040f39196151c2a588cc81a7034c06780f30a9e2312079c0f30f02232a079c0cf0a96034e5cc88cc819f232402788c90182232c2a088cd0a9a2312064c02d07dd02963de80010f7d022605280890ed902962a3876f0f0200ac06085748113151c3b780890a8e1dbc2a5876b009f013c00540898a9a00aa005c00b0261012e005804a8107002c07d402d801600b200ec00b00390176005830c80b3002c02c405380160ffa028c00b0b19013e005835a809b002c15d404380160832020c00b056d00f600582b08077002c02940398016347201bc00b19d900a60058028801f002c02e400d80de0452005c00b007a00dc1c880390112002c1e78547001e14bc0068051019a010438d83c90e5900e6044800b079e151c007852f001a0144066804d009e010c337400d8072002c007803d006e0e4401d800d010500ee1e680c8807305ec026800d0016151c01e8037009e1cb4337839107921c6a006c00b03020292005c547001e14bc1078089009a02940c2800f0a5e002c06780cc8017022402680a5030a0014006800b007209d408d8d7e8073)))) (q (q (ReplayFast.packedGroup 6 0x3f414c804c8007000c00f801701fa061400284eb006a0a5c00e816f0042079409083d3192d0086001801f002e03f40c2800509d600d400e816f0006007c00b80fd030a00142758035052e0a6400e802118fe145464b401d8006007c00b80fd030a001413c801c8043007c2e38003002e03f414c811d0a9e01340904003852e1a1c00f8021000e005c07e82990006007600b80fd0052007c0c28297053213646c58347003a042c0af81b1054e0eb401e4021803e0a640398006802f007c01d8007002e2e642a08069009d005e00b803b0062057c14b8299009601640108d8b19fe05040d8859f01310166025801f0076001c14b829900b2362c0ce807b00bb0ecc3cf404b80760a5c14c81bd00b100ee00b803102be00ec00f82970532001467481bd00aa020425d8adf009602642a2816f025e2cf458b8227168500c600b817f052e0a64018800509d6085c02e84d700a7014c1568cc48097335c0fa40318062007c14c800700960164039cb99009e01a426e82f080d31874034855107761f1a034c0010c3a0eec3e44059852e1a1c00f8017000e05fc14c80038006013602685248007000c2a6843880970a5c14c81491b1632d412c8257033a1134259818700f614d40684031803e0a5c14c8031000e008465a82570282061c67f84390fd900862a380208063005c0bf803b003e0a5c14c800519d20204260803101160262018c005037a085c092803101d60ad426b889f19ae30741eb85c6806333a426082250446022c5e74021803605040254017852e00c46c581b100620a5c14c801f0076005c0a48069004201cc12c8059031a01ea02cc29700b20a6404c808917e6318c05180e3052e362c14c80bf0aee16440ce8adf18ba06645a14089840a055428a8089044e3002039c4bb096601646c5852d089a115412989a1038e14d42a4819d02ca01ec0cd807302a900860348297006201646c582990292005c01d825704aa2b7c4d0819d013201ec0aa807316862fcc62e8c63025e0082039c0990a260224113809f180901a614c8187002e00c414c814900d20a5c12a8ccb04ad01a6060829700b2007c14c81fb04aa268404c85250b56126415283dd040d016605880da806302dc0188017003e0a5c14c805918fe01a469481b518c606ac5cc85410a8a02cc6a984bb17e633a406585a913d615444f64069802e0a6402c829718fe00c403981b518c606ac37b801f00d201542d484cb0a9a087449640698dee01a4218826901e2282a039c0170532016414b8c7f003e376c0b280a11aa601cc5f981e5019611044f240a1852e0a64286810909d604ac10b81f50832101c19840739aa61b9c0ca40598062005c00f82970532016403980bd03e20bdc2df85a5018602840d38189036a33f403d84811256376c06840c39a5206d4050c0a1013102f605e8d29036a31cc37b40bd818601ec0c480bc818723f4482854d120d02f604c8c6d01f2354c0d58029085a1bda02cc01f014200c402c801f017a06d469483190b520ee426540bd8062016401d820501da005c14b8299017a089c0448155018615e42db8237037e070c62c8c7b016b0a5c14c80b48187058419040bd840a2fa404f8c050a2614940aa409f837608140768c010a2a055411b85b30ae6163c04f8bd3016a2f940cc80de816b10bc26b4059802e00ec00f8297053204ac02c8055016a2fa40dd81ab0186301460080bd09322ffa061c20501da144c11b85b50b96300416e8424816b08140768227011202d463d81c3046e16cc2b980e6816b31dc05e84990549022628a8c76806300ec05a80b7018602241028031019d030e00b801f052e0a6403980c3018e01ec0c4809903523152063c8ad115605542a68541115d030e11a8197115902de2718034816b045c05a4089803e0a5c14c8088816b005c14c8297016e006a044cce9097601542a2819280ab0a5c2cd4031832222b200bc299052e015400b803102920224147828b19fe32d445788ef04de2172044c29900aa0a5c0188cff0292005c0b9808880630a6414b8055002e00c405680b3852e0a642a28db1097633a418c40ad85160a040674097904e03044144017812e005c04c4097836206d46c58d29006314c401840178162354c62a8017002202cc0d8808d04ae31845b981e1019e2e640e04073852e0a6402c808101310156112803b052e0a6402a820500e605140c4809880e7007c0504055803e0a6402a8149070233fc04b828b0056204c0398810812f22b445788ab00e715442a0815480ab0a5c14c807304fe070414080550ff901ce14b8299019e0a2c146880b105601564cb8ce8807702b401d80b1052e025c62a80b304ae0044039829900aa0cf41118b8f0486023406180ce815b00ec0588297012e31540598257016a005c14c80591aa601cc02a833d171a2ea412180cf05160a34405882b046a080c0878827174a136c0d1409780760a5c14c80ad0076007c04b40c3844607845ab409781f200a40038163012e0ebc02740979732025c4d884e8815b03e40028ce90982022e0e884eb0ca6129c6774073852e0a6401d80f9003e293c0c2808b000a13ac674821703a200a426b82ad0ca5015601d80b1003e0a5c14c89a104b202b40398bbd1766020402a818900f605540608108815b03e40c2812b000901ce01d80b1052e268412c81b500e6) (ReplayFast.packedGroup 5 0xf40b2400d800600b42f58019001a000c010889f092e124c0b580bb00d900860068003004205ac1b183ad08e60aba010c0030bb500662f58011089211441d680c50052014418f8079093e126a006c00315be00b4006852903d60eb40028363018a014422d400d800600b456f800d09e22ebc70c80050bd602ea006c003005a02ac008800d005601e4002854706b203541b285eb005238fc0108233052608440b6801903a6171c038831b0666324c5bb832308b900860088003005a0034015800500f2003c0f280d5005200842f583630a8e02ac56f8105003a097c13a80710636009c174849502a20c540e280308033000c0168adf02da03dc01480f3054e0eb2006c003005a11840068b1f006e17ac1a483ac801b000c0078461092e124c037849901562b7c2a3829b04be0034002816d1a1203dc00c818f00520144170841b006a17ac001800f005a05ba009c00308c2007417781dc802304d40088baf007a045c67f8625075a104c02b40118006019401e8135000602340498013002201ac04183ad082e077a01ec003005900ee13b8116806b009c1b8813300ea26e44a288cf009225ba018c1e50ad60c6c2aa85c90cc218ac311859d199e076c12488728033118403881dc802f005c3ce85470f3e152c0078154802f1e04003854700b900562a78781000d003e2a0800f1b0a006400b80050006003c00a8461000d005e001800f002a016c00b84110075005e00b8003001e005406083ac8033003c01a80190006003c00a80c10061006600784110032016c00180150077029c69f4035818a013200cc003001e005402d80190a4a1264230403180be03ea010c4e700a5007e130813c803b000c14d40178006003c292849913121254248801500b610441058007003201e405c80870b5d005601680af0a49003e001801d0192003c219801d02fa0a4c00a8255097606ca00ac01d04760a4c02d80c10006007c0548b1f02ee005c0848005002a04dc015401f801e10cc6ea805b0526000c26e80c106da0aac1d6839a803b003c219823d04760a4c02d84110182000c0208343092e124c17282e100da007c26e81b3010a025458f816700ee018400e831900fe1534420401f8366025425d8b1f04ad007618d80e500562ddc61e81391841005e08486d9000d000e00b854101820074001801f052e0a6401080051376149420f80b5085e00d401888bf11ee2074083896a806b23d401580b900f500c62a6895f11f2034c43840218f5a1e9c2a687aa802f02dc2a3801f0006005a00ec003003e17ac00e8547002d007614c805501fa013200bc1cd12b216544ad4003802e151c0014017802e)) (q (ReplayFast.packedGroup 4 0x441da8096802303040f78cb30496170401783b501390036060878103ca17ac00283b5105d0026007800900060fa42c481e50a8e0034149801309d617ac13a8019018a004404d8bc9063600e409d401180561f6c008401998ca03341e540138b120fa4002802b002236941e58057062e00fa008c033175e0112006c00f0012000c1f485470b120e6c1ac802503ca007407f800d09d6010c5e4807d007212a42888ca1012100360028da5163e0462004c02100220f3c1d680030a8e118419f8d3f001a008400883cf075a000c230830b012a0d24184801906b2194c1c684ad09d60024009401180420034008803d005601e41d6800506b2035427581e300510066001802d0006003c006801900c60ddc149802303c9006600c8d6515be000c0b540198006003c010854700220062010c003001e151c00885eb000a1a1c13b80270056008444f8adf084e023c2a780e88043009c2f580050a52151c01080a700ad008600885eb000a1a1c13b800d0006151c08b8020804f1a1c13b85eb000a003400185470022019c01d807d00430374018400d80421a1c001800f00220034002802d00560084297854704ee18440888026806320ac41981cf0ff5009e41781b9012d0086001800f0a8e00440068005003300b40b2400d801e151c00885eb001a) (q (ReplayFast.packedGroup 3 0x55c004800d002a17ac004854700020bf467f80c108e21e0434380070f72005c3bf825f08da0bb400283af009e0d3c3f383f3003611fc29e87ac800b1ee400382fd0fca0ebc0278047083e0b044bf40018a8e000430889b70c42000430889b71c5218444d986110a5e029400283b51065000667f8011000225cc00985eb131a1ee400283b51055004e23c8cf2800317ac000861111f600340028821071e24d469480ad046a1bdc0bc80ce8023151c308852f014a17ac0028833122207bc131800d1102119c713801e801b1844060800d00021fac3c083b303c9003667f80c10f020794297800d0bd60554002811b011e) (ReplayFast.packedGroup 0 0x30016151c0048007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18903 : (runProg 6 (evenMask 217) (s18903,get4 s18903 0) p18903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h88 h91 h95 h96 h106 h108 h109 h120
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18903 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4923 u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1291,Z5846,Z1291,Z1291⟩,⟨Z2581,(R (R Z7260 u95 95) u108 108),Z2581,Z2581⟩,Z3786⟩,⟨⟨Z291,(R Z5137 u86 86),Z291,Z291⟩,⟨Z1565,Z6298,Z1565,Z1565⟩,⟨(R u53 Z2821 53),(R Z7692 u108 108),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4136 u86 86)⟩,⟨⟨(R u68 Z589 68),Z5335,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1937,(R Z6682 u108 108),Z1937,Z1937⟩,(R u57 Z3015 57),Z4418⟩,⟨⟨(R u96 Z794 96),Z5556,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z2204,Z7042,Z2204,Z2204⟩,Z3428,(R (R Z4768 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4967,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1340,Z5990,Z1340,Z1340⟩,⟨Z2668,(R Z7353 u95 95),Z2668,Z2668⟩,Z3868⟩,⟨⟨Z387,(R Z5190 u86 86),Z387,Z387⟩,⟨Z1706,Z6374,Z1706,Z1706⟩,⟨(R u57 Z2920 57),(R (R Z7759 u46 46) u108 108),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨Z655,Z5389,Z655,Z655⟩,⟨(R u47 Z1986 47),(R Z6770 u95 95),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R (R Z3101 u108 108) u128 128),Z4600⟩,⟨⟨(R Z914 u84 84),Z5661,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u47 (R u45 Z2306 45) 47),(R Z7077 u108 108),(R u47 (R u45 Z2306 45) 47),(R u47 (R u45 Z2306 45) 47)⟩,Z3534,(R (R Z4799 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5028,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1447,Z6078,Z1447,Z1447⟩,⟨(R u53 Z2735 53),(R Z7448 u108 108),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u106 Z470 106),(R (R Z5221 u87 87) u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1799,Z6494,Z1799,Z1799⟩,(R u121 Z2941 121),(R Z4256 u91 91)⟩,⟨⟨Z711,(R Z5430 u91 91),Z711,Z711⟩,⟨Z2061,Z6829,Z2061,Z2061⟩,(R (R Z3258 u111 111) u128 128),Z4676⟩,⟨⟨(R u4 Z986 4),Z5707,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u47 (R u45 Z2415 45) 47),(R Z7133 u46 46),(R u47 (R u45 Z2415 45) 47),(R u47 (R u45 Z2415 45) 47)⟩,Z3595,(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5079 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1505,Z6210,Z1505,Z1505⟩,⟨Z2753,Z7578,Z2753,Z2753⟩,(R Z4054 u87 87)⟩,⟨⟨Z546,(R Z5296 u87 87),Z546,Z546⟩,⟨(R u68 Z1851 68),(R Z6550 u108 108),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2977 121),(R Z4336 u91 91)⟩,⟨⟨Z733,(R Z5500 u91 91),Z733,Z733⟩,⟨(R u121 Z2125 121),(R Z6912 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353,(R (R Z4734 u78 78) u87 87)⟩,⟨⟨Z1146,Z5799,Z1146,Z1146⟩,⟨(R u64 Z2473 64),Z7202,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3727,(R Z4889 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4937 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1305,Z5854,Z1305,Z1305⟩,⟨Z2607,Z7296,Z2607,Z2607⟩,Z3801⟩,⟨⟨Z307,(R Z5147 u86 86),Z307,Z307⟩,⟨Z1569,(R Z6316 u95 95),Z1569,Z1569⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7700 u95 95) u108 108),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,(R Z4162 u86 86)⟩,⟨⟨(R u45 Z603 45),Z5354,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1952,Z6735,Z1952,Z1952⟩,(R u121 Z3036 121),Z4494⟩,⟨⟨(R u65 Z840 65),Z5569,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7048 u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3469,(R (R Z4777 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4977,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1355,Z6006,Z1355,Z1355⟩,⟨Z2694,(R Z7364 u95 95),Z2694,Z2694⟩,Z3876⟩,⟨⟨(R u65 Z415 65),(R Z5194 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u106 Z1743 106),Z6394,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R (R Z7787 u46 46) u95 95) u108 108),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R Z4206 u87 87)⟩,⟨⟨Z663,Z5401,Z663,Z663⟩,⟨(R Z2024 u111 111),Z6782,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 (R u117 Z3136 117) 121),Z4614⟩,⟨⟨Z926,Z5679,Z926,Z926⟩,⟨Z2388,Z7096,Z2388,Z2388⟩,Z3568,(R (R Z4810 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5040,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1471 u61 61),Z6110,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u117 Z2739 117),(R (R Z7457 u46 46) u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z4008 u78 78)⟩,⟨⟨Z493,(R Z5232 u87 87),Z493,Z493⟩,⟨Z1815,Z6502,Z1815,Z1815⟩,(R u121 Z2945 121),Z4278⟩,⟨⟨(R u47 Z715 47),(R Z5453 u91 91),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u120 Z2068 120),(R Z6843 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3263 u95 95) u111 111),Z4690⟩,⟨⟨(R u53 Z1032 53),Z5722,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z2419 47),Z7150,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3641,(R Z4857 u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5087 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1509,Z6234,Z1509,Z1509⟩,⟨(R u53 Z2761 53),(R Z7584 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4088⟩,⟨⟨(R u4 Z555 4),(R Z5306 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1863 68),(R Z6578 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2981 121),(R Z4362 u91 91)⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R Z5507 u91 91),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6928 u46 46),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3373,(R Z4744 u78 78)⟩,⟨⟨Z1155,Z5806,Z1155,Z1155⟩,⟨(R (R (R Z2503 u108 108) u111 111) u128 128),(R Z7218 u95 95),(R (R (R Z2503 u108 108) u111 111) u128 128),(R (R (R Z2503 u108 108) u111 111) u128 128)⟩,Z3733,(R Z4901 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4950,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1317,Z5954,Z1317,Z1317⟩,⟨Z2634,(R Z7302 u108 108),Z2634,Z2634⟩,Z3823⟩,⟨⟨(R (R Z330 u72 72) u87 87),(R Z5172 u86 86),(R (R Z330 u72 72) u87 87),(R (R Z330 u72 72) u87 87)⟩,⟨Z1573,(R Z6330 u108 108),Z1573,Z1573⟩,⟨(R u120 (R u88 Z2892 88) 120),(R Z7733 u95 95),(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,(R Z4172 u86 86)⟩,⟨⟨Z639,Z5362,Z639,Z639⟩,⟨Z1968,(R Z6743 u108 108),Z1968,Z1968⟩,(R u64 Z3069 64),Z4510⟩,⟨⟨(R u65 Z854 65),Z5576,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7058,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3493,(R (R Z4783 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5000,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1367,Z6022,Z1367,Z1367⟩,⟨(R u120 Z2704 120),Z7398,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3881⟩,⟨⟨(R u65 Z424 65),(R (R Z5208 u87 87) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1761,(R Z6414 u95 95),Z1761,Z1761⟩,⟨(R u121 Z2933 121),(R (R Z7844 u46 46) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4230 u87 87)⟩,⟨⟨(R Z676 u46 46),Z5416,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z2028 u111 111),(R Z6788 u108 108),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R (R Z3183 u46 46) u61 61),Z4654⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z5691,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u47 (R u45 Z2403 45) 47),Z7118,(R u47 (R u45 Z2403 45) 47),(R u47 (R u45 Z2403 45) 47)⟩,Z3577,(R Z4817 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5055,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1481,Z6146,Z1481,Z1481⟩,⟨(R u117 Z2743 117),(R (R Z7479 u46 46) u108 108),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4028 u78 78)⟩,⟨⟨Z520,(R Z5257 u87 87),Z520,Z520⟩,⟨(R u4 Z1828 4),Z6526,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2950 57),Z4296⟩,⟨⟨Z719,(R Z5478 u91 91),Z719,Z719⟩,⟨Z2083,(R Z6869 u108 108),Z2083,Z2083⟩,(R u64 Z3276 64),Z4706⟩,⟨⟨(R u117 Z1069 117),Z5735,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z2459 47),Z7178,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3671,(R Z4873 u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5101 u86 86) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1519,Z6254,Z1519,Z1519⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7595,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z4120⟩,⟨⟨(R u4 Z563 4),(R Z5313 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u117 Z1900 117),(R Z6634 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3001 57),Z4388⟩,⟨⟨Z758,Z5530,Z758,Z758⟩,⟨(R (R u106 Z2188 106) u108 108),Z6961,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3390,(R (R Z4752 u78 78) u86 86)⟩,⟨⟨(R u57 Z1248 57),Z5814,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7238,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3741,(R Z4907 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4959 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1336,Z5970,Z1336,Z1336⟩,⟨Z2661,Z7343,Z2661,Z2661⟩,Z3837⟩,⟨⟨(R u4 Z341 4),(R Z5182 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6358,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u120 (R u88 Z2904 88) 120),(R (R Z7737 u46 46) u95 95),(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩,(R Z4184 u86 86)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5372,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1976,Z6764,Z1976,Z1976⟩,Z3087,Z4548⟩,⟨⟨Z885,Z5584,Z885,Z885⟩,⟨(R Z2265 u42 42),Z7069,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3527,(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5010,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1432 96),Z6050,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u53 Z2725 53),Z7438,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨Z440,(R (R Z5216 u87 87) u91 91),Z440,Z440⟩,⟨Z1788,Z6426,Z1788,Z1788⟩,(R u121 Z2937 121),(R Z4248 u87 87)⟩,⟨⟨Z707,(R Z5424 u91 91),Z707,Z707⟩,⟨(R Z2055 u56 56),Z6796,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3208 u128 128),Z4668⟩,⟨⟨(R u4 Z973 4),Z5699,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u47 Z2411 47),(R Z7124 u46 46),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3589,(R Z4825 u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z5059 u86 86) u87 87),Z175,Z175⟩,⟨(R Z1497 u95 95),Z6182,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u117 Z2748 117),(R Z7492 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4042 u78 78)⟩,⟨⟨(R Z540 u91 91),(R Z5278 u87 87),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u4 Z1836 4),Z6542,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2973 121),(R Z4314 u91 91)⟩,⟨⟨(R u47 Z723 47),(R Z5492 u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6901,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3331,Z4726⟩,⟨⟨(R Z1098 u24 24),Z5751,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u47 Z2463 47),Z7191,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3691,(R Z4884 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z275 u72 72) u78 78) u86 86),(R Z5113 u86 86),(R (R (R Z275 u72 72) u78 78) u86 86),(R (R (R Z275 u72 72) u78 78) u86 86)⟩,⟨Z1533,(R Z6274 u108 108),Z1533,Z1533⟩,⟨(R u117 Z2787 117),(R (R Z7601 u46 46) u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4128 u86 86)⟩,⟨⟨(R u68 Z577 68),(R Z5326 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u117 Z1913 117),(R Z6656 u108 108),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z3011 57),Z4404⟩,⟨⟨Z780,Z5539,Z780,Z780⟩,⟨(R u47 Z2195 47),(R Z6997 u46 46),(R u47 Z2195 47),(R u47 Z2195 47)⟩,Z3418,(R (R Z4763 u78 78) u86 86)⟩,⟨⟨(R u121 Z1279 121),Z5840,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7248 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3778,(R Z4919 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4930 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1299,Z5850,Z1299,Z1299⟩,⟨Z2582,(R (R Z7261 u46 46) u95 95),Z2582,Z2582⟩,Z3787⟩,⟨⟨Z301,(R Z5139 u86 86),Z301,Z301⟩,⟨Z1566,Z6306,Z1566,Z1566⟩,⟨(R u53 Z2822 53),(R Z7693 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4142 u86 86)⟩,⟨⟨(R Z595 u108 108),Z5337,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1945 u46 46),(R Z6694 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z3026 121),Z4420⟩,⟨⟨(R u96 Z803 96),Z5558,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u47 Z2207 47),Z7043,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3430,(R (R (R Z4769 u78 78) u87 87) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4972,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1346,(R Z5993 u95 95),Z1346,Z1346⟩,⟨Z2670,(R Z7357 u108 108),Z2670,Z2670⟩,Z3873⟩,⟨⟨(R u1 Z389 1),(R Z5191 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,Z6378,Z1712,Z1712⟩,⟨(R u57 Z2926 57),(R Z7761 u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4196 u87 87) u91 91)⟩,⟨⟨Z657,Z5397,Z657,Z657⟩,⟨(R u47 Z1995 47),(R Z6774 u108 108),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R Z3102 u108 108),Z4604⟩,⟨⟨(R Z915 u86 86),Z5662,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z7078 u46 46),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3539,(R (R Z4802 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5036,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1450,(R Z6082 u108 108),Z1450,Z1450⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7449 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u106 Z476 106),(R Z5226 u87 87),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1802,Z6496,Z1802,Z1802⟩,(R u121 Z2942 121),Z4258⟩,⟨⟨(R u47 Z712 47),(R Z5447 u91 91),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u120 Z2062 120),(R Z6830 u95 95),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R Z3259 u95 95) u128 128),Z4682⟩,⟨⟨(R u4 Z990 4),Z5718,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 (R u45 Z2416 45) 47),(R (R Z7140 u95 95) u108 108),(R u47 (R u45 Z2416 45) 47),(R u47 (R u45 Z2416 45) 47)⟩,Z3596,(R Z4852 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5081 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1506,(R Z6214 u108 108),Z1506,Z1506⟩,⟨(R u53 Z2758 53),(R Z7579 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4064 u91 91)⟩,⟨⟨(R u4 Z548 4),(R Z5297 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1854 68),(R Z6552 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 (R u106 Z2978 106) 121),(R Z4344 u91 91)⟩,⟨⟨Z736,(R Z5501 u91 91),Z736,Z736⟩,⟨(R u106 Z2180 106),(R Z6913 u46 46),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3355,(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R Z1151 u24 24),Z5800,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u64 Z2474 64),Z7205,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3729,(R Z4892 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4938,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1310,Z5866,Z1310,Z1310⟩,⟨Z2608,Z7297,Z2608,Z2608⟩,Z3803⟩,⟨⟨Z322,(R Z5158 u86 86),Z322,Z322⟩,⟨Z1570,Z6318,Z1570,Z1570⟩,⟨(R u117 Z2843 117),(R (R Z7701 u46 46) u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4163 u86 86)⟩,⟨⟨(R u45 Z609 45),Z5356,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1961,Z6737,Z1961,Z1961⟩,(R u121 Z3037 121),Z4502⟩,⟨⟨(R u65 Z843 65),Z5570,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7053,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3471,(R (R Z4778 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4978,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1358,(R Z6010 u108 108),Z1358,Z1358⟩,⟨(R u120 Z2697 120),(R (R Z7365 u95 95) u108 108),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3877⟩,⟨⟨(R u65 Z418 65),(R Z5201 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u106 Z1749 106),Z6406,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 Z2930 121),(R (R Z7789 u95 95) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4218 u87 87)⟩,⟨⟨Z664,Z5402,Z664,Z664⟩,⟨(R Z2025 u111 111),Z6783,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 (R u117 Z3142 117) 121),Z4616⟩,⟨⟨Z935,Z5687,Z935,Z935⟩,⟨(R u106 Z2391 106),Z7097,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3570,(R (R Z4811 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z5041,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1472 u61 61),Z6118,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u117 Z2740 117),(R Z7464 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4016 u78 78)⟩,⟨⟨Z512,(R Z5233 u87 87),Z512,Z512⟩,⟨Z1818,Z6510,Z1818,Z1818⟩,Z2946,Z4290⟩,⟨⟨Z716,(R Z5457 u91 91),Z716,Z716⟩,⟨(R u120 Z2070 120),(R Z6844 u46 46),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u64 Z3265 64),Z4692⟩,⟨⟨(R u53 Z1038 53),Z5723,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z2420 47),(R Z7165 u108 108),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3647,(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5088 u86 86) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1510,Z6236,Z1510,Z1510⟩,⟨(R u53 Z2762 53),Z7586,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4112⟩,⟨⟨(R u4 Z557 4),(R Z5310 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u53 Z1874 53),(R (R Z6582 u95 95) u108 108),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 (R u106 Z2982 106) 121),(R Z4364 u91 91)⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R Z5508 u91 91),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6935,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3382,(R Z4748 u78 78)⟩,⟨⟨Z1235,Z5808,Z1235,Z1235⟩,⟨(R (R Z2504 u111 111) u128 128),Z7221,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3737,(R Z4902 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4951,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1326,Z5958,Z1326,Z1326⟩,⟨Z2635,(R Z7303 u46 46),Z2635,Z2635⟩,Z3830⟩,⟨⟨(R (R Z332 u72 72) u87 87),(R Z5175 u86 86),(R (R Z332 u72 72) u87 87),(R (R Z332 u72 72) u87 87)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6334 u46 46),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u120 (R u88 Z2895 88) 120),(R Z7734 u95 95),(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩,(R Z4178 u86 86)⟩,⟨⟨(R Z646 u78 78),Z5364,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1971,(R Z6744 u46 46),Z1971,Z1971⟩,(R u64 Z3070 64),Z4520⟩,⟨⟨Z859,Z5578,Z859,Z859⟩,⟨(R Z2241 u111 111),(R Z7059 u95 95),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3495,(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5001,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨(R u120 Z2709 120),(R Z7402 u95 95),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3889⟩,⟨⟨(R u65 Z427 65),(R (R Z5210 u87 87) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1765,(R Z6416 u95 95),Z1765,Z1765⟩,(R u121 Z2934 121),(R Z4232 u87 87)⟩,⟨⟨(R Z678 u46 46),Z5417,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z2029 u111 111),(R Z6789 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3205 u128 128),Z4662⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5692,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u47 (R u45 Z2404 45) 47),(R Z7119 u95 95),(R u47 (R u45 Z2404 45) 47),(R u47 (R u45 Z2404 45) 47)⟩,Z3582,(R Z4819 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5056,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1490,(R Z6150 u108 108),Z1490,Z1490⟩,⟨(R u117 Z2744 117),(R Z7484 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4030 u78 78)⟩,⟨⟨Z523,(R Z5259 u87 87),Z523,Z523⟩,⟨(R u4 Z1831 4),(R Z6534 u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2951 57),Z4302⟩,⟨⟨(R u47 Z720 47),(R Z5480 u91 91),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z6874 u46 46) u108 108),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u64 (R Z3285 u56 56) 64),Z4708⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z5736,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u64 (R u47 Z2460 47) 64),(R Z7179 u95 95),(R u64 (R u47 Z2460 47) 64),(R u64 (R u47 Z2460 47) 64)⟩,Z3675,(R Z4874 u78 78)⟩⟩,⟨⟨⟨Z225,(R Z5108 u86 86),Z225,Z225⟩,⟨Z1520,(R Z6260 u95 95),Z1520,Z1520⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7597 u95 95),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R u4 Z564 4),(R Z5318 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u117 Z1903 117),(R Z6638 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3002 57),Z4398⟩,⟨⟨Z762,Z5531,Z762,Z762⟩,⟨Z2189,Z6982,Z2189,Z2189⟩,Z3413,(R (R (R Z4753 u78 78) u86 86) u91 91)⟩,⟨⟨(R u121 Z1268 121),Z5815,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7239 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3756,(R Z4914 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4963 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1337,Z5974,Z1337,Z1337⟩,⟨Z2662,(R Z7344 u95 95),Z2662,Z2662⟩,Z3854⟩,⟨⟨(R u4 Z345 4),(R Z5184 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6362,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7739 u95 95),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,(R Z4186 u86 86)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5383,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1977,Z6766,Z1977,Z1977⟩,Z3093,Z4552⟩,⟨⟨Z887,Z5585,Z887,Z887⟩,⟨(R Z2266 u42 42),Z7071,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3530,(R Z4796 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5011,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1433 96),Z6062,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u53 Z2728 53),(R Z7439 u108 108),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R Z3982 u78 78) u87 87)⟩,⟨⟨Z461,(R (R Z5217 u87 87) u91 91),Z461,Z461⟩,⟨Z1789,(R Z6430 u108 108),Z1789,Z1789⟩,(R u121 Z2938 121),(R Z4250 u87 87)⟩,⟨⟨Z708,(R Z5425 u91 91),Z708,Z708⟩,⟨(R Z2056 u56 56),(R Z6797 u95 95),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3211,Z4670⟩,⟨⟨(R u4 Z978 4),Z5701,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u47 (R u45 Z2412 45) 47),Z7126,(R u47 (R u45 Z2412 45) 47),(R u47 (R u45 Z2412 45) 47)⟩,Z3591,(R Z4843 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5070 u86 86) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1498,Z6190,Z1498,Z1498⟩,⟨(R u117 Z2749 117),Z7499,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4044 u78 78)⟩,⟨⟨Z541,(R Z5284 u87 87),Z541,Z541⟩,⟨(R u4 Z1837 4),Z6544,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2974 121),(R Z4316 u91 91)⟩,⟨⟨(R u47 Z724 47),(R Z5493 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6902,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3337,Z4728⟩,⟨⟨(R Z1100 u24 24),Z5752,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u64 (R u47 Z2464 47) 64),Z7192,(R u64 (R u47 Z2464 47) 64),(R u64 (R u47 Z2464 47) 64)⟩,Z3692,(R Z4886 u78 78)⟩⟩,⟨⟨⟨(R (R Z277 u72 72) u86 86),(R Z5114 u86 86),(R (R Z277 u72 72) u86 86),(R (R Z277 u72 72) u86 86)⟩,⟨(R u96 Z1539 96),(R Z6278 u46 46),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2817 53),(R Z7603 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u68 Z580 68),Z5328,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1919 u109 109),(R Z6658 u46 46),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z3012 57),Z4412⟩,⟨⟨(R Z783 u32 32),Z5541,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u47 Z2196 47),(R (R Z7005 u46 46) u95 95),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3422,(R (R Z4765 u78 78) u86 86)⟩,⟨⟨(R u121 Z1280 121),Z5842,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7250,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3780,(R Z4920 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4934 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1300,Z5851,Z1300,Z1300⟩,⟨Z2585,(R Z7263 u95 95),Z2585,Z2585⟩,Z3789⟩,⟨⟨Z303,(R Z5142 u86 86),Z303,Z303⟩,⟨Z1567,Z6310,Z1567,Z1567⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7695,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z4154 u86 86)⟩,⟨⟨Z599,Z5338,Z599,Z599⟩,⟨(R Z1948 u46 46),Z6732,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3027 121),Z4486⟩,⟨⟨(R (R Z806 u72 72) u78 78),Z5566,(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z2230,(R Z7044 u95 95),Z2230,Z2230⟩,Z3451,(R (R Z4770 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4974,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1347,(R Z5994 u95 95),Z1347,Z1347⟩,⟨(R Z2691 u56 56),(R Z7358 u46 46),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3874⟩,⟨⟨(R u1 Z392 1),(R Z5192 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1738 u42 42),(R Z6382 u108 108),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 Z2927 57),(R Z7764 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4198 u87 87)⟩,⟨⟨Z658,Z5398,Z658,Z658⟩,⟨Z2010,(R Z6775 u46 46),Z2010,Z2010⟩,(R (R Z3103 u108 108) u128 128),Z4610⟩,⟨⟨(R (R Z916 u84 84) u86 86),Z5673,(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨(R u106 Z2385 106),Z7082,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3540,(R (R Z4804 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5037,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1469 u61 61),(R Z6086 u46 46),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u117 Z2737 117),(R Z7455 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u106 Z482 106),(R Z5228 u87 87),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1808,(R Z6497 u95 95),Z1808,Z1808⟩,(R u121 Z2943 121),Z4260⟩,⟨⟨Z713,(R Z5451 u91 91),Z713,Z713⟩,⟨(R u120 Z2064 120),(R Z6835 u46 46),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128),Z4686⟩,⟨⟨Z1023,Z5719,Z1023,Z1023⟩,⟨(R u47 (R u45 Z2417 45) 47),(R (R Z7141 u46 46) u95 95),(R u47 (R u45 Z2417 45) 47),(R u47 (R u45 Z2417 45) 47)⟩,Z3613,(R Z4854 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5085 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1507,(R Z6218 u46 46),Z1507,Z1507⟩,⟨(R u53 Z2759 53),Z7580,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4068⟩,⟨⟨(R u4 Z551 4),(R Z5298 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1857 68),(R Z6554 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2979 121),(R Z4346 u91 91)⟩,⟨⟨Z742,(R Z5502 u91 91),Z742,Z742⟩,⟨(R u106 Z2181 106),Z6917,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3359,(R Z4740 u78 78)⟩,⟨⟨(R Z1153 u24 24),Z5801,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2495,(R Z7206 u95 95),Z2495,Z2495⟩,Z3730,(R Z4893 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4945,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1311,Z5867,Z1311,Z1311⟩,⟨Z2611,(R Z7298 u95 95),Z2611,Z2611⟩,Z3806⟩,⟨⟨(R (R Z328 u72 72) u87 87),(R Z5162 u86 86),(R (R Z328 u72 72) u87 87),(R (R Z328 u72 72) u87 87)⟩,⟨Z1571,Z6322,Z1571,Z1571⟩,⟨(R u117 Z2844 117),(R Z7703 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4166 u86 86)⟩,⟨⟨(R u45 Z615 45),Z5360,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1963,Z6738,Z1963,Z1963⟩,(R u121 Z3039 121),Z4506⟩,⟨⟨(R u65 Z845 65),Z5571,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7055,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3472,(R (R Z4781 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4995,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1363,(R Z6013 u46 46),Z1363,Z1363⟩,⟨(R u120 Z2698 120),(R (R Z7366 u46 46) u95 95),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3878⟩,⟨⟨(R u65 Z421 65),(R Z5206 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u106 Z1752 106),Z6410,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2931 121),(R (R Z7792 u46 46) u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4220 u87 87)⟩,⟨⟨Z666,Z5410,Z666,Z666⟩,⟨Z2026,(R Z6784 u95 95),Z2026,Z2026⟩,(R u121 (R u117 Z3149 117) 121),Z4620⟩,⟨⟨Z940,Z5688,Z940,Z940⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z7098 u95 95),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3574,(R (R Z4812 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5046,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1473 u61 61),Z6130,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u117 Z2741 117),(R Z7474 u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4024 u78 78)⟩,⟨⟨Z515,(R Z5234 u87 87),Z515,Z515⟩,⟨(R u4 Z1822 4),(R Z6514 u108 108),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2947 57),Z4292⟩,⟨⟨Z717,(R Z5463 u91 91),Z717,Z717⟩,⟨(R u120 Z2073 120),(R (R Z6851 u95 95) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u64 Z3267 64),Z4702⟩,⟨⟨(R u53 Z1043 53),Z5724,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u47 Z2421 47),Z7173,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3649,(R Z4869 u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5095 u86 86) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1517,Z6238,Z1517,Z1517⟩,⟨(R u53 Z2763 53),(R Z7588 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4116⟩,⟨⟨(R u4 Z560 4),(R Z5311 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6602,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,Z2999,(R Z4366 u91 91)⟩,⟨⟨(R (R Z756 u95 95) u111 111),Z5525,(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6937 u95 95),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3384,(R Z4749 u78 78)⟩,⟨⟨(R u57 Z1239 57),Z5809,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2505 u108 108) u111 111) u128 128),(R Z7223 u46 46),(R (R (R Z2505 u108 108) u111 111) u128 128),(R (R (R Z2505 u108 108) u111 111) u128 128)⟩,Z3738,(R Z4903 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4952 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1328,Z5962,Z1328,Z1328⟩,⟨Z2639,Z7307,Z2639,Z2639⟩,Z3833⟩,⟨⟨(R u4 Z335 4),(R Z5176 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1644 96),Z6342,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u120 (R u88 Z2898 88) 120),(R Z7735 u95 95),(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,(R Z4180 u86 86)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5370,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1973,Z6751,Z1973,Z1973⟩,(R u64 Z3071 64),Z4544⟩,⟨⟨Z864,Z5579,Z864,Z864⟩,⟨(R Z2263 u42 42),(R Z7063 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3500,(R Z4790 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5003,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1398,Z6042,Z1398,Z1398⟩,⟨(R Z2716 u84 84),(R Z7414 u95 95),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3970⟩,⟨⟨(R u65 Z428 65),(R (R Z5213 u87 87) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1782,Z6418,Z1782,Z1782⟩,(R u121 Z2935 121),(R Z4242 u87 87)⟩,⟨⟨Z705,(R Z5419 u91 91),Z705,Z705⟩,⟨Z2030,Z6793,Z2030,Z2030⟩,(R Z3206 u128 128),Z4664⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5696,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u47 (R u45 Z2405 45) 47),Z7122,(R u47 (R u45 Z2405 45) 47),(R u47 (R u45 Z2405 45) 47)⟩,Z3585,(R Z4823 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5057 u86 86) u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1495 u95 95),Z6174,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u117 Z2745 117),Z7490,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4032 u78 78)⟩,⟨⟨Z526,(R Z5261 u87 87),Z526,Z526⟩,⟨(R u4 Z1833 4),(R Z6536 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2953 57),Z4306⟩,⟨⟨(R u47 Z721 47),(R Z5488 u91 91),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6879 u46 46),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,Z3319,Z4722⟩,⟨⟨Z1093,Z5737,Z1093,Z1093⟩,⟨(R u47 Z2461 47),(R Z7184 u46 46),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3677,(R Z4875 u78 78)⟩⟩,⟨⟨⟨Z248,(R Z5110 u86 86),Z248,Z248⟩,⟨(R u96 Z1527 96),Z6266,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u117 Z2784 117),(R Z7599 u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4124 u86 86) u87 87)⟩,⟨⟨(R u4 Z566 4),(R Z5320 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u117 Z1907 117),Z6646,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z3003 57),Z4400⟩,⟨⟨Z771,Z5533,Z771,Z771⟩,⟨Z2193,(R Z6983 u95 95),Z2193,Z2193⟩,Z3415,(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R u121 Z1270 121),Z5816,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7242,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3763,(R Z4915 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4964 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1338,Z5978,Z1338,Z1338⟩,⟨Z2665,Z7347,Z2665,Z2665⟩,Z3861⟩,⟨⟨(R u4 Z347 4),(R Z5185 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u1 Z1663 1),(R Z6366 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2916 57),(R Z7749 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4188 u86 86)⟩,⟨⟨Z653,Z5385,Z653,Z653⟩,⟨(R u47 Z1982 47),Z6768,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R (R Z3099 u108 108) u128 128),Z4596⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5586,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2267,Z7072,Z2267,Z2267⟩,Z3531,(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5022,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1439 96),Z6064,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u53 Z2731 53),(R Z7444 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R Z462 u42 42),(R (R Z5219 u87 87) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1793,(R Z6434 u46 46),Z1793,Z1793⟩,(R u121 Z2939 121),(R Z4252 u87 87)⟩,⟨⟨(R u47 Z709 47),(R Z5426 u91 91),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z2058,(R Z6809 u95 95),Z2058,Z2058⟩,(R u64 (R u47 Z3219 47) 64),Z4672⟩,⟨⟨(R u4 Z980 4),Z5705,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u47 (R u45 Z2413 45) 47),(R Z7128 u95 95),(R u47 (R u45 Z2413 45) 47),(R u47 (R u45 Z2413 45) 47)⟩,Z3593,(R Z4847 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5072 u86 86) u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1499 u95 95),Z6196,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u117 Z2751 117),(R Z7513 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4046 u78 78)⟩,⟨⟨(R Z543 u91 91),(R Z5292 u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1838 4),Z6546,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 (R u106 Z2975 106) 121),(R Z4322 u91 91)⟩,⟨⟨(R u47 Z725 47),(R Z5496 u91 91),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6906,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3341,Z4730⟩,⟨⟨Z1101,Z5796,Z1101,Z1101⟩,⟨(R u64 Z2471 64),(R Z7193 u95 95),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3696,(R Z4887 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),(R Z5129 u86 86),(R (R (R Z280 u72 72) u78 78) u86 86),(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6286,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u53 Z2818 53),(R Z7625 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4132 u86 86) u91 91)⟩,⟨⟨(R u68 Z583 68),Z5333,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1924,Z6666,Z1924,Z1924⟩,(R u57 Z3013 57),Z4414⟩,⟨⟨(R Z784 u32 32),Z5552,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2198,Z7039,Z2198,Z2198⟩,Z3424,(R (R Z4766 u78 78) u86 86)⟩,⟨⟨(R Z1282 u91 91),Z5844,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2560,(R Z7252 u108 108),Z2560,Z2560⟩,Z3783,(R Z4921 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4936 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1302,Z5852,Z1302,Z1302⟩,⟨Z2602,Z7294,Z2602,Z2602⟩,Z3797⟩,⟨⟨Z304,(R Z5146 u86 86),Z304,Z304⟩,⟨Z1568,(R Z6314 u95 95),Z1568,Z1568⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7699 u95 95),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z4161 u86 86)⟩,⟨⟨Z602,Z5339,Z602,Z602⟩,⟨(R Z1949 u46 46),Z6733,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z3028 121),Z4490⟩,⟨⟨(R u1 Z814 1),Z5567,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2235,Z7047,Z2235,Z2235⟩,Z3456,(R (R Z4775 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4976,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1349,Z6002,Z1349,Z1349⟩,⟨(R u120 Z2693 120),(R Z7362 u95 95),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3875⟩,⟨⟨(R u1 Z398 1),(R (R Z5193 u87 87) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1739,(R Z6386 u46 46),Z1739,Z1739⟩,⟨(R u57 Z2928 57),(R (R Z7782 u95 95) u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4200 u87 87)⟩,⟨⟨Z660,Z5400,Z660,Z660⟩,⟨Z2016,Z6780,Z2016,Z2016⟩,(R (R Z3104 u108 108) u128 128),Z4612⟩,⟨⟨Z917,Z5677,Z917,Z917⟩,⟨(R u106 Z2386 106),(R Z7086 u95 95),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3566,(R (R Z4806 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5039,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1470 u61 61),Z6106,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u117 Z2738 117),(R (R Z7456 u95 95) u108 108),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z3996 u78 78)⟩,⟨⟨(R Z487 u78 78),(R Z5229 u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1814,(R Z6498 u95 95),Z1814,Z1814⟩,(R u121 Z2944 121),Z4266⟩,⟨⟨(R u47 Z714 47),(R Z5452 u91 91),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z2067,(R Z6839 u95 95),Z2067,Z2067⟩,(R (R (R Z3261 u95 95) u111 111) u128 128),Z4688⟩,⟨⟨(R u53 Z1027 53),Z5720,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z2418 47),Z7145,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3620,(R Z4856 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5086 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1508,Z6226,Z1508,Z1508⟩,⟨(R u53 Z2760 53),Z7582,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4080⟩,⟨⟨(R u4 Z554 4),(R Z5302 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1860 68),(R Z6570 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 (R u106 Z2980 106) 121),(R Z4352 u91 91)⟩,⟨⟨(R Z752 u95 95),(R Z5506 u91 91),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6923 u95 95),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3372,(R Z4742 u78 78)⟩,⟨⟨(R Z1154 u24 24),Z5804,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2501 u108 108) u111 111) u128 128),Z7217,(R (R (R Z2501 u108 108) u111 111) u128 128),(R (R (R Z2501 u108 108) u111 111) u128 128)⟩,Z3732,(R Z4897 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4949,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1313,Z5868,Z1313,Z1313⟩,⟨Z2623,Z7301,Z2623,Z2623⟩,Z3809⟩,⟨⟨(R Z329 u72 72),(R Z5164 u86 86),(R Z329 u72 72),(R Z329 u72 72)⟩,⟨Z1572,Z6326,Z1572,Z1572⟩,⟨(R u117 Z2846 117),(R Z7718 u108 108),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4170 u86 86)⟩,⟨⟨Z637,Z5361,Z637,Z637⟩,⟨Z1965,(R Z6739 u95 95),Z1965,Z1965⟩,Z3052,Z4508⟩,⟨⟨(R u65 Z849 65),Z5572,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2239 u108 108),Z7057,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3489,(R (R Z4782 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4999,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1364,(R Z6014 u46 46),Z1364,Z1364⟩,⟨(R u120 Z2703 120),(R Z7383 u108 108),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3879⟩,⟨⟨(R u65 Z422 65),(R Z5207 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u106 Z1755 106),Z6412,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 Z2932 121),(R (R Z7833 u46 46) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4226 u87 87)⟩,⟨⟨Z669,Z5415,Z669,Z669⟩,⟨(R Z2027 u111 111),Z6787,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3158,Z4650⟩,⟨⟨Z941,Z5690,Z941,Z941⟩,⟨(R u47 (R u45 Z2402 45) 47),Z7099,(R u47 (R u45 Z2402 45) 47),(R u47 (R u45 Z2402 45) 47)⟩,Z3575,(R Z4815 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5054,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1479,(R Z6136 u95 95),Z1479,Z1479⟩,⟨(R u117 Z2742 117),(R Z7475 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4026 u78 78)⟩,⟨⟨Z517,(R Z5255 u87 87),Z517,Z517⟩,⟨(R u4 Z1827 4),(R Z6518 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2948 57),Z4294⟩,⟨⟨(R u47 Z718 47),(R Z5474 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R Z2078 u72 72),(R (R Z6852 u46 46) u95 95),(R Z2078 u72 72),(R Z2078 u72 72)⟩,(R u64 Z3270 64),Z4704⟩,⟨⟨(R u117 Z1067 117),Z5733,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2454,Z7175,Z2454,Z2454⟩,Z3651,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5099 u86 86) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1518,Z6242,Z1518,Z1518⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7593 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z4118⟩,⟨⟨(R u4 Z561 4),(R Z5312 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6630,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u57 Z3000 57),(R Z4368 u91 91)⟩,⟨⟨(R (R Z757 u95 95) u111 111),Z5529,(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u106 Z2187 106),(R Z6941 u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3385,(R Z4750 u78 78)⟩,⟨⟨(R u57 Z1242 57),Z5810,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2506 u108 108) u128 128),Z7225,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3739,(R Z4905 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4957 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1335,Z5966,Z1335,Z1335⟩,⟨Z2660,(R Z7323 u95 95),Z2660,Z2660⟩,Z3835⟩,⟨⟨(R u4 Z339 4),(R Z5177 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6350,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u120 (R u88 Z2901 88) 120),(R (R Z7736 u95 95) u108 108),(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩,(R Z4182 u86 86)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5371,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1974,(R Z6755 u95 95),Z1974,Z1974⟩,Z3072,Z4546⟩,⟨⟨Z882,Z5580,Z882,Z882⟩,⟨(R Z2264 u42 42),(R Z7064 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3505,(R Z4792 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5005,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1420 u32 32),Z6046,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u53 Z2722 53),(R Z7435 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z3976 u78 78)⟩,⟨⟨Z436,(R (R Z5215 u87 87) u91 91),Z436,Z436⟩,⟨Z1787,Z6422,Z1787,Z1787⟩,(R u121 Z2936 121),(R Z4246 u87 87)⟩,⟨⟨Z706,(R Z5422 u91 91),Z706,Z706⟩,⟨Z2052,Z6795,Z2052,Z2052⟩,(R Z3207 u128 128),Z4666⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5697,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u47 Z2407 47),(R Z7123 u108 108),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3586,(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),(R (R (R Z5058 u86 86) u87 87) u91 91),(R (R (R u68 Z174 68) u72 72) u84 84),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨(R Z1496 u95 95),Z6178,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u117 Z2747 117),Z7491,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4040 u78 78)⟩,⟨⟨Z532,(R Z5267 u87 87),Z532,Z532⟩,⟨(R u4 Z1834 4),Z6538,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2955 57),Z4310⟩,⟨⟨Z722,(R Z5491 u91 91),Z722,Z722⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6890,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,Z3327,Z4724⟩,⟨⟨(R Z1097 u24 24),Z5742,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u64 (R u47 Z2462 47) 64),Z7189,(R u64 (R u47 Z2462 47) 64),(R u64 (R u47 Z2462 47) 64)⟩,Z3689,(R Z4883 u78 78)⟩⟩,⟨⟨⟨Z250,(R Z5112 u86 86),Z250,Z250⟩,⟨(R u96 Z1530 96),Z6270,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u117 Z2785 117),(R (R Z7600 u95 95) u108 108),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u68 Z574 68),(R Z5325 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1909 117),(R Z6654 u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3010 57),Z4402⟩,⟨⟨Z773,Z5535,Z773,Z773⟩,⟨(R u47 Z2194 47),(R Z6992 u95 95),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3417,(R (R Z4761 u78 78) u86 86)⟩,⟨⟨(R u121 Z1271 121),Z5838,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3775,(R Z4918 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4965 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1339,Z5986,Z1339,Z1339⟩,⟨Z2666,(R Z7349 u46 46),Z2666,Z2666⟩,Z3866⟩,⟨⟨(R u4 Z352 4),(R Z5186 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1689 65),Z6370,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2917 57),(R Z7754 u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4190 u87 87)⟩,⟨⟨Z654,Z5387,Z654,Z654⟩,⟨Z1984,Z6769,Z1984,Z1984⟩,(R Z3100 u128 128),Z4598⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5654,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2268 u42 42),(R Z7073 u95 95),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3533,(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z5027,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R Z1444 u84 84) u91 91),Z6074,(R (R Z1444 u84 84) u91 91),(R (R Z1444 u84 84) u91 91)⟩,⟨(R u53 Z2732 53),Z7447,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z3986 u78 78)⟩,⟨⟨(R Z464 u42 42),(R (R Z5220 u87 87) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1796,Z6442,Z1796,Z1796⟩,(R u121 Z2940 121),(R Z4254 u91 91)⟩,⟨⟨Z710,(R Z5428 u91 91),Z710,Z710⟩,⟨(R u120 Z2059 120),Z6816,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u64 (R u47 Z3221 47) 64),Z4674⟩,⟨⟨(R u4 Z984 4),Z5706,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u47 (R u45 Z2414 45) 47),(R Z7132 u108 108),(R u47 (R u45 Z2414 45) 47),(R u47 (R u45 Z2414 45) 47)⟩,Z3594,(R Z4848 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5074 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1500,Z6206,Z1500,Z1500⟩,⟨(R u117 Z2752 117),(R Z7522 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4048 u78 78)⟩,⟨⟨(R Z544 u91 91),(R Z5295 u87 87),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u68 Z1848 68),Z6548,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2976 121),(R Z4328 u91 91)⟩,⟨⟨Z732,(R Z5498 u91 91),Z732,Z732⟩,⟨(R u121 Z2123 121),(R Z6908 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352,Z4732⟩,⟨⟨(R Z1102 u24 24),Z5797,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2472,(R Z7197 u108 108),Z2472,Z2472⟩,Z3725,(R Z4888 u78 78)⟩⟩,⟨⟨⟨Z281,(R Z5131 u86 86),Z281,Z281⟩,⟨Z1564,Z6294,Z1564,Z1564⟩,⟨(R u53 Z2819 53),(R Z7688 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4134 u86 86)⟩,⟨⟨(R u68 Z586 68),Z5334,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1931,(R (R Z6674 u46 46) u108 108),Z1931,Z1931⟩,(R u57 Z3014 57),Z4416⟩,⟨⟨(R u96 Z790 96),Z5554,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u47 Z2202 47),Z7040,(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3425,(R (R Z4767 u78 78) u86 86)⟩,⟨⟨Z1288,Z5845,Z1288,Z1288⟩,⟨Z2576,(R Z7259 u95 95),Z2576,Z2576⟩,Z3784,(R (R Z4922 u87 87) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18903 ok18903)
